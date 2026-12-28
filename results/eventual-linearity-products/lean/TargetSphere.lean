import TargetReduced
open GraphPebbling.Core GraphPebbling.PaperF TargetSaving
namespace Prepub.Demand
variable {V : Type} {G : Graph V} [DecidableEq V]

/-- A full stack just below the distance bound can be padded at all other
    farthest sites. Their odd remainders have zero potential. -/
theorem far_stack (h : Connected G) (x y : V) {m t : Nat}
    (far : d h x y = m) (cap : ∀ v, d h x v ≤ m) (pos : 0 < t)
    (A : Board V) (thin : ∀ v, A v ≤ 1)
    (site : ∀ v, 0 < A v → d h x v = m ∧ v ≠ y ∧ v ≠ x) :
    t * 2^m + mass G A ≤ piRooted G h x t := by
  let W := fun v => 2^(m - d h x v)
  have pw (v : V) : 0 < W v := Nat.one_le_two_pow
  have wx : W x = 2^m := by
    simp [W,dist_eq h (x:=x) (y:=x) (k:=0) ⟨.refl _,fun _ _ => Nat.zero_le _⟩]
  have wy : W y = 1 := by simp [W,far]
  let f := fun v j => if 0 < A v then 2 * (j / 2) else j * W v
  have pay (u : V) (j : Nat) : f u j + 2 * W u ≤ f u (j+2) := by
    by_cases a : 0 < A u
    · have e : W u = 1 := by simp [W,(site u a).1]
      simp only [f,a,↓reduceIte,e]; omega
    simp [f,a,Nat.add_mul]
  have edge (u v : V) (e : G.adj u v) (j : Nat) : f v (j+1) ≤ f v j + 2 * W u := by
    by_cases a : 0 < A v
    · have := pw u
      simp only [f,a,↓reduceIte]; omega
    have b : m - d h x v ≤ m - d h x u + 1 := by
      have := dist_step h x (G.symm e)
      have := cap u
      omega
    have l := Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) b
    rw [Nat.pow_succ,Nat.mul_comm] at l
    simpa [f,a,Nat.succ_mul,W] using l
  let k := t * 2^m - 1
  let B := addBoard (single y k) A
  have start : (fun v => f v (B v)) = single y k := by
    funext v
    by_cases a : 0 < A v
    · have s := (site v a).2.1
      have e : A v = 1 := by have := thin v; omega
      simp [B,f,addBoard,single,s,e]
    have z : A v = 0 := by omega
    by_cases b : v = y
    · subst v; simp [B,f,addBoard,single,z,wy]
    simp [B,f,addBoard,single,b,z]
  have loss : ¬ Delivers G B x t := by
    rintro ⟨E,r,l⟩
    have a := tariff G f (fun u => 2 * W u) edge pay r
    rw [start,show total G.verts (single y k) = k from mass_single G y k] at a
    have b := Nat.le_trans (le_total_of_mem (f:=fun v => f v (E v)) (G.complete x)) a
    have z : ¬ 0 < A x := fun p => (site x p).2.2 rfl
    simp only [f,z,↓reduceIte,wx] at b
    have := Nat.mul_le_mul_right (2^m) l
    have := Nat.mul_pos pos (show 0 < 2^m from Nat.one_le_two_pow)
    unfold k at b; omega
  have := piRooted_gt_of_fail G h x t loss
  unfold B at this
  rw [mass_add,mass_single] at this
  unfold k at this; omega

/-- Rooted at the source, the stacked price pays for the whole distance
    bill and the support correction, including ties in the farthest sphere. -/
theorem bill_support (h : Connected G) (D : Board V) (x : V) (pos : 0 < mass G D) :
    bill G (cost h) D x + supportSize G D ≤ piRooted G h x (mass G D) + 1 := by
  letI : Nonempty V := ⟨x⟩
  obtain ⟨y,far⟩ := attain G (d h x)
  let m := top G.verts (d h x)
  change d h x y = m at far
  have cap (v : V) : d h x v ≤ m := le_top _ (G.complete v)
  let A : Board V := fun v => if d h x v = m ∧ v ≠ y ∧ v ≠ x then 1 else 0
  have b := far_stack h x y (m:=m) far cap pos A (by intro v; unfold A; split <;> omega)
    (by intro v; unfold A; split <;> simp_all)
  have s : leBoard (addBoard (fun v => D v * cost h x v) (marks D))
      (addBoard (addBoard (scale (2^m) D) A) (single y 1)) := by
    intro v
    have p : cost h x v ≤ 2^m := Nat.pow_le_pow_right (by decide) (cap v)
    have a := Nat.mul_le_mul_left (D v) p
    rw [Nat.mul_comm (D v) (2^m)] at a
    simp only [addBoard,marks,scale,single]
    by_cases dv : 0 < D v
    · simp only [dv,↓reduceIte]
      by_cases q : d h x v = m
      · by_cases e : v = y
        · simp only [e,↓reduceIte] at *; omega
        have g : v ≠ x := by
          intro z
          have zz : d h x x = 0 := dist_eq h ⟨.refl _,fun _ _ => Nat.zero_le _⟩
          have k : d h x y = 0 := by rw [far,← q,z,zz]
          have eq : y = x := by
            have w := (metric h x y).1
            rw [k] at w
            cases w; rfl
          exact e (z.trans eq.symm)
        have u : A v = 1 := by simp [A,q,e,g]
        omega
      have u : cost h x v < 2^m :=
        Nat.pow_lt_pow_right (by decide) (Nat.lt_of_le_of_ne (cap v) q)
      have l := Nat.mul_lt_mul_of_pos_left u dv
      rw [Nat.mul_comm (D v) (2^m)] at l
      omega
    simp only [dv,↓reduceIte]; omega
  have a := mass_mono G s
  rw [mass_add,mass_add,mass_add,marks_count,scale_mass,mass_single,
    Nat.mul_comm (2^m) (mass G D)] at a
  unfold bill
  omega

theorem slope_support (h : Connected G) (D : Board V) (pos : 0 < mass G D) :
    slope h D + supportSize G D ≤ piK G h (mass G D) + 1 := by
  obtain ⟨x,_⟩ := positive_site pos
  letI : Nonempty V := ⟨x⟩
  obtain ⟨y,e⟩ := attain G (bill G (cost h) D)
  unfold slope; rw [←e]
  have := bill_support h D y pos
  have := piRooted_le_piK G h y (mass G D)
  omega

end Prepub.Demand
