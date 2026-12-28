import DyadicBound
open GraphPebbling.Core GraphPebbling.PaperF TargetSaving
namespace Prepub.Demand
variable {V : Type} {G : Graph V} [DecidableEq V] {D : Board V} {m : Nat}

section
variable {C A : Board V} {t : Nat} {y : V}

/-- Arbitrarily many requests can be redirected if the designated site
has room for the bounded residual stack. -/
theorem redirect_dyadic (h : Connected G) {m : Nat} (diam : HasDiam G m)
    (extra : Extra D A) (zero : A y = 0)
    (room : threshold G.order (2^m) ≤ D y) (totalD : t ≤ mass G D)
    (big : t * 2^m < mass G C + G.order) (win : Delivers G (addBoard C A) y t) :
    ∃ B, leBoard B D ∧ mass G B = t ∧ CoversDist G C B := by
  induction t using Nat.strongRecOn generalizing C with
  | ind t ih =>
    by_cases small : t ≤ D y
    · exact marked_part extra zero small win
    have peel : Peel G (2^m) C A y t := by
      apply Classical.byContradiction
      intro bad
      have := dyadic_bound big win bad
      omega
    obtain ⟨k,S,hk,kt,s,sub,r⟩ := peel
    have count := minus_mass G sub
    rw [scale_mass,s,Nat.mul_comm (2^m)] at count
    have size : (t-k)*2^m < mass G (minus C (scale (2^m) S)) + G.order := by
      have := Nat.mul_le_mul_right (2^m) kt
      rw [Nat.sub_mul]; omega
    obtain ⟨B,bd,mb,b⟩ := ih (t-k) (by omega) (by omega) size r
    have := minus_mass G bd
    obtain ⟨E,es,me⟩ := trim_board G (minus D B) k (by omega)
    refine ⟨addBoard B E,?_,?_,?_⟩
    · intro x; have := es x; have := bd x
      simp only [addBoard,minus] at *; omega
    · rw [mass_add,mb,me]; omega
    · have c := coversDist_add G b (chunk_play h diam S E (by omega))
      rw [subtract sub] at c
      exact c

end

theorem dyadic_heavy_bound (h : Connected G) (diam : HasDiam G m) {y : V}
    (room : threshold G.order (2^m) ≤ D y) :
    piDist G h D + supportSize G D ≤
      max (piRooted G h y (mass G D)) (mass G D * 2^m) + 1 := by
  let p := max (piRooted G h y (mass G D)) (mass G D * 2^m)
  have hp : mass G D * 2^m ≤ p := Nat.le_max_right _ _
  have hr : piRooted G h y (mass G D) ≤ p := Nat.le_max_left _ _
  have ord : 0 < G.order := List.length_pos_of_mem (G.complete y)
  have hy : 0 < D y := Nat.lt_of_lt_of_le (Nat.mul_pos ord (Nat.succ_pos _)) room
  have mt : 0 < mass G D := Nat.lt_of_lt_of_le hy (le_total_of_mem (G.complete y))
  have sz := TargetSaving.size G D mt
  have := Nat.le_mul_of_pos_right (mass G D) (show 0 < 2^m from Nat.pow_pos (by decide))
  suffices piDist G h D ≤ p+1-supportSize G D by
    change piDist G h D + supportSize G D ≤ p + 1
    omega
  apply piDist_le_of_upper
  intro C large
  let A := decAt (marks D) y
  have ex : Extra D A := by
    intro x
    by_cases a : x = y
    · subst x; simp [A,decAt,marks,hy]
    simp [A,decAt,marks,a]; split <;> omega
  have zero : A y = 0 := by simp [A,decAt,marks,hy]
  have ma : mass G A + 1 = supportSize G D := by
    rw [← marks_count]
    exact mass_decAt G (by simp [marks,hy])
  have win := (piRooted_spec G h y (mass G D)).1 (addBoard C A) (by rw [mass_add]; omega)
  obtain ⟨B,sub,mb,b⟩ := redirect_dyadic h diam ex zero room (Nat.le_refl _) (by omega) win
  have eq : B = D := by
    have r : mass G (minus D B) = 0 := by have := minus_mass G sub; omega
    funext x
    have e := total_eq_zero_iff.mp r x (G.complete x)
    have := sub x
    unfold minus at e; omega
  exact eq ▸ b

theorem dyadic_heavy_strong (h : Connected G) (diam : HasDiam G m) {y : V}
    (room : threshold G.order (2^m) ≤ D y) :
    piDist G h D + supportSize G D ≤ piK G h (mass G D) + 1 :=
  Nat.le_trans (dyadic_heavy_bound h diam room) (Nat.add_le_add_right (Nat.max_le.mpr
    ⟨piRooted_le_piK G h y _,stack_floor h diam _⟩) 1)

/-- If each requested multiplicity is below the threshold, total mass is
at most this explicit function of order and diameter. -/
def dyadic_limit (n m : Nat) := n * (threshold n (2^m) - 1)

theorem dyadic_strong_large (h : Connected G) (diam : HasDiam G m)
    (large : dyadic_limit G.order m < mass G D) :
    piDist G h D + supportSize G D ≤ piK G h (mass G D) + 1 := by
  obtain ⟨y,_,hy⟩ := exists_ge_of_total_gt G.verts D (threshold G.order (2^m) - 1) large
  exact dyadic_heavy_strong h diam (y:=y) (by omega)

theorem dyadic_target_large (h : Connected G) (diam : HasDiam G m)
    (large : dyadic_limit G.order m < mass G D) :
    piDist G h D ≤ piK G h (mass G D) := by
  have := dyadic_strong_large h diam large
  have := (TargetSaving.size G D (by omega)).1
  omega

theorem dyadic_strong_finite (h : Connected G) (diam : HasDiam G m) :
    (∀ B : Board V, 0 < mass G B →
      piDist G h B + supportSize G B ≤ piK G h (mass G B) + 1) ↔
    (∀ B : Board V, 0 < mass G B → (∀ x, B x < threshold G.order (2^m)) →
      piDist G h B + supportSize G B ≤ piK G h (mass G B) + 1) := by
  refine ⟨fun a B pos _ => a B pos,?_⟩
  intro a B pos
  by_cases e : ∃ x, threshold G.order (2^m) ≤ B x
  · obtain ⟨x,b⟩ := e
    exact dyadic_heavy_strong h diam b
  exact a B pos (fun x => Nat.lt_of_not_ge fun b => e ⟨x,b⟩)

theorem dyadic_target_finite (h : Connected G) (diam : HasDiam G m) :
    (∀ B : Board V, 0 < mass G B → piDist G h B ≤ piK G h (mass G B)) ↔
    (∀ B : Board V, 0 < mass G B → (∀ x, B x < threshold G.order (2^m)) →
      piDist G h B ≤ piK G h (mass G B)) := by
  refine ⟨fun a B pos _ => a B pos,?_⟩
  intro a B pos
  by_cases e : ∃ x, threshold G.order (2^m) ≤ B x
  · obtain ⟨x,b⟩ := e
    have := dyadic_heavy_strong h diam b
    have := (TargetSaving.size G B pos).1
    omega
  exact a B pos (fun x => Nat.lt_of_not_ge fun b => e ⟨x,b⟩)

theorem dyadic_eventual_all [Nonempty V] (h : Connected G) :
    ∃ T, ∀ B : Board V, T ≤ mass G B →
      piDist G h B + supportSize G B ≤ piK G h (mass G B) + 1 := by
  obtain ⟨m,diam⟩ := diameter_exists h
  exact ⟨dyadic_limit G.order m + 1,fun _ large => dyadic_strong_large h diam large⟩

end Prepub.Demand
