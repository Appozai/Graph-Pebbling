import PebblingCore

open GraphPebbling.Core
namespace Separator
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {C : Board V}

def wing (f : V → Bool) (z : V) (C : Board V) : Board V :=
  fun v => if f v then C v else if v=z then 0 else 1

omit [DecidableEq V] in
theorem pair_forbidden (fail : ¬ Solves G C r) {x : V} (e : G.adj x r) : C x ≤ 1 := by
  classical
  apply Nat.le_of_not_gt
  intro h
  exact fail (delivers_of_walkLen G (.step e (.refl _)) (by omega))

omit [DecidableEq V] in
theorem remains {B : Board V} (fail : ¬ Solves G C r) (hr : Reach G C B) :
    ¬ Solves G B r := by
  rintro ⟨E,t,h⟩; exact fail ⟨E,reach_trans hr t,h⟩

/-- Pad one side with isolated singletons and leave the other endpoint
empty. A first crossing could have been redirected to the failed site. -/
theorem wing_bound (f : V → Bool) {z : V} (out : f z = false)
    (price : HasRootedUpper G z 1 G.order)
    (boundary : ∀ u v, f u = true → f v = false → G.adj u v → G.adj u r)
    (fail : ¬ Solves G C r) :
    mass G (wing f z C) < G.order := by
  apply Nat.lt_of_not_ge
  intro h
  obtain ⟨B,hr,hb⟩ := price _ h
  have mimic : ∃ X, Reach G C X ∧ B = wing f z X := by
    clear hb
    induction hr with
    | refl => exact ⟨C,.refl _,rfl⟩
    | @tail A B _ st ih =>
      obtain ⟨X,hx,rfl⟩ := ih
      obtain ⟨u,v,e,src,hu,hv,ho⟩ := st
      have fu : f u = true := by
        cases h : f u
        · simp only [wing,h,Bool.false_eq_true,ite_false] at src
          split at src <;> omega
        · rfl
      have fv : f v = true := by
        cases h : f v
        · have := pair_forbidden (remains fail hx) (boundary _ _ fu h e)
          simp [wing,fu] at src; omega
        · rfl
      let Y : Board V := fun w => if f w then B w else X w
      have hy : Step G X Y := by
        refine ⟨u,v,e,by simpa [wing,fu] using src,by simpa [Y,wing,fu] using hu,
          by simpa [Y,wing,fv] using hv,?_⟩
        intro w a b
        cases h : f w <;> simp [Y,h,ho w a b,wing]
      refine ⟨Y,.tail hx hy,?_⟩
      funext w
      cases h : f w with
      | true => simp [wing,Y,h]
      | false =>
        rw [ho w (by intro e; subst w; simp [fu] at h) (by intro e; subst w; simp [fv] at h)]
        simp [wing,h]
  obtain ⟨X,_,rfl⟩ := mimic
  simp [wing,out] at hb

theorem gain (f : V → Bool) {z : V} (out : f z = false)
    (price : HasRootedUpper G z 1 G.order)
    (boundary : ∀ u v, f u = true → f v = false → G.adj u v → G.adj u r)
    (fail : ¬ Solves G C r) {x v : V} (fx : f x = false) (fv : f v = true)
    (e : G.adj x v) (ge : 2 ≤ C x) :
    mass G (wing f z C) + 1 < G.order := by
  have ne : x ≠ v := fun h => by subst v; simp [fx] at fv
  let B := fun y => if y=x then C x-2 else if y=v then C v+1 else C y
  have st : Step G C B := ⟨x,v,e,ge,by simp [B]; omega,
    by simp [B,Ne.symm ne],by intro w a b; simp [B,a,b]⟩
  have bound := wing_bound f out price boundary (remains fail (reach_step st))
  have eq : wing f z B = addBoard (wing f z C) (single v 1) := by
    funext y
    by_cases h : y=x
    · subst y; simp [wing,fx,addBoard,single,ne]
    by_cases k : y=v
    · subst y; simp [wing,fv,addBoard,single,B,h]
    simp [wing,addBoard,single,h,k,B]
  rwa [eq,mass_add,mass_single] at bound

/-- Two disjoint sides with a common separating layer. Every site on
the separator sees the same outside neighbours. -/
theorem transfer (l b : V → Bool) {u v : V} (lu : l u = true) (bv : b v = true)
    (disj : ∀ x, l x = true → b x = false)
    (left : HasRootedUpper G u 1 G.order) (right : HasRootedUpper G v 1 G.order)
    (lb : ∀ x y, l x = true → l y = false → G.adj x y → G.adj x r)
    (bb : ∀ x y, b x = true → b y = false → G.adj x y → G.adj x r)
    (rl : l r = false) (rb : b r = false)
    (twins : ∀ x y z, l x = false → b x = false → l z = false → b z = false → l y = true → G.adj x y → G.adj z y)
    (leftExit : ∀ x, l x = false → b x = false → ∃ y, l y = true ∧ G.adj x y)
    (rightExit : ∀ x, l x = false → b x = false → ∃ y, b y = true ∧ G.adj x y) :
    HasRootedUpper G r 1 G.order := by
  intro C massC
  apply Classical.byContradiction
  intro fail
  have ru : r ≠ u := by intro e; subst r; simp [lu] at rl
  have rv : r ≠ v := by intro e; subst r; simp [bv] at rb
  have lv : l v = false := by cases h : l v <;> first | rfl | exact absurd (disj v h) (by simp [bv])
  have bu := disj u lu
  have zr : C r = 0 := Nat.eq_zero_of_not_pos (fun h => fail ⟨_,.refl _,h⟩)
  have a := wing_bound l lv right lb fail
  have d := wing_bound b bu left bb fail
  let p (x : V) := if l x = false ∧ b x = false then C x / 2 else 0
  have hsum : mass G C + G.order + 1 ≤
      mass G (wing l v C) + mass G (wing b u C) + 2 + 2*mass G p := by
    have h : mass G (fun x => C x + 1 + single r 1 x) ≤
        mass G (fun x => wing l v C x + wing b u C x + single u 1 x + single v 1 x + 2*p x) := by
      apply total_le_total
      intro x _
      by_cases hr : x=r
      · subst x; simp [wing,p,rl,rb,zr,single,ru,rv]
      have dx := disj x
      cases hl : l x <;> cases hb : b x <;>
        simp [p,hl,hb,wing,single,hr] at * <;> split <;> (try split) <;> omega
    unfold mass at *
    simp only [total_add,total_const,total_scale_left,Nat.mul_one] at h
    have (x : V) : total G.verts (single x 1) = 1 := mass_single _ _ _
    rw [this r,this u,this v] at h
    unfold Graph.order
    omega
  by_cases big : ∃ x, l x=false ∧ b x=false ∧ 2 ≤ C x
  · obtain ⟨x,hl,hb,ge⟩ := big
    obtain ⟨y,hy,e⟩ := leftExit x hl hb
    obtain ⟨w,hw,g⟩ := rightExit x hl hb
    have a' := gain l lv right lb fail hl hy e ge
    have d' := gain b bu left bb fail hb hw g ge
    have cap : mass G p ≤ 1 := by
      have ne : x ≠ y := by intro t; subst y; simp [hl] at hy
      let A := fun v => if v=x then C x-2 else if v=y then C y+1 else C v
      have st : Step G C A := ⟨x,y,e,ge,by simp [A]; omega,
        by simp [A,Ne.symm ne],by intro v a b; simp [A,a,b]⟩
      have no := remains fail (reach_step st)
      have hy1 : 1 ≤ A y := by simp [A,Ne.symm ne]
      have lim (z : V) (hz : l z = false) (ht : b z = false) (adj : G.adj z y) : A z ≤ 1 := by
        apply Nat.le_of_not_gt
        intro h
        have hn : z ≠ y := fun h => by subst z; simp [hy] at hz
        let B := fun v => if v=z then A z-2 else if v=y then A y+1 else A v
        have s : Step G A B := ⟨z,y,adj,h,by simp [B]; omega,
          by simp [B,Ne.symm hn],by intro v a b; simp [B,a,b]⟩
        have := pair_forbidden (remains no (reach_step s)) (lb _ _ hy hl (G.symm e))
        simp [B,Ne.symm hn] at this
        omega
      refine Nat.le_trans ?_ (Nat.le_of_eq (mass_single G x 1))
      apply mass_mono
      intro z
      by_cases h : z=x
      · subst z
        have := lim x hl hb e
        simp [A] at this; simp [p,single,hl,hb]; omega
      by_cases h1 : l z = false ∧ b z = false
      · have := lim z h1.1 h1.2 (twins x y z hl hb h1.1 h1.2 hy e)
        have hyz : z ≠ y := fun e => by subst z; simp [hy] at h1
        simp [A,h,hyz] at this
        simp [p,h1,single,h]; omega
      simp [p,h1,single,h]
    omega
  have he : mass G p = 0 := total_zero_of_all_zero (fun x _ => by
    unfold p; split
    · rename_i h
      have : C x < 2 := Nat.lt_of_not_ge fun hx => big ⟨x,h.1,h.2,hx⟩
      omega
    · rfl)
  omega
end Separator
