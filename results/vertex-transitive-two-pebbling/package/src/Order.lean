import Crowd
/- Leaf B1 in terms of the order alone: a vertex-transitive graph of diameter at most `D <= s*s` with more than
2^((4s+10)D) vertices has two-pebbling. No degree is assumed. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Spare Linked Chain Sym Carry Orbit Law
namespace Grow
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {D : Nat}

/-- A vertex within `i+j` has a stop within `i` of the start and `j` of the end. -/
theorem split (c : Connected G) (i : Nat) (v : V) : ∀ (j : Nat) (u : V), dst c v u ≤ i + j →
    ∃ w, dst c v w ≤ i ∧ dst c w u ≤ j := by
  have self : ∀ u, dst c u u ≤ 0 := fun u => (Prepub.Demand.metric c u u).2 0 (.refl u)
  intro j
  induction j with
  | zero => exact fun u l => ⟨u, l, self u⟩
  | succ j ih =>
    intro u l
    by_cases k : dst c v u ≤ i + j
    · obtain ⟨w, a, b⟩ := ih u k; exact ⟨w, a, by omega⟩
    · obtain ⟨x, xe, ad⟩ := closer c (v := v) (u := u) (j := i + j) (by omega)
      obtain ⟨w, a, b⟩ := ih x (by omega)
      have s := Prepub.Demand.dist_step c w (G.symm ad)
      change dst c w u ≤ dst c w x + 1 at s
      exact ⟨w, a, by omega⟩

/-- Balls grow at most multiplicatively. -/
theorem ball_add (c : Connected G) (tr : TransitiveAt G r) (i j : Nat) : ball c (i+j) r ≤ ball c i r * ball c j r := by
  classical
  have e : ball c i r * ball c j r = total G.verts fun w => total G.verts fun u =>
      (if dst c r w ≤ i then 1 else 0) * (if dst c w u ≤ j then 1 else 0) := by
    rw [show ball c i r = total G.verts fun w => if dst c r w ≤ i then 1 else 0 by
      unfold ball sites; exact total_congr fun _ _ => by split <;> rfl, ← scale_right]
    refine total_congr fun w _ => ?_
    rw [total_scale_left, ← ball_same c tr j w]; congr 1
    unfold ball sites; exact total_congr fun _ _ => by split <;> rfl
  rw [e, swap]; unfold ball sites
  refine total_le_total fun u _ => ?_
  by_cases k : dst c r u ≤ i + j
  · obtain ⟨w, a, b⟩ := split c i r j u k
    refine Nat.le_trans ?_ (le_total_of_mem (f := fun w => (if dst c r w ≤ i then 1 else 0) * (if dst c w u ≤ j then 1 else 0)) (G.complete w))
    simp only [a, b, k, ite_true]; exact Nat.le_refl _
  · rw [ite_eq_right k]; exact Nat.zero_le _

theorem ball_pow (c : Connected G) (tr : TransitiveAt G r) (k : Nat) : ∀ a, ball c (k * a) r ≤ ball c k r ^ a
  | 0 => by
    refine Nat.le_trans (sites_mono (q := fun u => u = r) fun u l => dst_zero c (Nat.le_zero.mp l)) ?_
    rw [sites_eq]; exact Nat.le_refl _
  | a+1 => by
    rw [Nat.mul_succ, Nat.pow_succ]
    exact Nat.le_trans (ball_add c tr _ _) (Nat.mul_le_mul_right _ (ball_pow c tr k a))

theorem order_le_pow (c : Connected G) (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D) {k a : Nat} (l : D ≤ k * a) :
    G.order ≤ ball c k r ^ a := by
  refine Nat.le_trans ?_ (ball_pow c tr k a)
  rw [← Seven.total_one (G := G)]; unfold ball sites
  refine total_le_total fun u _ => ?_
  rw [ite_eq_left (Nat.le_trans (le r u) l)]; exact Nat.le_refl _

theorem ball_one (c : Connected G) (r : V) : ball c 1 r ≤ sites G (G.adj r) + 1 := by
  refine Nat.le_trans (sites_mono (q := fun u => G.adj r u ∨ u = r) fun u l => ?_) (by
    have := sites_or (G := G) (G.adj r) fun u => u = r
    rwa [sites_eq] at this)
  have w := (Prepub.Demand.metric c r u).1
  change WalkLen G r u (dst c r u) at w
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp l with e | e
  · exact .inr (dst_zero c e)
  · rw [e] at w; cases w with
    | step h t => cases t; exact .inl h

/-- **Large order wins**, with a free choice of scale `k`. -/
theorem by_order (c : Connected G) (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D) (D1 : 1 ≤ D) {k a : Nat}
    (l : D ≤ k * a) (big : (16 * ((D+1) * 4 ^ D)) ^ a ≤ G.order) (wide : gate D k ^ D < G.order) : HasGlobal2PP G c := by
  have a0 : a ≠ 0 := fun i => by rw [i] at l; omega
  refine crowd c tr le D1 (k := k) (Nat.le_of_not_lt fun s => ?_) (Nat.le_of_not_lt fun s => ?_)
  · exact absurd (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left s a0) big) (Nat.not_lt.mpr (order_le_pow c tr le l))
  · have := order_le_pow c tr le (k := 1) (a := D) (by omega)
    have := Nat.le_trans this (Nat.pow_le_pow_left (Nat.le_trans (ball_one c r) s) D)
    omega

theorem small_pow : ∀ s : Nat, s * s + 1 ≤ 2 ^ (s+1)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | s+3 => by
    have ih := small_pow (s+2)
    have p : 2 ^ (s+3+1) = 2 ^ (s+2+1) * 2 := Nat.pow_succ ..
    rw [p]
    have e : (s+3) * (s+3) = (s+2) * (s+2) + 2 * (s+2) + 1 := by rw [show s+3 = (s+2)+1 by omega, Nat.add_mul, Nat.mul_add]; omega
    have e2 : 2 * (s+2) ≤ (s+2) * (s+2) := Nat.mul_le_mul_right _ (by omega)
    omega

theorem gate_le {s : Nat} (l : D ≤ s * s) : gate D s ≤ 2 ^ (4 * s + 10) := by
  have b1 : D + 1 ≤ 2 ^ (s+1) := Nat.le_trans (by omega) (small_pow s)
  unfold gate
  have K1 : 1 ≤ 2 ^ s := Nat.pow_pos (by decide)
  have bK : 1 ≤ (D+1) * 2 ^ s := Nat.mul_pos (by omega) K1
  have m := Nat.mul_le_mul b1 b1
  have e1 : 2 ^ (4 * s + 10) = 256 * (2 ^ (s+1) * 2 ^ (s+1) * (2 ^ s * 2 ^ s)) := by
    rw [show 256 = 2 ^ 8 from rfl, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have m2 := Nat.mul_le_mul_right (2 ^ s * 2 ^ s) m
  have e2 : 16 * ((D+1) * ((10 * ((D+1) * 2 ^ s)) * 2 ^ s)) = 160 * ((D+1) * (D+1) * (2 ^ s * 2 ^ s)) := by
    rw [show 16 * ((D+1) * ((10 * ((D+1) * 2 ^ s)) * 2 ^ s)) = 16 * 10 * ((D+1) * (D+1) * (2 ^ s * 2 ^ s)) by ac_rfl]
  refine Nat.le_trans (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (show 8 * ((D+1) * 2 ^ s) + 2 ≤ 10 * ((D+1) * 2 ^ s) by omega)))) ?_
  rw [e2, e1]; omega

/-- **Order alone.** With `s` about the square root of `D`, more than `2^((4s+10)D)` vertices force two-pebbling. -/
theorem large (c : Connected G) (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D) {s : Nat} (l : D ≤ s * s)
    (sD : s ≤ D) (D1 : 1 ≤ D) (big : 2 ^ ((4 * s + 10) * D) < G.order) : HasGlobal2PP G c := by
  refine by_order c tr le D1 l (Nat.le_trans ?_ (Nat.le_of_lt big)) (Nat.lt_of_le_of_lt ?_ big)
  · have d1 : D + 1 ≤ 2 ^ D := Nat.lt_two_pow_self
    have a : 16 * ((D+1) * 4 ^ D) ≤ 2 ^ (3 * D + 4) := by
      refine Nat.le_trans (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right _ d1)) (Nat.le_of_eq ?_)
      rw [show 4 ^ D = 2 ^ (2 * D) by rw [Nat.pow_mul], show 16 = 2 ^ 4 from rfl, ← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    refine Nat.le_trans (Nat.pow_le_pow_left a s) ?_
    rw [← Nat.pow_mul]
    refine Nat.pow_le_pow_right (by decide) ?_
    have : s * D = D * s := Nat.mul_comm _ _
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc 4 s D, this]; omega
  · rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (gate_le l) D
end Grow
#print axioms Grow.by_order
#print axioms Grow.large
