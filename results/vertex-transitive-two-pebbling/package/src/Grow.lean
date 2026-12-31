import LawMain
/- Crowded boards. A losing board has fewer than 2*4^D empty sites, so all but few vertices are good meeting points
for averaged routes. Once every ball of radius `k` contains a good vertex, pebbles only need to travel `k` steps at the
expensive rate, and the degree needed drops from about 2^D to about 4^k. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Spare Linked Chain Sym Carry Orbit Law
namespace Grow
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {D : Nat} {S : List (V → V)} {h : Nat} {p : V → Nat → V}

/-! ### Numbers -/
theorem n1 {b n h T d : Nat} (l : 4 * (b * T) ≤ d) : 4 * (b * (n * (h * T))) ≤ n * (h * d) := by
  have := Nat.mul_le_mul_left (n * h) l
  rw [show 4 * (b * (n * (h * T))) = n * h * (4 * (b * T)) by ac_rfl, ← Nat.mul_assoc n h d]; exact this
theorem n2 {N zw zt f : Nat} (pos : 0 < N) (a : 8 * zw ≤ N) (b : 8 * zt ≤ N) (c : 4 * f ≤ N) : (zw + f) + (zt + f) < N := by omega
theorem n3 {W N X b n h z d : Nat} (pos : 0 < X * (b * (n * h))) (hN : N = n * (h * d)) (deg : 16 * (b * X) ≤ d)
    (a : W * N ≤ 8 * (X * (b * (n * (h * z))))) : 2 * W ≤ z := by
  have e : X * (b * (n * h)) * (16 * W) ≤ W * N := by
    rw [hN, show W * (n * (h * d)) = W * (n * h) * d by ac_rfl,
      show X * (b * (n * h)) * (16 * W) = W * (n * h) * (16 * (b * X)) by ac_rfl]
    exact Nat.mul_le_mul_left _ deg
  have f := Nat.le_trans e a
  rw [show 8 * (X * (b * (n * (h * z)))) = X * (b * (n * h)) * (8 * z) by ac_rfl] at f
  have := Nat.le_of_mul_le_mul_left f pos
  omega

/-- Few routes from any vertex are blocked by a small set. -/
theorem small (bal : ∀ a v, (total S fun f => if f a = v then 1 else 0) = h) (F : V → Prop) (a : V) :
    blocked G S r p D F a ≤ (D+1) * (G.order * (h * sites G F)) := by
  classical
  have l := load (G := G) (r := r) (p := p) (D := D) bal F (fun x => if x = a then 1 else 0) 1 (fun v => by
    refine Nat.le_trans (total_le_total (g := fun x => if x = a then 1 else 0) fun x _ => ?_)
      (Nat.le_of_eq (total_ite_eq G.nodup (G.complete a) 1))
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _)
  rw [Nat.one_mul] at l
  refine Nat.le_trans (Nat.le_of_eq ?_) l
  refine ((total_congr fun x _ => ?_).trans (total_ite_eq G.nodup (G.complete a) (blocked G S r p D F a))).symm
  by_cases k : x = a
  · subst k; simp
  · simp [k]

/-- **Crowded delivery.** Good sources reach a good target although the sites of `F0` are used up. -/
theorem core (bal : ∀ a v, (total S fun f => if f a = v then 1 else 0) = h)
    (aut : ∀ f, f ∈ S → ∃ e : GraphIso G G, e.toFun = f)
    (rt : ∀ u, p u 0 = r ∧ p u D = u ∧ ∀ i, p u i = p u (i+1) ∨ G.adj (p u i) (p u (i+1)))
    {d q : Nat} (dg : ∀ a, sites G (G.adj a) = d) (pos : 0 < G.order * (h * d)) {E : Board V} {Z F0 Q : V → Prop} [DecidablePred Q] {t : V}
    (zero : ∀ v, E v = 0 → Z v ∨ F0 v) (gt : 8 * blocked G S r p D Z t ≤ G.order * (h * d))
    (gq : ∀ w, Q w → 8 * blocked G S r p D Z w ≤ G.order * (h * d))
    (size : 4 * ((D+1) * (sites G F0 + q * (2 * (D+1)))) ≤ d)
    (rich : q * (2 * (D+1)) < total G.verts fun v => if Q v ∧ v ≠ t then E v / 2 else 0) : Delivers G E t q := by
  refine gather (Q := Q) (L := 2 * (D+1)) (fun F sf w qw _ => ?_) rich
  have fb : ∀ a, 4 * blocked G S r p D (fun v => F0 v ∨ F v) a ≤ G.order * (h * d) := fun a => by
    have a1 := small (G := G) (r := r) (p := p) (D := D) bal (fun v => F0 v ∨ F v) a
    have a2 : sites G (fun v => F0 v ∨ F v) ≤ sites G F0 + q * (2 * (D+1)) :=
      Nat.le_trans (sites_or _ _) (Nat.add_le_add_left sf _)
    have a3 := n1 (n := G.order) (h := h) size
    have a4 : (D+1) * (G.order * (h * sites G (fun v => F0 v ∨ F v))) ≤ (D+1) * (G.order * (h * (sites G F0 + q * (2 * (D+1))))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a2))
    omega
  have both : ∀ a, blocked G S r p D (fun v => Z v ∨ (F0 v ∨ F v)) a ≤
      blocked G S r p D Z a + blocked G S r p D (fun v => F0 v ∨ F v) a := fun a => blocked_or _ _ a
  have bw := both w; have bt := both t; have fw := fb w; have ft := fb t
  have gw := gq w qw
  obtain ⟨k, kl, kw⟩ := meet bal aut rt (X := fun v => Z v ∨ (F0 v ∨ F v)) (dg w) (dg t) (by omega)
  refine ⟨k, kl, kw.mono fun v i => i.imp (fun j => ⟨fun e => ?_, fun e => j (.inr (.inr e))⟩) id⟩
  rcases zero v e with a | a
  · exact j (.inl a)
  · exact j (.inr (.inl a))

/-- Sites within `k` of `v`. -/
noncomputable def ball (c : Connected G) (k : Nat) (v : V) : Nat := sites G fun u => dst c v u ≤ k

theorem ball_same (c : Connected G) (tr : TransitiveAt G r) (k : Nat) (v : V) : ball c k v = ball c k r := by
  classical
  have := same c tr (fun x => if x ≤ k then 1 else 0) v
  unfold ball sites
  refine Eq.trans (total_congr fun u _ => ?_) (this.trans (total_congr fun u _ => ?_)) <;> split <;> rfl

/-- **Good vertices are near everywhere.** -/
theorem good_near (bal : ∀ a v, (total S fun f => if f a = v then 1 else 0) = h) (c : Connected G) (tr : TransitiveAt G r)
    {d k : Nat} (dg : ∀ a, sites G (G.adj a) = d) (pos : 0 < G.order * (h * d)) (Z : V → Prop)
    (big : 8 * ((D+1) * sites G Z) < ball c k r) (v : V) :
    ∃ t, dst c v t ≤ k ∧ 8 * blocked G S r p D Z t ≤ G.order * (h * d) := by
  classical
  apply Classical.byContradiction; intro no
  have all : ∀ t, dst c v t ≤ k → G.order * (h * d) < 8 * blocked G S r p D Z t := fun t l =>
    Nat.lt_of_not_le fun g => no ⟨t, l, g⟩
  have l := load (G := G) (r := r) (p := p) (D := D) bal Z (fun _ => 1) d (fun v => by
    rw [← dg v]; unfold sites
    refine total_le_total fun a _ => ?_
    by_cases k : G.adj a v
    · rw [ite_eq_left k, ite_eq_left (G.symm k)]; exact Nat.le_refl _
    · rw [ite_eq_right k]; exact Nat.zero_le _)
  rw [total_congr fun a _ => Nat.one_mul _] at l
  have m : ball c k v * (G.order * (h * d)) ≤ 8 * total G.verts fun a => blocked G S r p D Z a := by
    unfold ball sites; rw [← scale_right, ← total_scale_left]
    refine total_le_total fun a _ => ?_
    by_cases g : dst c v a ≤ k
    · rw [ite_eq_left g, Nat.one_mul]; exact Nat.le_of_lt (all a g)
    · rw [ite_eq_right g, Nat.zero_mul]; exact Nat.zero_le _
  rw [ball_same c tr] at m
  have e : ball c k r * (G.order * (h * d)) ≤ 8 * ((D+1) * sites G Z) * (G.order * (h * d)) := by
    refine Nat.le_trans m (Nat.le_trans (Nat.mul_le_mul_left 8 l) (Nat.le_of_eq ?_)); ac_rfl
  have := Nat.le_of_mul_le_mul_right e pos
  omega
end Grow
#print axioms Grow.core
#print axioms Grow.good_near
