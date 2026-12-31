import Deliver
/- One stage of merging. Either the tokens are spread out and win, or some ball holds many of them. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Spare Linked Chain Sym Carry Orbit Law Grow
namespace Pile
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {D : Nat} {S : List (V → V)} {h : Nat} {p : V → Nat → V}

theorem blk_room (bal : ∀ a v, (total S fun f => if f a = v then 1 else 0) = h) (c : Connected G) {l q : Nat}
    (room : 8 * ((D+1) * (q * (2 * D))) ≤ ball c l r) {Z F : V → Prop} (sf : sites G F ≤ q * (2 * D)) {t : V}
    (good : 8 * blk c S r p D l Z t ≤ G.order * (h * ball c l r)) :
    4 * blk c S r p D l (fun v => Z v ∨ F v) t ≤ G.order * (h * ball c l r) := by
  have a := blk_or (S := S) (r := r) (p := p) (D := D) c l Z F t
  have b := smallJ (r := r) (p := p) (D := D) bal c l F t
  have e : 8 * ((D+1) * (G.order * (h * sites G F))) ≤ G.order * (h * ball c l r) := by
    have := Nat.mul_le_mul_left (G.order * h) (Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left (D+1) sf)) room)
    rw [show 8 * ((D+1) * (G.order * (h * sites G F))) = G.order * h * (8 * ((D+1) * sites G F)) by ac_rfl,
      ← Nat.mul_assoc G.order h]; exact this
  omega

/-- **Finish.** Tokens that always find a free start put two pebbles on the root. -/
theorem finish (bal : ∀ a v, (total S fun f => if f a = v then 1 else 0) = h) (h0 : 0 < h)
    (aut : ∀ f, f ∈ S → ∃ e : GraphIso G G, e.toFun = f)
    (rt : ∀ u, p u 0 = r ∧ p u D = u ∧ ∀ i, p u i = p u (i+1) ∨ G.adj (p u i) (p u (i+1)))
    (c : Connected G) (tr : TransitiveAt G r) {j k l q : Nat} {t : V} {B H0 g0 : Board V} (hq : 2 * 2 ^ k * 2 ^ l ≤ q)
    (cov : CoversDist G B (addBoard H0 (scale (2 ^ j) g0))) (tk : dst c r t ≤ k)
    (good : 8 * blk c S r p D l (fun v => H0 v = 0) t ≤ G.order * (h * ball c l r))
    (inn : ∀ v, dst c t v < l → ¬ H0 v = 0) (room : 8 * ((D+1) * (q * (2 * D))) ≤ ball c l r)
    (src : ∀ (F : V → Prop) (g : Board V), sites G F ≤ q * (2 * D) → (∀ w, g w ≤ g0 w) → mass G g0 < mass G g + q →
      ∃ w, 1 ≤ g w ∧ 4 * blk c S r p D j (fun v => H0 v = 0 ∨ F v) w ≤ G.order * (h * ball c j r)) :
    Delivers G B r 2 := by
  obtain ⟨H, ℓ, cv, lm, lon, same⟩ := deliver bal h0 aut rt c tr (q := q) (l := l) (t := t) (Z := fun v => H0 v = 0)
    (fun _ e => e) src fun F sf => blk_room bal c room sf good
  obtain ⟨E, re, et⟩ := covers_delivers (Odd.covers_trans cov cv) (fold c t (q := 2 * 2 ^ k) l H ℓ (fun v n => by
      have := lon v n
      exact ⟨this.1, by rw [same v this.1]; exact Nat.pos_of_ne_zero this.2⟩)
    (fun v d => by rw [same v (Nat.le_of_lt d)]; exact Nat.pos_of_ne_zero (inn v d)) (by rw [lm]; exact hq))
  obtain ⟨E1, r1, e1⟩ := delivers_of_walkLen G (k := 2) (B := E) (Prepub.Demand.metric c t r).1
    (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by
      show dst c t r ≤ k
      rw [dst_symm]; exact tk))) et)
  exact ⟨E1, reach_trans re r1, e1⟩

/-- Spread tokens always find a free start. -/
theorem spread (bal : ∀ a v, (total S fun f => if f a = v then 1 else 0) = h) (h0 : 0 < h) (c : Connected G)
    {j q θ : Nat} {Z : V → Prop} {g1 : Board V}
    (top : ∀ x, (total G.verts fun w => if dst c w x ≤ j then g1 w else 0) ≤ θ)
    (num : 4 * (θ * ((D+1) * (sites G Z + q * (2 * D)))) < ball c j r * (mass G g1 - q))
    (F : V → Prop) (g : Board V) (sf : sites G F ≤ q * (2 * D)) (gl : ∀ w, g w ≤ g1 w) (gm : mass G g1 < mass G g + q) :
    ∃ w, 1 ≤ g w ∧ 4 * blk c S r p D j (fun v => Z v ∨ F v) w ≤ G.order * (h * ball c j r) := by
  apply Classical.byContradiction; intro no
  have l := loadJ (r := r) (p := p) (D := D) bal c j (fun v => Z v ∨ F v) g θ fun x =>
    Nat.le_trans (total_le_total fun w _ => by split; exact gl w; exact Nat.le_refl _) (top x)
  have m : mass G g * (G.order * (h * ball c j r)) ≤
      4 * total G.verts fun w => g w * blk c S r p D j (fun v => Z v ∨ F v) w := by
    unfold mass; rw [← scale_right, ← total_scale_left]
    refine total_le_total fun w _ => ?_
    by_cases k : 1 ≤ g w
    · rw [Nat.mul_left_comm 4]
      exact Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_of_not_le fun a => no ⟨w, k, a⟩))
    · rw [show g w = 0 by omega, Nat.zero_mul]; exact Nat.zero_le _
  have n0 : 0 < G.order * h := Nat.mul_pos (order_pos G r) h0
  have e : G.order * h * (ball c j r * mass G g) ≤ G.order * h * (4 * (θ * ((D+1) * sites G fun v => Z v ∨ F v))) := by
    rw [show G.order * h * (ball c j r * mass G g) = mass G g * (G.order * (h * ball c j r)) by ac_rfl,
      show G.order * h * (4 * (θ * ((D+1) * sites G fun v => Z v ∨ F v))) =
        4 * (θ * ((D+1) * (G.order * (h * sites G fun v => Z v ∨ F v)))) by ac_rfl]
    exact Nat.le_trans m (Nat.mul_le_mul_left 4 l)
  have e1 := Nat.le_of_mul_le_mul_left e n0
  have e2 : 4 * (θ * ((D+1) * sites G fun v => Z v ∨ F v)) ≤ 4 * (θ * ((D+1) * (sites G Z + q * (2 * D)))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_trans (sites_or Z F) (Nat.add_le_add_left sf _))))
  have e3 := Nat.mul_le_mul_left (ball c j r) (show mass G g1 - q ≤ mass G g by omega)
  omega

/-- One large pile at a clear vertex always finds a free start. -/
theorem heap (bal : ∀ a v, (total S fun f => if f a = v then 1 else 0) = h) (c : Connected G) {k q : Nat}
    (room : 8 * ((D+1) * (q * (2 * D))) ≤ ball c k r) {Z : V → Prop} {y : V}
    (good : 8 * blk c S r p D k Z y ≤ G.order * (h * ball c k r))
    (F : V → Prop) (g : Board V) (sf : sites G F ≤ q * (2 * D)) (gl : ∀ w, g w ≤ single y q w)
    (gm : mass G (single y q) < mass G g + q) :
    ∃ w, 1 ≤ g w ∧ 4 * blk c S r p D k (fun v => Z v ∨ F v) w ≤ G.order * (h * ball c k r) := by
  rw [mass_single] at gm
  obtain ⟨w, w1⟩ : ∃ w, 1 ≤ g w := by
    apply Classical.byContradiction; intro no
    have : mass G g = 0 := total_zero_of_all_zero fun w _ =>
      Nat.eq_zero_of_not_pos fun a => no ⟨w, a⟩
    omega
  have e : w = y := by
    apply Classical.byContradiction; intro n
    have := gl w; simp [single, n] at this; omega
  subst e
  exact ⟨w, w1, blk_room bal c room sf good⟩

/-- **Merging.** If spread tokens would win, half of the tokens can be merged into piles of size `θ`. -/
theorem clusters (c : Connected G) {j θ : Nat} {B H0 g : Board V} (cov : CoversDist G B (addBoard H0 (scale (2 ^ j) g)))
    (clump : ∀ g1 : Board V, mass G g ≤ 2 * mass G g1 → (∀ A : Board V, CoversDist G B (addBoard H0 (addBoard (scale (2 ^ j) g1) A)) →
      ∃ x, θ ≤ total G.verts fun w => if dst c w x ≤ j then g1 w else 0)) :
    ∀ i, 2 * (i * θ) ≤ mass G g → ∃ g' b : Board V, CoversDist G B (addBoard H0 (addBoard (scale (2 ^ j) g') (scale θ b))) ∧
      mass G b = i ∧ mass G g' + i * θ = mass G g := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨g, fun _ => 0, Odd.covers_trans cov (cle fun v => by simp [addBoard, scale]),
      total_zero_of_all_zero fun _ _ => rfl, by omega⟩
  | succ i ih =>
    intro le
    have sm : (i+1) * θ = i * θ + θ := Nat.succ_mul _ _
    rw [sm] at le
    obtain ⟨g', b, cv, bm, gm⟩ := ih (by omega)
    obtain ⟨x, hx⟩ := clump g' (by omega) _ cv
    obtain ⟨g2, _, m2, c2⟩ := merge c θ g' hx
    refine ⟨g2, addBoard b (single x 1), Odd.covers_trans cv (Odd.covers_trans (coversDist_add G (cle (A := H0)
      fun _ => Nat.le_refl _) (coversDist_add G c2 (cle (A := scale θ b) fun _ => Nat.le_refl _))) (cle fun v => ?_)), ?_, ?_⟩
    · show H0 v + (scale (2 ^ j) g2 v + (b v + if v = x then 1 else 0) * θ) ≤ H0 v + (scale (2 ^ j) g2 v + (if v = x then θ else 0) + b v * θ)
      rw [Nat.add_mul]; split <;> omega
    · rw [mass_add, mass_single, bm]
    · rw [sm]; omega

/-- Any smaller number of tokens can be kept. -/
theorem trim (g : Board V) : ∀ m, m ≤ mass G g → ∃ g' : Board V, (∀ v, g' v ≤ g v) ∧ mass G g' = m := by
  have go : ∀ k, k ≤ mass G g → ∃ g' : Board V, (∀ v, g' v ≤ g v) ∧ mass G g' + k = mass G g := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨g, fun _ => Nat.le_refl _, rfl⟩
    | succ k ih =>
      intro le
      obtain ⟨g', a, b⟩ := ih (by omega)
      obtain ⟨w, w1⟩ : ∃ w, 1 ≤ g' w := by
        apply Classical.byContradiction; intro no
        have : mass G g' = 0 := total_zero_of_all_zero fun w _ =>
          Nat.eq_zero_of_not_pos fun a => no ⟨w, a⟩
        omega
      exact ⟨less g' w, fun v => Nat.le_trans (less_le g' w v) (a v), by have := less_mass (G := G) w1; omega⟩
  intro m le
  obtain ⟨g', a, b⟩ := go (mass G g - m) (by omega)
  exact ⟨g', a, by omega⟩
end Pile
#print axioms Pile.finish
#print axioms Pile.spread
#print axioms Pile.heap
#print axioms Pile.clusters
#print axioms Pile.trim
