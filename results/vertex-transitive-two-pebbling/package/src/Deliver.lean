import Scale
import Move
/- Repeated delivery into a ball: the background board loses only the sites used by the routes. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Spare Linked Chain Sym Carry Orbit Law Grow
namespace Pile
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {D : Nat} {S : List (V → V)} {h : Nat} {p : V → Nat → V}

/-- **Delivery.** If tokens can always find a free start (`src`) and the target ball always has a free end (`tgt`),
then `q` pebbles land on occupied sites of the ball around `t`, whose own pebbles stay untouched. -/
theorem deliver (bal : ∀ a v, (total S fun f => if f a = v then 1 else 0) = h) (h0 : 0 < h)
    (aut : ∀ f, f ∈ S → ∃ e : GraphIso G G, e.toFun = f)
    (rt : ∀ u, p u 0 = r ∧ p u D = u ∧ ∀ i, p u i = p u (i+1) ∨ G.adj (p u i) (p u (i+1)))
    (c : Connected G) (tr : TransitiveAt G r) {j l q : Nat} {t : V} {H0 g0 : Board V} {Z : V → Prop}
    (zero : ∀ v, H0 v = 0 → Z v)
    (src : ∀ (F : V → Prop) (g : Board V), sites G F ≤ q * (2 * D) → (∀ w, g w ≤ g0 w) → mass G g0 < mass G g + q →
      ∃ w, 1 ≤ g w ∧ 4 * blk c S r p D j (fun v => Z v ∨ F v) w ≤ G.order * (h * ball c j r))
    (tgt : ∀ F : V → Prop, sites G F ≤ q * (2 * D) →
      4 * blk c S r p D l (fun v => Z v ∨ F v) t ≤ G.order * (h * ball c l r)) :
    ∃ H ℓ : Board V, CoversDist G (addBoard H0 (scale (2 ^ j) g0)) (addBoard H ℓ) ∧ mass G ℓ = q ∧
      (∀ v, ℓ v ≠ 0 → dst c t v ≤ l ∧ ¬ Z v) ∧ ∀ v, dst c t v ≤ l → H v = H0 v := by
  have go : ∀ i, i ≤ q → ∃ (H g ℓ : Board V) (F : V → Prop),
      CoversDist G (addBoard H0 (scale (2 ^ j) g0)) (addBoard (addBoard H (scale (2 ^ j) g)) ℓ) ∧
      mass G g + i = mass G g0 ∧ (∀ w, g w ≤ g0 w) ∧ mass G ℓ = i ∧ (∀ v, ℓ v ≠ 0 → dst c t v ≤ l ∧ ¬ Z v) ∧
      sites G F ≤ i * (2 * D) ∧ (∀ v, F v → ¬ dst c t v ≤ l) ∧ ∀ v, ¬ F v → H v = H0 v := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨H0, g0, fun _ => 0, fun _ => False, cle fun v => Nat.le_refl _, rfl, fun _ => Nat.le_refl _,
        total_zero_of_all_zero fun _ _ => rfl, fun _ k => (k rfl).elim, Nat.le_trans
          (Nat.le_of_eq (total_zero_of_all_zero fun v _ => by simp)) (Nat.zero_le _), fun _ => False.elim, fun _ _ => rfl⟩
    | succ i ih =>
      intro le
      obtain ⟨H, g, ℓ, F, cv, gm, gl, lm, lon, sf, fo, same⟩ := ih (by omega)
      have sq : sites G F ≤ q * (2 * D) := Nat.le_trans sf (Nat.mul_le_mul_right _ (by omega))
      obtain ⟨w, w1, wb⟩ := src F g sq gl (by omega)
      obtain ⟨u, v, n, wu, tv, ux, vx, nl, path⟩ := meetJ bal h0 aut rt c tr wb (tgt F sq)
      obtain ⟨m, ml, q1⟩ := enter (T := fun v => dst c t v ≤ l) path ux tv
      obtain ⟨k, q2, low⟩ := nat_least (Rt G (fun v => ¬ (Z v ∨ F v) ∧ ¬ dst c t v ≤ l)
        (fun v => dst c t v ≤ l ∧ ¬ (Z v ∨ F v)) u) ⟨m, q1⟩
      have km : k ≤ m := Nat.le_of_not_lt fun a => low m a q1
      obtain ⟨H', F1, y, ⟨ty, yx⟩, cy, s1, fa, sm⟩ := slide k u H q2 low (fun v _ _ _ av => by
        rw [same v fun a => av.1 (.inr a)]
        exact Nat.pos_of_ne_zero fun a => av.1 (.inl (zero v a)))
      have ge := less_eq w1
      refine ⟨H', less g w, addBoard ℓ (single y 1), fun v => F v ∨ F1 v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have c1 := hop c wu 1
        have c2 := Odd.covers_trans (coversDist_add G (cle (A := H) fun _ => Nat.le_refl _) c1) cy
        have c3 := coversDist_add G c2 (cle (A := addBoard (scale (2 ^ j) (less g w)) ℓ) fun _ => Nat.le_refl _)
        refine Odd.covers_trans cv (Odd.covers_trans (Odd.covers_trans (cle fun x => ?_) c3) (cle fun x => ?_))
        · have e : g x = less g w x + if x = w then 1 else 0 := (congrFun ge x).symm
          show H x + (if x = w then 1 * 2 ^ j else 0) + (less g w x * 2 ^ j + ℓ x) ≤ H x + g x * 2 ^ j + ℓ x
          rw [e, Nat.add_mul]
          by_cases i : x = w
          · rw [ite_eq_left i, ite_eq_left i]; omega
          · rw [ite_eq_right i, ite_eq_right i]; omega
        · unfold addBoard; omega
      · have := less_mass (G := G) w1; omega
      · exact fun x => Nat.le_trans (less_le g w x) (gl x)
      · rw [mass_add, mass_single, lm]
      · intro x n
        by_cases e : x = y
        · subst e; exact ⟨ty, fun a => yx (.inl a)⟩
        · exact lon x fun a => n (by simp [addBoard, single, e, a])
      · have := sites_or (G := G) F F1
        have e : (i+1) * (2 * D) = i * (2 * D) + 2 * D := Nat.succ_mul _ _
        omega
      · rintro x (a | a)
        · exact fo x a
        · exact (fa x a).2
      · intro x a
        rw [sm x fun b => a (.inr b), same x fun b => a (.inl b)]
  obtain ⟨H, g, ℓ, F, cv, _, _, lm, lon, _, fo, same⟩ := go q (Nat.le_refl _)
  exact ⟨H, ℓ, Odd.covers_trans cv (cle fun x => by unfold addBoard; omega), lm, lon,
    fun v a => same v fun b => fo v b a⟩
end Pile
#print axioms Pile.deliver
