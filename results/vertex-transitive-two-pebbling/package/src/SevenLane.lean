import SevenSaturate

/-! # One inequality per site

`biFlow_iff` turns a prism win into two arc sets with two inequalities at every site. When all the
arcs together are a flow of the donor with the receiver pairs dropped in, the second inequality is
free: a smallest choice of root-layer arcs has it. Holds for all finite graphs. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V} {m m0 : Arcs V}

/-- The root-layer part `m0` of the arcs `m`: it brings enough to the root, and every site can pay
    for its root-layer arcs. -/
structure Paid (G : Graph V) (r : V) (A B : Board V) (m m0 : Arcs V) : Prop where
  le : ∀ a b, m0 a b ≤ m a b
  hit : 2 ≤ 2 * A r + B r + into G m r + into G m0 r
  bal : ∀ v, v ≠ r → 2 * outOf G m v + 2 * outOf G m0 v ≤ 2 * A v + B v + into G m v + into G m0 v

/-- **Lane choice.** Arcs that form a flow of `B + A/2` give a prism win as soon as some part of
    them is `Paid`. -/
theorem lane_choice (adj : ∀ a b, 0 < m a b → G.adj a b) (stop : ∀ b, m r b = 0)
    (flow : ∀ v, v ≠ r → 4 * outOf G m v ≤ A v + 2 * B v + 2 * into G m v)
    (h : Paid G r A B m m0) : Solves (Cart G K2Graph) (two A B) (r,0) := by
  have all : ∀ (k : Nat) (m0 : Arcs V), size G m0 = k → Paid G r A B m m0 →
      Solves (Cart G K2Graph) (two A B) (r,0) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro m0 e h
      by_cases spare : ∃ u v, v ≠ r ∧ 0 < m0 u v ∧
          2 * outOf G m v + 2 * outOf G m0 v + 1 ≤ 2 * A v + B v + into G m v + into G m0 v
      · obtain ⟨u,v,vr,pos,sp⟩ := spare
        have q : put (take m0 u v) u v = m0 := put_take pos
        have uv : u ≠ v := fun q => G.irrefl u (by
          have := adj u v (Nat.lt_of_lt_of_le pos (h.le u v)); rw [← q] at this; exact this)
        have hin : ∀ x, into G m0 x = into G (take m0 u v) x + if x = v then 1 else 0 := by
          intro x; rw [← into_put,q]
        have hout : ∀ x, outOf G m0 x = outOf G (take m0 u v) x + if x = u then 1 else 0 := by
          intro x; rw [← out_put,q]
        have sz : size G m0 = size G (take m0 u v) + 1 := by rw [← size_put,q]
        refine ih _ (by omega) (take m0 u v) rfl ⟨fun a b => ?_,?_,fun x xr => ?_⟩
        · exact Nat.le_trans (Nat.sub_le _ _) (h.le a b)
        · have := h.hit; have i := hin r; rw [if_neg (Ne.symm vr)] at i; omega
        · have b := h.bal x xr; have i := hin x; have o := hout x
          by_cases xv : x = v
          · subst xv; rw [if_pos rfl] at i; rw [if_neg (Ne.symm uv)] at o; omega
          · rw [if_neg xv] at i; omega
      · have split : addArcs m0 (fun a b => m a b - m0 a b) = m := by
          funext a b; have := h.le a b; simp only [addArcs]; omega
        have so : ∀ v, outOf G m v = outOf G m0 v + outOf G (fun a b => m a b - m0 a b) v := by
          intro v; rw [← outOf_addArcs,split]
        have si : ∀ v, into G m v = into G m0 v + into G (fun a b => m a b - m0 a b) v := by
          intro v; rw [← into_addArcs,split]
        refine solves_of_biFlow (m0 := m0) (m1 := fun a b => m a b - m0 a b)
          ⟨fun a b q => adj a b (Nat.lt_of_lt_of_le q (h.le a b)),
           fun a b q => adj a b (Nat.lt_of_lt_of_le q (Nat.sub_le _ _)),
           fun b => by have := h.le r b; have := stop b; omega,
           fun b => by have := stop b; show m r b - m0 r b = 0; omega,?_,?_,?_⟩
        · have := h.hit; have := si r; omega
        · intro v vr; have := h.bal v vr; have := so v; have := si v; omega
        · intro v vr
          have b := h.bal v vr; have o := so v; have i := si v; have f := flow v vr
          by_cases z : into G m0 v = 0
          · omega
          · obtain ⟨u,hu⟩ := of_into (Nat.pos_of_ne_zero z)
            have : ¬ 2 * outOf G m v + 2 * outOf G m0 v + 1 ≤
                2 * A v + B v + into G m v + into G m0 v := fun q => spare ⟨u,v,vr,hu,q⟩
            omega
  exact all _ m0 rfl h

/-- **Where a lift fails.** In a loss, take any winning arcs of `B + A/2`. Every part of them that
    reaches the root has a site that cannot pay for its root-layer arcs. -/
theorem unpaid (adj : ∀ a b, 0 < m a b → G.adj a b) (stop : ∀ b, m r b = 0)
    (flow : ∀ v, v ≠ r → 4 * outOf G m v ≤ A v + 2 * B v + 2 * into G m v)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (le : ∀ a b, m0 a b ≤ m a b)
    (hit : 2 ≤ into G m r + into G m0 r) :
    ∃ x, x ≠ r ∧ 2 * A x + B x + into G m x + into G m0 x <
      2 * outOf G m x + 2 * outOf G m0 x := by
  apply Classical.byContradiction
  intro no
  refine bad (lane_choice (m0 := m0) adj stop flow ⟨le,by omega,fun v vr => ?_⟩)
  exact Nat.le_of_not_lt fun q => no ⟨v,vr,q⟩

/-- With an empty receiver both conditions are one-layer: the donor delivers two exactly when it
    has a flow `m` and a part `m0` for which `m + m0` is again a flow, with two arrivals. -/
theorem two_copies (adj : ∀ a b, 0 < m a b → G.adj a b) (stop : ∀ b, m r b = 0)
    (flow : ∀ v, v ≠ r → 2 * outOf G m v ≤ B v + into G m v) (le : ∀ a b, m0 a b ≤ m a b)
    (hit : 2 ≤ into G m r + into G m0 r)
    (twice : ∀ v, v ≠ r → 2 * outOf G (addArcs m m0) v ≤ B v + into G (addArcs m m0) v) :
    Solves (Cart G K2Graph) (two (fun _ => 0) B) (r,0) := by
  refine lane_choice (m0 := m0) adj stop (fun v vr => by have := flow v vr; omega)
    ⟨le,by omega,fun v vr => ?_⟩
  have := twice v vr
  rw [outOf_addArcs,into_addArcs] at this; omega
end Seven
#print axioms Seven.lane_choice
#print axioms Seven.unpaid
#print axioms Seven.two_copies
