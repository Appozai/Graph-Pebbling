import CutPlay
import CrossResult
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext TenCross
namespace Cut
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {B : Board V} {r : V}

/-- Outside neighbors of `X`. -/
def Border (G : Graph V) (X : V → Prop) (v : V) : Prop := ¬ X v ∧ ∃ u, X u ∧ G.adj v u

theorem zeros (G : Graph V) (B : Board V) : zeroCount G B = sites G (fun v => B v = 0) := by
  classical
  have a := support_zero_sum G B
  rw [support_count, ← Seven.total_one (G := G)] at a
  have b : mass G (fun v => if 0 < B v then 1 else 0) + sites G (fun v => B v = 0) =
      total G.verts (fun _ => 1) := by
    unfold mass sites
    rw [← total_add]
    apply total_congr; intro v _
    by_cases h : B v = 0 <;> simp [h]
  omega

open Classical in
noncomputable def arcs (G : Graph V) (r : V) (B : Board V) : List (Node V × Node V) :=
  let W : List (Node V) := G.verts.flatMap fun v => (List.range (mass G B + 2)).map fun i => (v, i)
  (W.flatMap fun a => W.map fun b => (a, b)).filter fun e =>
    decide (Ok B e.1 ∧ G.adj e.1.1 e.2.1 ∧ (Ok B e.2 ∨ Goal G r B e.2))

theorem mem_arcs (e : Node V × Node V) : e ∈ arcs G r B ↔
    Ok B e.1 ∧ G.adj e.1.1 e.2.1 ∧ (Ok B e.2 ∨ Goal G r B e.2) := by
  classical
  have small : ∀ a : Node V, Ok B a ∨ Goal G r B a → a.2 < mass G B + 2 := by
    intro a h
    have : B a.1 ≤ mass G B := le_total_of_mem (G.complete a.1)
    rcases h with (h | h) | ⟨_, h | h⟩ <;> omega
  unfold arcs
  simp only [List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range, decide_eq_true_eq]
  refine ⟨fun h => h.2, fun h => ⟨⟨e.1, ⟨e.1.1, G.complete _, e.1.2, small _ (.inl h.1), rfl⟩,
    e.2, ⟨e.2.1, G.complete _, e.2.2, small _ h.2.2, rfl⟩, rfl⟩, h⟩⟩

open Classical in
/-- **Cut law.** Every graph, every diameter, no threshold. Suppose `B` cannot deliver two pebbles to an empty
root `r`, no neighbor of `r` holds a pair, and there are two more pairs than empty neighbors
of `r`. Then a pile-free set `X` contains `r` and about half of its neighbors, its only empty
sites are `r` and neighbors of `r`, and some pile lies beyond its border. The border, the empty
neighbors of `r` outside `X`, and the empty sites beyond the border number at most `zeroCount`. -/
theorem cut_law (hr : B r = 0) (near : ∀ v, G.adj v r → B v ≤ 1) (bad : ¬ Delivers G B r 2)
    (pairs : sites G (fun v => G.adj v r ∧ B v = 0) + 2 ≤ mass G (fun v => B v / 2)) :
    ∃ X : V → Prop, X r ∧ (∀ v, X v → B v ≤ 1) ∧
      sites G (fun v => G.adj v r) ≤ 2 * sites G (fun v => G.adj v r ∧ X v) + 1 ∧
      (∀ v, X v → B v = 0 → v = r ∨ G.adj v r) ∧
      sites G (Border G X) + sites G (fun v => (G.adj v r ∧ B v = 0) ∧ ¬ X v) +
        sites G (fun v => B v = 0 ∧ ¬ X v ∧ ¬ Border G X v) ≤ zeroCount G B ∧
      ∃ q, 2 ≤ B q ∧ ¬ X q ∧ ¬ Border G X q := by
  let g := sites G (fun v => G.adj v r ∧ B v = 0)
  have lg : Legal G r B (arcs G r B) := fun e m => (mem_arcs e).mp m
  obtain ⟨S, sep, lt⟩ : ∃ S : List (Node V), Sep (arcs G r B) (Pair B) (Goal G r B) S ∧ S.length < g + 2 := by
    apply Classical.byContradiction; intro none
    obtain ⟨q⟩ := menger (g + 2) (arcs G r B) (Pair B) (Goal G r B)
      ⟨[], fun v a b => by rcases b.2 with c | c <;> have := a.1 <;> omega⟩
      (fun S s => Nat.le_of_not_lt fun l => none ⟨S, s, l⟩)
    exact bad (two_wins lg q (Nat.le_refl _))
  let X : V → Prop := fun v => v = r ∨ ∃ i t, Goal G r B t ∧ Walk (arcs G r B) (· ∈ S) (v, i) t
  have node : ∀ {a t : Node V}, Walk (arcs G r B) (· ∈ S) a t → Goal G r B t → Ok B a ∨ Goal G r B a := by
    intro a t w g
    cases w with
    | nil _ => exact .inr g
    | cons _ e _ => exact .inl (lg _ e).1
  have free : ∀ v, X v → B v ≤ 1 := by
    intro v x
    rcases x with e | ⟨i, t, g, w⟩
    · subst e; omega
    apply Nat.le_of_not_lt; intro big
    rcases node w g with (k | k) | k
    · simp only at k; omega
    · exact sep _ _ k g w
    · rcases k.2 with k | k <;> simp only at k <;> omega
  -- an occupied border site is cut in every copy
  have full : ∀ u i, Border G X u → Ok B (u, i) → (u, i) ∈ S := by
    rintro u i ⟨out, v, xv, adj⟩ ok
    apply Classical.byContradiction; intro no
    apply out
    rcases xv with e | ⟨j, t, g, w⟩
    · subst e
      have := near u adj
      have t : Goal G v B (u, i) := ⟨adj, .inl (by rcases ok with k | k <;> simp only at k ⊢ <;> omega)⟩
      exact .inr ⟨i, _, t, .nil no⟩
    · exact .inr ⟨i, t, g, .cons no ((mem_arcs _).mpr ⟨ok, adj, node w g⟩) w⟩
  have gate : ∀ u, G.adj u r → ¬ X u → B u = 0 → ∀ i, i < 2 → (u, i) ∈ S := by
    intro u adj out z i l
    apply Classical.byContradiction; intro no
    exact out (.inr ⟨i, (u, i), ⟨adj, .inr ⟨z, l⟩⟩, .nil no⟩)
  have gate1 : ∀ u, G.adj u r → ¬ X u → B u ≠ 0 → 1 ≤ cnt S u := by
    intro u adj out z
    have := near u adj
    refine le_cnt fun i l => full u i ⟨out, r, .inl rfl, adj⟩ (.inl ⟨by simp only; omega, by simp only; omega⟩)
  have total : S.length = mass G (cnt S) := cnt_total S
  refine ⟨X, .inl rfl, free, ?_, ?_, ?_, ?_⟩
  · have t : sites G (fun v => G.adj v r) + g ≤ mass G (cnt S) + 2 * sites G (fun v => G.adj v r ∧ X v) := by
      show sites G _ + sites G _ ≤ _
      unfold mass sites
      rw [← total_scale_left, ← total_add, ← total_add]
      apply total_le_total
      intro v _
      by_cases a : G.adj v r
      · by_cases x : X v
        · simp only [a, x, true_and, ite_true]; split <;> omega
        · by_cases z : B v = 0
          · have := le_cnt (gate v a x z)
            simp only [a, x, z, true_and, ite_true, ite_false]; omega
          · have := gate1 v a x z
            simp only [a, x, z, true_and, ite_true, ite_false]; omega
      · simp only [a, false_and, ite_false]; omega
    have u : sites G (fun v => G.adj v r ∧ X v) ≤ sites G (fun v => G.adj v r) := sites_mono fun _ h => h.1
    -- sharpen: an inner empty gate is charged once
    have t' : sites G (fun v => G.adj v r) + g ≤ mass G (cnt S) + sites G (fun v => G.adj v r ∧ X v) +
        sites G (fun v => (G.adj v r ∧ X v) ∧ B v = 0) := by
      show sites G _ + sites G _ ≤ _
      unfold mass sites
      rw [← total_add, ← total_add, ← total_add]
      apply total_le_total
      intro v _
      by_cases a : G.adj v r
      · by_cases x : X v
        · by_cases z : B v = 0 <;> simp only [a, x, z, true_and, ite_true, ite_false] <;> omega
        · by_cases z : B v = 0
          · have := le_cnt (gate v a x z)
            simp only [a, x, z, true_and, false_and, ite_true, ite_false]; omega
          · have := gate1 v a x z
            simp only [a, x, z, true_and, false_and, ite_true, ite_false]; omega
      · simp only [a, false_and, ite_false]; omega
    have w : sites G (fun v => (G.adj v r ∧ X v) ∧ B v = 0) ≤ sites G (fun v => G.adj v r ∧ X v) :=
      sites_mono fun _ h => h.1
    omega
  · intro v x z
    rcases x with e | ⟨i, t, g, w⟩
    · exact .inl e
    · rcases node w g with (k | k) | k
      · simp only at k; omega
      · simp only at k; omega
      · exact .inr k.1
  · have t : sites G (Border G X) + sites G (fun v => (G.adj v r ∧ B v = 0) ∧ ¬ X v) +
        sites G (fun v => B v = 0 ∧ ¬ X v ∧ ¬ Border G X v) + g + 1 ≤
          sites G (fun v => B v = 0) + mass G (cnt S) := by
      rw [← sites_eq (G := G) r]
      show sites G _ + sites G _ + sites G _ + sites G _ + sites G _ ≤ _
      unfold mass sites
      rw [← total_add, ← total_add, ← total_add, ← total_add, ← total_add]
      apply total_le_total
      intro v _
      by_cases e : v = r
      · subst v
        have nb : ¬ Border G X r := fun h => h.1 (.inl rfl)
        have xr : X r := .inl rfl
        simp only [nb, xr, G.irrefl, hr, not_true, false_and, and_false, ite_true, ite_false]; omega
      by_cases b : Border G X v
      · have o := b.1
        by_cases z : B v = 0
        · by_cases a : G.adj v r
          · have := le_cnt (gate v a b.1 z)
            simp only [b, a, z, e, o, not_true, not_false_iff, and_true, and_false, ite_true, ite_false]; omega
          · simp only [b, a, z, e, o, not_true, false_and, and_false, ite_true, ite_false]; omega
        · have : 1 ≤ cnt S v := le_cnt fun i l => full v i b (by
            by_cases one : B v = 1
            · exact .inl ⟨one, by simp only; omega⟩
            · exact .inr ⟨by simp only; omega, by simp only; omega⟩)
          simp only [b, z, e, false_and, and_false, ite_true, ite_false]; omega
      · by_cases z : B v = 0
        · by_cases a : G.adj v r
          · have x : X v := Classical.byContradiction fun n => b ⟨n, r, .inl rfl, a⟩
            simp only [b, a, z, e, x, not_true, false_and, and_false, and_true, ite_true, ite_false]; omega
          · simp only [b, a, z, e, false_and, ite_true, ite_false]; split <;> omega
        · simp only [b, z, e, false_and, and_false, ite_false]; omega
    rw [zeros]; omega
  · apply Classical.byContradiction; intro none
    have t : mass G (fun v => B v / 2) ≤ mass G (cnt S) := by
      apply total_le_total
      intro v _
      by_cases big : 2 ≤ B v
      · have out : ¬ X v := fun x => by have := free v x; omega
        have b : Border G X v := Classical.byContradiction fun n => none ⟨v, big, out, n⟩
        exact le_cnt fun i l => full v i b (.inr ⟨big, l⟩)
      · omega
    omega

/-- The cut law at the two-pebbling threshold. -/
theorem loss_cut (c : Connected G) (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B)
    (bad : ¬ Delivers G B r 2) :
    ∃ X : V → Prop, X r ∧ (∀ v, X v → B v ≤ 1) ∧
      sites G (fun v => G.adj v r) ≤ 2 * sites G (fun v => G.adj v r ∧ X v) + 1 ∧
      (∀ v, X v → B v = 0 → v = r ∨ G.adj v r) ∧
      sites G (Border G X) + sites G (fun v => (G.adj v r ∧ B v = 0) ∧ ¬ X v) +
        sites G (fun v => B v = 0 ∧ ¬ X v ∧ ¬ Border G X v) ≤ zeroCount G B ∧
      ∃ q, 2 ≤ B q ∧ ¬ X q ∧ ¬ Border G X q := by
  classical
  have hr := root_empty c sc bad
  have p := piRooted_le_piK G c r 1
  have o := piRooted_ge_order G c r
  have z := support_zero_sum G B
  have gz : sites G (fun v => G.adj v r ∧ B v = 0) + 1 ≤ zeroCount G B := by
    rw [zeros, ← sites_eq (G := G) r, sites_apart (fun v h (e : v = r) => G.irrefl _ (e ▸ h.1))]
    exact sites_mono fun v h => h.elim (fun h => h.2) (fun e => e ▸ hr)
  refine cut_law hr ?_ bad ?_
  · intro v adj
    apply Nat.le_of_not_lt; intro big
    have := cheap_forbidden c bad (single v 2) (fun u => by
      by_cases e : u = v <;> simp [single, e]; omega) (near_two adj (lone v 2))
    rw [mass_single] at this; omega
  · have t : mass G B ≤ 2 * mass G (fun v => B v / 2) + supportSize G B := by
      rw [support_count]
      unfold mass
      rw [← total_scale_left, ← total_add]
      apply total_le_total; intro v _; split <;> omega
    omega

/-- The sets produced by the cut law at a root. -/
def Side (G : Graph V) (r : V) (X : V → Prop) : Prop :=
  X r ∧ sites G (fun v => G.adj v r) ≤ 2 * sites G (fun v => G.adj v r ∧ X v) + 1 ∧
    ∃ q, ¬ X q ∧ ¬ Border G X q

/-- **Closure criterion, diameter at most three, no symmetry or degree assumption.**
If every set containing a vertex `r` and about half of its neighbors, with some vertex beyond
its border, has at least `11 - (price - order)` outside neighbors, then two-pebbling holds. -/
theorem closes_by_border (c : Connected G) (diam : ∀ r : V, Within G r)
    (wide : ∀ r X, Side G r X → 11 ≤ sites G (Border G X) + (piK G c 1 - G.order)) :
    HasGlobal2PP G c := by
  intro r B sc
  apply Classical.byContradiction; intro bad
  obtain ⟨C, t, f, _, z, _⟩ := small_loss c diam sc bad
  obtain ⟨X, x, _, half, _, b, q, _, o, n⟩ := loss_cut c t f
  have := wide r X ⟨x, half, q, o, n⟩
  omega

/-- On a vertex-transitive graph one root suffices. -/
theorem transitive_by_border (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (wide : ∀ X, Side G r X → 11 ≤ sites G (Border G X) + (piK G c 1 - G.order)) :
    HasGlobal2PP G c := by
  apply (one_root_iff c r tr).mpr
  intro B sc
  apply Classical.byContradiction; intro bad
  obtain ⟨C, t, f, _, z, _⟩ := small_loss c (all_centers tr d) sc bad
  obtain ⟨X, x, _, half, _, b, q, _, o, n⟩ := loss_cut c t f
  have := wide X ⟨x, half, q, o, n⟩
  omega

end Cut
#print axioms Cut.cut_law
#print axioms Cut.loss_cut
#print axioms Cut.closes_by_border
#print axioms Cut.transitive_by_border
