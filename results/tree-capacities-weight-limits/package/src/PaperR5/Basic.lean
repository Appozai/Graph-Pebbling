import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Operational pebbling semantics, reserve cancellation, and rooted trees

This module defines ordinary unweighted graph pebbling on finite simple graphs
`SimpleGraph V`, proves the edge-supported integer-balance equivalence via
direct cycle cancellation, deduces unrestricted reserve cancellation, defines
rooted trees `RootedTree V` realized as `SimpleGraph.IsTree`, and proves the
exact inward harvest recurrence on rooted trees.
-/

namespace PaperR5

universe u

/-- A pebble configuration assigns a nonnegative integer stock to each vertex. -/
abbrev Config (V : Type u) := V → ℕ

/-- Pointwise addition of configurations. -/
def addConfig {V : Type u} (A B : Config V) : Config V := fun v => A v + B v

/-- Pointwise truncated subtraction of configurations. -/
def subConfig {V : Type u} (A B : Config V) : Config V := fun v => A v - B v

/-- Unit stock placing `d` pebbles at `r` and `0` elsewhere. -/
def singleConfig {V : Type u} [DecidableEq V] (r : V) (d : ℕ) : Config V :=
  fun v => if v = r then d else 0

/-- Total mass of a configuration. -/
def mass {V : Type u} [Fintype V] (C : Config V) : ℕ := ∑ v : V, C v

/-- One legal adjacent pebbling move removes two pebbles from `u` and adds one to `v`. -/
inductive PebblingStep {V : Type u} (G : SimpleGraph V) : Config V → Config V → Prop where
  | move (u v : V) (C C' : Config V) (adj : G.Adj u v) (stock : 2 ≤ C u)
      (source : C' u = C u - 2) (target : C' v = C v + 1)
      (other : ∀ w, w ≠ u → w ≠ v → C' w = C w) : PebblingStep G C C'

/-- Finite reflexive-transitive sequence of legal pebbling moves. -/
inductive Steps {V : Type u} (G : SimpleGraph V) : Config V → Config V → Prop where
  | refl (C : Config V) : Steps G C C
  | step {C D E : Config V} : PebblingStep G C D → Steps G D E → Steps G C E

/-- `C` covers demand `D` if some legal move sequence reaches at least `D` everywhere. -/
def Covers {V : Type u} (G : SimpleGraph V) (C D : Config V) : Prop :=
  ∃ E, Steps G C E ∧ ∀ v, D v ≤ E v

/-- `C` can deliver at least `k` pebbles to vertex `r`. -/
def CanReachK {V : Type u} [DecidableEq V] (G : SimpleGraph V) (C : Config V) (r : V) (k : ℕ) :
    Prop :=
  Covers G C (singleConfig r k)

/-- Explicit move update function for moving from `u` to `v`. -/
def applyMove {V : Type u} [DecidableEq V] (C : Config V) (u v : V) : Config V :=
  fun w => if w = u then C u - 2 else if w = v then C v + 1 else C w

lemma pebblingStep_applyMove {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {C : Config V} {u v : V} (adj : G.Adj u v) (h : 2 ≤ C u) :
    PebblingStep G C (applyMove C u v) := by
  have huv : u ≠ v := G.ne_of_adj adj
  refine PebblingStep.move u v C (applyMove C u v) adj h ?_ ?_ ?_
  · simp [applyMove]
  · simp [applyMove, huv.symm]
  · intro w hwu hwv; simp [applyMove, hwu, hwv]

lemma Steps.trans {V : Type u} {G : SimpleGraph V} {A B C : Config V}
    (h1 : Steps G A B) (h2 : Steps G B C) : Steps G A C := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact Steps.step hs (ih h2)

lemma Steps.single {V : Type u} {G : SimpleGraph V} {A B : Config V}
    (h : PebblingStep G A B) : Steps G A B :=
  Steps.step h (Steps.refl B)

lemma pebblingStep_mono_graph {V : Type u} {G H : SimpleGraph V}
    (hGH : ∀ u v, G.Adj u v → H.Adj u v) {C C' : Config V}
    (hs : PebblingStep G C C') : PebblingStep H C C' := by
  cases hs with
  | move u v _ _ adj stock src tgt oth =>
    exact PebblingStep.move u v C C' (hGH u v adj) stock src tgt oth

lemma steps_mono_graph {V : Type u} {G H : SimpleGraph V}
    (hGH : ∀ u v, G.Adj u v → H.Adj u v) {C E : Config V}
    (hs : Steps G C E) : Steps H C E := by
  induction hs with
  | refl C => exact Steps.refl C
  | step h _ ih => exact Steps.step (pebblingStep_mono_graph hGH h) ih

/-- Adding extra edges preserves reachability (embedding a tree into an ambient graph). -/
theorem covers_mono_graph {V : Type u} {G H : SimpleGraph V}
    (hGH : ∀ u v, G.Adj u v → H.Adj u v) {C D : Config V}
    (h : Covers G C D) : Covers H C D := by
  rcases h with ⟨E, hE, hD⟩
  exact ⟨E, steps_mono_graph hGH hE, hD⟩

lemma pebblingStep_add_reserve {V : Type u} {G : SimpleGraph V} {A A' : Config V}
    (B : Config V) (h : PebblingStep G A A') :
    PebblingStep G (addConfig A B) (addConfig A' B) := by
  cases h with
  | move u v _ _ adj stock src tgt oth =>
    refine PebblingStep.move u v _ _ adj (by simp [addConfig]; omega) ?_ ?_ ?_
    · simp only [addConfig, src]; omega
    · simp only [addConfig, tgt]; omega
    · intro w hwu hwv; simp [addConfig, oth w hwu hwv]

lemma steps_add_reserve {V : Type u} {G : SimpleGraph V} {A A' : Config V}
    (B : Config V) (h : Steps G A A') : Steps G (addConfig A B) (addConfig A' B) := by
  induction h with
  | refl _ => exact Steps.refl _
  | step hs _ ih => exact Steps.step (pebblingStep_add_reserve B hs) ih

lemma steps_mono {V : Type u} {G : SimpleGraph V} {A A' C : Config V}
    (h : Steps G A A') (hAC : ∀ v, A v ≤ C v) :
    ∃ C', Steps G C C' ∧ ∀ v, A' v ≤ C' v := by
  let B : Config V := fun v => C v - A v
  have hAB : addConfig A B = C := by
    funext v; simp [addConfig, B]; exact Nat.add_sub_of_le (hAC v)
  refine ⟨addConfig A' B, ?_, fun v => Nat.le_add_right _ _⟩
  rw [← hAB]
  exact steps_add_reserve B h

theorem covers_mono {V : Type u} {G : SimpleGraph V} {A C D : Config V}
    (h : Covers G A D) (hAC : ∀ v, A v ≤ C v) : Covers G C D := by
  rcases h with ⟨A', hA', hDA'⟩
  rcases steps_mono hA' hAC with ⟨C', hC', hA'C'⟩
  exact ⟨C', hC', fun v => le_trans (hDA' v) (hA'C' v)⟩

lemma covers_refl {V : Type u} {G : SimpleGraph V} {C D : Config V}
    (h : ∀ v, D v ≤ C v) : Covers G C D :=
  ⟨C, Steps.refl C, h⟩

/-! ## Edge-supported integer-balance equivalence and reserve cancellation -/

section Balance

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Directed move multiplicity table. -/
abbrev MoveTable (V : Type u) := V → V → ℕ

/-- Total incoming move multiplicity at `v`. -/
def inflow (f : MoveTable V) (v : V) : ℕ := ∑ u : V, f u v

/-- Total outgoing move multiplicity at `v`. -/
def outflow (f : MoveTable V) (v : V) : ℕ := ∑ w : V, f v w

/-- Total number of moves in `f`. -/
def totalMoves (f : MoveTable V) : ℕ := ∑ u : V, ∑ v : V, f u v

/-- Every positive entry of `f` lies along an edge of `G`. -/
def ValidTable (G : SimpleGraph V) (f : MoveTable V) : Prop :=
  ∀ u v, 0 < f u v → G.Adj u v

/-- Coordinatewise pebbling balance condition `D + 2 out ≤ C + in`. -/
def Balanced (C D : Config V) (f : MoveTable V) : Prop :=
  ∀ v, D v + 2 * outflow f v ≤ C v + inflow f v

omit [DecidableEq V] in
lemma sum_inflow_eq_total (f : MoveTable V) : ∑ v : V, inflow f v = totalMoves f := by
  unfold inflow totalMoves
  exact Finset.sum_comm

omit [DecidableEq V] in
lemma sum_outflow_eq_total (f : MoveTable V) : ∑ v : V, outflow f v = totalMoves f := rfl

omit [DecidableEq V] in
lemma sum_inflow_eq_sum_outflow (f : MoveTable V) :
    ∑ v : V, inflow f v = ∑ v : V, outflow f v := by
  rw [sum_inflow_eq_total, sum_outflow_eq_total]

/-- Incrementing one arc `(u, v)` in a move table. -/
def incArc (f : MoveTable V) (u v : V) : MoveTable V :=
  fun x y => if x = u ∧ y = v then f x y + 1 else f x y

/-- Decrementing one arc `(u, v)` in a move table. -/
def decArc (f : MoveTable V) (u v : V) : MoveTable V :=
  fun x y => if x = u ∧ y = v then f x y - 1 else f x y

lemma inflow_incArc (f : MoveTable V) (u v w : V) :
    inflow (incArc f u v) w = inflow f w + if w = v then 1 else 0 := by
  unfold inflow incArc
  by_cases hw : w = v
  · subst hw
    simp only [ite_true, and_true]
    rw [show (fun x => if x = u then f x w + 1 else f x w) =
        (fun x => f x w + if x = u then 1 else 0) by funext x; split_ifs <;> omega]
    rw [Finset.sum_add_distrib]
    simp
  · simp [hw]

lemma outflow_incArc (f : MoveTable V) (u v w : V) :
    outflow (incArc f u v) w = outflow f w + if w = u then 1 else 0 := by
  unfold outflow incArc
  by_cases hw : w = u
  · subst hw
    simp only [ite_true, true_and]
    rw [show (fun y => if y = v then f w y + 1 else f w y) =
        (fun y => f w y + if y = v then 1 else 0) by funext y; split_ifs <;> omega]
    rw [Finset.sum_add_distrib]
    simp
  · simp [hw]

lemma inflow_decArc (f : MoveTable V) (u v w : V) (hpos : 0 < f u v) :
    inflow (decArc f u v) w + (if w = v then 1 else 0) = inflow f w := by
  unfold inflow decArc
  by_cases hw : w = v
  · subst hw
    simp only [ite_true, and_true]
    have hsplit : ∑ x : V, (if x = u then f x w - 1 else f x w) + 1 =
        ∑ x : V, ((if x = u then f x w - 1 else f x w) + if x = u then 1 else 0) := by
      rw [Finset.sum_add_distrib]; simp
    rw [hsplit]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hxu : x = u
    · subst hxu; simp; omega
    · simp [hxu]
  · simp [hw]

lemma outflow_decArc (f : MoveTable V) (u v w : V) (hpos : 0 < f u v) :
    outflow (decArc f u v) w + (if w = u then 1 else 0) = outflow f w := by
  unfold outflow decArc
  by_cases hw : w = u
  · subst hw
    simp only [ite_true, true_and]
    have hsplit : ∑ y : V, (if y = v then f w y - 1 else f w y) + 1 =
        ∑ y : V, ((if y = v then f w y - 1 else f w y) + if y = v then 1 else 0) := by
      rw [Finset.sum_add_distrib]; simp
    rw [hsplit]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hyv : y = v
    · subst hyv; simp; omega
    · simp [hyv]
  · simp [hw]

lemma totalMoves_decArc (f : MoveTable V) (u v : V) (hpos : 0 < f u v) :
    totalMoves (decArc f u v) + 1 = totalMoves f := by
  have h := Finset.sum_congr rfl (fun w (_ : w ∈ Finset.univ) => outflow_decArc f u v w hpos)
  rw [Finset.sum_add_distrib] at h
  simpa [sum_outflow_eq_total] using h

omit [Fintype V] in
lemma validTable_decArc {G : SimpleGraph V} {f : MoveTable V} (hf : ValidTable G f) (u v : V) :
    ValidTable G (decArc f u v) := by
  intro x y hpos
  apply hf x y
  unfold decArc at hpos
  split_ifs at hpos <;> omega

lemma exists_balanced_of_steps {G : SimpleGraph V} {C E : Config V} (hs : Steps G C E) :
    ∃ f : MoveTable V, ValidTable G f ∧ Balanced C E f := by
  induction hs with
  | refl C =>
    refine ⟨fun _ _ => 0, fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun v => by simp [inflow, outflow]⟩
  | @step C C' E hstep _ ih =>
    rcases ih with ⟨f, hvf, hbf⟩
    cases hstep with
    | move u v _ _ adj stock src tgt oth =>
      refine ⟨incArc f u v, ?_, ?_⟩
      · intro x y hpos
        unfold incArc at hpos
        split_ifs at hpos with hxy
        · rcases hxy with ⟨rfl, rfl⟩; exact adj
        · exact hvf x y hpos
      · intro w
        have huv : u ≠ v := G.ne_of_adj adj
        have hbw := hbf w
        rw [inflow_incArc, outflow_incArc]
        by_cases hwu : w = u
        · subst hwu; simp only [ite_true, huv, ite_false]; rw [src] at hbw; omega
        · by_cases hwv : w = v
          · subst hwv; simp only [ite_true, hwu, ite_false]; rw [tgt] at hbw; omega
          · simp only [hwu, hwv, ite_false]; rw [oth w hwu hwv] at hbw; omega

/-- A simple directed cycle of positive-multiplicity arcs in `f`. -/
private lemma exists_cycle_of_active (f : MoveTable V)
    (hclosed : ∀ u, 0 < outflow f u → ∃ v, 0 < f u v ∧ 0 < outflow f v)
    (hnonempty : ∃ u, 0 < outflow f u) :
    ∃ (k : ℕ) (cyc : Fin k → V) (hk : 0 < k), Function.Injective cyc ∧
      ∀ i : Fin k, 0 < f (cyc i) (cyc ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩) := by
  classical
  rcases hnonempty with ⟨v0, hv0⟩
  choose nxt hnxt_arc hnxt_out using hclosed
  let step : {u : V // 0 < outflow f u} → {u : V // 0 < outflow f u} :=
    fun ⟨u, hu⟩ => ⟨nxt u hu, hnxt_out u hu⟩
  let seq : ℕ → {u : V // 0 < outflow f u} := fun t => step^[t] ⟨v0, hv0⟩
  have hrep : ∃ i j : ℕ, i < j ∧ seq i = seq j := by
    by_contra hno
    push Not at hno
    have hinj : Function.Injective seq := by
      intro i j hij
      rcases lt_trichotomy i j with h | h | h
      · exact absurd hij (hno i j h)
      · exact h
      · exact absurd hij.symm (hno j i h)
    exact (Infinite.of_injective seq hinj).false
  -- Pick minimal `j` that repeats some earlier `i < j`.
  let P : ℕ → Prop := fun j => ∃ i < j, seq i = seq j
  have hP : ∃ j, P j := by rcases hrep with ⟨i, j, hij, h⟩; exact ⟨j, i, hij, h⟩
  let j := Nat.find hP
  have hj : P j := Nat.find_spec hP
  have hj_min : ∀ j' < j, ¬ P j' := fun j' hj' => Nat.find_min hP hj'
  rcases hj with ⟨i, hij, hseq_eq⟩
  let k := j - i
  have hk : 0 < k := Nat.sub_pos_of_lt hij
  let cyc : Fin k → V := fun t => (seq (i + t.val)).val
  refine ⟨k, cyc, hk, ?_, ?_⟩
  · intro a b hab
    have hval_eq : seq (i + a.val) = seq (i + b.val) := Subtype.ext hab
    by_contra hne
    have hne' : a.val ≠ b.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact hj_min (i + b.val) (by omega) ⟨i + a.val, by omega, hval_eq⟩
    · exact hj_min (i + a.val) (by omega) ⟨i + b.val, by omega, hval_eq.symm⟩
  · intro t
    have hnext_val : seq (i + t.val + 1) = step (seq (i + t.val)) := by
      simp [seq, Function.iterate_succ_apply']
    have hmod_eq : seq (i + (t.val + 1) % k) = step (seq (i + t.val)) := by
      by_cases hlast : t.val + 1 < k
      · rw [Nat.mod_eq_of_lt hlast, ← Nat.add_assoc]; exact hnext_val
      · have heq : t.val + 1 = k := by omega
        rw [heq, Nat.mod_self, Nat.add_zero]
        have heqj : i + t.val + 1 = j := by omega
        rw [← hnext_val, heqj, ← hseq_eq]
    change 0 < f (seq (i + t.val)).val (seq (i + (t.val + 1) % k)).val
    rw [hmod_eq]
    exact hnxt_arc (seq (i + t.val)).val (seq (i + t.val)).property

/-- Decrement every arc of a list of directed edges by 1. -/
private def decList (f : MoveTable V) : List (V × V) → MoveTable V
  | [] => f
  | (u, v) :: rest => decArc (decList f rest) u v

omit [Fintype V] in
private lemma decList_eq_sub (f : MoveTable V) (L : List (V × V)) :
    ∀ u v, decList f L u v = f u v - (L.count (u, v)) := by
  induction L with
  | nil => intro u v; simp [decList]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    intro u v
    simp only [decList, decArc, List.count_cons]
    by_cases h : u = a ∧ v = b
    · rcases h with ⟨rfl, rfl⟩
      simp [ih u v]; omega
    · have hne : (u, v) ≠ (a, b) := fun heq => h (Prod.mk.inj heq)
      simp [h, hne.symm, ih u v]

private lemma balance_decList_cycle (f : MoveTable V) (k : ℕ) (hk : 0 < k)
    (cyc : Fin k → V) (hinj : Function.Injective cyc)
    (harc : ∀ i : Fin k, 0 < f (cyc i) (cyc ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩)) :
    let edges : List (V × V) :=
      (List.finRange k).map (fun i => (cyc i, cyc ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩))
    let f' := decList f edges
    (∀ u v, f' u v ≤ f u v) ∧
    totalMoves f' + k = totalMoves f ∧
    (∀ w, outflow f' w + (if w ∈ Set.range cyc then 1 else 0) = outflow f w) ∧
    (∀ w, inflow f' w + (if w ∈ Set.range cyc then 1 else 0) = inflow f w) := by
  classical
  intro edges f'
  have hnodup_edges : edges.Nodup := by
    apply List.Nodup.map _ (List.nodup_finRange k)
    intro a b hab
    exact hinj (Prod.mk.inj hab).1
  have hcount_le : ∀ u v, edges.count (u, v) ≤ f u v := by
    intro u v
    by_cases hm : (u, v) ∈ edges
    · have hc : edges.count (u, v) = 1 := by
        rw [List.count_eq_one_of_mem hnodup_edges hm]
      rw [hc]
      rcases List.mem_map.mp hm with ⟨i, _, hi⟩
      rcases Prod.mk.inj hi with ⟨hu, hv⟩
      rw [← hu, ← hv]; exact harc i
    · rw [List.count_eq_zero_of_not_mem hm]; exact Nat.zero_le _
  have hle : ∀ u v, f' u v ≤ f u v := by
    intro u v; show decList f edges u v ≤ f u v; rw [decList_eq_sub]; exact Nat.sub_le _ _
  have hout : ∀ w, outflow f' w + (if w ∈ Set.range cyc then 1 else 0) = outflow f w := by
    intro w
    have hsum : outflow f' w + ∑ y : V, edges.count (w, y) = outflow f w := by
      unfold outflow
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      show decList f edges w y + edges.count (w, y) = f w y
      rw [decList_eq_sub]
      exact Nat.sub_add_cancel (hcount_le w y)
    have hcnt : ∑ y : V, edges.count (w, y) = if w ∈ Set.range cyc then 1 else 0 := by
      by_cases hw : w ∈ Set.range cyc
      · rcases hw with ⟨i, rfl⟩
        rw [ite_eq_left ⟨i, rfl⟩]
        let y0 := cyc ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩
        have hmem0 : (cyc i, y0) ∈ edges :=
          List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
        rw [Finset.sum_eq_single y0]
        · exact List.count_eq_one_of_mem hnodup_edges hmem0
        · intro y _ hy
          apply List.count_eq_zero_of_not_mem
          intro hmem
          rcases List.mem_map.mp hmem with ⟨j, _, hj⟩
          rcases Prod.mk.inj hj with ⟨h1, h2⟩
          have : j = i := hinj h1
          subst this
          exact hy h2.symm
        · intro habs; exact absurd (Finset.mem_univ y0) habs
      · rw [ite_eq_right hw]
        apply Finset.sum_eq_zero
        intro y _
        apply List.count_eq_zero_of_not_mem
        intro hmem
        rcases List.mem_map.mp hmem with ⟨j, _, hj⟩
        exact hw ⟨j, (Prod.mk.inj hj).1⟩
    omega
  have hin : ∀ w, inflow f' w + (if w ∈ Set.range cyc then 1 else 0) = inflow f w := by
    intro w
    have hsum : inflow f' w + ∑ x : V, edges.count (x, w) = inflow f w := by
      unfold inflow
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      show decList f edges x w + edges.count (x, w) = f x w
      rw [decList_eq_sub]
      exact Nat.sub_add_cancel (hcount_le x w)
    have hcnt : ∑ x : V, edges.count (x, w) = if w ∈ Set.range cyc then 1 else 0 := by
      by_cases hw : w ∈ Set.range cyc
      · rcases hw with ⟨i, rfl⟩
        rw [ite_eq_left ⟨i, rfl⟩]
        let prev : Fin k := ⟨(i.val + k - 1) % k, Nat.mod_lt _ hk⟩
        have hprev_nxt : (prev.val + 1) % k = i.val := by
          have : prev.val = if i.val = 0 then k - 1 else i.val - 1 := by
            show (i.val + k - 1) % k = _
            split_ifs with h0
            · rw [h0]; simp
            · have : i.val + k - 1 = (i.val - 1) + k := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          split_ifs at this with h0
          · rw [this, h0]; have : k - 1 + 1 = k := by omega
            rw [this, Nat.mod_self]
          · rw [this]; have : i.val - 1 + 1 = i.val := by omega
            rw [this, Nat.mod_eq_of_lt i.isLt]
        have hmem0 : (cyc prev, cyc i) ∈ edges := by
          refine List.mem_map.mpr ⟨prev, List.mem_finRange prev, ?_⟩
          congr 2; exact Fin.ext hprev_nxt
        rw [Finset.sum_eq_single (cyc prev)]
        · exact List.count_eq_one_of_mem hnodup_edges hmem0
        · intro x _ hx
          apply List.count_eq_zero_of_not_mem
          intro hmem
          rcases List.mem_map.mp hmem with ⟨j, _, hj⟩
          rcases Prod.mk.inj hj with ⟨h1, h2⟩
          have hj_nxt : (j.val + 1) % k = i.val := congrArg Fin.val (hinj h2)
          have hjp : j = prev := by
            apply Fin.ext
            show j.val = (i.val + k - 1) % k
            rw [← hj_nxt]
            by_cases hlast : j.val + 1 < k
            · rw [Nat.mod_eq_of_lt hlast]
              have : j.val + 1 + k - 1 = j.val + k := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
            · have heq : j.val + 1 = k := by omega
              rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          subst hjp
          exact hx h1.symm
        · intro habs; exact absurd (Finset.mem_univ (cyc prev)) habs
      · rw [ite_eq_right hw]
        apply Finset.sum_eq_zero
        intro x _
        apply List.count_eq_zero_of_not_mem
        intro hmem
        rcases List.mem_map.mp hmem with ⟨j, _, hj⟩
        exact hw ⟨⟨(j.val + 1) % k, Nat.mod_lt _ hk⟩, (Prod.mk.inj hj).2⟩
    omega
  have htot : totalMoves f' + k = totalMoves f := by
    have hsum := Finset.sum_congr rfl (fun w (_ : w ∈ Finset.univ) => hout w)
    rw [Finset.sum_add_distrib, sum_outflow_eq_total, sum_outflow_eq_total] at hsum
    have hcard : ∑ w : V, (if w ∈ Set.range cyc then 1 else 0) = k := by
      rw [← Finset.card_filter]
      have heq : Finset.univ.filter (fun w => w ∈ Set.range cyc) = Finset.univ.image cyc := by
        ext w; simp
      rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_fin]
    omega
  exact ⟨hle, htot, hout, hin⟩

private lemma covers_of_balanced_aux {G : SimpleGraph V} :
    ∀ (m : ℕ) (C D : Config V) (f : MoveTable V),
      totalMoves f = m → ValidTable G f → Balanced C D f → Covers G C D := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro C D f htot hvf hbf
    by_cases hzero : m = 0
    · apply covers_refl
      intro v
      have hout0 : outflow f v = 0 := by
        apply Nat.eq_zero_of_le_zero
        calc outflow f v ≤ ∑ u : V, outflow f u :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
          _ = totalMoves f := sum_outflow_eq_total f
          _ = 0 := by omega
      have hin0 : inflow f v = 0 := by
        apply Nat.eq_zero_of_le_zero
        calc inflow f v ≤ ∑ u : V, inflow f u :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
          _ = totalMoves f := sum_inflow_eq_total f
          _ = 0 := by omega
      have := hbf v; omega
    · by_cases hfire : ∃ u v, 0 < f u v ∧ 2 ≤ C u
      · rcases hfire with ⟨u, v, hpos, hstock⟩
        have adj : G.Adj u v := hvf u v hpos
        have huv : u ≠ v := G.ne_of_adj adj
        let C' := applyMove C u v
        let f' := decArc f u v
        have hlt : totalMoves f' < m := by
          have := totalMoves_decArc f u v hpos; change totalMoves (decArc f u v) < m; omega
        have hbal' : Balanced C' D f' := by
          intro w
          have hbw := hbf w
          have hinw : inflow f' w + (if w = v then 1 else 0) = inflow f w :=
            inflow_decArc f u v w hpos
          have houtw : outflow f' w + (if w = u then 1 else 0) = outflow f w :=
            outflow_decArc f u v w hpos
          by_cases hwu : w = u
          · subst hwu
            simp only [C', applyMove, ite_true, huv, ite_false] at hinw houtw ⊢
            omega
          · by_cases hwv : w = v
            · subst hwv
              simp only [C', applyMove, hwu, ite_false, ite_true] at hinw houtw ⊢
              omega
            · simp only [C', applyMove, hwu, hwv, ite_false] at hinw houtw ⊢
              omega
        rcases ih (totalMoves f') hlt C' D f' rfl (validTable_decArc hvf u v) hbal' with
          ⟨E, hE, hDE⟩
        exact ⟨E, Steps.step (pebblingStep_applyMove adj hstock) hE, hDE⟩
      · -- No active arc has stock ≥ 2: find and cancel a directed cycle.
        push Not at hfire
        have hle_in : ∀ u, outflow f u ≤ inflow f u := by
          intro u
          by_cases hout_pos : 0 < outflow f u
          · have hex : ∃ v, 0 < f u v := by
              by_contra hno; push Not at hno
              have : outflow f u = 0 := Finset.sum_eq_zero fun v _ => Nat.eq_zero_of_le_zero (hno v)
              omega
            rcases hex with ⟨v, hv⟩
            have hcu : C u ≤ 1 := by have := hfire u v hv; omega
            have hbu := hbf u
            omega
          · omega
        have heq_in : ∀ u, outflow f u = inflow f u := by
          intro u
          by_contra hne
          have hlt_u : outflow f u < inflow f u := lt_of_le_of_ne (hle_in u) hne
          have hsum_lt : ∑ w : V, outflow f w < ∑ w : V, inflow f w :=
            Finset.sum_lt_sum (fun w _ => hle_in w) ⟨u, Finset.mem_univ u, hlt_u⟩
          have := sum_inflow_eq_sum_outflow f
          omega
        have hclosed : ∀ u, 0 < outflow f u → ∃ v, 0 < f u v ∧ 0 < outflow f v := by
          intro u hu
          have hex : ∃ v, 0 < f u v := by
            by_contra hno; push Not at hno
            have : outflow f u = 0 := Finset.sum_eq_zero fun v _ => Nat.eq_zero_of_le_zero (hno v)
            omega
          rcases hex with ⟨v, hv⟩
          have hin_pos : 0 < inflow f v :=
            lt_of_lt_of_le hv (Finset.single_le_sum (f := fun x => f x v)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ u))
          exact ⟨v, hv, by rw [heq_in v]; exact hin_pos⟩
        have hnonempty : ∃ u, 0 < outflow f u := by
          by_contra hno; push Not at hno
          have : totalMoves f = 0 := by
            rw [← sum_outflow_eq_total]
            exact Finset.sum_eq_zero fun u _ => Nat.eq_zero_of_le_zero (hno u)
          omega
        rcases exists_cycle_of_active f hclosed hnonempty with ⟨k, cyc, hk, hinj, harc⟩
        rcases balance_decList_cycle f k hk cyc hinj harc with ⟨hle, htot', hout', hin'⟩
        let edges : List (V × V) :=
          (List.finRange k).map (fun i => (cyc i, cyc ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩))
        let f' := decList f edges
        have hvf' : ValidTable G f' := fun x y hpos => hvf x y (lt_of_lt_of_le hpos (hle x y))
        have hbal' : Balanced C D f' := by
          intro w
          have hbw := hbf w
          have ho : outflow f' w + (if w ∈ Set.range cyc then 1 else 0) = outflow f w := hout' w
          have hi : inflow f' w + (if w ∈ Set.range cyc then 1 else 0) = inflow f w := hin' w
          omega
        have hlt' : totalMoves f' < m := by
          have : totalMoves f' + k = totalMoves f := htot'; omega
        exact ih (totalMoves f') hlt' C D f' rfl hvf' hbal'

/-- Edge-supported integer-balance equivalence for simultaneous pebbling reachability. -/
theorem covers_iff_exists_balanced (G : SimpleGraph V) (C D : Config V) :
    Covers G C D ↔ ∃ f : MoveTable V, ValidTable G f ∧ Balanced C D f := by
  constructor
  · rintro ⟨E, hE, hDE⟩
    rcases exists_balanced_of_steps hE with ⟨f, hvf, hbf⟩
    exact ⟨f, hvf, fun v => by have := hbf v; have := hDE v; omega⟩
  · rintro ⟨f, hvf, hbf⟩
    exact covers_of_balanced_aux (totalMoves f) C D f rfl hvf hbf

/-- **Unrestricted reserve cancellation.** Subtracting any reserve `ρ ≤ min(C, D)`
leaves simultaneous reachability unchanged (temporary borrowing of reserves is allowed). -/
theorem reserve_cancellation (G : SimpleGraph V) (C D ρ : Config V)
    (hρC : ∀ v, ρ v ≤ C v) (hρD : ∀ v, ρ v ≤ D v) :
    Covers G C D ↔ Covers G (subConfig C ρ) (subConfig D ρ) := by
  rw [covers_iff_exists_balanced, covers_iff_exists_balanced]
  constructor
  · rintro ⟨f, hvf, hbf⟩
    refine ⟨f, hvf, fun v => ?_⟩
    have := hbf v; have := hρC v; have := hρD v; simp only [subConfig]; omega
  · rintro ⟨f, hvf, hbf⟩
    refine ⟨f, hvf, fun v => ?_⟩
    have h1 := hbf v; have h2 := hρC v; have h3 := hρD v; simp only [subConfig] at h1; omega

/-- Specialization of unrestricted reserve cancellation to funded baselines `b + e`
with reserves `ρ ≤ b` and additional target demand `d` at `r`. -/
theorem funded_reserve_cancellation (G : SimpleGraph V) (b ρ e : Config V)
    (r : V) (d : ℕ) (hρb : ∀ v, ρ v ≤ b v) :
    Covers G (addConfig b e) (addConfig ρ (singleConfig r d)) ↔
      CanReachK G (addConfig (subConfig b ρ) e) r d := by
  have h := reserve_cancellation G (addConfig b e) (addConfig ρ (singleConfig r d)) ρ
    (fun v => by simp only [addConfig]; have := hρb v; omega)
    (fun v => by simp only [addConfig]; omega)
  have h1 : subConfig (addConfig b e) ρ = addConfig (subConfig b ρ) e := by
    funext v; simp only [subConfig, addConfig]; have := hρb v; omega
  have h2 : subConfig (addConfig ρ (singleConfig r d)) ρ = singleConfig r d := by
    funext v; simp [subConfig, addConfig, singleConfig]
  rw [h1, h2] at h
  exact h

end Balance

/-! ## Rooted trees, `SimpleGraph.IsTree` realization, and inward harvest recurrence -/

/-- A finite rooted tree represented by parent pointers and exact root distances. -/
structure RootedTree (V : Type u) [Fintype V] [DecidableEq V] where
  root : V
  parent : V → Option V
  depth : V → ℕ
  hroot : parent root = none
  hparent_some : ∀ v, v ≠ root → (parent v).isSome = true
  hdepth_root : depth root = 0
  hdepth : ∀ u v, parent u = some v → depth u = depth v + 1

namespace RootedTree

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Children of vertex `v` in `T`. -/
def children (T : RootedTree V) (v : V) : Finset V :=
  Finset.univ.filter (fun c => T.parent c = some v)

lemma mem_children {T : RootedTree V} {c v : V} :
    c ∈ T.children v ↔ T.parent c = some v := by
  simp [children]

lemma children_disjoint {T : RootedTree V} {v₁ v₂ : V} (hne : v₁ ≠ v₂) :
    Disjoint (T.children v₁) (T.children v₂) := by
  rw [Finset.disjoint_left]
  intro c h1 h2
  rw [mem_children] at h1 h2
  rw [h1] at h2
  exact hne (Option.some.inj h2)

lemma not_mem_children_self (T : RootedTree V) (v : V) : v ∉ T.children v := by
  rw [mem_children]
  intro h
  have := T.hdepth v v h
  omega

/-- Maximum depth of any vertex in `T`. -/
def maxDepth (T : RootedTree V) : ℕ := Finset.univ.sup T.depth

lemma depth_le_maxDepth (T : RootedTree V) (v : V) : T.depth v ≤ T.maxDepth :=
  Finset.le_sup (Finset.mem_univ v)

/-- Bottom-up induction principle for `RootedTree V`. -/
lemma induction_bottom_up (T : RootedTree V) {P : V → Prop}
    (h : ∀ v, (∀ c ∈ T.children v, P c) → P v) : ∀ v, P v := by
  have haux : ∀ k v, T.maxDepth - T.depth v = k → P v := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hk
      apply h v
      intro c hc
      rw [mem_children] at hc
      have hd := T.hdepth c v hc
      have hle := T.depth_le_maxDepth c
      exact ih (T.maxDepth - T.depth c) (by omega) c rfl
  intro v
  exact haux (T.maxDepth - T.depth v) v rfl

/-- Bottom-up recursion combinator for `RootedTree V`. -/
def recBottomUp (T : RootedTree V) {α : Sort*}
    (step : (v : V) → ((c : V) → c ∈ T.children v → α) → α) : V → α :=
  WellFounded.fix
    (InvImage.wf (fun v => T.maxDepth - T.depth v) Nat.lt_wfRel.wf)
    (fun v f => step v fun c hc => by
      have hd := T.hdepth c v (mem_children.mp hc)
      have hle := T.depth_le_maxDepth c
      exact f c (by show T.maxDepth - T.depth c < T.maxDepth - T.depth v; omega))

lemma recBottomUp_eq (T : RootedTree V) {α : Sort*}
    (step : (v : V) → ((c : V) → c ∈ T.children v → α) → α) (v : V) :
    T.recBottomUp step v = step v (fun c _ => T.recBottomUp step c) := by
  unfold recBottomUp
  exact WellFounded.fix_eq _ _ v

/-- `IsDesc T v u` means `u` lies in the subtree rooted at `v` (including `v`). -/
def IsDesc (T : RootedTree V) (v u : V) : Prop :=
  Relation.ReflTransGen (fun x y => T.parent y = some x) v u

lemma isDesc_refl (T : RootedTree V) (v : V) : T.IsDesc v v :=
  Relation.ReflTransGen.refl

lemma isDesc_child (T : RootedTree V) {v c : V} (hc : c ∈ T.children v) : T.IsDesc v c :=
  Relation.ReflTransGen.single (mem_children.mp hc)

lemma isDesc_trans {T : RootedTree V} {a b c : V}
    (h1 : T.IsDesc a b) (h2 : T.IsDesc b c) : T.IsDesc a c :=
  Relation.ReflTransGen.trans h1 h2

lemma isDesc_depth_le {T : RootedTree V} {v u : V} (h : T.IsDesc v u) :
    T.depth v ≤ T.depth u := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    have := T.hdepth _ _ hstep; omega

lemma isDesc_eq_of_depth_eq {T : RootedTree V} {v u : V}
    (h : T.IsDesc v u) (hd : T.depth v = T.depth u) : v = u := by
  induction h with
  | refl => rfl
  | tail h1 hstep _ =>
    have hle := isDesc_depth_le h1
    have := T.hdepth _ _ hstep
    omega

lemma isDesc_cases {T : RootedTree V} {v u : V} (h : T.IsDesc v u) :
    u = v ∨ ∃ c ∈ T.children v, T.IsDesc c u := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => left; rfl
  | @head a b hab _ _ =>
    right
    exact ⟨b, mem_children.mpr hab, ‹T.IsDesc b u›⟩

lemma isDesc_children_disjoint {T : RootedTree V} {v c₁ c₂ u : V}
    (h1 : c₁ ∈ T.children v) (h2 : c₂ ∈ T.children v)
    (hd1 : T.IsDesc c₁ u) (hd2 : T.IsDesc c₂ u) : c₁ = c₂ := by
  have hup : ∀ {x y z : V}, T.IsDesc x z → T.IsDesc y z →
      T.depth x = T.depth y → x = y := by
    intro x y z hx hy hd
    induction hy generalizing x with
    | refl => exact isDesc_eq_of_depth_eq hx hd
    | @tail b c hyb hstep ih =>
      rcases hx.cases_tail with rfl | ⟨b', hb', hb'step⟩
      · have := T.hdepth c b hstep
        have := isDesc_depth_le hyb
        omega
      · have hb_eq : b' = b := by
          rw [hstep] at hb'step; exact Option.some.inj hb'step.symm
        subst hb_eq
        exact ih hb' hd
  have hd_eq : T.depth c₁ = T.depth c₂ := by
    have := T.hdepth c₁ v (mem_children.mp h1)
    have := T.hdepth c₂ v (mem_children.mp h2)
    omega
  exact hup hd1 hd2 hd_eq

lemma isDesc_root (T : RootedTree V) (u : V) : T.IsDesc T.root u := by
  have haux : ∀ k v, T.depth v = k → T.IsDesc T.root v := by
    intro k
    induction k with
    | zero =>
      intro v hv
      by_cases hr : v = T.root
      · subst hr; exact isDesc_refl T T.root
      · rcases Option.isSome_iff_exists.mp (T.hparent_some v hr) with ⟨p, hp⟩
        have := T.hdepth v p hp
        omega
    | succ k ih =>
      intro v hv
      by_cases hr : v = T.root
      · subst hr; exact isDesc_refl T T.root
      · rcases Option.isSome_iff_exists.mp (T.hparent_some v hr) with ⟨p, hp⟩
        have := T.hdepth v p hp
        exact Relation.ReflTransGen.tail (ih p (by omega)) hp
  exact haux (T.depth u) u rfl

/-- The finset of vertices in the subtree rooted at `v` (computed bottom-up). -/
def subtree (T : RootedTree V) : V → Finset V :=
  T.recBottomUp fun v rec =>
    insert v ((T.children v).attach.biUnion fun ⟨c, hc⟩ => rec c hc)

lemma subtree_eq (T : RootedTree V) (v : V) :
    T.subtree v = insert v ((T.children v).biUnion T.subtree) := by
  unfold subtree
  rw [recBottomUp_eq]
  congr 1
  ext u
  simp [Finset.mem_biUnion, Finset.mem_attach]

lemma mem_subtree_iff (T : RootedTree V) (v u : V) : u ∈ T.subtree v ↔ T.IsDesc v u := by
  revert u
  refine T.induction_bottom_up (P := fun v => ∀ u, u ∈ T.subtree v ↔ T.IsDesc v u) (fun v ih => ?_) v
  intro u
  rw [subtree_eq, Finset.mem_insert, Finset.mem_biUnion]
  constructor
  · rintro (rfl | ⟨c, hc, huc⟩)
    · exact isDesc_refl T u
    · exact isDesc_trans (isDesc_child T hc) ((ih c hc u).mp huc)
  · intro h
    rcases isDesc_cases h with rfl | ⟨c, hc, hcu⟩
    · left; rfl
    · right; exact ⟨c, hc, (ih c hc u).mpr hcu⟩

lemma subtree_root (T : RootedTree V) : T.subtree T.root = Finset.univ := by
  ext u; simp [mem_subtree_iff, isDesc_root]

/-- Number of vertices in the subtree rooted at `v`. -/
def subtreeSize (T : RootedTree V) (v : V) : ℕ := (T.subtree v).card

lemma subtreeSize_eq (T : RootedTree V) (v : V) :
    T.subtreeSize v = 1 + ∑ c ∈ T.children v, T.subtreeSize c := by
  unfold subtreeSize
  rw [subtree_eq]
  have hnotin : v ∉ (T.children v).biUnion T.subtree := by
    rw [Finset.mem_biUnion]
    rintro ⟨c, hc, hvc⟩
    have hd := (T.mem_subtree_iff c v).mp hvc
    have := isDesc_depth_le hd
    have := T.hdepth c v (mem_children.mp hc)
    omega
  rw [Finset.card_insert_of_notMem hnotin]
  have hpw : (T.children v : Set V).PairwiseDisjoint T.subtree := by
    intro c₁ h1 c₂ h2 hne
    change Disjoint (T.subtree c₁) (T.subtree c₂)
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact hne (isDesc_children_disjoint h1 h2
      ((T.mem_subtree_iff c₁ u).mp hu1) ((T.mem_subtree_iff c₂ u).mp hu2))
  rw [Finset.card_biUnion hpw]
  omega

lemma one_le_subtreeSize (T : RootedTree V) (v : V) : 1 ≤ T.subtreeSize v := by
  rw [subtreeSize_eq]; omega

lemma subtreeSize_root (T : RootedTree V) : T.subtreeSize T.root = Fintype.card V := by
  simp [subtreeSize, subtree_root]

lemma sum_children_subtreeSize (T : RootedTree V) (v : V) :
    ∑ c ∈ T.children v, T.subtreeSize c = T.subtreeSize v - 1 := by
  have := T.subtreeSize_eq v; omega

lemma sum_over_subtree {β : Type*} [AddCommMonoid β] (T : RootedTree V) (f : V → β) (v : V) :
    ∑ u ∈ T.subtree v, f u = f v + ∑ c ∈ T.children v, ∑ u ∈ T.subtree c, f u := by
  rw [subtree_eq]
  have hnotin : v ∉ (T.children v).biUnion T.subtree := by
    rw [Finset.mem_biUnion]
    rintro ⟨c, hc, hvc⟩
    have hd := (T.mem_subtree_iff c v).mp hvc
    have := isDesc_depth_le hd
    have := T.hdepth c v (mem_children.mp hc)
    omega
  rw [Finset.sum_insert hnotin]
  have hpw : (T.children v : Set V).PairwiseDisjoint T.subtree := by
    intro c₁ h1 c₂ h2 hne
    change Disjoint (T.subtree c₁) (T.subtree c₂)
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact hne (isDesc_children_disjoint h1 h2
      ((T.mem_subtree_iff c₁ u).mp hu1) ((T.mem_subtree_iff c₂ u).mp hu2))
  rw [Finset.sum_biUnion hpw]

/-- The undirected `SimpleGraph` underlying `T`. -/
def toSimpleGraph (T : RootedTree V) : SimpleGraph V where
  Adj u v := T.parent u = some v ∨ T.parent v = some u
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := by
    refine ⟨fun v hv => ?_⟩
    rcases hv with h | h <;> (have := T.hdepth v v h; omega)

lemma adj_child_parent (T : RootedTree V) {c v : V} (hc : c ∈ T.children v) :
    T.toSimpleGraph.Adj c v :=
  Or.inl (mem_children.mp hc)

lemma toSimpleGraph_connected (T : RootedTree V) : T.toSimpleGraph.Connected := by
  have hreach_root : ∀ v, T.toSimpleGraph.Reachable v T.root := by
    have haux : ∀ k v, T.depth v = k → T.toSimpleGraph.Reachable v T.root := by
      intro k
      induction k with
      | zero =>
        intro v hv
        by_cases hr : v = T.root
        · subst hr; exact SimpleGraph.Reachable.refl _
        · rcases Option.isSome_iff_exists.mp (T.hparent_some v hr) with ⟨p, hp⟩
          have := T.hdepth v p hp; omega
      | succ k ih =>
        intro v hv
        by_cases hr : v = T.root
        · subst hr; exact SimpleGraph.Reachable.refl _
        · rcases Option.isSome_iff_exists.mp (T.hparent_some v hr) with ⟨p, hp⟩
          have := T.hdepth v p hp
          exact SimpleGraph.Reachable.trans
            (SimpleGraph.Adj.reachable (Or.inl hp)) (ih p (by omega))
    intro v; exact haux (T.depth v) v rfl
  have : Nonempty V := ⟨T.root⟩
  exact ⟨fun u v => (hreach_root u).trans (hreach_root v).symm⟩

/-- In a non-backtracking walk of length ≥ 1, the maximum depth cannot drop and immediately rise
without a unique parent conflict; in particular `T.toSimpleGraph` is acyclic. -/
lemma toSimpleGraph_isAcyclic (T : RootedTree V) : T.toSimpleGraph.IsAcyclic := by
  intro v p hp
  -- Take a vertex on the cycle of maximum depth.
  have hsup_pos : ∃ u ∈ p.support, ∀ w ∈ p.support, T.depth w ≤ T.depth u := by
    classical
    let S := p.support.toFinset
    have hS : S.Nonempty := ⟨v, List.mem_toFinset.mpr p.start_mem_support⟩
    rcases Finset.exists_max_image S T.depth hS with ⟨u, hu, hmax⟩
    exact ⟨u, List.mem_toFinset.mp hu, fun w hw => hmax w (List.mem_toFinset.mpr hw)⟩
  rcases hsup_pos with ⟨u, hu, hmax⟩
  -- Rotate the cycle so it starts and ends at `u`.
  let q := p.rotate u hu
  have hq : q.IsCycle := hp.rotate hu
  have hq_max : ∀ w ∈ q.support, T.depth w ≤ T.depth u := fun w hw =>
    hmax w ((p.mem_support_rotate_iff u hu).mp hw)
  have hlen : 3 ≤ q.length := hq.three_le_length
  -- First edge is `u — a`, last edge is `b — u`.
  let a := q.getVert 1
  let b := q.getVert (q.length - 1)
  have ha_adj : T.toSimpleGraph.Adj u a := by
    have := q.adj_getVert_succ (i := 0) (by omega)
    simpa [a] using this
  have hb_adj : T.toSimpleGraph.Adj b u := by
    have h := q.adj_getVert_succ (i := q.length - 1) (by omega)
    have hlast : q.length - 1 + 1 = q.length := by omega
    rw [hlast, q.getVert_length] at h
    exact h
  have ha_mem : a ∈ q.support := q.getVert_mem_support 1
  have hb_mem : b ∈ q.support := q.getVert_mem_support (q.length - 1)
  have ha_le : T.depth a ≤ T.depth u := hq_max a ha_mem
  have hb_le : T.depth b ≤ T.depth u := hq_max b hb_mem
  have hpa : T.parent u = some a := by
    rcases ha_adj with h | h
    · exact h
    · have := T.hdepth a u h; omega
  have hpb : T.parent u = some b := by
    rcases hb_adj with h | h
    · have := T.hdepth b u h; omega
    · exact h
  have hab : a = b := Option.some.inj (hpa.symm.trans hpb)
  -- Contradicts that `q.support.tail` is Nodup (since `1 < q.length - 1 < q.length`).
  have hnd : q.support.tail.Nodup := hq.support_nodup
  have hget : ∀ {x y : V} (w : T.toSimpleGraph.Walk x y) (i : ℕ) (hi : i < w.support.length),
      w.support[i]'hi = w.getVert i := by
    intro x y w
    induction w with
    | nil =>
      intro i hi; simp at hi; subst hi; simp
    | @cons x₁ x₂ x₃ _ rest ih =>
      intro i hi
      cases i with
      | zero => simp
      | succ i =>
        simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ,
          SimpleGraph.Walk.getVert_cons_succ]
        exact ih i (by simpa using hi)
  have h1 : q.support.tail[0]'(by rw [List.length_tail, q.length_support]; omega) = a := by
    simp only [List.getElem_tail, Nat.zero_add, a]
    exact hget q 1 (by rw [q.length_support]; omega)
  have h2 : q.support.tail[q.length - 2]'(by rw [List.length_tail, q.length_support]; omega) = b := by
    simp only [List.getElem_tail, b]
    have hi : q.length - 2 + 1 = q.length - 1 := by omega
    rw [hget q (q.length - 2 + 1) (by rw [q.length_support]; omega), hi]
  have hidx_eq : (0 : ℕ) = q.length - 2 :=
    (List.Nodup.getElem_inj_iff hnd).mp (by rw [h1, h2, hab])
  omega

/-- Every `RootedTree` realizes a `SimpleGraph.IsTree`. -/
theorem toSimpleGraph_isTree (T : RootedTree V) : T.toSimpleGraph.IsTree :=
  ⟨T.toSimpleGraph_connected, T.toSimpleGraph_isAcyclic⟩

/-- Exact graph distance from the root equals `T.depth`. -/
theorem dist_root_eq_depth (T : RootedTree V) (v : V) :
    T.toSimpleGraph.dist T.root v = T.depth v := by
  have hle_walk : ∀ {a b : V} (w : T.toSimpleGraph.Walk a b),
      T.depth b ≤ T.depth a + w.length := by
    intro a b w
    induction w with
    | nil => simp
    | @cons x y z hxy _ ih =>
      have hstep : T.depth y ≤ T.depth x + 1 := by
        rcases hxy with h | h
        · have := T.hdepth x y h; omega
        · have := T.hdepth y x h; omega
      simp only [SimpleGraph.Walk.length_cons]
      omega
  have hwalk_up : ∀ k u, T.depth u = k →
      ∃ w : T.toSimpleGraph.Walk u T.root, w.length = T.depth u := by
    intro k
    induction k with
    | zero =>
      intro u hu
      by_cases hr : u = T.root
      · subst hr; exact ⟨SimpleGraph.Walk.nil, by simp [T.hdepth_root]⟩
      · rcases Option.isSome_iff_exists.mp (T.hparent_some u hr) with ⟨p, hp⟩
        have := T.hdepth u p hp; omega
    | succ k ih =>
      intro u hu
      by_cases hr : u = T.root
      · subst hr; exact ⟨SimpleGraph.Walk.nil, by simp [T.hdepth_root]⟩
      · rcases Option.isSome_iff_exists.mp (T.hparent_some u hr) with ⟨p, hp⟩
        have hdp := T.hdepth u p hp
        rcases ih p (by omega) with ⟨wp, hwp⟩
        have hadj : T.toSimpleGraph.Adj u p := Or.inl hp
        exact ⟨SimpleGraph.Walk.cons hadj wp, by
          rw [SimpleGraph.Walk.length_cons, hwp, hdp]⟩
  apply le_antisymm
  · rcases hwalk_up (T.depth v) v rfl with ⟨w, hw⟩
    rw [SimpleGraph.dist_comm]
    exact le_trans (SimpleGraph.dist_le w) (by omega)
  · rcases T.toSimpleGraph_connected.exists_walk_length_eq_dist T.root v with ⟨w, hw⟩
    have := hle_walk w
    rw [T.hdepth_root] at this
    omega

/-! ## Exact inward harvest recurrence -/

/-- Exact available stock `A_v` collected at vertex `v` from its subtree.
The output sent from a nonroot vertex `v` to its parent is `harvest T C v / 2`. -/
def harvest (T : RootedTree V) (C : Config V) : V → ℕ :=
  T.recBottomUp fun v rec =>
    C v + ∑ c ∈ (T.children v).attach, rec c.val c.property / 2

lemma harvest_eq (T : RootedTree V) (C : Config V) (v : V) :
    T.harvest C v = C v + ∑ c ∈ T.children v, T.harvest C c / 2 := by
  unfold harvest
  rw [recBottomUp_eq]
  congr 1
  exact Finset.sum_attach (T.children v) (fun c => T.harvest C c / 2)

/-- Exact integer output `q_v = ⌊A_v / 2⌋` sent from vertex `v` to its parent. -/
def output (T : RootedTree V) (C : Config V) (v : V) : ℕ := T.harvest C v / 2

lemma output_eq (T : RootedTree V) (C : Config V) (v : V) :
    T.output C v = (C v + ∑ c ∈ T.children v, T.output C c) / 2 := by
  unfold output
  rw [harvest_eq]

lemma harvest_mono (T : RootedTree V) {C₁ C₂ : Config V} (h : ∀ v, C₁ v ≤ C₂ v) :
    ∀ v, T.harvest C₁ v ≤ T.harvest C₂ v :=
  T.induction_bottom_up fun v ih => by
    rw [harvest_eq, harvest_eq]
    exact Nat.add_le_add (h v) (Finset.sum_le_sum fun c hc => Nat.div_le_div_right (ih c hc))

lemma harvest_congr_subtree (T : RootedTree V) {C₁ C₂ : Config V} (v : V)
    (h : ∀ u ∈ T.subtree v, C₁ u = C₂ u) : T.harvest C₁ v = T.harvest C₂ v := by
  revert h
  refine T.induction_bottom_up
    (P := fun v => (∀ u ∈ T.subtree v, C₁ u = C₂ u) → T.harvest C₁ v = T.harvest C₂ v)
    (fun v ih => ?_) v
  intro h
  rw [harvest_eq, harvest_eq]
  have hv : C₁ v = C₂ v := h v ((T.mem_subtree_iff v v).mpr (isDesc_refl T v))
  rw [hv]
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  rw [ih c hc fun u hu => h u ((T.mem_subtree_iff v u).mpr
    (isDesc_trans (isDesc_child T hc) ((T.mem_subtree_iff c u).mp hu)))]

lemma harvest_zero (T : RootedTree V) : ∀ v, T.harvest (fun _ => 0) v = 0 :=
  T.induction_bottom_up fun v ih => by
    rw [harvest_eq, Nat.zero_add]
    exact Finset.sum_eq_zero fun c hc => by rw [ih c hc]; rfl

lemma sum_harvest_le_two_mass (T : RootedTree V) (C : Config V) :
    ∑ v : V, T.harvest C v ≤ 2 * mass C := by
  have hsum : ∑ v : V, T.harvest C v =
      mass C + ∑ v : V, ∑ c ∈ T.children v, T.harvest C c / 2 := by
    unfold mass
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => T.harvest_eq C v
  have hswap : ∑ v : V, ∑ c ∈ T.children v, T.harvest C c / 2 ≤
      ∑ c : V, T.harvest C c / 2 := by
    have : ∀ v, ∑ c ∈ T.children v, T.harvest C c / 2 =
        ∑ c : V, if T.parent c = some v then T.harvest C c / 2 else 0 := by
      intro v; simp [children, Finset.sum_filter]
    simp_rw [this]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro c _
    cases hp : T.parent c with
    | none => simp
    | some p =>
      rw [Finset.sum_eq_single p]
      · simp
      · intro v _ hv; simp [Ne.symm hv]
      · intro h; exact absurd (Finset.mem_univ p) h
  have hhalf : 2 * ∑ c : V, T.harvest C c / 2 ≤ ∑ c : V, T.harvest C c := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => Nat.mul_div_le _ _
  omega

omit [Fintype V] in
/-- Helper: fire `k` moves from `u` to `v` along an edge when `2 * k ≤ C u`. -/
lemma steps_fire_many {G : SimpleGraph V} {u v : V} (adj : G.Adj u v) :
    ∀ (k : ℕ) (C : Config V), 2 * k ≤ C u →
      ∃ C', Steps G C C' ∧ C' u = C u - 2 * k ∧ C' v = C v + k ∧
        ∀ w, w ≠ u → w ≠ v → C' w = C w := by
  have huv : u ≠ v := G.ne_of_adj adj
  intro k
  induction k with
  | zero =>
    intro C _; exact ⟨C, Steps.refl C, by omega, by omega, fun _ _ _ => rfl⟩
  | succ k ih =>
    intro C hC
    let C1 := applyMove C u v
    have hstep : PebblingStep G C C1 := pebblingStep_applyMove adj (by omega)
    have hC1u : C1 u = C u - 2 := by simp [C1, applyMove]
    have hC1v : C1 v = C v + 1 := by simp [C1, applyMove, huv.symm]
    have hC1o : ∀ w, w ≠ u → w ≠ v → C1 w = C w := fun w h1 h2 => by simp [C1, applyMove, h1, h2]
    rcases ih C1 (by omega) with ⟨C', hC', hu', hv', ho'⟩
    exact ⟨C', Steps.step hstep hC', by omega, by omega,
      fun w h1 h2 => by rw [ho' w h1 h2, hC1o w h1 h2]⟩

/-- Exact inward harvest characterization on a rooted tree:
`C` can deliver `d` pebbles to the root iff `d ≤ T.harvest C T.root`. -/
theorem covers_root_iff_harvest (T : RootedTree V) (C : Config V) (d : ℕ) :
    CanReachK T.toSimpleGraph C T.root d ↔ d ≤ T.harvest C T.root := by
  constructor
  · intro h
    rw [CanReachK, covers_iff_exists_balanced] at h
    rcases h with ⟨f, hvf, hbf⟩
    -- Helper: split inflow/outflow at `v` into parent edge and child edges.
    have hsplit_out : ∀ v : V,
        outflow f v = (match T.parent v with | some p => f v p | none => 0) +
          ∑ c ∈ T.children v, f v c := by
      intro v
      unfold outflow
      have hpart : ∀ w : V, f v w =
          (if T.parent v = some w then f v w else 0) +
          (if T.parent w = some v then f v w else 0) := by
        intro w
        by_cases h1 : T.parent v = some w
        · have h2 : T.parent w ≠ some v := by
            intro h2; have := T.hdepth v w h1; have := T.hdepth w v h2; omega
          simp [h1, h2]
        · by_cases h2 : T.parent w = some v
          · simp [h1, h2]
          · have h0 : f v w = 0 := by
              by_contra hne
              rcases hvf v w (Nat.pos_of_ne_zero hne) with ha | hb
              · exact h1 ha
              · exact h2 hb
            simp [h1, h2, h0]
      rw [Finset.sum_congr rfl fun w _ => hpart w, Finset.sum_add_distrib]
      congr 1
      · cases hp : T.parent v with
        | none => simp
        | some p =>
          rw [Finset.sum_eq_single p]
          · simp
          · intro w _ hw; simp [Ne.symm hw]
          · intro h; exact absurd (Finset.mem_univ p) h
      · rw [← Finset.sum_filter]; rfl
    have hsplit_in : ∀ v : V,
        inflow f v = (match T.parent v with | some p => f p v | none => 0) +
          ∑ c ∈ T.children v, f c v := by
      intro v
      unfold inflow
      have hpart : ∀ u : V, f u v =
          (if T.parent v = some u then f u v else 0) +
          (if T.parent u = some v then f u v else 0) := by
        intro u
        by_cases h1 : T.parent v = some u
        · have h2 : T.parent u ≠ some v := by
            intro h2; have := T.hdepth v u h1; have := T.hdepth u v h2; omega
          simp [h1, h2]
        · by_cases h2 : T.parent u = some v
          · simp [h1, h2]
          · have h0 : f u v = 0 := by
              by_contra hne
              rcases hvf u v (Nat.pos_of_ne_zero hne) with ha | hb
              · exact h2 ha
              · exact h1 hb
            simp [h1, h2, h0]
      rw [Finset.sum_congr rfl fun u _ => hpart u, Finset.sum_add_distrib]
      congr 1
      · cases hp : T.parent v with
        | none => simp
        | some p =>
          rw [Finset.sum_eq_single p]
          · simp
          · intro u _ hu; simp [Ne.symm hu]
          · intro h; exact absurd (Finset.mem_univ p) h
      · rw [← Finset.sum_filter]; rfl
    -- Net inward flow bound in `ℤ` by bottom-up induction.
    have hnet : ∀ v p : V, T.parent v = some p →
        (f v p : ℤ) - (f p v : ℤ) ≤ ((T.harvest C v / 2 : ℕ) : ℤ) := by
      refine T.induction_bottom_up fun v ih => ?_
      intro p hp
      have hbv : (2 * outflow f v : ℤ) ≤ (C v : ℤ) + (inflow f v : ℤ) := by
        have := hbf v; omega
      rw [hsplit_out v, hsplit_in v, hp] at hbv
      push_cast at hbv
      have hsum_le : ∑ c ∈ T.children v, ((f c v : ℤ) - (f v c : ℤ)) ≤
          ∑ c ∈ T.children v, ((T.harvest C c / 2 : ℕ) : ℤ) :=
        Finset.sum_le_sum fun c hc => ih c hc v (mem_children.mp hc)
      have hsum_nn : (0 : ℤ) ≤ ∑ c ∈ T.children v, (f v c : ℤ) :=
        Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
      have hsub_eq : ∑ c ∈ T.children v, ((f c v : ℤ) - (f v c : ℤ)) =
          (∑ c ∈ T.children v, (f c v : ℤ)) - (∑ c ∈ T.children v, (f v c : ℤ)) :=
        Finset.sum_sub_distrib _ _
      have hhv : ((T.harvest C v : ℕ) : ℤ) =
          (C v : ℤ) + ∑ c ∈ T.children v, ((T.harvest C c / 2 : ℕ) : ℤ) := by
        rw [harvest_eq]; push_cast; rfl
      omega
    -- Apply balance at the root (which has no parent).
    have hbr : (d : ℤ) + 2 * (outflow f T.root : ℤ) ≤ (C T.root : ℤ) + (inflow f T.root : ℤ) := by
      have := hbf T.root; simp [singleConfig] at this; omega
    rw [hsplit_out T.root, hsplit_in T.root, T.hroot] at hbr
    push_cast at hbr
    have hsum_le : ∑ c ∈ T.children T.root, ((f c T.root : ℤ) - (f T.root c : ℤ)) ≤
        ∑ c ∈ T.children T.root, ((T.harvest C c / 2 : ℕ) : ℤ) :=
      Finset.sum_le_sum fun c hc => hnet c T.root (mem_children.mp hc)
    have hsum_nn : (0 : ℤ) ≤ ∑ c ∈ T.children T.root, (f T.root c : ℤ) :=
      Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
    have hsub_eq : ∑ c ∈ T.children T.root, ((f c T.root : ℤ) - (f T.root c : ℤ)) =
        (∑ c ∈ T.children T.root, (f c T.root : ℤ)) - (∑ c ∈ T.children T.root, (f T.root c : ℤ)) :=
      Finset.sum_sub_distrib _ _
    have hhr : ((T.harvest C T.root : ℕ) : ℤ) =
        (C T.root : ℤ) + ∑ c ∈ T.children T.root, ((T.harvest C c / 2 : ℕ) : ℤ) := by
      rw [harvest_eq]; push_cast; rfl
    omega
  · intro hd
    -- Proof of sufficiency by constructing the inward balanced move table.
    rw [CanReachK, covers_iff_exists_balanced]
    let f : MoveTable V := fun u v =>
      if T.parent u = some v then T.harvest C u / 2 else 0
    refine ⟨f, ?_, ?_⟩
    · intro u v hpos
      unfold f at hpos
      split_ifs at hpos with hp
      · exact Or.inl hp
      · omega
    · intro v
      have hout : outflow f v = match T.parent v with
          | some _ => T.harvest C v / 2
          | none => 0 := by
        unfold outflow f
        cases hp : T.parent v with
        | none => simp
        | some p =>
          rw [Finset.sum_eq_single p]
          · simp
          · intro w _ hw; simp [Ne.symm hw]
          · intro h; exact absurd (Finset.mem_univ p) h
      have hin : inflow f v = ∑ c ∈ T.children v, T.harvest C c / 2 := by
        unfold inflow f
        simp [children, Finset.sum_filter]
      rw [hout, hin]
      have hhv := T.harvest_eq C v
      by_cases hvr : v = T.root
      · subst hvr; simp [singleConfig, T.hroot]; omega
      · simp only [singleConfig, hvr, ite_false, Nat.zero_add]
        cases hp : T.parent v with
        | none =>
          have := T.hparent_some v hvr
          rw [hp] at this; simp at this
        | some _ => change 2 * (T.harvest C v / 2) ≤ C v + ∑ c ∈ T.children v, T.harvest C c / 2; omega

end RootedTree

end PaperR5
