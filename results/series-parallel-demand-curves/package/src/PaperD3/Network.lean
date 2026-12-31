import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Directed two-terminal series-parallel pebbling networks, operational
play under arbitrary legal interleavings, exact min-plus/series demand
composition, and minimum source-to-sink path cost products. -/

namespace PaperD3

universe u

/-- A physical directed arc with a unique identifier, endpoints, and firing cost. -/
structure Arc (V : Type u) where
  id : ℕ
  src : V
  tgt : V
  cost : ℕ
  deriving DecidableEq

/-- A directed two-terminal series-parallel network decomposition. -/
inductive SPNet (V : Type u) : Type u where
  | edge (id : ℕ) (s t : V) (cost : ℕ) : SPNet V
  | parallel (A B : SPNet V) : SPNet V
  | series (A B : SPNet V) : SPNet V
  deriving DecidableEq

namespace SPNet

variable {V : Type u} [DecidableEq V]

/-- Source terminal of a decomposition node. -/
def source : SPNet V → V
  | edge _ s _ _ => s
  | parallel A _ => A.source
  | series A _ => A.source

/-- Sink terminal of a decomposition node. -/
def sink : SPNet V → V
  | edge _ _ t _ => t
  | parallel A _ => A.sink
  | series _ B => B.sink

/-- Interior vertices (excluding both terminals). -/
def interiors : SPNet V → Finset V
  | edge _ _ _ _ => ∅
  | parallel A B => A.interiors ∪ B.interiors
  | series A B => A.interiors ∪ insert A.sink B.interiors

/-- All vertices participating in the network. -/
def vertices (N : SPNet V) : Finset V :=
  insert N.source (insert N.sink N.interiors)

/-- List of physical directed arcs in the network. -/
def arcs : SPNet V → List (Arc V)
  | edge id s t a => [⟨id, s, t, a⟩]
  | parallel A B => A.arcs ++ B.arcs
  | series A B => A.arcs ++ B.arcs

/-- Set of physical arc identifiers in the network. -/
def arcIds : SPNet V → Finset ℕ
  | edge id _ _ _ => {id}
  | parallel A B => A.arcIds ∪ B.arcIds
  | series A B => A.arcIds ∪ B.arcIds

/-- Number of decomposition nodes (edges, parallel joins, and series joins). -/
def nodeCount : SPNet V → ℕ
  | edge _ _ _ _ => 1
  | parallel A B => A.nodeCount + B.nodeCount + 1
  | series A B => A.nodeCount + B.nodeCount + 1

/-- Number of physical directed arcs (leaves of the decomposition). -/
def arcCount : SPNet V → ℕ
  | edge _ _ _ _ => 1
  | parallel A B => A.arcCount + B.arcCount
  | series A B => A.arcCount + B.arcCount

/-- Number of series joins in the decomposition. -/
def seriesCount : SPNet V → ℕ
  | edge _ _ _ _ => 0
  | parallel A B => A.seriesCount + B.seriesCount
  | series A B => A.seriesCount + B.seriesCount + 1

/-- Minimum product of arc costs along a directed source-to-sink path. -/
def minPathCost : SPNet V → ℕ
  | edge _ _ _ a => a
  | parallel A B => min A.minPathCost B.minPathCost
  | series A B => A.minPathCost * B.minPathCost

/-- Product of all arc costs in the decomposition (upper bound on path costs). -/
def arcProduct : SPNet V → ℕ
  | edge _ _ _ a => a
  | parallel A B => A.arcProduct * B.arcProduct
  | series A B => A.arcProduct * B.arcProduct

/-- Total fixed initial stock held at interior vertices (excluding both terminals). -/
def totalInternalStock (N : SPNet V) (C : V → ℕ) : ℕ :=
  N.interiors.sum C

/-- Structural validity of a directed two-terminal series-parallel network:
distinct terminals, firing costs `≥ 2`, disjoint interiors and physical arcs
across parallel children, and series children sharing only their join vertex. -/
inductive Valid : SPNet V → Prop where
  | edge {id : ℕ} {s t : V} {a : ℕ} (ha : 2 ≤ a) (hst : s ≠ t) :
      Valid (edge id s t a)
  | parallel {A B : SPNet V} (hA : Valid A) (hB : Valid B)
      (hsrc : A.source = B.source) (hsink : A.sink = B.sink)
      (hint : Disjoint A.interiors B.interiors)
      (harc : Disjoint A.arcIds B.arcIds) :
      Valid (parallel A B)
  | series {A B : SPNet V} (hA : Valid A) (hB : Valid B)
      (hjoin : A.sink = B.source)
      (hst : A.source ≠ B.sink)
      (hsB : A.source ∉ B.interiors)
      (htA : B.sink ∉ A.interiors)
      (hint : Disjoint A.interiors B.interiors)
      (harc : Disjoint A.arcIds B.arcIds) :
      Valid (series A B)

lemma Valid.source_ne_sink {N : SPNet V} (h : N.Valid) : N.source ≠ N.sink := by
  induction h with
  | edge _ hst => exact hst
  | parallel _ _ _ _ _ _ ihA _ => exact ihA
  | series _ _ _ hst _ _ _ _ _ _ => exact hst

lemma Valid.source_not_mem_interiors {N : SPNet V} (h : N.Valid) :
    N.source ∉ N.interiors := by
  induction h with
  | edge _ _ => simp [interiors]
  | parallel _ _ hsrc _ _ _ ihA ihB =>
    simp only [source, interiors, Finset.mem_union, not_or]
    exact ⟨ihA, by rwa [hsrc]⟩
  | series hA _ _ _ hsB _ _ _ ihA _ =>
    simp only [source, interiors, Finset.mem_union, Finset.mem_insert, not_or]
    exact ⟨ihA, hA.source_ne_sink, hsB⟩

lemma Valid.sink_not_mem_interiors {N : SPNet V} (h : N.Valid) :
    N.sink ∉ N.interiors := by
  induction h with
  | edge _ _ => simp [interiors]
  | parallel _ _ _ hsink _ _ ihA ihB =>
    simp only [sink, interiors, Finset.mem_union, not_or]
    exact ⟨ihA, by rwa [hsink]⟩
  | series _ hB hjoin _ _ htA _ _ _ ihB =>
    simp only [sink, interiors, Finset.mem_union, Finset.mem_insert, not_or]
    exact ⟨htA, fun heq => hB.source_ne_sink (hjoin.symm.trans heq.symm), ihB⟩

lemma Valid.two_le_minPathCost {N : SPNet V} (h : N.Valid) : 2 ≤ N.minPathCost := by
  induction h with
  | edge ha _ => exact ha
  | parallel _ _ _ _ _ _ ihA ihB => exact le_min ihA ihB
  | series _ _ _ _ _ _ _ _ ihA ihB =>
    calc 2 = 2 * 1 := by simp
      _ ≤ _ * _ := Nat.mul_le_mul ihA (le_trans (by omega : 1 ≤ 2) ihB)

lemma Valid.minPathCost_le_arcProduct {N : SPNet V} (h : N.Valid) :
    N.minPathCost ≤ N.arcProduct := by
  induction h with
  | edge _ _ => exact le_rfl
  | @parallel A B _ hB _ _ _ _ ihA ihB =>
    have hBpos : 1 ≤ B.arcProduct :=
      le_trans (by omega) (le_trans hB.two_le_minPathCost ihB)
    exact le_trans (min_le_left _ _) (le_trans ihA (Nat.le_mul_of_pos_right _ hBpos))
  | series _ _ _ _ _ _ _ _ ihA ihB => exact Nat.mul_le_mul ihA ihB

omit [DecidableEq V] in
lemma seriesCount_mul_two_add_one_le_nodeCount (N : SPNet V) :
    2 * N.seriesCount + 1 ≤ N.nodeCount := by
  induction N with
  | edge _ _ _ _ => simp [seriesCount, nodeCount]
  | parallel _ _ ihA ihB => simp [seriesCount, nodeCount]; omega
  | series _ _ ihA ihB => simp [seriesCount, nodeCount]; omega

lemma series_interiors_sum {A B : SPNet V} (h : Valid (SPNet.series A B)) (C : V → ℕ) :
    (SPNet.series A B).totalInternalStock C =
      A.totalInternalStock C + C A.sink + B.totalInternalStock C := by
  cases h with
  | series hA hB hjoin _ _ _ hint _ =>
    simp only [totalInternalStock, interiors]
    have hdisj : Disjoint A.interiors (insert A.sink B.interiors) :=
      Finset.disjoint_insert_right.mpr ⟨hA.sink_not_mem_interiors, hint⟩
    rw [Finset.sum_union hdisj, Finset.sum_insert (by rw [hjoin]; exact hB.source_not_mem_interiors)]
    show A.interiors.sum C + (C A.sink + B.interiors.sum C) = A.interiors.sum C + C A.sink + B.interiors.sum C
    omega

lemma parallel_interiors_sum {A B : SPNet V} (h : Valid (SPNet.parallel A B)) (C : V → ℕ) :
    (SPNet.parallel A B).totalInternalStock C =
      A.totalInternalStock C + B.totalInternalStock C := by
  cases h with
  | parallel _ _ _ _ hint _ =>
    simp only [totalInternalStock, interiors]
    exact Finset.sum_union hint

/-! ### Forward-arc invariants -/

lemma Valid.arc_cost_ge_two {N : SPNet V} (h : N.Valid) {e : Arc V} (he : e ∈ N.arcs) :
    2 ≤ e.cost := by
  induction h with
  | edge ha _ => simp [arcs] at he; subst he; exact ha
  | parallel _ _ _ _ _ _ ihA ihB =>
    simp [arcs] at he; rcases he with h1 | h2 <;> [exact ihA h1; exact ihB h2]
  | series _ _ _ _ _ _ _ _ ihA ihB =>
    simp [arcs] at he; rcases he with h1 | h2 <;> [exact ihA h1; exact ihB h2]

lemma Valid.arc_src_ne_tgt {N : SPNet V} (h : N.Valid) {e : Arc V} (he : e ∈ N.arcs) :
    e.src ≠ e.tgt := by
  induction h with
  | edge _ hst => simp [arcs] at he; subst he; exact hst
  | parallel _ _ _ _ _ _ ihA ihB =>
    simp [arcs] at he; rcases he with h1 | h2 <;> [exact ihA h1; exact ihB h2]
  | series _ _ _ _ _ _ _ _ ihA ihB =>
    simp [arcs] at he; rcases he with h1 | h2 <;> [exact ihA h1; exact ihB h2]

lemma Valid.arc_src_mem {N : SPNet V} (h : N.Valid) {e : Arc V} (he : e ∈ N.arcs) :
    e.src = N.source ∨ e.src ∈ N.interiors := by
  induction h with
  | edge _ _ => simp [arcs] at he; subst he; left; rfl
  | parallel _ _ hsrc _ _ _ ihA ihB =>
    simp only [arcs, List.mem_append] at he
    simp only [source, interiors, Finset.mem_union]
    rcases he with h1 | h2
    · rcases ihA h1 with hs | hi; exact Or.inl hs; exact Or.inr (Or.inl hi)
    · rcases ihB h2 with hs | hi; exact Or.inl (hs.trans hsrc.symm); exact Or.inr (Or.inr hi)
  | series _ _ hjoin _ _ _ _ _ ihA ihB =>
    simp only [arcs, List.mem_append] at he
    simp only [source, interiors, Finset.mem_union, Finset.mem_insert]
    rcases he with h1 | h2
    · rcases ihA h1 with hs | hi; exact Or.inl hs; exact Or.inr (Or.inl hi)
    · rcases ihB h2 with hs | hi
      · exact Or.inr (Or.inr (Or.inl (hs.trans hjoin.symm)))
      · exact Or.inr (Or.inr (Or.inr hi))

lemma Valid.arc_tgt_mem {N : SPNet V} (h : N.Valid) {e : Arc V} (he : e ∈ N.arcs) :
    e.tgt = N.sink ∨ e.tgt ∈ N.interiors := by
  induction h with
  | edge _ _ => simp [arcs] at he; subst he; left; rfl
  | parallel _ _ _ hsink _ _ ihA ihB =>
    simp only [arcs, List.mem_append] at he
    simp only [sink, interiors, Finset.mem_union]
    rcases he with h1 | h2
    · rcases ihA h1 with ht | hi; exact Or.inl ht; exact Or.inr (Or.inl hi)
    · rcases ihB h2 with ht | hi; exact Or.inl (ht.trans hsink.symm); exact Or.inr (Or.inr hi)
  | series _ _ _ _ _ _ _ _ ihA ihB =>
    simp only [arcs, List.mem_append] at he
    simp only [sink, interiors, Finset.mem_union, Finset.mem_insert]
    rcases he with h1 | h2
    · rcases ihA h1 with ht | hi
      · exact Or.inr (Or.inr (Or.inl ht))
      · exact Or.inr (Or.inl hi)
    · rcases ihB h2 with ht | hi; exact Or.inl ht; exact Or.inr (Or.inr (Or.inr hi))

lemma Valid.arc_src_ne_sink {N : SPNet V} (h : N.Valid) {e : Arc V} (he : e ∈ N.arcs) :
    e.src ≠ N.sink := by
  rcases h.arc_src_mem he with hs | hi
  · rw [hs]; exact h.source_ne_sink
  · intro heq; exact h.sink_not_mem_interiors (heq ▸ hi)

lemma Valid.arc_tgt_ne_source {N : SPNet V} (h : N.Valid) {e : Arc V} (he : e ∈ N.arcs) :
    e.tgt ≠ N.source := by
  rcases h.arc_tgt_mem he with ht | hi
  · rw [ht]; exact h.source_ne_sink.symm
  · intro heq; exact h.source_not_mem_interiors (heq ▸ hi)

/-! ### Exact source-to-sink directed paths and `minPathCost` -/

/-- A directed source-to-sink path through `N`, represented by the list of arcs traversed. -/
inductive SPPath (N : SPNet V) : V → V → List (Arc V) → Prop where
  | nil (v : V) : SPPath N v v []
  | cons {u v w : V} {e : Arc V} {rest : List (Arc V)}
      (he : e ∈ N.arcs) (hs : e.src = u) (ht : e.tgt = v)
      (hrest : SPPath N v w rest) : SPPath N u w (e :: rest)

def pathProduct : List (Arc V) → ℕ
  | [] => 1
  | e :: es => e.cost * pathProduct es

omit [DecidableEq V] in
lemma pathProduct_append (p1 p2 : List (Arc V)) :
    pathProduct (p1 ++ p2) = pathProduct p1 * pathProduct p2 := by
  induction p1 with
  | nil => simp [pathProduct]
  | cons _ _ ih => simp [pathProduct, ih, Nat.mul_assoc]

omit [DecidableEq V] in
lemma SPPath.mono_arcs {A B : SPNet V} {u w : V} {p : List (Arc V)}
    (hsub : ∀ e ∈ A.arcs, e ∈ B.arcs) (hp : SPPath A u w p) : SPPath B u w p := by
  induction hp with
  | nil v => exact SPPath.nil v
  | cons he hs ht _ ih => exact SPPath.cons (hsub _ he) hs ht ih

omit [DecidableEq V] in
lemma SPPath.append {N : SPNet V} {x y z : V} {p1 p2 : List (Arc V)}
    (h1 : SPPath N x y p1) (h2 : SPPath N y z p2) : SPPath N x z (p1 ++ p2) := by
  induction h1 with
  | nil _ => simpa using h2
  | cons he hs ht _ ih => exact SPPath.cons he hs ht (ih h2)

lemma Valid.exists_minPath {N : SPNet V} (h : N.Valid) :
    ∃ p, SPPath N N.source N.sink p ∧ pathProduct p = N.minPathCost := by
  induction h with
  | @edge id s t a ha hst =>
    refine ⟨[⟨id, s, t, a⟩], SPPath.cons (by simp [arcs]) rfl rfl (SPPath.nil _), ?_⟩
    simp [pathProduct, minPathCost]
  | @parallel A B _ _ hsrc hsink _ _ ihA ihB =>
    rcases ihA with ⟨pA, hpA, hcostA⟩
    rcases ihB with ⟨pB, hpB, hcostB⟩
    by_cases hle : A.minPathCost ≤ B.minPathCost
    · refine ⟨pA, hpA.mono_arcs (fun e he => by simp [arcs, he]), ?_⟩
      simp [minPathCost, Nat.min_eq_left hle, hcostA]
    · refine ⟨pB, ?_, ?_⟩
      · have hpB' : SPPath (SPNet.parallel A B) B.source B.sink pB :=
          hpB.mono_arcs (fun e he => by simp [arcs, he])
        rwa [← hsrc, ← hsink] at hpB'
      · simp [minPathCost, Nat.min_eq_right (le_of_not_ge hle), hcostB]
  | @series A B _ _ hjoin _ _ _ _ _ ihA ihB =>
    rcases ihA with ⟨pA, hpA, hcostA⟩
    rcases ihB with ⟨pB, hpB, hcostB⟩
    refine ⟨pA ++ pB, (hpA.mono_arcs (fun e he => by simp [arcs, he])).append ?_, ?_⟩
    · have hpB' : SPPath (SPNet.series A B) B.source B.sink pB :=
        hpB.mono_arcs (fun e he => by simp [arcs, he])
      rwa [← hjoin] at hpB'
    · simp [minPathCost, pathProduct_append, hcostA, hcostB]

lemma minPathCost_le_of_path {N : SPNet V} (h : Valid N) {p : List (Arc V)}
    (hp : SPPath N N.source N.sink p) : N.minPathCost ≤ pathProduct p := by
  induction h generalizing p with
  | @edge id s t a ha hst =>
    cases hp with
    | nil _ => exact absurd rfl hst
    | cons he _ ht hrest =>
      simp only [arcs, List.mem_singleton] at he
      subst he
      cases hrest with
      | nil _ => simp [minPathCost, pathProduct]
      | cons he' hs' _ _ =>
        simp only [arcs, List.mem_singleton] at he'
        subst he'
        exact absurd (ht.trans hs'.symm) hst.symm
  | @parallel A B hA hB hsrc hsink hint _ ihA ihB =>
    have stayA : ∀ {u w : V} {q : List (Arc V)},
        SPPath (SPNet.parallel A B) u w q → u ∈ A.interiors → w = A.sink →
        SPPath A u A.sink q := by
      intro u w q hq hu hw
      induction hq with
      | nil _ => subst hw; exact absurd hu hA.sink_not_mem_interiors
      | cons he hs ht hrest ih =>
        simp only [arcs, List.mem_append] at he
        rcases he with h1 | h2
        · rcases hA.arc_tgt_mem h1 with hts | hti
          · cases hrest with
            | nil _ => exact SPPath.cons h1 hs hts (SPPath.nil _)
            | cons he' hs' _ _ =>
              simp only [arcs, List.mem_append] at he'
              rcases he' with h1' | h2'
              · exact absurd (hs'.trans (ht.symm.trans hts)) (hA.arc_src_ne_sink h1')
              · exact absurd (hs'.trans (ht.symm.trans (hts.trans hsink))) (hB.arc_src_ne_sink h2')
          · exact SPPath.cons h1 hs ht (ih (ht ▸ hti) hw)
        · rcases hB.arc_src_mem h2 with hbs | hbi
          · exact absurd (hs.symm.trans (hbs.trans hsrc.symm) ▸ hu) hA.source_not_mem_interiors
          · exact absurd (Finset.disjoint_left.mp hint hu (hs ▸ hbi)) id
    have stayB : ∀ {u w : V} {q : List (Arc V)},
        SPPath (SPNet.parallel A B) u w q → u ∈ B.interiors → w = B.sink →
        SPPath B u B.sink q := by
      intro u w q hq hu hw
      induction hq with
      | nil _ => subst hw; exact absurd hu hB.sink_not_mem_interiors
      | cons he hs ht hrest ih =>
        simp only [arcs, List.mem_append] at he
        rcases he with h1 | h2
        · rcases hA.arc_src_mem h1 with has | hai
          · exact absurd (hs.symm.trans (has.trans hsrc) ▸ hu) hB.source_not_mem_interiors
          · exact absurd (Finset.disjoint_right.mp hint hu (hs ▸ hai)) id
        · rcases hB.arc_tgt_mem h2 with hts | hti
          · cases hrest with
            | nil _ => exact SPPath.cons h2 hs hts (SPPath.nil _)
            | cons he' hs' _ _ =>
              simp only [arcs, List.mem_append] at he'
              rcases he' with h1' | h2'
              · exact absurd (hs'.trans (ht.symm.trans (hts.trans hsink.symm))) (hA.arc_src_ne_sink h1')
              · exact absurd (hs'.trans (ht.symm.trans hts)) (hB.arc_src_ne_sink h2')
          · exact SPPath.cons h2 hs ht (ih (ht ▸ hti) hw)
    generalize hps : (SPNet.parallel A B).source = ps at hp
    generalize hpt : (SPNet.parallel A B).sink = pt at hp
    cases hp with
    | nil _ => exact absurd (hps.trans hpt.symm) hA.source_ne_sink
    | cons he hs ht hrest =>
      simp only [source] at hps; subst hps
      simp only [sink] at hpt; subst hpt
      simp only [arcs, List.mem_append] at he
      rcases he with h1 | h2
      · rcases hA.arc_tgt_mem h1 with hts | hti
        · cases hrest with
          | nil _ =>
            exact le_trans (min_le_left _ _) (ihA (SPPath.cons h1 hs hts (SPPath.nil _)))
          | cons he' hs' _ _ =>
            simp only [arcs, List.mem_append] at he'
            rcases he' with h1' | h2'
            · exact absurd (hs'.trans (ht.symm.trans hts)) (hA.arc_src_ne_sink h1')
            · exact absurd (hs'.trans (ht.symm.trans (hts.trans hsink))) (hB.arc_src_ne_sink h2')
        · exact le_trans (min_le_left _ _) (ihA (SPPath.cons h1 hs ht (stayA hrest (ht ▸ hti) rfl)))
      · rcases hB.arc_tgt_mem h2 with hts | hti
        · cases hrest with
          | nil _ =>
            exact le_trans (min_le_right _ _)
              (ihB (SPPath.cons h2 (hs.trans hsrc) hts (SPPath.nil _)))
          | cons he' hs' _ _ =>
            simp only [arcs, List.mem_append] at he'
            rcases he' with h1' | h2'
            · exact absurd (hs'.trans (ht.symm.trans (hts.trans hsink.symm))) (hA.arc_src_ne_sink h1')
            · exact absurd (hs'.trans (ht.symm.trans hts)) (hB.arc_src_ne_sink h2')
        · exact le_trans (min_le_right _ _)
            (ihB (SPPath.cons h2 (hs.trans hsrc) ht (stayB hrest (ht ▸ hti) hsink)))
  | @series A B hA hB hjoin hst hsB htA hint _ ihA ihB =>
    have stayB : ∀ {u w : V} {q : List (Arc V)},
        SPPath (SPNet.series A B) u w q → (u = B.source ∨ u ∈ B.interiors) → w = B.sink →
        SPPath B u B.sink q := by
      intro u w q hq hu hw
      induction hq with
      | nil _ => subst hw; exact SPPath.nil _
      | cons he hs ht hrest ih =>
        simp only [arcs, List.mem_append] at he
        rcases he with h1 | h2
        · rcases hA.arc_src_mem h1 with has | hai
          · rcases hu with hus | hui
            · exact absurd (has.symm.trans (hs.trans (hus.trans hjoin.symm))) hA.source_ne_sink
            · exact absurd (hs.symm.trans has ▸ hui) hsB
          · rcases hu with hus | hui
            · exact absurd (hs.trans (hus.trans hjoin.symm) ▸ hai) hA.sink_not_mem_interiors
            · exact absurd (Finset.disjoint_left.mp hint (hs ▸ hai) hui) id
        · rcases hB.arc_tgt_mem h2 with hbt | hbi
          · cases hrest with
            | nil _ => exact SPPath.cons h2 hs hbt (SPPath.nil _)
            | cons he' hs' _ _ =>
              exfalso
              simp only [arcs, List.mem_append] at he'
              rcases he' with h1' | h2'
              · rcases hA.arc_src_mem h1' with has | hai
                · exact hst (has.symm.trans (hs'.trans (ht.symm.trans hbt)))
                · exact htA (by rwa [← hbt, ht, ← hs'])
              · exact hB.arc_src_ne_sink h2' (hs'.trans (ht.symm.trans hbt))
          · exact SPPath.cons h2 hs ht (ih (Or.inr (ht ▸ hbi)) hw)
    have splitAB : ∀ {u w : V} {q : List (Arc V)},
        SPPath (SPNet.series A B) u w q → (u = A.source ∨ u ∈ A.interiors) → w = B.sink →
        ∃ pA pB, q = pA ++ pB ∧ SPPath A u A.sink pA ∧ SPPath B B.source B.sink pB := by
      intro u w q hq hu hw
      induction hq with
      | nil _ =>
        subst hw
        rcases hu with hus | hui
        · exact absurd hus.symm hst
        · exact absurd hui htA
      | @cons u v w e rest he hs ht hrest ih =>
        simp only [arcs, List.mem_append] at he
        rcases he with h1 | h2
        · rcases hA.arc_tgt_mem h1 with hta | hia
          · have hBpath : SPPath B B.source B.sink rest := by
              have hveq : v = B.source := ht.symm.trans (hta.trans hjoin)
              have hb := stayB hrest (Or.inl hveq) hw
              exact hveq ▸ hb
            exact ⟨[e], rest, rfl, SPPath.cons h1 hs hta (SPPath.nil _), hBpath⟩
          · rcases ih (Or.inr (ht ▸ hia)) hw with ⟨pA, pB, heq, hpA, hpB⟩
            exact ⟨e :: pA, pB, by simp [heq], SPPath.cons h1 hs ht hpA, hpB⟩
        · rcases hB.arc_src_mem h2 with hbs | hbi
          · rcases hu with hus | hui
            · exact absurd (hus.symm.trans (hs.symm.trans (hbs.trans hjoin.symm))) hA.source_ne_sink
            · exact absurd (hs.symm.trans (hbs.trans hjoin.symm) ▸ hui) hA.sink_not_mem_interiors
          · rcases hu with hus | hui
            · exact absurd (hus.symm.trans hs.symm ▸ hbi) hsB
            · exact absurd (Finset.disjoint_right.mp hint (hs ▸ hbi) hui) id
    rcases splitAB hp (Or.inl rfl) rfl with ⟨pA, pB, rfl, hpA, hpB⟩
    rw [pathProduct_append, minPathCost]
    exact Nat.mul_le_mul (ihA hpA) (ihB hpB)

/-! ### Operational directed pebbling semantics under arbitrary interleavings -/

/-- Configuration after firing physical arc `e` once from `C`. -/
def fire (e : Arc V) (C : V → ℕ) : V → ℕ :=
  fun v =>
    if v = e.src then C v - e.cost
    else if v = e.tgt then C v + 1
    else C v

/-- One legal directed move along a physical arc of `N`. -/
inductive SPStep (N : SPNet V) : (V → ℕ) → (V → ℕ) → Prop where
  | move {e : Arc V} {C : V → ℕ} (he : e ∈ N.arcs) (hcost : e.cost ≤ C e.src) :
      SPStep N C (fire e C)

/-- Finite reflexive-transitive sequence of legal directed moves on `N`. -/
inductive SPSteps (N : SPNet V) : (V → ℕ) → (V → ℕ) → Prop where
  | refl (C : V → ℕ) : SPSteps N C C
  | step {C D E : V → ℕ} : SPStep N C D → SPSteps N D E → SPSteps N C E

lemma SPSteps.trans {N : SPNet V} {C D E : V → ℕ}
    (h1 : SPSteps N C D) (h2 : SPSteps N D E) : SPSteps N C E := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact SPSteps.step hs (ih h2)

lemma SPSteps.mono_arcs {A B : SPNet V} {C D : V → ℕ}
    (hsub : ∀ e ∈ A.arcs, e ∈ B.arcs) (h : SPSteps A C D) : SPSteps B C D := by
  induction h with
  | refl C => exact SPSteps.refl C
  | step hs _ ih =>
    cases hs with
    | move he hcost => exact SPSteps.step (SPStep.move (hsub _ he) hcost) ih

lemma fire_add_reserve (e : Arc V) (C R : V → ℕ) (hcost : e.cost ≤ C e.src) :
    fire e (fun v => C v + R v) = fun v => fire e C v + R v := by
  funext v
  simp only [fire]
  split_ifs with h1 h2
  · subst h1; omega
  · omega
  · rfl

lemma SPSteps.add_reserve {N : SPNet V} {C D : V → ℕ} (R : V → ℕ)
    (h : SPSteps N C D) : SPSteps N (fun v => C v + R v) (fun v => D v + R v) := by
  induction h with
  | refl _ => exact SPSteps.refl _
  | @step C0 _ _ hs _ ih =>
    cases hs with
    | @move e _ he hcost =>
      have hcost' : e.cost ≤ C0 e.src + R e.src := le_trans hcost (Nat.le_add_right _ _)
      have hstep := SPStep.move (C := fun v => C0 v + R v) he hcost'
      rw [fire_add_reserve e C0 R hcost] at hstep
      exact SPSteps.step hstep ih

lemma SPSteps.monotone {N : SPNet V} {C D C' : V → ℕ}
    (h : SPSteps N C C') (hle : ∀ v, C v ≤ D v) :
    ∃ D', SPSteps N D D' ∧ ∀ v, C' v ≤ D' v := by
  let R : V → ℕ := fun v => D v - C v
  have heq : D = fun v => C v + R v := by
    funext v; have := hle v; simp only [R]; omega
  refine ⟨fun v => C' v + R v, ?_, fun v => Nat.le_add_right _ _⟩
  rw [heq]; exact h.add_reserve R

lemma Valid.steps_preserve_outside {N : SPNet V} (h : N.Valid) {C D : V → ℕ}
    (hsteps : SPSteps N C D) {v : V} (hs : v ≠ N.source) (ht : v ≠ N.sink)
    (hi : v ∉ N.interiors) : D v = C v := by
  induction hsteps with
  | refl _ => rfl
  | step hstep _ ih =>
    cases hstep with
    | @move e _ he _ =>
      rw [ih]
      simp only [fire]
      have hns : v ≠ e.src := fun heq => by
        rw [heq] at hs hi
        rcases h.arc_src_mem he with h1 | h2 <;> [exact hs h1; exact hi h2]
      have hnt : v ≠ e.tgt := fun heq => by
        rw [heq] at ht hi
        rcases h.arc_tgt_mem he with h1 | h2 <;> [exact ht h1; exact hi h2]
      simp [hns, hnt]

lemma SPSteps.congr_init {N : SPNet V} {C1 C2 D1 : V → ℕ}
    (h : N.Valid) (hsteps : SPSteps N C1 D1)
    (hagree : ∀ v, v = N.source ∨ v = N.sink ∨ v ∈ N.interiors → C1 v = C2 v) :
    ∃ D2, SPSteps N C2 D2 ∧
      (∀ v, v = N.source ∨ v = N.sink ∨ v ∈ N.interiors → D1 v = D2 v) := by
  induction hsteps generalizing C2 with
  | refl _ => exact ⟨C2, SPSteps.refl C2, hagree⟩
  | @step C0 _ _ hstep _ ih =>
    cases hstep with
    | @move e _ he hcost =>
      have hcost2 : e.cost ≤ C2 e.src := by
        have hmem : e.src = N.source ∨ e.src = N.sink ∨ e.src ∈ N.interiors := by
          rcases h.arc_src_mem he with hs | hi
          · exact Or.inl hs
          · exact Or.inr (Or.inr hi)
        rw [← hagree e.src hmem]
        exact hcost
      have hagree' : ∀ v, v = N.source ∨ v = N.sink ∨ v ∈ N.interiors → fire e C0 v = fire e C2 v := by
        intro v hv; simp only [fire]
        split_ifs <;> rw [hagree v hv]
      rcases ih hagree' with ⟨D2, hD2, hfin⟩
      exact ⟨D2, SPSteps.step (SPStep.move he hcost2) hD2, hfin⟩

/-- Set both endpoints of `N` while preserving internal initial stock. -/
def setEndpoints (N : SPNet V) (C : V → ℕ) (p tVal : ℕ) : V → ℕ :=
  fun v => if v = N.source then p else if v = N.sink then tVal else C v

lemma setEndpoints_fire_reserve {N : SPNet V} (hN : N.Valid) {e : Arc V} (he : e ∈ N.arcs)
    (C : V → ℕ) (sN : ℕ) (v : V) :
    let ds := if e.src = N.source then e.cost else 0
    let dt := if e.tgt = N.sink then 1 else 0
    setEndpoints N (fire e C) sN 0 v + (if v = N.sink then dt else 0) =
      fire e (setEndpoints N C (sN + ds) 0) v := by
  have hst : N.source ≠ N.sink := hN.source_ne_sink
  have hns : e.src ≠ N.sink := hN.arc_src_ne_sink he
  have hnt : e.tgt ≠ N.source := hN.arc_tgt_ne_source he
  dsimp only
  by_cases hvs : v = N.source
  · subst hvs
    simp only [setEndpoints, ↓reduceIte, ite_eq_right hst, fire, ite_eq_right hnt.symm]
    by_cases hs : N.source = e.src
    · rw [hs]; simp
    · simp [hs, Ne.symm hs]
  · by_cases hvt : v = N.sink
    · subst hvt
      simp only [setEndpoints, ite_eq_right hvs, ↓reduceIte, fire, ite_eq_right hns.symm]
      by_cases ht : N.sink = e.tgt
      · rw [ht]; simp
      · simp [ht, Ne.symm ht]
    · simp only [setEndpoints, ite_eq_right hvs, ite_eq_right hvt, Nat.add_zero, fire]

lemma setEndpoints_fire_source_add {N : SPNet V} (hN : N.Valid) {e : Arc V} (he : e ∈ N.arcs)
    (C : V → ℕ) (hcost : e.cost ≤ C e.src) (k : ℕ) (v : V) :
    let dt := if e.tgt = N.sink then 1 else 0
    setEndpoints N (fire e C) (fire e C N.source + k) 0 v + (if v = N.sink then dt else 0) =
      fire e (setEndpoints N C (C N.source + k) 0) v := by
  have hst : N.source ≠ N.sink := hN.source_ne_sink
  have hns : e.src ≠ N.sink := hN.arc_src_ne_sink he
  have hnt : e.tgt ≠ N.source := hN.arc_tgt_ne_source he
  dsimp only
  by_cases hvs : v = N.source
  · subst hvs
    simp only [setEndpoints, ↓reduceIte, ite_eq_right hst, fire, ite_eq_right hnt.symm]
    by_cases hs : N.source = e.src
    · have hc : e.cost ≤ C N.source := by rwa [hs]
      simp [hs]; omega
    · simp [hs]
  · by_cases hvt : v = N.sink
    · subst hvt
      simp only [setEndpoints, ite_eq_right hvs, ↓reduceIte, fire, ite_eq_right hns.symm]
      by_cases ht : N.sink = e.tgt
      · rw [ht]; simp
      · simp [ht, Ne.symm ht]
    · simp only [setEndpoints, ite_eq_right hvs, ite_eq_right hvt, Nat.add_zero, fire]

/-- Network `N` can deliver `q` new arrivals to `N.sink` from source supply `p`
and fixed internal stock `C`, excluding initial stock at both terminals. -/
def Delivers (N : SPNet V) (C : V → ℕ) (p q : ℕ) : Prop :=
  ∃ C', SPSteps N (setEndpoints N C p 0) C' ∧ q ≤ C' N.sink

/-- Exact uncapped minimum source supply for `q` new sink arrivals on `N`. -/
def demand : SPNet V → (V → ℕ) → ℕ → ℕ
  | edge _ _ _ a, _, q => a * q
  | parallel A B, C, q =>
      (Finset.range (q + 1)).inf' (by simp) (fun i => demand A C i + demand B C (q - i))
  | series A B, C, q =>
      demand A C (demand B C q - C A.sink)

lemma demand_zero (N : SPNet V) (C : V → ℕ) : demand N C 0 = 0 := by
  induction N with
  | edge _ _ _ a => simp [demand]
  | parallel _ _ ihA ihB => simp [demand, ihA, ihB]
  | series _ _ ihA ihB => simp [demand, ihB, ihA]

lemma demand_edge (id : ℕ) (s t : V) (a : ℕ) (C : V → ℕ) (q : ℕ) :
    demand (edge id s t a) C q = a * q := rfl

lemma demand_parallel (A B : SPNet V) (C : V → ℕ) (q : ℕ) :
    demand (parallel A B) C q =
      (Finset.range (q + 1)).inf' (by simp) (fun i => demand A C i + demand B C (q - i)) := rfl

lemma demand_series (A B : SPNet V) (C : V → ℕ) (q : ℕ) :
    demand (series A B) C q = demand A C (demand B C q - C A.sink) := rfl

lemma Delivers.mono_source {N : SPNet V} {C : V → ℕ} {p p' q : ℕ}
    (h : Delivers N C p q) (hp : p ≤ p') : Delivers N C p' q := by
  rcases h with ⟨C', hsteps, hq⟩
  have hle : ∀ v, setEndpoints N C p 0 v ≤ setEndpoints N C p' 0 v := by
    intro v; simp only [setEndpoints]; split_ifs <;> omega
  rcases hsteps.monotone hle with ⟨D', hD', hle'⟩
  exact ⟨D', hD', le_trans hq (hle' N.sink)⟩

lemma Delivers.mono_target {N : SPNet V} {C : V → ℕ} {p q q' : ℕ}
    (h : Delivers N C p q) (hq : q' ≤ q) : Delivers N C p q' := by
  rcases h with ⟨C', hsteps, hle⟩
  exact ⟨C', hsteps, le_trans hq hle⟩

lemma delivers_zero (N : SPNet V) (C : V → ℕ) (p : ℕ) : Delivers N C p 0 :=
  ⟨setEndpoints N C p 0, SPSteps.refl _, Nat.zero_le _⟩

/-! ### Splitting arbitrary interleaved traces -/

lemma parallel_trace_split {A B : SPNet V} (h : (parallel A B).Valid) {C C' : V → ℕ}
    (hsteps : SPSteps (parallel A B) C C') :
    ∃ sA sB tA tB,
      sA + sB ≤ C A.source ∧
      C' A.sink ≤ C A.sink + tA + tB ∧
      Delivers A C sA tA ∧
      Delivers B C sB tB := by
  rcases h with _ | ⟨hA, hB, hsrc, hsink, hint, _⟩
  induction hsteps with
  | refl C =>
    exact ⟨0, 0, 0, 0, Nat.zero_le _, by omega, delivers_zero A C 0, delivers_zero B C 0⟩
  | @step C D C' hstep _ ih =>
    rcases ih with ⟨sA, sB, tA, tB, hsum, hsinkLe, hdA, hdB⟩
    cases hstep with
    | @move e _ he hcost =>
      simp only [arcs, List.mem_append] at he
      have hDsink_eq : fire e C A.sink = C A.sink ∨ (e.tgt = A.sink ∧ fire e C A.sink = C A.sink + 1) := by
        simp only [fire]
        split_ifs with h1 h2
        · rcases he with hA' | hB'
          · exact absurd h1.symm (hA.arc_src_ne_sink hA')
          · rw [hsink] at h1; exact absurd h1.symm (hB.arc_src_ne_sink hB')
        · exact Or.inr ⟨h2.symm, rfl⟩
        · exact Or.inl rfl
      rcases he with heA | heB
      · have hB_int : ∀ v ∈ B.interiors, fire e C v = C v := by
          intro v hv; simp only [fire]
          have hns : v ≠ e.src := by
            intro heq; subst heq
            rcases hA.arc_src_mem heA with h1 | h2
            · exact hB.source_not_mem_interiors (by rwa [← hsrc, ← h1])
            · exact Finset.disjoint_left.mp hint h2 hv
          have hnt : v ≠ e.tgt := by
            intro heq; subst heq
            rcases hA.arc_tgt_mem heA with h1 | h2
            · exact hB.sink_not_mem_interiors (by rwa [← hsink, ← h1])
            · exact Finset.disjoint_left.mp hint h2 hv
          simp [hns, hnt]
        have hdB' : Delivers B C sB tB := by
          rcases hdB with ⟨CB, hCB, htCB⟩
          have hagree : ∀ v, v = B.source ∨ v = B.sink ∨ v ∈ B.interiors →
              setEndpoints B (fire e C) sB 0 v = setEndpoints B C sB 0 v := by
            intro v hv; simp only [setEndpoints]
            split_ifs with h1 h2
            · rfl
            · rfl
            · rcases hv with hs | ht | hi
              · exact absurd hs h1
              · exact absurd ht h2
              · exact hB_int v hi
          rcases hCB.congr_init hB hagree with ⟨CB', hCB', hfin⟩
          exact ⟨CB', hCB', by rw [← hfin B.sink (Or.inr (Or.inl rfl))]; exact htCB⟩
        let ds := if e.src = A.source then e.cost else 0
        let dt := if e.tgt = A.sink then 1 else 0
        have hsum' : (sA + ds) + sB ≤ C A.source := by
          simp only [ds]
          split_ifs with h1
          · have hDs : fire e C A.source = C A.source - e.cost := by simp [fire, h1.symm]
            rw [h1] at hcost; omega
          · have hDs : fire e C A.source = C A.source := by
              simp [fire, Ne.symm h1, Ne.symm (hA.arc_tgt_ne_source heA)]
            omega
        have hsinkLe' : C' A.sink ≤ C A.sink + (tA + dt) + tB := by
          simp only [dt]
          rcases hDsink_eq with hEq | ⟨htEq, hInc⟩
          · split_ifs <;> omega
          · simp [htEq]; omega
        have hdA' : Delivers A C (sA + ds) (tA + dt) := by
          rcases hdA with ⟨CA, hCA, htCA⟩
          let C0 := setEndpoints A C (sA + ds) 0
          have hcost0 : e.cost ≤ C0 e.src := by
            simp only [C0, setEndpoints, ds]
            split_ifs with h1 h2
            · omega
            · exact absurd h2 (hA.arc_src_ne_sink heA)
            · exact hcost
          let C1 := fire e C0
          have hagree : ∀ v, v = A.source ∨ v = A.sink ∨ v ∈ A.interiors →
              setEndpoints A (fire e C) sA 0 v + (if v = A.sink then dt else 0) = C1 v :=
            fun v _ => setEndpoints_fire_reserve hA heA C sA v
          have hCA_lift := hCA.add_reserve (fun v => if v = A.sink then dt else 0)
          rcases hCA_lift.congr_init hA hagree with ⟨CA', hCA', hfin⟩
          refine ⟨CA', SPSteps.step (SPStep.move heA hcost0) hCA', ?_⟩
          have hsk := hfin A.sink (Or.inr (Or.inl rfl))
          simp only [↓reduceIte] at hsk
          omega
        exact ⟨sA + ds, sB, tA + dt, tB, hsum', hsinkLe', hdA', hdB'⟩
      · have hA_int : ∀ v ∈ A.interiors, fire e C v = C v := by
          intro v hv; simp only [fire]
          have hns : v ≠ e.src := by
            intro heq; subst heq
            rcases hB.arc_src_mem heB with h1 | h2
            · exact hA.source_not_mem_interiors (by rwa [hsrc, ← h1])
            · exact Finset.disjoint_right.mp hint h2 hv
          have hnt : v ≠ e.tgt := by
            intro heq; subst heq
            rcases hB.arc_tgt_mem heB with h1 | h2
            · exact hA.sink_not_mem_interiors (by rwa [hsink, ← h1])
            · exact Finset.disjoint_right.mp hint h2 hv
          simp [hns, hnt]
        have hdA' : Delivers A C sA tA := by
          rcases hdA with ⟨CA, hCA, htCA⟩
          have hagree : ∀ v, v = A.source ∨ v = A.sink ∨ v ∈ A.interiors →
              setEndpoints A (fire e C) sA 0 v = setEndpoints A C sA 0 v := by
            intro v hv; simp only [setEndpoints]
            split_ifs with h1 h2
            · rfl
            · rfl
            · rcases hv with hs | ht | hi
              · exact absurd hs h1
              · exact absurd ht h2
              · exact hA_int v hi
          rcases hCA.congr_init hA hagree with ⟨CA', hCA', hfin⟩
          exact ⟨CA', hCA', by rw [← hfin A.sink (Or.inr (Or.inl rfl))]; exact htCA⟩
        let ds := if e.src = B.source then e.cost else 0
        let dt := if e.tgt = B.sink then 1 else 0
        have hsum' : sA + (sB + ds) ≤ C A.source := by
          simp only [ds]
          split_ifs with h1
          · have hDs : fire e C A.source = C A.source - e.cost := by simp [fire, hsrc, h1.symm]
            have hCcost : e.cost ≤ C A.source := by rwa [hsrc, ← h1]
            omega
          · have hDs : fire e C A.source = C A.source := by
              have h1' : A.source ≠ e.src := by rw [hsrc]; exact Ne.symm h1
              have h2' : A.source ≠ e.tgt := by rw [hsrc]; exact Ne.symm (hB.arc_tgt_ne_source heB)
              simp [fire, h1', h2']
            omega
        have hsinkLe' : C' A.sink ≤ C A.sink + tA + (tB + dt) := by
          simp only [dt]
          rcases hDsink_eq with hEq | ⟨htEq, hInc⟩
          · split_ifs <;> omega
          · rw [hsink] at htEq; simp [htEq]; omega
        have hdB' : Delivers B C (sB + ds) (tB + dt) := by
          rcases hdB with ⟨CB, hCB, htCB⟩
          let C0 := setEndpoints B C (sB + ds) 0
          have hcost0 : e.cost ≤ C0 e.src := by
            simp only [C0, setEndpoints, ds]
            split_ifs with h1 h2
            · omega
            · exact absurd h2 (hB.arc_src_ne_sink heB)
            · exact hcost
          let C1 := fire e C0
          have hagree : ∀ v, v = B.source ∨ v = B.sink ∨ v ∈ B.interiors →
              setEndpoints B (fire e C) sB 0 v + (if v = B.sink then dt else 0) = C1 v :=
            fun v _ => setEndpoints_fire_reserve hB heB C sB v
          have hCB_lift := hCB.add_reserve (fun v => if v = B.sink then dt else 0)
          rcases hCB_lift.congr_init hB hagree with ⟨CB', hCB', hfin⟩
          refine ⟨CB', SPSteps.step (SPStep.move heB hcost0) hCB', ?_⟩
          have hsk := hfin B.sink (Or.inr (Or.inl rfl))
          simp only [↓reduceIte] at hsk
          omega
        exact ⟨sA, sB + ds, tA, tB + dt, hsum', hsinkLe', hdA', hdB'⟩

lemma series_trace_split {A B : SPNet V} (h : (series A B).Valid) {C C' : V → ℕ}
    (hsteps : SPSteps (series A B) C C') :
    ∃ k, Delivers A C (C A.source) k ∧ Delivers B C (C A.sink + k) (C' B.sink - C B.sink) := by
  rcases h with _ | _ | ⟨hA, hB, hjoin, hst, hsB, htA, hint, _⟩
  induction hsteps with
  | refl C =>
    exact ⟨0, delivers_zero A C _, by simpa using delivers_zero B C (C A.sink)⟩
  | @step C D C' hstep _ ih =>
    rcases ih with ⟨k, hdA, hdB⟩
    cases hstep with
    | @move e _ he hcost =>
      simp only [arcs, List.mem_append] at he
      rcases he with heA | heB
      · have hB_int : ∀ v ∈ B.interiors, fire e C v = C v := by
          intro v hv; simp only [fire]
          have hns : v ≠ e.src := by
            intro heq; subst heq
            rcases hA.arc_src_mem heA with h1 | h2
            · exact hsB (h1 ▸ hv)
            · exact Finset.disjoint_left.mp hint h2 hv
          have hnt : v ≠ e.tgt := by
            intro heq; subst heq
            rcases hA.arc_tgt_mem heA with h1 | h2
            · exact hB.source_not_mem_interiors (by rwa [← hjoin, ← h1])
            · exact Finset.disjoint_left.mp hint h2 hv
          simp [hns, hnt]
        have hBsink_eq : fire e C B.sink = C B.sink := by
          simp only [fire]
          have hns : B.sink ≠ e.src := fun heq => by
            rcases hA.arc_src_mem heA with h1 | h2
            · exact hst (h1.symm.trans heq.symm)
            · exact htA (heq ▸ h2)
          have hnt : B.sink ≠ e.tgt := fun heq => by
            rcases hA.arc_tgt_mem heA with h1 | h2
            · exact hB.source_ne_sink (hjoin.symm.trans (h1.symm.trans heq.symm))
            · exact htA (heq ▸ h2)
          simp [hns, hnt]
        let dk := if e.tgt = A.sink then 1 else 0
        have hjoin_sum : fire e C A.sink + k = C A.sink + (k + dk) := by
          by_cases ht : A.sink = e.tgt
          · simp [dk, fire, ht, (hA.arc_src_ne_tgt heA).symm]; omega
          · simp [dk, fire, ht, Ne.symm ht, (hA.arc_src_ne_sink heA).symm]
        have hdB' : Delivers B C (C A.sink + (k + dk)) (C' B.sink - C B.sink) := by
          rcases hdB with ⟨CB, hCB, htCB⟩
          have hagree : ∀ v, v = B.source ∨ v = B.sink ∨ v ∈ B.interiors →
              setEndpoints B (fire e C) (fire e C A.sink + k) 0 v =
              setEndpoints B C (C A.sink + (k + dk)) 0 v := by
            intro v hv; simp only [setEndpoints]
            split_ifs with h1 h2
            · exact hjoin_sum
            · rfl
            · rcases hv with hs | ht | hi
              · exact absurd hs h1
              · exact absurd ht h2
              · exact hB_int v hi
          rcases hCB.congr_init hB hagree with ⟨CB', hCB', hfin⟩
          refine ⟨CB', hCB', ?_⟩
          rw [← hfin B.sink (Or.inr (Or.inl rfl)), ← hBsink_eq]
          exact htCB
        have hdA' : Delivers A C (C A.source) (k + dk) := by
          rcases hdA with ⟨CA, hCA, htCA⟩
          let C0 := setEndpoints A C (C A.source) 0
          have hcost0 : e.cost ≤ C0 e.src := by
            simp only [C0, setEndpoints]
            split_ifs with h1 h2
            · rwa [h1] at hcost
            · exact absurd h2 (hA.arc_src_ne_sink heA)
            · exact hcost
          let C1 := fire e C0
          have hagree : ∀ v, v = A.source ∨ v = A.sink ∨ v ∈ A.interiors →
              setEndpoints A (fire e C) (fire e C A.source) 0 v + (if v = A.sink then dk else 0) = C1 v := by
            intro v _
            have h := setEndpoints_fire_source_add hA heA C hcost 0 v
            simpa [C1, C0, dk] using h
          have hCA_lift := hCA.add_reserve (fun v => if v = A.sink then dk else 0)
          rcases hCA_lift.congr_init hA hagree with ⟨CA', hCA', hfin⟩
          refine ⟨CA', SPSteps.step (SPStep.move heA hcost0) hCA', ?_⟩
          have hsk := hfin A.sink (Or.inr (Or.inl rfl))
          simp only [↓reduceIte] at hsk
          omega
        exact ⟨k + dk, hdA', hdB'⟩
      · have hA_int : ∀ v ∈ A.interiors, fire e C v = C v := by
          intro v hv; simp only [fire]
          have hns : v ≠ e.src := by
            intro heq; subst heq
            rcases hB.arc_src_mem heB with h1 | h2
            · exact hA.sink_not_mem_interiors (by rwa [hjoin, ← h1])
            · exact Finset.disjoint_right.mp hint h2 hv
          have hnt : v ≠ e.tgt := by
            intro heq; subst heq
            rcases hB.arc_tgt_mem heB with h1 | h2
            · exact htA (h1 ▸ hv)
            · exact Finset.disjoint_right.mp hint h2 hv
          simp [hns, hnt]
        have hAsource_eq : fire e C A.source = C A.source := by
          simp only [fire]
          have hns : A.source ≠ e.src := fun heq => by
            rcases hB.arc_src_mem heB with h1 | h2
            · exact hA.source_ne_sink (heq.trans (h1.trans hjoin.symm))
            · exact hsB (heq ▸ h2)
          have hnt : A.source ≠ e.tgt := fun heq => by
            rcases hB.arc_tgt_mem heB with h1 | h2
            · exact hst (heq.trans h1)
            · exact hsB (heq ▸ h2)
          simp [hns, hnt]
        have hdA' : Delivers A C (C A.source) k := by
          rcases hdA with ⟨CA, hCA, htCA⟩
          have hagree : ∀ v, v = A.source ∨ v = A.sink ∨ v ∈ A.interiors →
              setEndpoints A (fire e C) (fire e C A.source) 0 v = setEndpoints A C (C A.source) 0 v := by
            intro v hv; simp only [setEndpoints]
            split_ifs with h1 h2
            · exact hAsource_eq
            · rfl
            · rcases hv with hs | ht | hi
              · exact absurd hs h1
              · exact absurd ht h2
              · exact hA_int v hi
          rcases hCA.congr_init hA hagree with ⟨CA', hCA', hfin⟩
          exact ⟨CA', hCA', by rw [← hfin A.sink (Or.inr (Or.inl rfl))]; exact htCA⟩
        let dt := if e.tgt = B.sink then 1 else 0
        have hsink_eq : fire e C B.sink = C B.sink + dt := by
          by_cases ht : B.sink = e.tgt
          · simp [dt, fire, ht, (hB.arc_src_ne_tgt heB).symm]
          · simp [dt, fire, ht, Ne.symm ht, (hB.arc_src_ne_sink heB).symm]
        have hdB' : Delivers B C (C A.sink + k) (C' B.sink - C B.sink) := by
          rcases hdB with ⟨CB, hCB, htCB⟩
          let C0 := setEndpoints B C (C A.sink + k) 0
          have hcost0 : e.cost ≤ C0 e.src := by
            simp only [C0, setEndpoints]
            split_ifs with h1 h2
            · rw [h1, ← hjoin] at hcost; omega
            · exact absurd h2 (hB.arc_src_ne_sink heB)
            · exact hcost
          let C1 := fire e C0
          have hagree : ∀ v, v = B.source ∨ v = B.sink ∨ v ∈ B.interiors →
              setEndpoints B (fire e C) (fire e C A.sink + k) 0 v + (if v = B.sink then dt else 0) = C1 v := by
            intro v _
            have h := setEndpoints_fire_source_add hB heB C hcost k v
            rw [← hjoin] at h
            exact h
          have hCB_lift := hCB.add_reserve (fun v => if v = B.sink then dt else 0)
          rcases hCB_lift.congr_init hB hagree with ⟨CB', hCB', hfin⟩
          refine ⟨CB', SPSteps.step (SPStep.move heB hcost0) hCB', ?_⟩
          have hsk := hfin B.sink (Or.inr (Or.inl rfl))
          simp only [↓reduceIte] at hsk
          omega
        exact ⟨k, hdA', hdB'⟩

/-! ### Exact composition theorem (attainability and necessity) -/

theorem delivers_iff_demand_le {N : SPNet V} (h : N.Valid) (C : V → ℕ) (p q : ℕ) :
    Delivers N C p q ↔ demand N C q ≤ p := by
  induction h generalizing p q with
  | @edge id s t a ha hst =>
    rw [demand_edge]
    constructor
    · rintro ⟨C', hsteps, hq⟩
      have inv : ∀ {X Y : V → ℕ}, SPSteps (edge id s t a) X Y →
          a * (Y t - X t) ≤ X s - Y s ∧ X t ≤ Y t ∧ Y s ≤ X s := by
        intro X Y hs
        induction hs with
        | refl _ => simp
        | @step X Z Y hst1 _ ih =>
          cases hst1 with
          | @move e _ he hcost =>
            simp only [arcs, List.mem_singleton] at he
            subst he
            have hZs : fire ⟨id, s, t, a⟩ X s = X s - a := by simp [fire]
            have hZt : fire ⟨id, s, t, a⟩ X t = X t + 1 := by simp [fire, Ne.symm hst]
            rw [hZs, hZt] at ih
            rcases ih with ⟨h1, h2, h3⟩
            refine ⟨?_, by omega, by omega⟩
            have hc : a ≤ X s := hcost
            have : a * (Y t - X t) = a * (Y t - (X t + 1)) + a := by
              rw [show Y t - X t = (Y t - (X t + 1)) + 1 by omega, Nat.mul_add, Nat.mul_one]
            omega
      rcases inv hsteps with ⟨h1, _, _⟩
      have hs0 : setEndpoints (edge id s t a) C p 0 s = p := by simp [setEndpoints, source]
      have ht0 : setEndpoints (edge id s t a) C p 0 t = 0 := by simp [setEndpoints, source, sink, Ne.symm hst]
      have hq' : q ≤ C' t := by simpa [sink] using hq
      rw [hs0, ht0] at h1
      have hmul : a * q ≤ a * (C' t - 0) := Nat.mul_le_mul_left a (by omega)
      have h1' : a * (C' t - 0) ≤ p - C' s := h1
      exact le_trans hmul (le_trans h1' (Nat.sub_le _ _))
    · intro hle
      have run : ∀ (k : ℕ) (X : V → ℕ), a * k ≤ X s →
          ∃ Y, SPSteps (edge id s t a) X Y ∧ X t + k ≤ Y t := by
        intro k; induction k with
        | zero => intro X _; exact ⟨X, SPSteps.refl X, by omega⟩
        | succ k ih =>
          intro X hX
          have hcost : a ≤ X s := by
            have : a * 1 ≤ a * (k + 1) := Nat.mul_le_mul_left a (by omega)
            omega
          let e : Arc V := ⟨id, s, t, a⟩
          have hstep : SPStep (edge id s t a) X (fire e X) :=
            SPStep.move (e := e) (by simp [arcs, e]) hcost
          have hnext : a * k ≤ fire e X s := by
            simp [fire, e]; rw [Nat.mul_succ] at hX; omega
          rcases ih (fire e X) hnext with ⟨Y, hY, hYt⟩
          have hft : fire e X t = X t + 1 := by simp [fire, e, Ne.symm hst]
          exact ⟨Y, SPSteps.step hstep hY, by omega⟩
      rcases run q (setEndpoints (edge id s t a) C p 0) (by simpa [setEndpoints, source] using hle) with
        ⟨Y, hY, hYt⟩
      exact ⟨Y, hY, by simpa [setEndpoints, source, sink, Ne.symm hst] using hYt⟩
  | @parallel A B hA hB hsrc hsink hint harc ihA ihB =>
    rw [demand_parallel]
    constructor
    · rintro ⟨C', hsteps, hq⟩
      have hpar : (parallel A B).Valid := SPNet.Valid.parallel hA hB hsrc hsink hint harc
      rcases parallel_trace_split hpar hsteps with ⟨sA, sB, tA, tB, hsum, hsinkLe, hdA, hdB⟩
      have hsrc0 : setEndpoints (parallel A B) C p 0 A.source = p := by
        simp [setEndpoints, source]
      have hsink0 : setEndpoints (parallel A B) C p 0 A.sink = 0 := by
        simp [setEndpoints, sink, source, hA.source_ne_sink.symm]
      rw [hsrc0] at hsum
      rw [hsink0] at hsinkLe
      have hagreeA : ∀ v, v = A.source ∨ v = A.sink ∨ v ∈ A.interiors →
          setEndpoints A (setEndpoints (parallel A B) C p 0) sA 0 v = setEndpoints A C sA 0 v := by
        intro v _; simp only [setEndpoints, source, sink]
        by_cases hvs : v = A.source
        · simp [hvs]
        · by_cases hvt : v = A.sink <;> simp [hvs, hvt]
      have hagreeB : ∀ v, v = B.source ∨ v = B.sink ∨ v ∈ B.interiors →
          setEndpoints B (setEndpoints (parallel A B) C p 0) sB 0 v = setEndpoints B C sB 0 v := by
        intro v _; simp only [setEndpoints, source, sink, hsrc, hsink]
        by_cases hvs : v = B.source
        · simp [hvs]
        · by_cases hvt : v = B.sink <;> simp [hvs, hvt]
      have hdA' : Delivers A C sA tA := by
        rcases hdA with ⟨CA, hCA, htCA⟩
        rcases hCA.congr_init hA hagreeA with ⟨CA', hCA', hfin⟩
        exact ⟨CA', hCA', by rw [← hfin A.sink (Or.inr (Or.inl rfl))]; exact htCA⟩
      have hdB' : Delivers B C sB tB := by
        rcases hdB with ⟨CB, hCB, htCB⟩
        rcases hCB.congr_init hB hagreeB with ⟨CB', hCB', hfin⟩
        exact ⟨CB', hCB', by rw [← hfin B.sink (Or.inr (Or.inl rfl))]; exact htCB⟩
      have hq' : q ≤ C' A.sink := by simpa [sink] using hq
      let i := min tA q
      have hi : i ∈ Finset.range (q + 1) := by simp [i]
      have hA_le : demand A C i ≤ sA := (ihA sA i).mp (hdA'.mono_target (min_le_left _ _))
      have hB_le : demand B C (q - i) ≤ sB := (ihB sB (q - i)).mp (hdB'.mono_target (by omega))
      exact le_trans (Finset.inf'_le _ hi) (by omega)
    · intro hle
      obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' (by simp : (Finset.range (q + 1)).Nonempty)
        (fun i => demand A C i + demand B C (q - i))
      rw [heq] at hle
      let pA := demand A C i
      let pB := demand B C (q - i)
      rcases (ihA pA i).mpr le_rfl with ⟨CA, hCA, htCA⟩
      rcases (ihB pB (q - i)).mpr le_rfl with ⟨CB, hCB, htCB⟩
      have hA_lifted := hCA.add_reserve (fun v => if v = A.source then pB else 0)
      have hA_init : ∀ v, v = A.source ∨ v = A.sink ∨ v ∈ A.interiors →
          setEndpoints A C pA 0 v + (if v = A.source then pB else 0) =
          setEndpoints (parallel A B) C (pA + pB) 0 v := by
        intro v _; simp only [setEndpoints, source, sink]
        by_cases hvs : v = A.source
        · simp [hvs]
        · by_cases hvt : v = A.sink
          · simp [hvt, hA.source_ne_sink.symm]
          · simp [hvs, hvt]
      rcases hA_lifted.congr_init hA hA_init with ⟨M, hM, hMfin⟩
      have hM_to_par : SPSteps (parallel A B) (setEndpoints (parallel A B) C (pA + pB) 0) M :=
        hM.mono_arcs (fun e he => by simp [arcs, he])
      have hM_src : pB ≤ M B.source := by
        rw [← hsrc, ← hMfin A.source (Or.inl rfl)]; simp [setEndpoints]
      have hM_sink : i ≤ M B.sink := by
        rw [← hsink, ← hMfin A.sink (Or.inr (Or.inl rfl))]
        simp only [ite_eq_right hA.source_ne_sink.symm, ↓reduceIte]; omega
      have hM_Bint : ∀ v ∈ B.interiors, M v = C v := by
        intro v hv
        rw [hA.steps_preserve_outside hM]
        · simp [setEndpoints, source, sink,
            show v ≠ A.source by rw [hsrc]; exact fun heq => hB.source_not_mem_interiors (heq ▸ hv),
            show v ≠ A.sink by rw [hsink]; exact fun heq => hB.sink_not_mem_interiors (heq ▸ hv)]
        · rw [hsrc]; exact fun heq => hB.source_not_mem_interiors (heq ▸ hv)
        · rw [hsink]; exact fun heq => hB.sink_not_mem_interiors (heq ▸ hv)
        · exact Finset.disjoint_right.mp hint hv
      let R : V → ℕ := fun v => M v - setEndpoints B C pB 0 v
      have hB_lifted := hCB.add_reserve R
      have hB_init : ∀ v, v = B.source ∨ v = B.sink ∨ v ∈ B.interiors →
          setEndpoints B C pB 0 v + R v = M v := by
        intro v hv; simp only [R, setEndpoints]
        split_ifs with h1 h2
        · rw [h1]; omega
        · omega
        · rcases hv with hs | ht | hi'
          · exact absurd hs h1
          · exact absurd ht h2
          · rw [hM_Bint v hi']; omega
      rcases hB_lifted.congr_init hB hB_init with ⟨F, hF, hFfin⟩
      have hF_sink : q ≤ F (parallel A B).sink := by
        simp only [sink]
        have hfsk := hFfin B.sink (Or.inr (Or.inl rfl))
        have hRsink : R B.sink = M B.sink := by
          simp [R, setEndpoints, hB.source_ne_sink.symm]
        rw [← hsink] at hfsk hRsink hM_sink htCB
        have hqi : i + (q - i) = q := by
          have := Finset.mem_range.mp hi; omega
        omega
      exact Delivers.mono_source ⟨F, hM_to_par.trans (hF.mono_arcs (fun e he => by simp [arcs, he])), hF_sink⟩ hle
  | @series A B hA hB hjoin hst hsB htA hint harc ihA ihB =>
    rw [demand_series]
    constructor
    · rintro ⟨C', hsteps, hq⟩
      have hser : (series A B).Valid := SPNet.Valid.series hA hB hjoin hst hsB htA hint harc
      rcases series_trace_split hser hsteps with ⟨k, hdA, hdB⟩
      have hsrc0 : setEndpoints (series A B) C p 0 A.source = p := by
        simp [setEndpoints, source]
      have hjoin0 : setEndpoints (series A B) C p 0 A.sink = C A.sink := by
        simp [setEndpoints, source, sink, hA.source_ne_sink.symm,
          show A.sink ≠ B.sink by rw [hjoin]; exact hB.source_ne_sink]
      have hsink0 : setEndpoints (series A B) C p 0 B.sink = 0 := by
        simp [setEndpoints, source, sink, hst.symm]
      rw [hsrc0] at hdA
      rw [hjoin0, hsink0] at hdB
      have hagreeA : ∀ v, v = A.source ∨ v = A.sink ∨ v ∈ A.interiors →
          setEndpoints A (setEndpoints (series A B) C p 0) p 0 v = setEndpoints A C p 0 v := by
        intro v hv; simp only [setEndpoints, source, sink]
        by_cases hvs : v = A.source
        · simp [hvs]
        · by_cases hvt : v = A.sink
          · simp [hvs, hvt]
          · have hvb : v ≠ B.sink := fun heq => htA (by
              rcases hv with hs | ht | hi
              · exact absurd hs hvs
              · exact absurd ht hvt
              · exact heq ▸ hi)
            simp [hvs, hvt, hvb]
      have hagreeB : ∀ v, v = B.source ∨ v = B.sink ∨ v ∈ A.interiors ∨ v ∈ B.interiors → True := by
        intro _ _; trivial
      have hagreeB' : ∀ v, v = B.source ∨ v = B.sink ∨ v ∈ B.interiors →
          setEndpoints B (setEndpoints (series A B) C p 0) (C A.sink + k) 0 v =
          setEndpoints B C (C A.sink + k) 0 v := by
        intro v hv; simp only [setEndpoints, source, sink]
        by_cases hvs : v = B.source
        · simp [hvs]
        · by_cases hvt : v = B.sink
          · simp [hvs, hvt]
          · have hva : v ≠ A.source := fun heq => hsB (by
              rcases hv with hs | ht | hi
              · exact absurd hs hvs
              · exact absurd ht hvt
              · exact heq ▸ hi)
            simp [hvs, hvt, hva]
      have hdA' : Delivers A C p k := by
        rcases hdA with ⟨CA, hCA, htCA⟩
        rcases hCA.congr_init hA hagreeA with ⟨CA', hCA', hfin⟩
        exact ⟨CA', hCA', by rw [← hfin A.sink (Or.inr (Or.inl rfl))]; exact htCA⟩
      have hdB' : Delivers B C (C A.sink + k) q := by
        rcases hdB with ⟨CB, hCB, htCB⟩
        rcases hCB.congr_init hB hagreeB' with ⟨CB', hCB', hfin⟩
        exact ⟨CB', hCB', by rw [← hfin B.sink (Or.inr (Or.inl rfl))]; exact le_trans (by simpa [sink] using hq) htCB⟩
      have hB_le : demand B C q ≤ C A.sink + k := (ihB (C A.sink + k) q).mp hdB'
      exact (ihA p (demand B C q - C A.sink)).mp (hdA'.mono_target (by omega))
    · intro hle
      let r := demand B C q - C A.sink
      rcases (ihA p r).mpr hle with ⟨CA, hCA, htCA⟩
      rcases (ihB (C A.sink + r) q).mpr (by simp only [r]; omega) with ⟨CB, hCB, htCB⟩
      have hA_lifted := hCA.add_reserve (fun v => if v = A.sink then C A.sink else 0)
      have hA_init : ∀ v, v = A.source ∨ v = A.sink ∨ v ∈ A.interiors →
          setEndpoints A C p 0 v + (if v = A.sink then C A.sink else 0) =
          setEndpoints (series A B) C p 0 v := by
        intro v hv; simp only [setEndpoints, source, sink]
        have h1ne : A.sink ≠ B.sink := by rw [hjoin]; exact hB.source_ne_sink
        by_cases hvs : v = A.source
        · subst hvs; simp [hA.source_ne_sink, hst]
        · by_cases hvt : v = A.sink
          · subst hvt; simp [hvs, h1ne]
          · by_cases hvb : v = B.sink
            · subst hvb
              rcases hv with hs | ht | hi
              · exact absurd hs hvs
              · exact absurd ht hvt
              · exact absurd hi htA
            · simp [hvs, hvt, hvb]
      rcases hA_lifted.congr_init hA hA_init with ⟨M, hM, hMfin⟩
      have hM_to_ser : SPSteps (series A B) (setEndpoints (series A B) C p 0) M :=
        hM.mono_arcs (fun e he => by simp [arcs, he])
      have hM_join : C A.sink + r ≤ M B.source := by
        rw [← hjoin, ← hMfin A.sink (Or.inr (Or.inl rfl))]
        simp only [setEndpoints, ite_eq_right hA.source_ne_sink.symm, ↓reduceIte]
        omega
      have hM_Bint : ∀ v ∈ B.interiors, M v = C v := by
        intro v hv
        rw [hA.steps_preserve_outside hM]
        · simp [setEndpoints, source, sink,
            show v ≠ A.source from fun heq => hsB (heq ▸ hv),
            show v ≠ B.sink from fun heq => hB.sink_not_mem_interiors (heq ▸ hv)]
        · exact fun heq => hsB (heq ▸ hv)
        · exact fun heq => hB.source_not_mem_interiors (by rwa [← hjoin, ← heq])
        · exact Finset.disjoint_right.mp hint hv
      let R : V → ℕ := fun v => M v - setEndpoints B C (C A.sink + r) 0 v
      have hB_lifted := hCB.add_reserve R
      have hB_init : ∀ v, v = B.source ∨ v = B.sink ∨ v ∈ B.interiors →
          setEndpoints B C (C A.sink + r) 0 v + R v = M v := by
        intro v hv; simp only [R, setEndpoints]
        split_ifs with h1 h2
        · rw [h1]; omega
        · omega
        · rcases hv with hs | ht | hi
          · exact absurd hs h1
          · exact absurd ht h2
          · rw [hM_Bint v hi]; omega
      rcases hB_lifted.congr_init hB hB_init with ⟨F, hF, hFfin⟩
      exact ⟨F, hM_to_ser.trans (hF.mono_arcs (fun e he => by simp [arcs, he])), by
        simp only [sink]; rw [← hFfin B.sink (Or.inr (Or.inl rfl))]; omega⟩

end SPNet

end PaperD3
