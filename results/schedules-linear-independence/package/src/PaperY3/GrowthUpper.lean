import PaperY3.JumpOperators
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Polynomial Growth Upper Bounds, Edgeless Case, and Path/Padding Helpers

Supports `PaperY3.PolynomialGrowth` (Theorem 15):
- `nonisoSet`, `nonisoCard`, `interfacesOfLength`, `growthCount`.
- Edgeless case (`a_0 = 1`, `a_ℓ = 0` for `ℓ ≥ 1`, `dim_K 𝒜_M = 1`).
- Upper bounds `growthCount_le_poly` and `finrank_schedAlgebra_le_poly`.
- Injective alternating-edge padding (`altPad_residual_le_one`, `altPad_padding_injective`).
- Simple path delivery word (`pathDeliver_exec`) and shortest-walk distance (`sdist`).
-/

set_option linter.unusedSectionVars false

namespace PaperY3

universe u v
variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ### Nonisolated vertices and finite interface counts -/

/-- The finite set of nonisolated vertices of `G`. -/
def nonisoSet (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun w => ∃ z, G.Adj w z

/-- Number of nonisolated vertices of `G`. -/
def nonisoCard (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (nonisoSet G).card

theorem mem_nonisoSet_iff (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) :
    w ∈ nonisoSet G ↔ ∃ z, G.Adj w z := by
  simp [nonisoSet]

theorem nonisoCard_ge_two_of_has_edge (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (hadj : G.Adj a b) : 2 ≤ nonisoCard G := by
  have ha : a ∈ nonisoSet G := (mem_nonisoSet_iff G a).mpr ⟨b, hadj⟩
  have hb : b ∈ nonisoSet G := (mem_nonisoSet_iff G b).mpr ⟨a, hadj.symm⟩
  have hsub : ({a, b} : Finset V) ⊆ nonisoSet G := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard : ({a, b} : Finset V).card = 2 := Finset.card_pair (G.ne_of_adj hadj)
  exact hcard ▸ Finset.card_le_card hsub

/-- Finite type of directed edges of `G`. -/
abbrev DirEdge (G : SimpleGraph V) := { e : V × V // G.Adj e.1 e.2 }

/-- The finite set of all schedule interfaces realizable by edge-valid words of exact length `ℓ`. -/
noncomputable def interfacesOfLength (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : ℕ) :
    Finset (ScheduleInterface V) :=
  (Finset.univ : Finset (Fin ℓ → DirEdge G)).image
    (fun f => scheduleInterface (List.ofFn fun i => (f i).1))

/-- Exact count `a_ℓ = |interfacesOfLength G ℓ|`. -/
noncomputable def growthCount (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : ℕ) : ℕ :=
  (interfacesOfLength G ℓ).card

theorem mem_interfacesOfLength_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : ℕ) (I : ScheduleInterface V) :
    I ∈ interfacesOfLength G ℓ ↔
      ∃ P : List (V × V), P.length = ℓ ∧ AcceptedEdges G P ∧ scheduleInterface P = I := by
  classical
  constructor
  · intro hI
    obtain ⟨f, _, hf⟩ := Finset.mem_image.mp hI
    refine ⟨List.ofFn fun i => (f i).1, List.length_ofFn, ?_, hf⟩
    intro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    exact (f i).2
  · rintro ⟨P, hlen, hedges, rfl⟩
    let f : Fin ℓ → DirEdge G := fun i =>
      ⟨P.get ⟨i.val, by omega⟩, hedges _ (List.get_mem _ _)⟩
    refine Finset.mem_image.mpr ⟨f, Finset.mem_univ f, ?_⟩
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp [f]

theorem interfacesOfLength_valid (G : SimpleGraph V) [DecidableRel G.Adj]
    {ℓ : ℕ} {I : ScheduleInterface V} (hI : I ∈ interfacesOfLength G ℓ) :
    ValidInterface I := by
  obtain ⟨P, _, hedges, rfl⟩ := (mem_interfacesOfLength_iff G ℓ I).mp hI
  exact scheduleInterface_valid G P hedges

theorem interfacesOfLength_sum_net (G : SimpleGraph V) [DecidableRel G.Adj]
    {ℓ : ℕ} {I : ScheduleInterface V} (hI : I ∈ interfacesOfLength G ℓ) :
    ∑ w : V, I.net w = -(ℓ : ℤ) := by
  obtain ⟨P, hlen, hedges, rfl⟩ := (mem_interfacesOfLength_iff G ℓ I).mp hI
  change ∑ w : V, scheduleDelta P w = -(ℓ : ℤ)
  rw [sum_scheduleDelta hedges, hlen]

theorem interfacesOfLength_disjoint (G : SimpleGraph V) [DecidableRel G.Adj]
    {ℓ₁ ℓ₂ : ℕ} (hne : ℓ₁ ≠ ℓ₂) :
    Disjoint (interfacesOfLength G ℓ₁) (interfacesOfLength G ℓ₂) := by
  rw [Finset.disjoint_left]
  intro I h1 h2
  have s1 := interfacesOfLength_sum_net G h1
  have s2 := interfacesOfLength_sum_net G h2
  omega

theorem interfacesOfLength_demand_zero_of_isolated (G : SimpleGraph V) [DecidableRel G.Adj]
    {ℓ : ℕ} {I : ScheduleInterface V} (hI : I ∈ interfacesOfLength G ℓ)
    {w : V} (hw : w ∉ nonisoSet G) : I.demand w = 0 := by
  obtain ⟨P, _, hedges, rfl⟩ := (mem_interfacesOfLength_iff G ℓ I).mp hI
  apply prefixNeed_eq_zero_of_unused
  intro e he
  have hadj := hedges e he
  constructor
  · intro heq; apply hw; exact (mem_nonisoSet_iff G w).mpr ⟨e.2, heq ▸ hadj⟩
  · intro heq; apply hw; exact (mem_nonisoSet_iff G w).mpr ⟨e.1, heq ▸ hadj.symm⟩

theorem interfacesOfLength_net_zero_of_isolated (G : SimpleGraph V) [DecidableRel G.Adj]
    {ℓ : ℕ} {I : ScheduleInterface V} (hI : I ∈ interfacesOfLength G ℓ)
    {w : V} (hw : w ∉ nonisoSet G) : I.net w = 0 := by
  obtain ⟨P, _, hedges, rfl⟩ := (mem_interfacesOfLength_iff G ℓ I).mp hI
  apply scheduleDelta_eq_zero_of_unused
  intro e he
  have hadj := hedges e he
  constructor
  · intro heq; apply hw; exact (mem_nonisoSet_iff G w).mpr ⟨e.2, heq ▸ hadj⟩
  · intro heq; apply hw; exact (mem_nonisoSet_iff G w).mpr ⟨e.1, heq ▸ hadj.symm⟩

/-! ### Edgeless Case -/

theorem edgeless_growthCount_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    growthCount G 0 = 1 := by
  have heq : interfacesOfLength G 0 = {⟨zeroConfig, fun _ => 0⟩} := by
    ext I
    simp only [mem_interfacesOfLength_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨P, hlen, _, rfl⟩
      have hP : P = [] := List.eq_nil_of_length_eq_zero hlen
      rw [hP, scheduleInterface_nil]
    · rintro rfl
      exact ⟨[], rfl, acceptedEdges_nil G, scheduleInterface_nil⟩
  rw [growthCount, heq, Finset.card_singleton]

theorem edgeless_growthCount_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ a b, ¬ G.Adj a b) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : growthCount G ℓ = 0 := by
  have heq : interfacesOfLength G ℓ = ∅ := by
    ext I
    simp only [mem_interfacesOfLength_iff, Finset.notMem_empty, iff_false]
    rintro ⟨P, hlen, hedges, _⟩
    cases P with
    | nil => simp at hlen; omega
    | cons e _ => exact h e.1 e.2 (hedges e (by simp))
  rw [growthCount, heq, Finset.card_empty]

theorem edgeless_finrank_schedAlgebra (K : Type v) [Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : ∀ a b, ¬ G.Adj a b) (M : ℕ) :
    Module.finrank K (schedAlgebra K G M) = 1 := by
  let idOp : OccSpace K V M →ₗ[K] OccSpace K V M := LinearMap.id
  have hmem_id : idOp ∈ schedAlgebra K G M := (schedAlgebra K G M).one_mem
  have hspan : (schedAlgebra K G M).toSubmodule = Submodule.span K {idOp} := by
    rw [schedAlgebra_eq_span_schedules]
    congr 1
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨P, hedges, rfl⟩
      cases P with
      | nil => rfl
      | cons e _ => exact False.elim (h e.1 e.2 (hedges e (by simp)))
    · rintro rfl
      exact ⟨[], acceptedEdges_nil G, rfl⟩
  have h1ne : idOp ≠ 0 := by
    intro hz
    have hev : idOp (basisVec K (zeroBounded (V := V) M)) = 0 := by rw [hz]; rfl
    exact basisVec_zero_ne_zero K M hev
  let e : K ≃ₗ[K] Submodule.span K {idOp} :=
    LinearEquiv.ofBijective
      { toFun := fun r => ⟨r • idOp, Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton _))⟩
        map_add' := fun a b => Subtype.ext (add_smul a b idOp)
        map_smul' := fun a b => Subtype.ext (mul_smul a b idOp) }
      ⟨by
        intro a b hab
        have heq_smul : a • idOp = b • idOp := congrArg Subtype.val hab
        have h0 := congrFun (congrArg (fun T : OccSpace K V M →ₗ[K] OccSpace K V M =>
          T (basisVec K (zeroBounded (V := V) M))) heq_smul) (zeroBounded (V := V) M)
        simpa [idOp, basisVec_self] using h0,
       by
        rintro ⟨x, hx⟩
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
        exact ⟨r, rfl⟩⟩
  calc
    Module.finrank K (schedAlgebra K G M)
        = Module.finrank K (schedAlgebra K G M).toSubmodule := rfl
    _ = Module.finrank K (Submodule.span K {idOp}) := by rw [hspan]
    _ = Module.finrank K K := (e.finrank_eq).symm
    _ = 1 := Module.finrank_self K

/-! ### Upper Bounds on `a_ℓ` and `dim_K 𝒜_M` -/

theorem growthCount_le_poly (G : SimpleGraph V) [DecidableRel G.Adj]
    (hedge : ∃ a b, G.Adj a b) (ℓ : ℕ) :
    growthCount G ℓ ≤ (2 * ℓ + 1) ^ (nonisoCard G) * (4 * ℓ + 1) ^ (nonisoCard G - 1) := by
  classical
  obtain ⟨a, b, hab⟩ := hedge
  have ha : a ∈ nonisoSet G := (mem_nonisoSet_iff G a).mpr ⟨b, hab⟩
  let rest := (nonisoSet G).erase a
  have hrest_card : rest.card = nonisoCard G - 1 := by
    simp [rest, nonisoCard, Finset.card_erase_of_mem ha]
  let Cod := ({ w : V // w ∈ nonisoSet G } → Fin (2 * ℓ + 1)) ×
             ({ w : V // w ∈ rest } → Fin (4 * ℓ + 1))
  let enc : { I : ScheduleInterface V // I ∈ interfacesOfLength G ℓ } → Cod := fun I =>
    (fun w =>
      ⟨I.1.demand w.1, by
        obtain ⟨P, hlen, _, heq⟩ := (mem_interfacesOfLength_iff G ℓ I.1).mp I.2
        have hbd := prefixNeed_le_two_length P w.1
        rw [← heq] at *; change prefixNeed P w.1 < 2 * ℓ + 1; omega⟩,
     fun w =>
      ⟨Int.toNat (I.1.net w.1 + 2 * (ℓ : ℤ)), by
        obtain ⟨P, hlen, _, heq⟩ := (mem_interfacesOfLength_iff G ℓ I.1).mp I.2
        have h1 := neg_two_length_le_scheduleDelta P w.1
        have h2 := scheduleDelta_le_length P w.1
        rw [← heq] at *; change Int.toNat (scheduleDelta P w.1 + 2 * (ℓ : ℤ)) < 4 * ℓ + 1
        omega⟩)
  have hinj : Function.Injective enc := by
    intro I J hij
    apply Subtype.ext
    have hdem_eq : I.1.demand = J.1.demand := funext fun w => by
      by_cases hw : w ∈ nonisoSet G
      · exact congrArg Fin.val (congrFun (congrArg Prod.fst hij) ⟨w, hw⟩)
      · rw [interfacesOfLength_demand_zero_of_isolated G I.2 hw,
            interfacesOfLength_demand_zero_of_isolated G J.2 hw]
    have hnet_rest : ∀ w ∈ rest, I.1.net w = J.1.net w := by
      intro w hw
      have hval := congrArg Fin.val (congrFun (congrArg Prod.snd hij) ⟨w, hw⟩)
      obtain ⟨PI, hlenI, _, heqI⟩ := (mem_interfacesOfLength_iff G ℓ I.1).mp I.2
      obtain ⟨PJ, hlenJ, _, heqJ⟩ := (mem_interfacesOfLength_iff G ℓ J.1).mp J.2
      have hI1 := neg_two_length_le_scheduleDelta PI w
      have hJ1 := neg_two_length_le_scheduleDelta PJ w
      dsimp only [enc] at hval
      rw [← heqI, ← heqJ] at hval ⊢
      change Int.toNat (scheduleDelta PI w + 2 * (ℓ : ℤ)) =
        Int.toNat (scheduleDelta PJ w + 2 * (ℓ : ℤ)) at hval
      change scheduleDelta PI w = scheduleDelta PJ w
      omega
    have hnet_eq : I.1.net = J.1.net := funext fun w => by
      by_cases hw : w ∈ nonisoSet G
      · by_cases hwa : w = a
        · have hsumI : ∑ x ∈ nonisoSet G, I.1.net x = -(ℓ : ℤ) := by
            rw [Finset.sum_subset (Finset.subset_univ _)]
            · exact interfacesOfLength_sum_net G I.2
            · intro x _ hx; exact interfacesOfLength_net_zero_of_isolated G I.2 hx
          have hsumJ : ∑ x ∈ nonisoSet G, J.1.net x = -(ℓ : ℤ) := by
            rw [Finset.sum_subset (Finset.subset_univ _)]
            · exact interfacesOfLength_sum_net G J.2
            · intro x _ hx; exact interfacesOfLength_net_zero_of_isolated G J.2 hx
          rw [← Finset.add_sum_erase (nonisoSet G) I.1.net ha] at hsumI
          rw [← Finset.add_sum_erase (nonisoSet G) J.1.net ha] at hsumJ
          have heq_sum : ∑ x ∈ rest, I.1.net x = ∑ x ∈ rest, J.1.net x :=
            Finset.sum_congr rfl fun x hx => hnet_rest x hx
          change I.1.net a + ∑ x ∈ rest, I.1.net x = -(ℓ : ℤ) at hsumI
          change J.1.net a + ∑ x ∈ rest, J.1.net x = -(ℓ : ℤ) at hsumJ
          rw [hwa]
          omega
        · exact hnet_rest w (Finset.mem_erase.mpr ⟨hwa, hw⟩)
      · rw [interfacesOfLength_net_zero_of_isolated G I.2 hw,
            interfacesOfLength_net_zero_of_isolated G J.2 hw]
    exact ScheduleInterface.ext hdem_eq hnet_eq
  have hcard := Fintype.card_le_of_injective enc hinj
  simp only [Fintype.card_coe, Cod, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, nonisoCard, hrest_card] at hcard
  exact hcard

theorem compJumpOp_eq_zero_of_length_gt (K : Type v) [Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : ℕ} {P : List (V × V)}
    (edges : AcceptedEdges G P) (hgt : M < P.length) :
    compJumpOp K G M P = 0 := by
  apply linearOfBasis_ext K
  intro C
  cases h : execMoves G C.1 P with
  | none => exact compJumpOp_execMoves_none K G P C h
  | some D =>
      exfalso
      have hlen := execMoves_length_le_mass_of_edge_valid G edges h
      have hC := C.2
      omega

theorem finrank_schedAlgebra_le_sum (K : Type v) [Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : ℕ) :
    Module.finrank K (schedAlgebra K G M) ≤ ∑ ℓ ∈ Finset.range (M + 1), growthCount G ℓ := by
  classical
  let allIfs : Finset (ScheduleInterface V) :=
    (Finset.range (M + 1)).biUnion (fun ℓ => interfacesOfLength G ℓ)
  let W : Submodule K (OccSpace K V M →ₗ[K] OccSpace K V M) := (schedAlgebra K G M).toSubmodule
  let f : { I : ScheduleInterface V // I ∈ allIfs } → (OccSpace K V M →ₗ[K] OccSpace K V M) :=
    fun I => interfaceOp K M I.1
  have hle : W ≤ Submodule.span K (Set.range f) := by
    rw [show W = (schedAlgebra K G M).toSubmodule from rfl, schedAlgebra_eq_span_schedules]
    apply Submodule.span_le.mpr
    rintro _ ⟨P, edges, rfl⟩
    by_cases hlen : P.length ≤ M
    · rw [compJumpOp_eq_interfaceOp K G M P edges]
      have hmem : scheduleInterface P ∈ allIfs :=
        Finset.mem_biUnion.mpr ⟨P.length, Finset.mem_range.mpr (by omega),
          (mem_interfacesOfLength_iff G P.length _).mpr ⟨P, rfl, edges, rfl⟩⟩
      exact Submodule.subset_span ⟨⟨scheduleInterface P, hmem⟩, rfl⟩
    · rw [compJumpOp_eq_zero_of_length_gt K G edges (by omega)]
      exact Submodule.zero_mem _
  have hfg : (Submodule.span K (Set.range f)).FG :=
    Submodule.fg_span (Set.finite_range f)
  have hfin1 : Module.finrank K W ≤ Module.finrank K (Submodule.span K (Set.range f)) :=
    Submodule.finrank_mono hle
  have hfin2 : Module.finrank K (Submodule.span K (Set.range f)) ≤ Fintype.card { I // I ∈ allIfs } :=
    finrank_range_le_card (R := K) f |> fun h => by
      have : Submodule.span K (Set.range f) = LinearMap.range (Fintype.linearCombination K f) := by
        rw [Fintype.range_linearCombination]
      rw [this]
      exact LinearMap.finrank_range_le (Fintype.linearCombination K f) |> fun h' => by
        simpa [Module.finrank_fintype_fun_eq_card] using h'
  calc
    Module.finrank K (schedAlgebra K G M) = Module.finrank K W := rfl
    _ ≤ Module.finrank K (Submodule.span K (Set.range f)) := hfin1
    _ ≤ Fintype.card { I // I ∈ allIfs } := hfin2
    _ = allIfs.card := Fintype.card_coe allIfs
    _ ≤ ∑ ℓ ∈ Finset.range (M + 1), growthCount G ℓ := Finset.card_biUnion_le

theorem finrank_schedAlgebra_le_poly (K : Type v) [Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hedge : ∃ a b, G.Adj a b) (M : ℕ) :
    Module.finrank K (schedAlgebra K G M) ≤
      (M + 1) * ((2 * M + 1) ^ (nonisoCard G) * (4 * M + 1) ^ (nonisoCard G - 1)) := by
  calc
    Module.finrank K (schedAlgebra K G M)
        ≤ ∑ ℓ ∈ Finset.range (M + 1), growthCount G ℓ := finrank_schedAlgebra_le_sum K G M
    _ ≤ ∑ _ℓ ∈ Finset.range (M + 1),
          ((2 * M + 1) ^ (nonisoCard G) * (4 * M + 1) ^ (nonisoCard G - 1)) := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        have hℓM : ℓ ≤ M := by simp only [Finset.mem_range] at hℓ; omega
        calc
          growthCount G ℓ
              ≤ (2 * ℓ + 1) ^ (nonisoCard G) * (4 * ℓ + 1) ^ (nonisoCard G - 1) :=
                growthCount_le_poly G hedge ℓ
          _ ≤ (2 * M + 1) ^ (nonisoCard G) * (4 * M + 1) ^ (nonisoCard G - 1) :=
                Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
    _ = (M + 1) * ((2 * M + 1) ^ (nonisoCard G) * (4 * M + 1) ^ (nonisoCard G - 1)) := by
        simp

/-! ### Helper A: Alternating-Edge Padding (Injective Exact-Length Padding) -/

/-- Alternating edge word `[(a, b), (b, a), (a, b), ...]` of exact length `k`. -/
def altPad (a b : V) : ℕ → List (V × V)
  | 0 => []
  | k + 1 => (a, b) :: altPad b a k

@[simp]
theorem altPad_length (a b : V) (k : ℕ) : (altPad a b k).length = k := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih => simp [altPad, ih]

theorem altPad_acceptedEdges (G : SimpleGraph V) {a b : V} (hadj : G.Adj a b) (k : ℕ) :
    AcceptedEdges G (altPad a b k) := by
  induction k generalizing a b with
  | zero => exact acceptedEdges_nil G
  | succ k ih =>
      exact acceptedEdges_cons.mpr ⟨hadj, ih hadj.symm⟩

theorem altPad_unused {a b w : V} (ha : w ≠ a) (hb : w ≠ b) (k : ℕ) :
    ∀ e ∈ altPad a b k, w ≠ e.1 ∧ w ≠ e.2 := by
  induction k generalizing a b with
  | zero => intro _ h; cases h
  | succ k ih =>
      intro e he
      simp only [altPad, List.mem_cons] at he
      rcases he with rfl | hrest
      · exact ⟨ha, hb⟩
      · exact ih hb ha e hrest

/-- Key padding property: from its minimal enabling stock `D_P`, `altPad a b k` leaves
at most `1` pebble on `{a, b}` and `0` pebbles on every other vertex. -/
theorem altPad_residual_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (hadj : G.Adj a b) (k : ℕ) (w : V) :
    (prefixNeed (altPad a b k) w : ℤ) + scheduleDelta (altPad a b k) w ≤
      if w = a ∨ w = b then 1 else 0 := by
  have hne : a ≠ b := G.ne_of_adj hadj
  induction k generalizing a b with
  | zero =>
      simp only [altPad, scheduleDelta_nil, add_zero]
      have hz : prefixNeed ([] : List (V × V)) w = 0 :=
        prefixNeed_eq_zero_of_unused fun _ h => by cases h
      rw [hz]; simp; split_ifs <;> omega
  | succ k ih =>
      have heq_append : altPad a b (k + 1) = [(a, b)] ++ altPad b a k := rfl
      have hcomp := scheduleInterface_append G [(a, b)] (altPad b a k)
        (acceptedEdges_cons.mpr ⟨hadj, acceptedEdges_nil G⟩)
        (altPad_acceptedEdges G hadj.symm k)
      rw [← heq_append] at hcomp
      have hD := congrFun (congrArg ScheduleInterface.demand hcomp) w
      have hΔ := congrFun (congrArg ScheduleInterface.net hcomp) w
      change prefixNeed (altPad a b (k + 1)) w =
        max (prefixNeed [(a, b)] w)
          (Int.toNat ((prefixNeed (altPad b a k) w : ℤ) - scheduleDelta [(a, b)] w)) at hD
      change scheduleDelta (altPad a b (k + 1)) w =
        scheduleDelta [(a, b)] w + scheduleDelta (altPad b a k) w at hΔ
      rw [hD, hΔ]
      have hsingleD : prefixNeed [(a, b)] w = if w = a then 2 else 0 := by
        have h := congrFun (congrArg ScheduleInterface.demand (repeatedEdge_interface G hadj 1)) w
        change prefixNeed [(a, b)] w = if w = a then 2 * 1 else 0 at h
        simpa using h
      have hsingleΔ : scheduleDelta [(a, b)] w = moveDelta (a, b) w := by simp [scheduleDelta]
      rw [hsingleD, hsingleΔ]
      have hih := ih hadj.symm
      cases k with
      | zero =>
          have hzD : prefixNeed (altPad b a 0) w = 0 :=
            prefixNeed_eq_zero_of_unused fun _ h => by cases h
          have hzΔ : scheduleDelta (altPad b a 0) w = 0 := rfl
          rw [hzD, hzΔ]
          unfold moveDelta
          by_cases hwa : w = a
          · subst hwa; simp
          · by_cases hwb : w = b
            · subst hwb; simp [hne.symm]
            · simp [hwa, hwb]
      | succ m =>
          have hih_w : (prefixNeed (altPad b a (m + 1)) w : ℤ) + scheduleDelta (altPad b a (m + 1)) w ≤
              if w = b ∨ w = a then 1 else 0 := by
            have := ih (a := b) (b := a) hadj.symm
            exact this hne.symm
          have hfirst_b : 2 ≤ prefixNeed (altPad b a (m + 1)) b := by
            have h1 := (prefixNeed_le_iff (altPad b a (m + 1)) b
              (prefixNeed (altPad b a (m + 1)) b)).mp (Nat.le_refl _) 1 (by simp)
            change 0 ≤ (prefixNeed (altPad b a (m + 1)) b : ℤ) +
              scheduleDelta ((b, a) :: altPad a b m |>.take 1) b at h1
            simp only [List.take_succ_cons, List.take_zero, scheduleDelta_cons,
              scheduleDelta_nil, add_zero, moveDelta, ↓reduceIte] at h1
            omega
          unfold moveDelta
          by_cases hwa : w = a
          · rw [hwa] at hih_w ⊢
            simp only [↓reduceIte, true_or, or_true] at hih_w ⊢
            omega
          · by_cases hwb : w = b
            · rw [hwb] at hih_w ⊢
              simp only [hne.symm, ↓reduceIte, or_true, true_or] at hih_w ⊢
              omega
            · simp only [hwa, hwb, ↓reduceIte, or_self] at hih_w ⊢
              have hunused := altPad_unused hwb hwa (m + 1)
              have hzD : prefixNeed (altPad b a (m + 1)) w = 0 :=
                prefixNeed_eq_zero_of_unused hunused
              have hzΔ : scheduleDelta (altPad b a (m + 1)) w = 0 :=
                scheduleDelta_eq_zero_of_unused hunused
              rw [hzD, hzΔ]; simp

/-- Exact formula for prepending `altPad a b k` to any edge-valid word whose enabling
stock is positive on `{a, b}`: `D_{P ++ W} = D_W - Δ_P` and `Δ_{P ++ W} = Δ_P + Δ_W`. -/
theorem scheduleInterface_altPad_append (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (hadj : G.Adj a b) (k : ℕ) {W : List (V × V)}
    (hW : AcceptedEdges G W) (ha : 1 ≤ prefixNeed W a) (hb : 1 ≤ prefixNeed W b) :
    (∀ w, (prefixNeed (altPad a b k ++ W) w : ℤ) =
        (prefixNeed W w : ℤ) - scheduleDelta (altPad a b k) w) ∧
    (∀ w, scheduleDelta (altPad a b k ++ W) w =
        scheduleDelta (altPad a b k) w + scheduleDelta W w) := by
  have hcomp := scheduleInterface_append G (altPad a b k) W (altPad_acceptedEdges G hadj k) hW
  constructor
  · intro w
    have hD := congrFun (congrArg ScheduleInterface.demand hcomp) w
    change prefixNeed (altPad a b k ++ W) w =
      max (prefixNeed (altPad a b k) w)
        (Int.toNat ((prefixNeed W w : ℤ) - scheduleDelta (altPad a b k) w)) at hD
    rw [hD]
    have hres := altPad_residual_le_one G hadj k w
    have hDw : (if w = a ∨ w = b then (1 : ℤ) else 0) ≤ (prefixNeed W w : ℤ) := by
      by_cases h : w = a ∨ w = b
      · rw [ite_eq_left h]
        rcases h with rfl | rfl <;> omega
      · rw [ite_eq_right h]; omega
    omega
  · intro w
    exact scheduleDelta_append _ _ w

/-- Injectivity of alternating-edge padding on interfaces with positive demand on `{a, b}`. -/
theorem altPad_padding_injective (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (hadj : G.Adj a b) (k : ℕ)
    {W₁ W₂ : List (V × V)} (h1 : AcceptedEdges G W₁) (h2 : AcceptedEdges G W₂)
    (h1a : 1 ≤ prefixNeed W₁ a) (h1b : 1 ≤ prefixNeed W₁ b)
    (h2a : 1 ≤ prefixNeed W₂ a) (h2b : 1 ≤ prefixNeed W₂ b)
    (heq : scheduleInterface (altPad a b k ++ W₁) = scheduleInterface (altPad a b k ++ W₂)) :
    scheduleInterface W₁ = scheduleInterface W₂ := by
  obtain ⟨hD1, hΔ1⟩ := scheduleInterface_altPad_append G hadj k h1 h1a h1b
  obtain ⟨hD2, hΔ2⟩ := scheduleInterface_altPad_append G hadj k h2 h2a h2b
  ext w
  · have hD := congrFun (congrArg ScheduleInterface.demand heq) w
    change prefixNeed (altPad a b k ++ W₁) w = prefixNeed (altPad a b k ++ W₂) w at hD
    have e1 := hD1 w
    have e2 := hD2 w
    change prefixNeed W₁ w = prefixNeed W₂ w
    omega
  · have hΔ := congrFun (congrArg ScheduleInterface.net heq) w
    change scheduleDelta (altPad a b k ++ W₁) w = scheduleDelta (altPad a b k ++ W₂) w at hΔ
    have e1 := hΔ1 w
    have e2 := hΔ2 w
    change scheduleDelta W₁ w = scheduleDelta W₂ w
    omega

/-! ### Helper B: Simple Path Delivery Word (for Stage 2 Distribution) -/

/-- Deliver `t` pebbles along a vertex list `[v_0, ..., v_d]`:
sends `t * 2^(d-1)` along the first edge, then recursively sends `t` along the tail. -/
def pathDeliver (t : ℕ) : List V → List (V × V)
  | [] => []
  | [_] => []
  | u :: v :: rest => List.replicate (t * 2 ^ rest.length) (u, v) ++ pathDeliver t (v :: rest)

theorem pathDeliver_acceptedEdges (G : SimpleGraph V) (t : ℕ) :
    ∀ (vs : List V), vs.IsChain G.Adj → AcceptedEdges G (pathDeliver t vs)
  | [], _ => acceptedEdges_nil G
  | [_], _ => acceptedEdges_nil G
  | u :: v :: rest, hch => by
      simp only [pathDeliver]
      have hhead : G.Adj u v := (List.isChain_cons_cons.mp hch).1
      have htail : (v :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp hch).2
      apply acceptedEdges_append
      · intro e he
        have : e = (u, v) := (List.mem_replicate.mp he).2
        simpa [this] using hhead
      · exact pathDeliver_acceptedEdges G t (v :: rest) htail

theorem pathDeliver_length (t : ℕ) :
    ∀ (vs : List V), (pathDeliver t vs).length = t * (2 ^ (vs.length - 1) - 1)
  | [] => by simp [pathDeliver]
  | [_] => by simp [pathDeliver]
  | u :: v :: rest => by
      simp only [pathDeliver, List.length_append, List.length_replicate,
        pathDeliver_length t (v :: rest), List.length_cons]
      have hpow : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow
      have hsub : rest.length + 1 - 1 = rest.length := by omega
      have hsub2 : rest.length + 1 + 1 - 1 = rest.length + 1 := by omega
      rw [hsub, hsub2, pow_succ]
      zify [hpow, show 1 ≤ 2 ^ rest.length * 2 by omega]
      ring

/-- Exact effect of `pathDeliver t (u :: rest)` on a `Nodup` edge-chain ending at `target`:
starting from any `C` with `C u ≥ t * 2 ^ rest.length`, it executes legally,
subtracts `t * 2 ^ rest.length` from `u`, adds `t` to `target`, and leaves all other
vertices unchanged. -/
theorem pathDeliver_exec (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    ∀ (u : V) (rest : List V) (target : V)
      (hchain : (u :: rest).IsChain G.Adj)
      (hnodup : (u :: rest).Nodup)
      (hlast : (u :: rest).getLast (by simp) = target)
      (C : Config V) (hstock : t * 2 ^ rest.length ≤ C u),
      ∃ D, execMoves G C (pathDeliver t (u :: rest)) = some D ∧
        (∀ w, (D w : ℤ) = (C w : ℤ) +
          (if w = target then (t : ℤ) else 0) -
          (if w = u then (t * 2 ^ rest.length : ℤ) else 0)) := by
  intro u rest
  induction rest generalizing u with
  | nil =>
      intro target _ _ hlast C _
      simp only [List.getLast_singleton] at hlast
      subst hlast
      refine ⟨C, rfl, fun w => by simp⟩
  | cons v tail ih =>
      intro target hchain hnodup hlast C hstock
      simp only [pathDeliver]
      have hadj : G.Adj u v := (List.isChain_cons_cons.mp hchain).1
      have hchain_tail : (v :: tail).IsChain G.Adj := (List.isChain_cons_cons.mp hchain).2
      have hnd := List.nodup_cons.mp hnodup
      have hu_notin : u ∉ v :: tail := hnd.1
      have hnodup_tail : (v :: tail).Nodup := hnd.2
      have hlast_tail : (v :: tail).getLast (by simp) = target := by
        simpa [List.getLast_cons (by simp : v :: tail ≠ [])] using hlast
      have hne_uv : u ≠ v := G.ne_of_adj hadj
      set m := t * 2 ^ tail.length
      have h2m : 2 * m ≤ C u := by
        have hpow : 2 ^ (tail.length + 1) = 2 * 2 ^ tail.length := by ring
        simp only [List.length_cons] at hstock
        rw [hpow] at hstock
        have hm_eq : t * (2 * 2 ^ tail.length) = 2 * m := by dsimp [m]; ring
        omega
      have hrep_edges : AcceptedEdges G (List.replicate m (u, v)) := by
        intro e he; have := (List.mem_replicate.mp he).2; simpa [this] using hadj
      have hrep_req : ConfigLe (prefixRequirement (List.replicate m (u, v))) C := by
        intro w
        have h := congrFun (congrArg ScheduleInterface.demand (repeatedEdge_interface G hadj m)) w
        change prefixNeed (List.replicate m (u, v)) w = if w = u then 2 * m else 0 at h
        change prefixNeed (List.replicate m (u, v)) w ≤ C w
        rw [h]
        split_ifs with hwu
        · subst hwu; exact h2m
        · exact Nat.zero_le _
      obtain ⟨C1, hC1⟩ := (execMoves_some_iff_prefixRequirement G _ C hrep_edges).mpr hrep_req
      have hC1_inv : ∀ w, (C1 w : ℤ) = (C w : ℤ) + (m : ℤ) * moveDelta (u, v) w := by
        intro w
        have hi := execMoves_inventory G C C1 _ hC1 w
        rw [scheduleDelta_replicate] at hi
        exact hi
      have hC1_v : m ≤ C1 v := by
        have hv := hC1_inv v
        simp [moveDelta, hne_uv.symm] at hv
        omega
      obtain ⟨D, hD, hD_inv⟩ := ih v target hchain_tail hnodup_tail hlast_tail C1 hC1_v
      refine ⟨D, ?_, ?_⟩
      · rw [execMoves_append, hC1]; exact hD
      · intro w
        have h1 := hD_inv w
        have h2 := hC1_inv w
        have hpow : (t * 2 ^ (v :: tail).length : ℤ) = 2 * (m : ℤ) := by
          simp only [List.length_cons, m]; push_cast; ring
        rw [hpow]
        unfold moveDelta at h2
        by_cases hwu : w = u
        · have hne_ut : u ≠ target := fun heq => hu_notin (by
            have hmem : (v :: tail).getLast (by simp) ∈ v :: tail := List.getLast_mem _
            rwa [hlast_tail, ← heq] at hmem)
          rw [hwu] at h1 h2 ⊢
          simp only [↓reduceIte, hne_ut, hne_uv] at h1 h2 ⊢
          omega
        · by_cases hwv : w = v
          · rw [hwv] at h1 h2 ⊢
            simp only [↓reduceIte, hne_uv.symm] at h1 h2 ⊢
            change (D v : ℤ) = (C1 v : ℤ) + (if v = target then ↑t else 0) - ↑m at h1
            omega
          · simp only [hwu, hwv, ↓reduceIte] at h1 h2 ⊢
            omega

/-- Every reachable pair in a finite graph is connected by a simple path whose support
lies in `nonisoSet G` (when `u ≠ w`), hence has length at most `nonisoCard G - 1`. -/
theorem exists_short_path_in_noniso (G : SimpleGraph V) [DecidableRel G.Adj]
    {u w : V} (hne : u ≠ w) (h : G.Reachable u w) :
    ∃ vs : List V, vs.IsChain G.Adj ∧ vs.Nodup ∧
      vs.head? = some u ∧
      (∀ (hnn : vs ≠ []), vs.getLast hnn = w) ∧
      2 ≤ vs.length ∧ vs.length ≤ nonisoCard G := by
  classical
  obtain ⟨q⟩ := h
  let p := q.toPath.1
  have hp : p.support.Nodup := q.toPath.2.support_nodup
  refine ⟨p.support, p.isChain_adj_support, hp, ?_, ?_, ?_, ?_⟩
  · cases p with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => rfl
  · intro _; exact SimpleGraph.Walk.getLast_support p
  · have hlen := p.length_support
    have hpos : 0 < p.length := by
      cases p with
      | nil => exact False.elim (hne rfl)
      | cons _ _ => simp
    omega
  · have hsub : p.support.toFinset ⊆ nonisoSet G := by
      intro x hx
      have hmem : x ∈ p.support := List.mem_toFinset.mp hx
      have hchain := p.isChain_adj_support
      have hlen2 : 2 ≤ p.support.length := by
        have := p.length_support
        have hpos : 0 < p.length := by
          cases p with
          | nil => exact False.elim (hne rfl)
          | cons _ _ => simp
        omega
      have hmem_pair : ∀ (l : List V), l.IsChain G.Adj → 2 ≤ l.length →
          ∀ z ∈ l, ∃ r, G.Adj z r := by
        intro l
        induction l with
        | nil => intro _ hl; simp at hl
        | cons a l' ihl =>
            intro hch hl z hz
            cases l' with
            | nil => simp at hl
            | cons b l'' =>
                have hab : G.Adj a b := (List.isChain_cons_cons.mp hch).1
                have hcht : (b :: l'').IsChain G.Adj := (List.isChain_cons_cons.mp hch).2
                simp only [List.mem_cons] at hz
                rcases hz with rfl | rfl | hrest
                · exact ⟨b, hab⟩
                · exact ⟨a, hab.symm⟩
                · exact ihl hcht (by cases l'' with
                    | nil => cases hrest
                    | cons _ _ => simp) z (List.mem_cons_of_mem b hrest)
      exact (mem_nonisoSet_iff G x).mpr (hmem_pair p.support hchain hlen2 x hmem)
    calc
      p.support.length = p.support.toFinset.card := (List.toFinset_card_of_nodup hp).symm
      _ ≤ (nonisoSet G).card := Finset.card_le_card hsub

/-- Shortest walk length between reachable vertices `u` and `w`. -/
noncomputable def sdist (G : SimpleGraph V) (u w : V) (h : G.Reachable u w) : ℕ :=
  letI := Classical.decPred (fun k => ∃ p : G.Walk u w, p.length = k)
  Nat.find (show ∃ k, ∃ p : G.Walk u w, p.length = k from let ⟨p⟩ := h; ⟨p.length, p, rfl⟩)

theorem sdist_le_length (G : SimpleGraph V) {u w : V} (p : G.Walk u w) :
    sdist G u w ⟨p⟩ ≤ p.length := by
  classical
  exact Nat.find_min' (p := fun k => ∃ q : G.Walk u w, q.length = k)
    (show ∃ k, ∃ q : G.Walk u w, q.length = k from ⟨p.length, p, rfl⟩) ⟨p, rfl⟩

theorem sdist_exists_walk (G : SimpleGraph V) (u w : V) (h : G.Reachable u w) :
    ∃ p : G.Walk u w, p.length = sdist G u w h := by
  classical
  exact Nat.find_spec (p := fun k => ∃ q : G.Walk u w, q.length = k)
    (show ∃ k, ∃ q : G.Walk u w, q.length = k from let ⟨p⟩ := h; ⟨p.length, p, rfl⟩)

theorem sdist_eq_zero_iff (G : SimpleGraph V) {u w : V} (h : G.Reachable u w) :
    sdist G u w h = 0 ↔ u = w := by
  constructor
  · intro hz
    obtain ⟨p, hp⟩ := sdist_exists_walk G u w h
    rw [hz] at hp
    cases p with
    | nil => rfl
    | cons _ _ => simp at hp
  · intro heq; subst heq
    have := sdist_le_length G (SimpleGraph.Walk.nil (G := G) (u := u))
    simp at this
    exact this

theorem exists_parent_sdist_lt (G : SimpleGraph V) {u w : V}
    (h : G.Reachable u w) (hne : u ≠ w) :
    ∃ z, G.Adj z w ∧ ∃ hz : G.Reachable u z, sdist G u z hz < sdist G u w h := by
  obtain ⟨p, hp⟩ := sdist_exists_walk G u w h
  have hpos : 0 < sdist G u w h := by
    by_contra h0
    have : sdist G u w h = 0 := by omega
    exact hne ((sdist_eq_zero_iff G h).mp this)
  have hrev_len : p.reverse.length = p.length := SimpleGraph.Walk.length_reverse p
  generalize hrev_eq : p.reverse = r at hrev_len
  cases r with
  | nil => simp at hrev_len; omega
  | @cons _ z _ hadj q =>
      simp only [SimpleGraph.Walk.length_cons] at hrev_len
      refine ⟨z, hadj.symm, ⟨q.reverse⟩, ?_⟩
      have hle := sdist_le_length G q.reverse
      rw [SimpleGraph.Walk.length_reverse] at hle
      omega

theorem sdist_lt_nonisoCard (G : SimpleGraph V) [DecidableRel G.Adj]
    {u w : V} (h : G.Reachable u w) :
    sdist G u w h ≤ nonisoCard G := by
  by_cases heq : u = w
  · subst heq; rw [(sdist_eq_zero_iff G h).mpr rfl]; exact Nat.zero_le _
  · obtain ⟨vs, hch, _, hhd, hlt, _, hle⟩ := exists_short_path_in_noniso G heq h
    have hwalk : ∀ (l : List V) (a b : V),
        l.IsChain G.Adj → l.head? = some a → (∀ (hn : l ≠ []), l.getLast hn = b) →
        ∃ p : G.Walk a b, p.length = l.length - 1 := by
      intro l
      induction l with
      | nil => intro _ _ _ hh _; simp at hh
      | cons x xs ihl =>
          intro a b hch hh hl
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst hh
          cases xs with
          | nil =>
              have hxb : x = b := by simpa using hl (by simp)
              subst hxb
              exact ⟨.nil, by simp⟩
          | cons y ys =>
              have hxy : G.Adj x y := (List.isChain_cons_cons.mp hch).1
              have hcht : (y :: ys).IsChain G.Adj := (List.isChain_cons_cons.mp hch).2
              have hlt' : ∀ (hn : y :: ys ≠ []), (y :: ys).getLast hn = b := fun _ => by
                simpa [List.getLast_cons (by simp : y :: ys ≠ [])] using hl (by simp)
              obtain ⟨q, hq⟩ := ihl y b hcht rfl hlt'
              refine ⟨.cons hxy q, ?_⟩
              simp [hq]
    obtain ⟨p, hp⟩ := hwalk vs u w hch hhd hlt
    have := sdist_le_length G p
    omega

end PaperY3
