import PebblingCore
import Mathlib.Data.Finset.Union
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open Finset BigOperators PaperT

namespace PaperT.Packing

/-- `D` is an eligible firing region avoiding root `r`:
    nonempty, connected in `G`, and `r ∉ N[D]`. -/
def IsEligible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (D : Finset V) : Prop :=
  D.Nonempty ∧ (G.induce (D : Set V)).Connected ∧ r ∉ closedNhd G D

/-- A configuration `C` is trapped in `D` if it is supported inside `D` and cannot
    deliver 2 pebbles to any boundary vertex `g ∈ Γ(D)` using only moves originating in `D`. -/
def IsTrapped {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (C : Cfg V) : Prop :=
  (∀ v ∉ D, C v = 0) ∧ (∀ g ∈ bdry G D, ¬ DeliversFrom G (D : Set V) C g 2)

/-- A valid packing family: eligible regions with pairwise disjoint closed neighborhoods. -/
def IsPackingFamily {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (𝒟 : Finset (Finset V)) : Prop :=
  (∀ D ∈ 𝒟, IsEligible G r D) ∧ (𝒟 : Set (Finset V)).PairwiseDisjoint (closedNhd G)

lemma mem_closedNhd_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : Finset V} {v : V} (hv : v ∈ D) :
    v ∈ closedNhd G D := by
  simp [closedNhd, hv]

lemma subset_closedNhd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) :
    D ⊆ closedNhd G D :=
  fun _ hv => mem_closedNhd_of_mem G hv

lemma mem_bdry_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : Finset V} {u x : V}
    (hu : u ∈ D) (hx : x ∉ D) (hadj : G.Adj u x) : x ∈ bdry G D := by
  simp only [bdry, mem_sdiff, closedNhd, mem_filter, mem_univ, true_and]
  exact ⟨Or.inr ⟨u, hu, hadj⟩, hx⟩

lemma card_bdry_add_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) :
    (bdry G D).card + D.card = (closedNhd G D).card :=
  Finset.card_sdiff_add_card_eq_card (subset_closedNhd G D)

/-! ### Part 1: Active-vertex properties and component decomposition -/

lemma avoider_root_zero {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C : Cfg V} {r : V} (hav : Avoider G C r) : C r = 0 := by
  by_contra h
  exact hav ⟨C, reach_refl G C, Nat.pos_of_ne_zero h⟩

lemma avoider_inactive_le_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C : Cfg V} {v : V} (hinact : v ∉ Active G C) : C v ≤ 1 := by
  by_contra h; push Not at h
  exact hinact ⟨C, reach_refl G C, by omega⟩

/-- Every legal play starting from `C` only fires vertices in `Active G C`. -/
lemma reach_only_active {V : Type*} [DecidableEq V] (G : SimpleGraph V) (C : Cfg V) :
    ∀ C', Reach G C C' → ReachFrom G (Active G C) C C' := by
  intro C' h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail Cmid _ _ hs ih =>
    cases hs with
    | @fire u v hadj hge =>
      have hu : u ∈ Active G C := ⟨Cmid, reachFrom_to_reach ih, hge⟩
      exact Relation.ReflTransGen.tail ih (StepFrom.fire hu hadj hge)

/-- Every inactive vertex adjacent to an active vertex is initially empty. -/
lemma inactive_neighbor_zero {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C : Cfg V} {u v : V} (hu : u ∈ Active G C) (hv : v ∉ Active G C)
    (hadj : G.Adj u v) : C v = 0 := by
  by_contra hpos
  have hge1 : 1 ≤ C v := Nat.pos_of_ne_zero hpos
  obtain ⟨C', hr, hu2⟩ := hu
  have hrA : ReachFrom G (Active G C) C C' := reach_only_active G C C' hr
  have hv_le : C v ≤ C' v := reachFrom_unchanged hrA hv
  have hv2 : 2 ≤ move C' u v v := by rw [move_dst C' hadj.ne.symm]; omega
  exact hv ⟨move C' u v, Relation.ReflTransGen.tail hr (Step.fire hadj hu2), hv2⟩

/-- In an `r`-avoider, `r` is neither active nor adjacent to any active vertex. -/
lemma root_not_active_or_neighbor {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C : Cfg V} {r : V} (hav : Avoider G C r) :
    r ∉ Active G C ∧ ∀ u ∈ Active G C, ¬ G.Adj u r := by
  refine ⟨fun hr => hav (delivers_of_le_k (by omega : 1 ≤ 2) hr), ?_⟩
  intro u hu hadj
  obtain ⟨C', hr, hu2⟩ := hu
  have hr1 : 1 ≤ move C' u r r := by rw [move_dst C' hadj.ne.symm]; omega
  exact hav ⟨move C' u r, Relation.ReflTransGen.tail hr (Step.fire hadj hu2), hr1⟩

/-- Filtering a `ReachFrom G T` play to an isolated subset `S ⊆ T` (no edges from `S` to `T \ S`)
    preserves final values on `S` and never decreases final values outside `S`. -/
lemma filter_reachFrom_isolated {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S T : Set V}
    (hiso : ∀ u ∈ S, ∀ v ∈ T, v ∉ S → ¬ G.Adj u v)
    {C C' : Cfg V} (hr : ReachFrom G T C C') :
    ∃ D, ReachFrom G S C D ∧ (∀ x ∈ S, D x = C' x) := by
  induction hr with
  | refl => exact ⟨C, Relation.ReflTransGen.refl, fun _ _ => rfl⟩
  | @tail Cmid _ _ hs ih =>
    obtain ⟨D, hrD, heqS⟩ := ih
    cases hs with
    | @fire u v huT hadj hge =>
      by_cases huS : u ∈ S
      · have hDu : 2 ≤ D u := by rw [heqS u huS]; exact hge
        refine ⟨move D u v, Relation.ReflTransGen.tail hrD (StepFrom.fire huS hadj hDu), ?_⟩
        intro x hxS
        unfold move
        by_cases h1 : x = u
        · simp [h1, heqS u huS]
        · by_cases h2 : x = v
          · have hvu : v ≠ u := fun h => h1 (h2.trans h)
            simp [h2, hvu, heqS v (h2 ▸ hxS)]
          · simp [h1, h2, heqS x hxS]
      · have hv_not_S : v ∉ S := fun hvS => hiso v hvS u huT huS hadj.symm
        refine ⟨D, hrD, ?_⟩
        intro x hxS
        have hxu : x ≠ u := fun h => huS (h ▸ hxS)
        have hxv : x ≠ v := fun h => hv_not_S (h ▸ hxS)
        rw [move_ne Cmid hxu hxv]
        exact heqS x hxS

/-- Restricting the initial configuration to `S` keeps every `ReachFrom G S` sequence valid. -/
lemma reachFrom_restrict_support {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Set V} [DecidablePred (· ∈ S)] {C C' : Cfg V} (hr : ReachFrom G S C C') :
    ∃ D, ReachFrom G S (fun x => if x ∈ S then C x else 0) D ∧
      (∀ x ∈ S, D x = C' x) ∧
      (∀ x ∉ S, C x + D x = C' x) := by
  induction hr with
  | refl =>
    exact ⟨fun x => if x ∈ S then C x else 0, Relation.ReflTransGen.refl,
           fun x hx => by simp [hx], fun x hx => by simp [hx]⟩
  | @tail Cmid _ _ hs ih =>
    obtain ⟨D, hrD, heqS, hadd⟩ := ih
    cases hs with
    | @fire u v hu hadj hge =>
      have hDu : 2 ≤ D u := by rw [heqS u hu]; exact hge
      refine ⟨move D u v, Relation.ReflTransGen.tail hrD (StepFrom.fire hu hadj hDu), ?_, ?_⟩
      · intro x hx
        unfold move
        by_cases h1 : x = u
        · simp [h1, heqS u hu]
        · by_cases h2 : x = v
          · have hvu : v ≠ u := fun h => h1 (h2.trans h)
            simp [h2, hvu, heqS v (h2 ▸ hx)]
          · simp [h1, h2, heqS x hx]
      · intro x hx
        have hne_u : x ≠ u := fun h => hx (h ▸ hu)
        by_cases hxv : x = v
        · subst hxv; rw [move_dst Cmid hne_u, move_dst D hne_u]; have := hadd x hx; omega
        · rw [move_ne Cmid hne_u hxv, move_ne D hne_u hxv]; exact hadd x hx

/-- Connected-component relation inside `Active G C`. -/
def actStep {V : Type*} [DecidableEq V] (G : SimpleGraph V) (C : Cfg V) (u v : V) : Prop :=
  u ∈ Active G C ∧ v ∈ Active G C ∧ G.Adj u v

def actRel {V : Type*} [DecidableEq V] (G : SimpleGraph V) (C : Cfg V) : V → V → Prop :=
  Relation.ReflTransGen (actStep G C)

lemma actRel_symm {V : Type*} [DecidableEq V] {G : SimpleGraph V} {C : Cfg V} {u v : V}
    (h : actRel G C u v) : actRel G C v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    exact Relation.ReflTransGen.head ⟨hs.2.1, hs.1, hs.2.2.symm⟩ ih

lemma actRel_trans {V : Type*} [DecidableEq V] {G : SimpleGraph V} {C : Cfg V} {u v w : V}
    (h1 : actRel G C u v) (h2 : actRel G C v w) : actRel G C u w :=
  Relation.ReflTransGen.trans h1 h2

lemma actRel_mem_active {V : Type*} [DecidableEq V] {G : SimpleGraph V} {C : Cfg V}
    {u v : V} (hu : u ∈ Active G C) (h : actRel G C u v) : v ∈ Active G C := by
  induction h with
  | refl => exact hu
  | tail _ hs _ => exact hs.2.1

/-- The connected component of `v` inside `Active G C`. -/
noncomputable def compOf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : Cfg V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w => actRel G C v w

lemma mem_compOf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : Cfg V) (v w : V) :
    w ∈ compOf G C v ↔ actRel G C v w := by
  classical
  simp [compOf]

lemma compOf_eq_of_rel {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : Cfg V) {u v : V} (h : actRel G C u v) :
    compOf G C u = compOf G C v := by
  ext w; simp only [mem_compOf]
  exact ⟨fun hw => actRel_trans (actRel_symm h) hw, fun hw => actRel_trans h hw⟩

lemma compOf_subset_active {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : Cfg V) {v : V} (hv : v ∈ Active G C) :
    (compOf G C v : Set V) ⊆ Active G C := by
  intro w hw
  exact actRel_mem_active hv ((mem_compOf G C v w).mp hw)

lemma compOf_isolated {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : Cfg V) {v : V} (hv : v ∈ Active G C) :
    ∀ u ∈ (compOf G C v : Set V), ∀ w ∈ Active G C, w ∉ (compOf G C v : Set V) → ¬ G.Adj u w := by
  intro u hu w hw hw_not hadj
  have huA : u ∈ Active G C := compOf_subset_active G C hv hu
  have hrel' : actRel G C v w :=
    Relation.ReflTransGen.tail ((mem_compOf G C v u).mp hu) ⟨huA, hw, hadj⟩
  exact hw_not ((mem_compOf G C v w).mpr hrel')

lemma compOf_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : Cfg V) (v : V) :
    (G.induce (compOf G C v : Set V)).Connected := by
  have hv_mem : v ∈ (compOf G C v : Set V) := (mem_compOf G C v v).mpr Relation.ReflTransGen.refl
  have : Nonempty (compOf G C v : Set V) := ⟨⟨v, hv_mem⟩⟩
  refine SimpleGraph.Connected.mk ?_
  intro ⟨x, hx⟩ ⟨y, hy⟩
  have hto : ∀ z (hz : actRel G C v z),
      (G.induce (compOf G C v : Set V)).Reachable ⟨v, hv_mem⟩ ⟨z, (mem_compOf G C v z).mpr hz⟩ := by
    intro z hz
    induction hz with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail a b hprev hs ih =>
      have hb : b ∈ (compOf G C v : Set V) :=
        (mem_compOf G C v b).mpr (Relation.ReflTransGen.tail hprev hs)
      have ha : a ∈ (compOf G C v : Set V) := (mem_compOf G C v a).mpr hprev
      have hadj : (G.induce (compOf G C v : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hs.2.2
      exact ih.trans hadj.reachable
  exact (hto x ((mem_compOf G C v x).mp hx)).symm.trans (hto y ((mem_compOf G C v y).mp hy))

/-- Build the padded avoider from a family of disjoint-closed-neighborhood regions `𝒟`
    and trapped stocks `stk D` supported in each `D ∈ 𝒟`. -/
def buildPadded {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) (𝒟 : Finset (Finset V)) (stk : Finset V → Cfg V) : Cfg V :=
  fun x =>
    if ∃ D ∈ 𝒟, x ∈ D then ∑ D ∈ 𝒟, if x ∈ D then stk D x else 0
    else if x ∈ 𝒟.biUnion (closedNhd G) ∨ x = r then 0
    else 1

lemma buildPadded_mass_int {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) (𝒟 : Finset (Finset V)) (stk : Finset V → Cfg V)
    (hfam : IsPackingFamily G r 𝒟)
    (htrap : ∀ D ∈ 𝒟, IsTrapped G D (stk D)) :
    (mass (buildPadded G r 𝒟 stk) : ℤ) =
      (Fintype.card V : ℤ) - 1 +
      ∑ D ∈ 𝒟, ((mass (stk D) : ℤ) - ((closedNhd G D).card : ℤ)) := by
  let B : Finset V := 𝒟.biUnion (closedNhd G)
  have hrB : r ∉ B := by
    intro h; obtain ⟨D, hD, hrD⟩ := Finset.mem_biUnion.mp h
    exact (hfam.1 D hD).2.2 hrD
  have hB_card : B.card = ∑ D ∈ 𝒟, (closedNhd G D).card :=
    Finset.card_biUnion hfam.2
  have hstk_sum : ∑ x : V, (∑ D ∈ 𝒟, stk D x) = ∑ D ∈ 𝒟, mass (stk D) := by
    rw [Finset.sum_comm]; rfl
  let pad : Cfg V := fun x => if x ∈ B ∨ x = r then 0 else 1
  have hpad_mass : mass pad = Fintype.card V - 1 - B.card := by
    unfold mass pad
    have hcard_Br : (B ∪ {r}).card = B.card + 1 := by
      rw [Finset.card_union_of_disjoint (by simp [hrB]), Finset.card_singleton]
    have hsum : ∑ x : V, (if x ∈ B ∨ x = r then (0 : ℕ) else 1) =
        (Finset.univ \ (B ∪ {r})).card := by
      calc ∑ x : V, (if x ∈ B ∨ x = r then (0 : ℕ) else 1)
          = ∑ x : V, (if ¬(x ∈ B ∨ x = r) then (1 : ℕ) else 0) :=
              Finset.sum_congr rfl fun x _ => by split_ifs <;> simp_all
        _ = (Finset.univ.filter fun x => ¬(x ∈ B ∨ x = r)).card := by
              rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        _ = (Finset.univ \ (B ∪ {r})).card := by
              congr 1; ext x; simp [not_or, and_comm]
    rw [hsum, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard_Br]; omega
  have hle_B : B.card + 1 ≤ Fintype.card V := by
    have hcard_Br : (B ∪ {r}).card = B.card + 1 := by
      rw [Finset.card_union_of_disjoint (by simp [hrB]), Finset.card_singleton]
    have hle := Finset.card_le_univ (B ∪ {r})
    omega
  have hbuild_eq : buildPadded G r 𝒟 stk = fun x => (∑ D ∈ 𝒟, stk D x) + pad x := by
    funext x; unfold buildPadded pad
    by_cases hxU : ∃ D ∈ 𝒟, x ∈ D
    · obtain ⟨D₀, hD₀, hxD₀⟩ := hxU
      have hmem : x ∈ B := Finset.mem_biUnion.mpr ⟨D₀, hD₀, mem_closedNhd_of_mem G hxD₀⟩
      simp only [ite_eq_left (⟨D₀, hD₀, hxD₀⟩ : ∃ D ∈ 𝒟, x ∈ D), ite_eq_left (Or.inl hmem), add_zero]
      refine Finset.sum_congr rfl fun D hD => ?_
      split_ifs with hxD
      · rfl
      · exact ((htrap D hD).1 x hxD).symm
    · simp only [ite_eq_right hxU]
      have hsum0 : ∑ D ∈ 𝒟, stk D x = 0 :=
        Finset.sum_eq_zero fun D hD => (htrap D hD).1 x (fun hx => hxU ⟨D, hD, hx⟩)
      rw [hsum0, zero_add]
  have hmass_nat : mass (buildPadded G r 𝒟 stk) =
      (∑ D ∈ 𝒟, mass (stk D)) + (Fintype.card V - 1 - B.card) := by
    rw [hbuild_eq]
    change ∑ x : V, ((∑ D ∈ 𝒟, stk D x) + pad x) = _
    rw [Finset.sum_add_distrib, hstk_sum]
    exact congrArg _ hpad_mass
  rw [hmass_nat, Finset.sum_sub_distrib]
  have hsub_cast : ((Fintype.card V - 1 - B.card : ℕ) : ℤ) =
      (Fintype.card V : ℤ) - 1 - (B.card : ℤ) := by omega
  have hB_cast : (∑ D ∈ 𝒟, ((closedNhd G D).card : ℤ)) = (B.card : ℤ) := by
    rw [← Nat.cast_sum, hB_card]
  rw [Nat.cast_add, Nat.cast_sum, hsub_cast, hB_cast]
  ring

/-- The active components of an `r`-avoider form a valid packing family whose restricted
    stocks are trapped, yielding the exact upper bound of Theorem 1! -/
theorem packing_upper_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) (C : Cfg V) (hav : Avoider G C r) :
    ∃ (𝒟 : Finset (Finset V)) (stk : Finset V → Cfg V),
      IsPackingFamily G r 𝒟 ∧
      (∀ D ∈ 𝒟, IsTrapped G D (stk D)) ∧
      (mass C : ℤ) ≤
        (Fintype.card V : ℤ) - 1 +
        ∑ D ∈ 𝒟, ((mass (stk D) : ℤ) - ((closedNhd G D).card : ℤ)) := by
  classical
  let actSet : Finset V := Finset.univ.filter fun v => v ∈ Active G C
  let 𝒟 : Finset (Finset V) := actSet.image (compOf G C)
  let stk : Finset V → Cfg V := fun D x => if x ∈ D then C x else 0
  have hmemD_active : ∀ D ∈ 𝒟, ∀ v ∈ D, v ∈ Active G C := by
    intro D hD v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hD
    exact compOf_subset_active G C (Finset.mem_filter.mp hu).2 hv
  have hD_iso : ∀ D ∈ 𝒟, ∀ u ∈ (D : Set V), ∀ w ∈ Active G C, w ∉ (D : Set V) → ¬ G.Adj u w := by
    intro D hD
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hD
    exact compOf_isolated G C (Finset.mem_filter.mp hu).2
  have hD_deliv : ∀ D ∈ 𝒟, ∀ u ∈ D, DeliversFrom G (D : Set V) C u 2 := by
    intro D hD u huD
    have huA : u ∈ Active G C := hmemD_active D hD u huD
    obtain ⟨C', hr, hu2⟩ := huA
    have hrA := reach_only_active G C C' hr
    obtain ⟨E, hrE, heqD⟩ := filter_reachFrom_isolated (hD_iso D hD) hrA
    exact ⟨E, hrE, by rw [heqD u huD]; exact hu2⟩
  have hD_disj : ∀ D₁ ∈ 𝒟, ∀ D₂ ∈ 𝒟, D₁ ≠ D₂ → Disjoint D₁ D₂ := by
    intro D₁ hD₁ D₂ hD₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨u1, _, rfl⟩ := Finset.mem_image.mp hD₁
    obtain ⟨u2, _, rfl⟩ := Finset.mem_image.mp hD₂
    have heq := (compOf_eq_of_rel G C ((mem_compOf G C u1 x).mp hx1)).trans
                (compOf_eq_of_rel G C ((mem_compOf G C u2 x).mp hx2)).symm
    exact hne heq
  have hD_noadj : ∀ D₁ ∈ 𝒟, ∀ D₂ ∈ 𝒟, D₁ ≠ D₂ → ∀ u ∈ D₁, ∀ w ∈ D₂, ¬ G.Adj u w := by
    intro D₁ hD₁ D₂ hD₂ hne u hu w hw hadj
    have hdisj := hD_disj D₁ hD₁ D₂ hD₂ hne
    have hw_not : w ∉ D₁ := fun h => Finset.disjoint_left.mp hdisj h hw
    exact hD_iso D₁ hD₁ u hu w (hmemD_active D₂ hD₂ w hw) hw_not hadj
  have hpair : (𝒟 : Set (Finset V)).PairwiseDisjoint (closedNhd G) := by
    intro D₁ hD₁ D₂ hD₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro g hg1 hg2
    have hdisj := hD_disj D₁ hD₁ D₂ hD₂ hne
    have hg_not1 : g ∉ D₁ := by
      intro h1
      have hgN2 := (Finset.mem_filter.mp hg2).2
      rcases hgN2 with h2 | ⟨u2, hu2, hadj⟩
      · exact Finset.disjoint_left.mp hdisj h1 h2
      · exact hD_noadj D₁ hD₁ D₂ hD₂ hne g h1 u2 hu2 hadj.symm
    have hg_not2 : g ∉ D₂ := by
      intro h2
      have hgN1 := (Finset.mem_filter.mp hg1).2
      rcases hgN1 with h1 | ⟨u1, hu1, hadj⟩
      · exact Finset.disjoint_left.mp hdisj h1 h2
      · exact hD_noadj D₁ hD₁ D₂ hD₂ hne u1 hu1 g h2 hadj
    have hg_inact : g ∉ Active G C := by
      intro hgA
      have hgN1 := (Finset.mem_filter.mp hg1).2
      rcases hgN1 with h1 | ⟨u1, hu1, hadj⟩
      · exact hg_not1 h1
      · exact hD_iso D₁ hD₁ u1 hu1 g hgA hg_not1 hadj
    obtain ⟨u1, hu1, hadj1⟩ : ∃ u1 ∈ D₁, G.Adj u1 g := by
      rcases (Finset.mem_filter.mp hg1).2 with h1 | h
      · exact absurd h1 hg_not1
      · exact h
    obtain ⟨u2, hu2, hadj2⟩ : ∃ u2 ∈ D₂, G.Adj u2 g := by
      rcases (Finset.mem_filter.mp hg2).2 with h2 | h
      · exact absurd h2 hg_not2
      · exact h
    -- Run D₁-play to fire u₁ → g, and D₂-play to fire u₂ → g, independently on disjoint stocks!
    obtain ⟨E₁, hr₁, hE₁u1⟩ := hD_deliv D₁ hD₁ u1 hu1
    obtain ⟨E₂, hr₂, hE₂u2⟩ := hD_deliv D₂ hD₂ u2 hu2
    obtain ⟨F₁, hrF₁, hF₁eq, _⟩ := reachFrom_restrict_support hr₁
    obtain ⟨F₂, hrF₂, hF₂eq, _⟩ := reachFrom_restrict_support hr₂
    have hF₁u1 : 2 ≤ F₁ u1 := by rw [hF₁eq u1 hu1]; exact hE₁u1
    have hF₂u2 : 2 ≤ F₂ u2 := by rw [hF₂eq u2 hu2]; exact hE₂u2
    have hdel1 : Delivers G (stk D₁) g 1 :=
      ⟨move F₁ u1 g, Relation.ReflTransGen.tail (reachFrom_to_reach hrF₁) (Step.fire hadj1 hF₁u1),
       by rw [move_dst F₁ hadj1.ne.symm]; omega⟩
    have hdel2 : Delivers G (stk D₂) g 1 :=
      ⟨move F₂ u2 g, Relation.ReflTransGen.tail (reachFrom_to_reach hrF₂) (Step.fire hadj2 hF₂u2),
       by rw [move_dst F₂ hadj2.ne.symm]; omega⟩
    have hsum_le : ∀ x, stk D₁ x + stk D₂ x ≤ C x := by
      intro x; dsimp [stk]
      by_cases h1 : x ∈ D₁
      · have h2 : x ∉ D₂ := Finset.disjoint_left.mp hdisj h1
        simp [h1, h2]
      · split_ifs <;> omega
    exact hg_inact (delivers_mono hsum_le (delivers_add hdel1 hdel2))
  have hroot := root_not_active_or_neighbor hav
  have helig : ∀ D ∈ 𝒟, IsEligible G r D := by
    intro D hD
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hD
    refine ⟨⟨u, (mem_compOf G C u u).mpr Relation.ReflTransGen.refl⟩, compOf_connected G C u, ?_⟩
    intro hrN
    rcases (Finset.mem_filter.mp hrN).2 with hrD | ⟨w, hwD, hadj⟩
    · exact hroot.1 (hmemD_active _ hD r hrD)
    · exact hroot.2 w (hmemD_active _ hD w hwD) hadj
  have htrap : ∀ D ∈ 𝒟, IsTrapped G D (stk D) := by
    intro D hD
    refine ⟨fun v hv => by simp [stk, hv], ?_⟩
    intro g hgB hdel
    have hg_notD : g ∉ D := (Finset.mem_sdiff.mp hgB).2
    have hle_C : ∀ x, stk D x ≤ C x := fun x => by dsimp [stk]; split_ifs <;> omega
    obtain ⟨X, hrX, hXg⟩ := hdel
    have hdelC : Delivers G C g 2 :=
      delivers_mono hle_C ⟨X, reachFrom_to_reach hrX, hXg⟩
    have hg_act : g ∈ Active G C := hdelC
    rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp hgB).1).2 with hgD | ⟨u, huD, hadj⟩
    · exact hg_notD hgD
    · exact hD_iso D hD u huD g hg_act hg_notD hadj
  refine ⟨𝒟, stk, ⟨helig, hpair⟩, htrap, ?_⟩
  -- Compare `C` pointwise with `buildPadded G r 𝒟 stk`!
  let B : Finset V := 𝒟.biUnion (closedNhd G)
  have hC_le : ∀ x, C x ≤ buildPadded G r 𝒟 stk x := by
    intro x
    unfold buildPadded
    by_cases hxU : ∃ D ∈ 𝒟, x ∈ D
    · obtain ⟨D₀, hD₀, hxD₀⟩ := hxU
      rw [ite_eq_left ⟨D₀, hD₀, hxD₀⟩]
      have hterm : (if x ∈ D₀ then stk D₀ x else 0) = C x := by simp [stk, hxD₀]
      rw [← hterm]
      exact Finset.single_le_sum (f := fun D => if x ∈ D then stk D x else 0)
        (fun _ _ => Nat.zero_le _) hD₀
    · rw [ite_eq_right hxU]
      have hx_inact : x ∉ Active G C := fun hxA =>
        hxU ⟨compOf G C x, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨mem_univ x, hxA⟩, rfl⟩,
             (mem_compOf G C x x).mpr Relation.ReflTransGen.refl⟩
      by_cases hxBr : x ∈ B ∨ x = r
      · rw [ite_eq_left hxBr]
        rcases hxBr with hxB | rfl
        · obtain ⟨D₀, hD₀, hxN⟩ := Finset.mem_biUnion.mp hxB
          have hx_notD₀ : x ∉ D₀ := fun h => hxU ⟨D₀, hD₀, h⟩
          rcases (Finset.mem_filter.mp hxN).2 with h | ⟨u, hu, hadj⟩
          · exact absurd h hx_notD₀
          · rw [inactive_neighbor_zero (hmemD_active D₀ hD₀ u hu) hx_inact hadj]
        · rw [avoider_root_zero hav]
      · rw [ite_eq_right hxBr]
        exact avoider_inactive_le_one hx_inact
  have hmass_le : mass C ≤ mass (buildPadded G r 𝒟 stk) :=
    Finset.sum_le_sum fun x _ => hC_le x
  have hbuild_eq := buildPadded_mass_int G r 𝒟 stk ⟨helig, hpair⟩ htrap
  omega

/-! ### Part 1b: Lower Bound (Constructing the Padded Avoider) -/

/-- Build the padded avoider from a family of disjoint-closed-neighborhood regions `𝒟`
    and trapped stocks `stk D` supported in each `D ∈ 𝒟`. -/
lemma buildPadded_avoider {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) (𝒟 : Finset (Finset V)) (stk : Finset V → Cfg V)
    (hfam : IsPackingFamily G r 𝒟)
    (htrap : ∀ D ∈ 𝒟, IsTrapped G D (stk D)) :
    Avoider G (buildPadded G r 𝒟 stk) r := by
  let U : Set V := {x | ∃ D ∈ 𝒟, x ∈ D}
  let P : Set V := Uᶜ
  let pad : Cfg V := fun x =>
    if x ∈ 𝒟.biUnion (closedNhd G) ∨ x = r then 0 else 1
  have hbuild_eq : buildPadded G r 𝒟 stk = fun x => (∑ D ∈ 𝒟, stk D x) + pad x := by
    funext x; unfold buildPadded pad
    by_cases hxU : ∃ D ∈ 𝒟, x ∈ D
    · obtain ⟨D₀, hD₀, hxD₀⟩ := hxU
      have hmem : x ∈ 𝒟.biUnion (closedNhd G) :=
        Finset.mem_biUnion.mpr ⟨D₀, hD₀, mem_closedNhd_of_mem G hxD₀⟩
      simp only [ite_eq_left (⟨D₀, hD₀, hxD₀⟩ : ∃ D ∈ 𝒟, x ∈ D), ite_eq_left (Or.inl hmem), add_zero]
      refine Finset.sum_congr rfl fun D hD => ?_
      split_ifs with hxD
      · rfl
      · exact ((htrap D hD).1 x hxD).symm
    · simp only [ite_eq_right hxU]
      have hsum0 : ∑ D ∈ 𝒟, stk D x = 0 :=
        Finset.sum_eq_zero fun D hD => (htrap D hD).1 x (fun hx => hxU ⟨D, hD, hx⟩)
      rw [hsum0, zero_add]
  have hdecomp : ∀ X, ReachFrom G U (buildPadded G r 𝒟 stk) X →
      ∃ stks : Finset V → Cfg V,
        (∀ D ∈ 𝒟, ReachFrom G (D : Set V) (stk D) (stks D)) ∧
        X = fun x => (∑ D ∈ 𝒟, stks D x) + pad x := by
    intro X hX
    induction hX with
    | refl => exact ⟨stk, fun _ _ => Relation.ReflTransGen.refl, hbuild_eq⟩
    | tail _ hs ih =>
      obtain ⟨stks, hstks, hEq⟩ := ih
      cases hs with
      | @fire u v huU hadj hge =>
        obtain ⟨D₀, hD₀, huD₀⟩ := huU
        have hdisj_other : ∀ D ∈ 𝒟, D ≠ D₀ → stks D u = 0 := by
          intro D hD hne
          have hnot_nhd : u ∉ closedNhd G D := fun hmem =>
            Finset.disjoint_left.mp (hfam.2 hD hD₀ hne) hmem (mem_closedNhd_of_mem G huD₀)
          have hnotD : u ∉ D := fun h => hnot_nhd (mem_closedNhd_of_mem G h)
          have hno_adj : ∀ w ∈ (D : Set V), ¬ G.Adj w u := fun w hw hwu =>
            hnot_nhd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inr ⟨w, hw, hwu⟩⟩)
          rw [reachFrom_eq_if_no_adj (hstks D hD) hnotD hno_adj]
          exact (htrap D hD).1 u hnotD
        have hpad_u : pad u = 0 := by
          unfold pad
          have hmem : u ∈ 𝒟.biUnion (closedNhd G) :=
            Finset.mem_biUnion.mpr ⟨D₀, hD₀, mem_closedNhd_of_mem G huD₀⟩
          simp [hmem]
        have hgeD₀ : 2 ≤ stks D₀ u := by
          rw [hEq] at hge
          have hsum_eq : ∑ D ∈ 𝒟, stks D u = stks D₀ u :=
            Finset.sum_eq_single D₀ hdisj_other (fun h => absurd hD₀ h)
          dsimp only at hge
          rw [hsum_eq, hpad_u, add_zero] at hge
          exact hge
        let stks' : Finset V → Cfg V :=
          fun D => if D = D₀ then move (stks D₀) u v else stks D
        refine ⟨stks', ?_, ?_⟩
        · intro D hD; dsimp [stks']
          split_ifs with heq
          · subst heq
            exact Relation.ReflTransGen.tail (hstks D hD) (StepFrom.fire huD₀ hadj hgeD₀)
          · exact hstks D hD
        · rw [hEq]; funext x
          have hsplit : ∑ D ∈ 𝒟, stks D x = stks D₀ x + ∑ D ∈ 𝒟.erase D₀, stks D x :=
            (Finset.add_sum_erase 𝒟 (fun D => stks D x) hD₀).symm
          have hsplit' : ∑ D ∈ 𝒟, stks' D x =
              move (stks D₀) u v x + ∑ D ∈ 𝒟.erase D₀, stks D x := by
            rw [← Finset.add_sum_erase 𝒟 (fun D => stks' D x) hD₀]
            congr 1
            · simp [stks']
            · refine Finset.sum_congr rfl fun D hD => by simp [stks', (Finset.mem_erase.mp hD).1]
          have hrew : (fun y => ∑ D ∈ 𝒟, stks D y + pad y) =
              fun y => stks D₀ y + ((∑ D ∈ 𝒟.erase D₀, stks D y) + pad y) := by
            funext y
            rw [(Finset.add_sum_erase 𝒟 (fun D => stks D y) hD₀).symm, add_assoc]
          rw [hrew, hsplit']
          have hm := move_add_right (stks D₀)
            (fun y => (∑ D ∈ 𝒟.erase D₀, stks D y) + pad y) (v := v) hgeD₀
          have hval := congrFun hm x
          simpa [add_assoc] using hval
  have hPc : Pᶜ = U := compl_compl U
  refine avoider_of_first_departure G P (buildPadded G r 𝒟 stk) r ?_ ?_
  · intro X hrX; rw [hPc] at hrX
    obtain ⟨stks, hstks, hEq⟩ := hdecomp X hrX
    rw [hEq]
    have hpadr : pad r = 0 := by simp [pad]
    have hsumr : ∑ D ∈ 𝒟, stks D r = 0 := by
      refine Finset.sum_eq_zero fun D hD => ?_
      have hnot_nhd : r ∉ closedNhd G D := (hfam.1 D hD).2.2
      have hnotD : r ∉ D := fun h => hnot_nhd (mem_closedNhd_of_mem G h)
      have hno_adj : ∀ w ∈ (D : Set V), ¬ G.Adj w r := fun w hw hwr =>
        hnot_nhd (Finset.mem_filter.mpr ⟨Finset.mem_univ r, Or.inr ⟨w, hw, hwr⟩⟩)
      rw [reachFrom_eq_if_no_adj (hstks D hD) hnotD hno_adj]
      exact (htrap D hD).1 r hnotD
    simp [hpadr, hsumr]
  · intro X hrX p hpP; rw [hPc] at hrX
    obtain ⟨stks, hstks, hEq⟩ := hdecomp X hrX
    rw [hEq]
    by_cases hmem : p ∈ 𝒟.biUnion (closedNhd G)
    · obtain ⟨D₀, hD₀, hpN⟩ := Finset.mem_biUnion.mp hmem
      have hnotD₀ : p ∉ D₀ := fun h => hpP ⟨D₀, hD₀, h⟩
      have hpB : p ∈ bdry G D₀ := Finset.mem_sdiff.mpr ⟨hpN, hnotD₀⟩
      have hothers : ∀ D ∈ 𝒟, D ≠ D₀ → stks D p = 0 := by
        intro D hD hne
        have hnot_nhd : p ∉ closedNhd G D := fun h =>
          Finset.disjoint_left.mp (hfam.2 hD hD₀ hne) h hpN
        have hnotD : p ∉ D := fun h => hnot_nhd (mem_closedNhd_of_mem G h)
        have hno_adj : ∀ w ∈ (D : Set V), ¬ G.Adj w p := fun w hw hwp =>
          hnot_nhd (Finset.mem_filter.mpr ⟨Finset.mem_univ p, Or.inr ⟨w, hw, hwp⟩⟩)
        rw [reachFrom_eq_if_no_adj (hstks D hD) hnotD hno_adj]
        exact (htrap D hD).1 p hnotD
      have hsum_eq : ∑ D ∈ 𝒟, stks D p = stks D₀ p :=
        Finset.sum_eq_single D₀ hothers (fun h => absurd hD₀ h)
      have hpad_p : pad p = 0 := by
        unfold pad; exact ite_eq_left (Or.inl hmem)
      dsimp only
      rw [hsum_eq, hpad_p, add_zero]
      by_contra hge2; push Not at hge2
      exact (htrap D₀ hD₀).2 p hpB ⟨stks D₀, hstks D₀ hD₀, hge2⟩
    · have hsum0 : ∑ D ∈ 𝒟, stks D p = 0 := by
        refine Finset.sum_eq_zero fun D hD => ?_
        have hnot_nhd : p ∉ closedNhd G D := fun h => hmem (Finset.mem_biUnion.mpr ⟨D, hD, h⟩)
        have hnotD : p ∉ D := fun h => hnot_nhd (mem_closedNhd_of_mem G h)
        have hno_adj : ∀ w ∈ (D : Set V), ¬ G.Adj w p := fun w hw hwp =>
          hnot_nhd (Finset.mem_filter.mpr ⟨Finset.mem_univ p, Or.inr ⟨w, hw, hwp⟩⟩)
        rw [reachFrom_eq_if_no_adj (hstks D hD) hnotD hno_adj]
        exact (htrap D hD).1 p hnotD
      dsimp only; rw [hsum0, zero_add]; unfold pad; split_ifs <;> omega

theorem packing_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) (p : ℕ) (hp : IsRootedPebblingBound G r p)
    (𝒟 : Finset (Finset V)) (stk : Finset V → Cfg V)
    (hfam : IsPackingFamily G r 𝒟)
    (htrap : ∀ D ∈ 𝒟, IsTrapped G D (stk D)) :
    ∑ D ∈ 𝒟, ((mass (stk D) : ℤ) - ((closedNhd G D).card : ℤ)) ≤
      (p : ℤ) - (Fintype.card V : ℤ) := by
  have hav := buildPadded_avoider G r 𝒟 stk hfam htrap
  have hmass_lt : mass (buildPadded G r 𝒟 stk) < p := by
    by_contra hge; push Not at hge
    exact hav (hp _ hge)
  have hEq := buildPadded_mass_int G r 𝒟 stk hfam htrap
  omega

/-- Exact algebraic surplus identity for Corollary 3:
    `pq - gh = h(p - g) + g(q - h) + (p - g)(q - h)`. -/
theorem product_surplus_identity (g h p q : ℤ) :
    p * q - g * h = h * (p - g) + g * (q - h) + (p - g) * (q - h) := by
  ring

/-! ### Part 2: Exact Class-0 Characterization (Theorem 1 Corollary) -/

/-- Theorem 1 (local Class-0 characterization):
    `(G, r)` is Class 0 if and only if every eligible connected region `D` with `r ∉ N[D]`
    has every trapped stock of mass at most `|N[D]|`. -/
theorem class0_iff_firing_packing {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    Class0At G r ↔
      ∀ (D : Finset V) (C : Cfg V), IsEligible G r D → IsTrapped G D C →
        mass C ≤ (closedNhd G D).card := by
  constructor
  · intro hc0 D C hElig hTrap
    have hlow := packing_lower_bound G r (Fintype.card V) hc0.1 {D}
      (fun _ => C)
      ⟨fun D' hD' => by simp only [mem_singleton] at hD'; rwa [hD'],
       by simp [Set.pairwiseDisjoint_singleton]⟩
      (fun D' hD' => by simp only [mem_singleton] at hD'; rwa [hD'])
    simp only [Finset.sum_singleton] at hlow
    omega
  · intro hcap
    refine ⟨?_, ?_⟩
    · intro C hmass
      by_contra hav
      obtain ⟨𝒟, stk, hfam, htrap, hup⟩ := packing_upper_bound G r C hav
      have hsum_le : ∑ D ∈ 𝒟, ((mass (stk D) : ℤ) - ((closedNhd G D).card : ℤ)) ≤ 0 := by
        calc ∑ D ∈ 𝒟, ((mass (stk D) : ℤ) - ((closedNhd G D).card : ℤ))
            ≤ ∑ _D ∈ 𝒟, (0 : ℤ) := Finset.sum_le_sum fun D hD => by
                have := hcap D (stk D) (hfam.1 D hD) (htrap D hD); omega
          _ = 0 := by simp
      omega
    · intro q hq hb
      have := card_le_rooted_pebbling G r q hb
      omega

/-- Exact packing formula (Theorem 1):
    `p = π(G, r)` iff `p - |V|` is the maximum of `∑ (mass (stk D) - |N[D]|)` over all
    valid packing families `𝒟` and trapped stocks `stk`. -/
theorem exact_packing_formula {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (p : ℕ) :
    IsExactRootedPebbling G r p ↔
      (∀ (𝒟 : Finset (Finset V)) (stk : Finset V → Cfg V),
        IsPackingFamily G r 𝒟 → (∀ D ∈ 𝒟, IsTrapped G D (stk D)) →
        ∑ D ∈ 𝒟, ((mass (stk D) : ℤ) - ((closedNhd G D).card : ℤ)) ≤
          (p : ℤ) - (Fintype.card V : ℤ)) ∧
      (∃ (𝒟 : Finset (Finset V)) (stk : Finset V → Cfg V),
        IsPackingFamily G r 𝒟 ∧ (∀ D ∈ 𝒟, IsTrapped G D (stk D)) ∧
        ∑ D ∈ 𝒟, ((mass (stk D) : ℤ) - ((closedNhd G D).card : ℤ)) =
          (p : ℤ) - (Fintype.card V : ℤ)) := by
  constructor
  · intro hp
    refine ⟨fun 𝒟 stk hf ht => packing_lower_bound G r p hp.1 𝒟 stk hf ht, ?_⟩
    have hge_card := card_le_rooted_pebbling G r p hp.1
    by_cases heq : p = Fintype.card V
    · refine ⟨∅, fun _ => fun _ => 0,
              ⟨fun _ h => absurd h (notMem_empty _), by simp⟩,
              fun _ h => absurd h (notMem_empty _), ?_⟩
      simp [heq]
    · have hlt : p - 1 < p := by omega
      have hnot := hp.2 (p - 1) hlt
      unfold IsRootedPebblingBound at hnot
      push Not at hnot
      obtain ⟨C, hCmass, hav⟩ := hnot
      obtain ⟨𝒟, stk, hfam, htrap, hup⟩ := packing_upper_bound G r C hav
      have hlow := packing_lower_bound G r p hp.1 𝒟 stk hfam htrap
      refine ⟨𝒟, stk, hfam, htrap, ?_⟩
      omega
  · rintro ⟨hupper, 𝒟, stk, hfam, htrap, heq⟩
    refine ⟨?_, ?_⟩
    · intro C hCmass
      by_contra hav
      obtain ⟨𝒟', stk', hfam', htrap', hup'⟩ := packing_upper_bound G r C hav
      have hbd := hupper 𝒟' stk' hfam' htrap'
      omega
    · intro q hq hqb
      have hlow := packing_lower_bound G r q hqb 𝒟 stk hfam htrap
      omega

end PaperT.Packing
