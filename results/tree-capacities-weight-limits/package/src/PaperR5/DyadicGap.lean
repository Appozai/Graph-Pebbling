import PaperR5.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp extremal gap of all dyadic tree weight cuts

For any `n`-vertex rooted tree `T` with root `r` and board `C` satisfying `C r = 0`,
assume that for every ancestor-closed vertex set `S ∋ r`:
  `∑_{v ∈ S \ {r}} 2^{-d(r,v)} (C v - 1) ≤ 0`.

Define the continuous branch excess `F_v = max(0, (C v - 1 + ∑_c F_c) / 2)`.
We prove:
1. The full family of ancestor-closed dyadic cuts holds iff `F_c = 0` for every child `c` of `r`.
2. By bottom-up induction, `q_v - F_v ≤ (n_v + 1) / 4`, where `q_v = ⌊(C v + ∑_c q_c)/2⌋` and
   `n_v` is the subtree size at `v`.
3. Consequently `q_c ≥ 1 → n_c ≥ 4 q_c - 1 ≥ 3 q_c`, so the exact root harvest obeys
   `harvest T C r ≤ ⌊(n - 1) / 3⌋`.
4. For every `n ≥ 1` (including `n = 1, 2, 3`), equality is attained by attaching
   `⌊(n - 1) / 3⌋` disjoint 3-vertex forks (empty child + two grandchildren carrying 2 each)
   and padding with empty root leaves.
-/

namespace PaperR5

universe u

namespace RootedTree

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- `S` is ancestor-closed containing the root `T.root`. -/
def AncClosed (T : RootedTree V) (S : Finset V) : Prop :=
  T.root ∈ S ∧ ∀ u v, u ∈ S → T.parent u = some v → v ∈ S

/-- `S` is a downward branch anchored at `v`: `v ∈ S`, `S ⊆ T.subtree v`, and
every `u ∈ S \ {v}` has its parent in `S`. -/
def DownBranch (T : RootedTree V) (v : V) (S : Finset V) : Prop :=
  v ∈ S ∧ S ⊆ T.subtree v ∧ ∀ u p, u ∈ S → u ≠ v → T.parent u = some p → p ∈ S

/-- The full family of ancestor-closed dyadic tree weight cuts. -/
def AncClosedCuts (T : RootedTree V) (C : Config V) : Prop :=
  ∀ S : Finset V, T.AncClosed S →
    ∑ v ∈ S.erase T.root, ((1 : ℚ) / (2 : ℚ) ^ T.depth v) * ((C v : ℚ) - 1) ≤ 0

/-- Continuous branch excess `F_v = max(0, (C v - 1 + ∑_c F_c) / 2)`. -/
def contExcess (T : RootedTree V) (C : Config V) : V → ℚ :=
  T.recBottomUp fun v rec =>
    max 0 (((C v : ℚ) - 1 + ∑ c ∈ (T.children v).attach, rec c.val c.property) / 2)

lemma contExcess_eq (T : RootedTree V) (C : Config V) (v : V) :
    T.contExcess C v =
      max 0 (((C v : ℚ) - 1 + ∑ c ∈ T.children v, T.contExcess C c) / 2) := by
  unfold contExcess
  rw [recBottomUp_eq]
  congr 3
  exact Finset.sum_attach (T.children v)
    (fun c => T.recBottomUp (fun v rec =>
      max 0 (((C v : ℚ) - 1 + ∑ c ∈ (T.children v).attach, rec c.val c.property) / 2)) c)

private lemma qsum_div {α : Type*} (S : Finset α) (f : α → ℚ) (d : ℚ) :
    (∑ x ∈ S, f x) / d = ∑ x ∈ S, f x / d := by
  simp_rw [div_eq_mul_inv, Finset.sum_mul]

lemma contExcess_nonneg (T : RootedTree V) (C : Config V) (v : V) :
    0 ≤ T.contExcess C v := by
  rw [contExcess_eq]; exact le_max_left _ _

/-- Normalized branch score anchored at `v`:
`∑_{u ∈ S} 2^{-(1 + d(u) - d(v))} (C u - 1)`. -/
def branchScore (T : RootedTree V) (C : Config V) (v : V) (S : Finset V) : ℚ :=
  ∑ u ∈ S, ((1 : ℚ) / (2 : ℚ) ^ (1 + (T.depth u - T.depth v))) * ((C u : ℚ) - 1)

lemma branchScore_child_eq (T : RootedTree V) (C : Config V) {v c : V}
    (hc : c ∈ T.children v) (S : Finset V) (hsub : S ⊆ T.subtree c) :
    T.branchScore C v S = T.branchScore C c S / 2 := by
  unfold branchScore
  rw [qsum_div]
  apply Finset.sum_congr rfl
  intro u hu
  have hd_u : T.depth c ≤ T.depth u := isDesc_depth_le ((T.mem_subtree_iff c u).mp (hsub hu))
  have hd_c : T.depth c = T.depth v + 1 := T.hdepth c v (mem_children.mp hc)
  have hexp : 1 + (T.depth u - T.depth v) = (1 + (T.depth u - T.depth c)) + 1 := by omega
  rw [hexp, pow_succ]
  ring

/-- Exact characterization of `contExcess`:
for every `v`, `F_v ≥ branchScore v S` for every down-branch `S` anchored at `v`,
and whenever `F_v > 0` some down-branch attains `F_v`. -/
lemma branchScore_le_contExcess (T : RootedTree V) (C : Config V) :
    ∀ v (S : Finset V), T.DownBranch v S → T.branchScore C v S ≤ T.contExcess C v := by
  refine T.induction_bottom_up (P := fun v =>
    ∀ S, T.DownBranch v S → T.branchScore C v S ≤ T.contExcess C v) fun v ih => ?_
  intro S ⟨hvS, hSsub, hScl⟩
  have hpart : S = insert v ((T.children v).biUnion fun c => S ∩ T.subtree c) := by
    ext u
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro huS
      rcases isDesc_cases ((T.mem_subtree_iff v u).mp (hSsub huS)) with rfl | ⟨c, hc, hcu⟩
      · left; rfl
      · right; exact ⟨c, hc, huS, (T.mem_subtree_iff c u).mpr hcu⟩
    · rintro (rfl | ⟨_, _, huS, _⟩)
      · exact hvS
      · exact huS
  have hpw : (T.children v : Set V).PairwiseDisjoint (fun c => S ∩ T.subtree c) := by
    intro c₁ h1 c₂ h2 hne
    change Disjoint (S ∩ T.subtree c₁) (S ∩ T.subtree c₂)
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact hne (isDesc_children_disjoint h1 h2
      ((T.mem_subtree_iff c₁ u).mp (Finset.mem_inter.mp hu1).2)
      ((T.mem_subtree_iff c₂ u).mp (Finset.mem_inter.mp hu2).2))
  have hnotin : v ∉ (T.children v).biUnion (fun c => S ∩ T.subtree c) := by
    rw [Finset.mem_biUnion]
    rintro ⟨c, hc, hvc⟩
    have hd := isDesc_depth_le ((T.mem_subtree_iff c v).mp (Finset.mem_inter.mp hvc).2)
    have := T.hdepth c v (mem_children.mp hc); omega
  have hsum : T.branchScore C v S =
      ((C v : ℚ) - 1) / 2 + ∑ c ∈ T.children v, T.branchScore C v (S ∩ T.subtree c) := by
    unfold branchScore
    conv_lhs => rw [hpart]
    rw [Finset.sum_insert hnotin, Finset.sum_biUnion hpw]
    simp only [Nat.sub_self, Nat.add_zero, pow_one]
    ring
  have hchild : ∀ c ∈ T.children v,
      T.branchScore C v (S ∩ T.subtree c) ≤ T.contExcess C c / 2 := by
    intro c hc
    by_cases hempty : (S ∩ T.subtree c) = ∅
    · rw [hempty]; unfold branchScore; simp
      exact div_nonneg (T.contExcess_nonneg C c) (by norm_num)
    · have hne : (S ∩ T.subtree c).Nonempty := Finset.ne_empty_iff_nonempty.mp hempty
      have hc_mem : c ∈ S ∩ T.subtree c := by
        rcases hne with ⟨u, hu⟩
        have huS := (Finset.mem_inter.mp hu).1
        have huc := (T.mem_subtree_iff c u).mp (Finset.mem_inter.mp hu).2
        have hwalk_up : ∀ x, T.IsDesc c x → x ∈ S → c ∈ S := by
          intro x hx
          induction hx with
          | refl => exact id
          | @tail b d hcb hstep ihw =>
            intro hdS
            have hne_dv : d ≠ v := by
              intro heq; subst heq
              have := isDesc_depth_le hcb
              have := T.hdepth d b hstep
              have := T.hdepth c d (mem_children.mp hc); omega
            exact ihw (hScl d b hdS hne_dv hstep)
        exact Finset.mem_inter.mpr ⟨hwalk_up u huc huS,
          (T.mem_subtree_iff c c).mpr (isDesc_refl T c)⟩
      have hdb : T.DownBranch c (S ∩ T.subtree c) := by
        refine ⟨hc_mem, Finset.inter_subset_right, ?_⟩
        intro u p hu huc hp
        have huS := (Finset.mem_inter.mp hu).1
        have hu_sub := (T.mem_subtree_iff c u).mp (Finset.mem_inter.mp hu).2
        have hne_uv : u ≠ v := by
          intro heq; subst heq
          have := isDesc_depth_le hu_sub
          have := T.hdepth c u (mem_children.mp hc); omega
        have hpS : p ∈ S := hScl u p huS hne_uv hp
        have hp_sub : T.IsDesc c p := by
          rcases hu_sub.cases_tail with rfl | ⟨b, hcb, hbstep⟩
          · exact absurd rfl huc
          · rw [hp] at hbstep; cases Option.some.inj hbstep; exact hcb
        exact Finset.mem_inter.mpr ⟨hpS, (T.mem_subtree_iff c p).mpr hp_sub⟩
      rw [T.branchScore_child_eq C hc _ Finset.inter_subset_right]
      exact div_le_div_of_nonneg_right (ih c hc _ hdb) (by norm_num)
  rw [hsum, contExcess_eq]
  have hle_sum : ∑ c ∈ T.children v, T.branchScore C v (S ∩ T.subtree c) ≤
      (∑ c ∈ T.children v, T.contExcess C c) / 2 := by
    rw [qsum_div]
    exact Finset.sum_le_sum hchild
  calc ((C v : ℚ) - 1) / 2 + ∑ c ∈ T.children v, T.branchScore C v (S ∩ T.subtree c)
      ≤ ((C v : ℚ) - 1) / 2 + (∑ c ∈ T.children v, T.contExcess C c) / 2 := by linarith
    _ = ((C v : ℚ) - 1 + ∑ c ∈ T.children v, T.contExcess C c) / 2 := by ring
    _ ≤ max 0 (((C v : ℚ) - 1 + ∑ c ∈ T.children v, T.contExcess C c) / 2) := le_max_right _ _

lemma exists_downBranch_eq_contExcess (T : RootedTree V) (C : Config V) :
    ∀ v, 0 < T.contExcess C v →
      ∃ S : Finset V, T.DownBranch v S ∧ T.branchScore C v S = T.contExcess C v := by
  refine T.induction_bottom_up (P := fun v =>
    0 < T.contExcess C v →
      ∃ S : Finset V, T.DownBranch v S ∧ T.branchScore C v S = T.contExcess C v) fun v ih => ?_
  intro hpos
  have heq : T.contExcess C v =
      ((C v : ℚ) - 1 + ∑ c ∈ T.children v, T.contExcess C c) / 2 := by
    have := T.contExcess_eq C v
    rw [this] at hpos ⊢
    exact max_eq_right (by by_contra hlt; push Not at hlt; rw [max_eq_left (le_of_lt hlt)] at hpos; linarith)
  have hch : ∀ c ∈ T.children v,
      ∃ Sc : Finset V, Sc ⊆ T.subtree c ∧
        (∀ u p, u ∈ Sc → u ≠ c → T.parent u = some p → p ∈ Sc) ∧
        (Sc.Nonempty → c ∈ Sc) ∧
        T.branchScore C c Sc = T.contExcess C c := by
    intro c hc
    by_cases hcpos : 0 < T.contExcess C c
    · rcases ih c hc hcpos with ⟨Sc, ⟨hcS, hsub, hcl⟩, hsc⟩
      exact ⟨Sc, hsub, hcl, fun _ => hcS, hsc⟩
    · have hc0 : T.contExcess C c = 0 := le_antisymm (not_lt.mp hcpos) (T.contExcess_nonneg C c)
      refine ⟨∅, Finset.empty_subset _, fun _ _ h => by simp at h, fun h => by simp at h, ?_⟩
      unfold branchScore; simp [hc0]
  classical
  choose Sc hSc using hch
  let S : Finset V := insert v ((T.children v).attach.biUnion fun c => Sc c.val c.property)
  have hpw : ((T.children v).attach : Set {c // c ∈ T.children v}).PairwiseDisjoint
      (fun c => Sc c.val c.property) := by
    intro c₁ _ c₂ _ hne
    change Disjoint (Sc c₁.val c₁.property) (Sc c₂.val c₂.property)
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact hne (Subtype.ext (isDesc_children_disjoint c₁.property c₂.property
      ((T.mem_subtree_iff c₁.val u).mp ((hSc c₁.val c₁.property).1 hu1))
      ((T.mem_subtree_iff c₂.val u).mp ((hSc c₂.val c₂.property).1 hu2))))
  have hnotin : v ∉ (T.children v).attach.biUnion (fun c => Sc c.val c.property) := by
    rw [Finset.mem_biUnion]
    rintro ⟨⟨c, hc⟩, _, hvc⟩
    have hd := isDesc_depth_le ((T.mem_subtree_iff c v).mp ((hSc c hc).1 hvc))
    have := T.hdepth c v (mem_children.mp hc); omega
  refine ⟨S, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact Finset.mem_insert_self v _
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact (T.mem_subtree_iff u u).mpr (isDesc_refl T u)
    · rcases Finset.mem_biUnion.mp hu' with ⟨⟨c, hc⟩, _, huc⟩
      exact (T.mem_subtree_iff v u).mpr
        (isDesc_trans (isDesc_child T hc) ((T.mem_subtree_iff c u).mp ((hSc c hc).1 huc)))
  · intro u p hu hne hp
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact absurd rfl hne
    · rcases Finset.mem_biUnion.mp hu' with ⟨⟨c, hc⟩, _, huc⟩
      by_cases huc_eq : u = c
      · subst huc_eq
        have : p = v := Option.some.inj (hp.symm.trans (mem_children.mp hc))
        subst this; exact Finset.mem_insert_self p _
      · have hpSc : p ∈ Sc c hc := (hSc c hc).2.1 u p huc huc_eq hp
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _, hpSc⟩)
  · rw [heq]
    unfold branchScore
    change ∑ u ∈ insert v ((T.children v).attach.biUnion fun c => Sc c.val c.property), _ = _
    rw [Finset.sum_insert hnotin, Finset.sum_biUnion hpw]
    simp only [Nat.sub_self, Nat.add_zero, pow_one]
    have hsum_eq : ∑ c ∈ (T.children v).attach,
        ∑ u ∈ Sc c.val c.property,
          ((1 : ℚ) / (2 : ℚ) ^ (1 + (T.depth u - T.depth v))) * ((C u : ℚ) - 1) =
        ∑ c ∈ T.children v, T.contExcess C c / 2 := by
      have : ∀ c ∈ (T.children v).attach,
          ∑ u ∈ Sc c.val c.property,
            ((1 : ℚ) / (2 : ℚ) ^ (1 + (T.depth u - T.depth v))) * ((C u : ℚ) - 1) =
          T.contExcess C c.val / 2 := by
        rintro ⟨c, hc⟩ _
        change T.branchScore C v (Sc c hc) = T.contExcess C c / 2
        rw [T.branchScore_child_eq C hc (Sc c hc) (hSc c hc).1, (hSc c hc).2.2.2]
      rw [Finset.sum_congr rfl this]
      exact Finset.sum_attach (T.children v) (fun c => T.contExcess C c / 2)
    rw [hsum_eq, ← qsum_div]
    ring

/-- **Continuous compression equivalence:** all ancestor-closed dyadic tree weight cuts
hold if and only if `contExcess T C c = 0` for every child `c` of the root. -/
theorem dyadic_cuts_iff_F_eq_zero (T : RootedTree V) (C : Config V) :
    T.AncClosedCuts C ↔ ∀ c ∈ T.children T.root, T.contExcess C c = 0 := by
  have hscore_eq : ∀ c ∈ T.children T.root, ∀ S : Finset V, S ⊆ T.subtree c →
      ∑ u ∈ S, ((1 : ℚ) / (2 : ℚ) ^ T.depth u) * ((C u : ℚ) - 1) = T.branchScore C c S := by
    intro c hc S hsub
    unfold branchScore
    apply Finset.sum_congr rfl
    intro u hu
    have hdc : T.depth c = 1 := by
      have := T.hdepth c T.root (mem_children.mp hc); rw [T.hdepth_root] at this; exact this
    have hdu : T.depth c ≤ T.depth u := isDesc_depth_le ((T.mem_subtree_iff c u).mp (hsub hu))
    have hexp : 1 + (T.depth u - T.depth c) = T.depth u := by omega
    rw [hexp]
  constructor
  · intro hcuts c hc
    apply le_antisymm _ (T.contExcess_nonneg C c)
    by_contra hlt; push Not at hlt
    rcases T.exists_downBranch_eq_contExcess C c hlt with ⟨Sc, ⟨hcS, hsub, hcl⟩, hsc⟩
    let S := insert T.root Sc
    have hanc : T.AncClosed S := by
      refine ⟨Finset.mem_insert_self T.root Sc, ?_⟩
      intro u p hu hp
      rcases Finset.mem_insert.mp hu with rfl | huSc
      · rw [T.hroot] at hp; cases hp
      · by_cases huc : u = c
        · subst huc
          have : p = T.root := Option.some.inj (hp.symm.trans (mem_children.mp hc))
          subst this; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hcl u p huSc huc hp)
    have hnotin : T.root ∉ Sc := fun hr => by
      have := isDesc_depth_le ((T.mem_subtree_iff c T.root).mp (hsub hr))
      have := T.hdepth c T.root (mem_children.mp hc); omega
    have herase : S.erase T.root = Sc := Finset.erase_insert hnotin
    have hbound := hcuts S hanc
    rw [herase, hscore_eq c hc Sc hsub, hsc] at hbound
    linarith
  · intro hzero S ⟨hrS, hScl⟩
    have hpart : S.erase T.root = (T.children T.root).biUnion fun c => S ∩ T.subtree c := by
      ext u
      simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · rintro ⟨hne, huS⟩
        rcases isDesc_cases (isDesc_root T u) with rfl | ⟨c, hc, hcu⟩
        · exact absurd rfl hne
        · exact ⟨c, hc, huS, (T.mem_subtree_iff c u).mpr hcu⟩
      · rintro ⟨c, hc, huS, huc⟩
        have hne : u ≠ T.root := fun heq => by
          subst heq
          have := isDesc_depth_le ((T.mem_subtree_iff c T.root).mp huc)
          have := T.hdepth c T.root (mem_children.mp hc); omega
        exact ⟨hne, huS⟩
    have hpw : (T.children T.root : Set V).PairwiseDisjoint (fun c => S ∩ T.subtree c) := by
      intro c₁ h1 c₂ h2 hne
      change Disjoint (S ∩ T.subtree c₁) (S ∩ T.subtree c₂)
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact hne (isDesc_children_disjoint h1 h2
        ((T.mem_subtree_iff c₁ u).mp (Finset.mem_inter.mp hu1).2)
        ((T.mem_subtree_iff c₂ u).mp (Finset.mem_inter.mp hu2).2))
    rw [hpart, Finset.sum_biUnion hpw]
    apply Finset.sum_nonpos
    intro c hc
    rw [hscore_eq c hc _ Finset.inter_subset_right]
    by_cases hempty : S ∩ T.subtree c = ∅
    · rw [hempty]; unfold branchScore; simp
    · have hne : (S ∩ T.subtree c).Nonempty := Finset.ne_empty_iff_nonempty.mp hempty
      have hc_mem : c ∈ S ∩ T.subtree c := by
        rcases hne with ⟨u, hu⟩
        have huS := (Finset.mem_inter.mp hu).1
        have huc := (T.mem_subtree_iff c u).mp (Finset.mem_inter.mp hu).2
        have hwalk : ∀ x, T.IsDesc c x → x ∈ S → c ∈ S := by
          intro x hx
          induction hx with
          | refl => exact id
          | @tail b d _ hstep ihw => intro hdS; exact ihw (hScl d b hdS hstep)
        exact Finset.mem_inter.mpr ⟨hwalk u huc huS, (T.mem_subtree_iff c c).mpr (isDesc_refl T c)⟩
      have hdb : T.DownBranch c (S ∩ T.subtree c) := by
        refine ⟨hc_mem, Finset.inter_subset_right, ?_⟩
        intro u p hu huc hp
        have huS := (Finset.mem_inter.mp hu).1
        have huc_desc := (T.mem_subtree_iff c u).mp (Finset.mem_inter.mp hu).2
        have hp_desc : T.IsDesc c p := by
          rcases huc_desc.cases_tail with rfl | ⟨b, hcb, hbstep⟩
          · exact absurd rfl huc
          · rw [hp] at hbstep; cases Option.some.inj hbstep; exact hcb
        exact Finset.mem_inter.mpr ⟨hScl u p huS hp, (T.mem_subtree_iff c p).mpr hp_desc⟩
      calc T.branchScore C c (S ∩ T.subtree c)
          ≤ T.contExcess C c := T.branchScore_le_contExcess C c _ hdb
        _ = 0 := hzero c hc

/-- **Key gap inequality:** `q_v - F_v ≤ (n_v + 1) / 4` at every vertex `v`. -/
theorem output_sub_contExcess_le (T : RootedTree V) (C : Config V) :
    ∀ v : V, (T.output C v : ℚ) - T.contExcess C v ≤ ((T.subtreeSize v : ℚ) + 1) / 4 := by
  refine T.induction_bottom_up fun v ih => ?_
  have hqv : (T.output C v : ℚ) ≤
      ((C v : ℚ) + ∑ c ∈ T.children v, (T.output C c : ℚ)) / 2 := by
    have hnat : 2 * T.output C v ≤ C v + ∑ c ∈ T.children v, T.output C c := by
      rw [T.output_eq C v]; exact Nat.mul_div_le _ _
    have hq : (2 : ℚ) * (T.output C v : ℚ) ≤
        (C v : ℚ) + ∑ c ∈ T.children v, (T.output C c : ℚ) := by
      exact_mod_cast hnat
    linarith
  have hFv : ((C v : ℚ) - 1 + ∑ c ∈ T.children v, T.contExcess C c) / 2 ≤ T.contExcess C v := by
    rw [T.contExcess_eq C v]; exact le_max_right _ _
  have hsum_diff : ∑ c ∈ T.children v, ((T.output C c : ℚ) - T.contExcess C c) ≤
      ∑ c ∈ T.children v, (T.subtreeSize c : ℚ) / 2 := by
    apply Finset.sum_le_sum
    intro c hc
    have h1 : (1 : ℚ) ≤ (T.subtreeSize c : ℚ) := by exact_mod_cast T.one_le_subtreeSize c
    have hih := ih c hc
    linarith
  have hsub_eq : ∑ c ∈ T.children v, ((T.output C c : ℚ) - T.contExcess C c) =
      (∑ c ∈ T.children v, (T.output C c : ℚ)) - (∑ c ∈ T.children v, T.contExcess C c) :=
    Finset.sum_sub_distrib _ _
  have hsz : (T.subtreeSize v : ℚ) = 1 + ∑ c ∈ T.children v, (T.subtreeSize c : ℚ) := by
    exact_mod_cast T.subtreeSize_eq v
  have hhalf_sum : ∑ c ∈ T.children v, (T.subtreeSize c : ℚ) / 2 =
      (∑ c ∈ T.children v, (T.subtreeSize c : ℚ)) / 2 :=
    (qsum_div _ _ _).symm
  linarith

/-- **Theorem 5 (Upper bound):** Under all ancestor-closed dyadic cuts with
`C r = 0`, the exact root harvest is at most `⌊(|V| - 1) / 3⌋`. -/
theorem dyadic_gap_upper_bound (T : RootedTree V) (C : Config V)
    (hr : C T.root = 0) (hcuts : T.AncClosedCuts C) :
    T.harvest C T.root ≤ (Fintype.card V - 1) / 3 := by
  have hF0 := (T.dyadic_cuts_iff_F_eq_zero C).mp hcuts
  have hchild : ∀ c ∈ T.children T.root, 3 * T.output C c ≤ T.subtreeSize c := by
    intro c hc
    have hgap := T.output_sub_contExcess_le C c
    rw [hF0 c hc, sub_zero] at hgap
    have h4 : (4 : ℚ) * (T.output C c : ℚ) ≤ (T.subtreeSize c : ℚ) + 1 := by linarith
    have h4n : 4 * T.output C c ≤ T.subtreeSize c + 1 := by exact_mod_cast h4
    have h1 := T.one_le_subtreeSize c
    omega
  have hsum : 3 * T.harvest C T.root ≤ Fintype.card V - 1 := by
    have hhr : T.harvest C T.root = ∑ c ∈ T.children T.root, T.output C c := by
      rw [T.harvest_eq C T.root, hr, Nat.zero_add]; rfl
    rw [hhr, Finset.mul_sum]
    calc ∑ c ∈ T.children T.root, 3 * T.output C c
        ≤ ∑ c ∈ T.children T.root, T.subtreeSize c := Finset.sum_le_sum hchild
      _ = T.subtreeSize T.root - 1 := T.sum_children_subtreeSize T.root
      _ = Fintype.card V - 1 := by rw [T.subtreeSize_root]
  omega

end RootedTree

/-! ## Explicit sharpness construction for every `n ≥ 1` -/

/-- The extremal `n`-vertex rooted tree: `k = (n - 1) / 3` disjoint 3-vertex forks
`(3i+1) — {3i+2, 3i+3}` attached to root `0`, plus `(n - 1) % 3` empty root leaves. -/
def sharpTree (n : ℕ) (hn : 1 ≤ n) : RootedTree (Fin n) where
  root := ⟨0, hn⟩
  parent := fun v =>
    let k := (n - 1) / 3
    if v.val = 0 then none
    else if v.val ≤ 3 * k then
      if v.val % 3 = 1 then some ⟨0, hn⟩
      else if v.val % 3 = 2 then some ⟨v.val - 1, by omega⟩
      else some ⟨v.val - 2, by omega⟩
    else some ⟨0, hn⟩
  depth := fun v =>
    let k := (n - 1) / 3
    if v.val = 0 then 0
    else if v.val ≤ 3 * k then
      if v.val % 3 = 1 then 1 else 2
    else 1
  hroot := by simp
  hparent_some := fun v hv => by
    have h0 : v.val ≠ 0 := fun h => hv (Fin.ext h)
    dsimp only
    rw [ite_eq_right h0]
    split_ifs <;> rfl
  hdepth_root := by simp
  hdepth := fun u v hp => by
    dsimp only at hp ⊢
    by_cases hu0 : u.val = 0
    · simp [hu0] at hp
    · rw [ite_eq_right hu0] at hp ⊢
      by_cases huf : u.val ≤ 3 * ((n - 1) / 3)
      · rw [ite_eq_left huf] at hp ⊢
        by_cases h1 : u.val % 3 = 1
        · rw [ite_eq_left h1] at hp ⊢; injection hp with hv; subst hv; simp
        · rw [ite_eq_right h1] at hp ⊢
          by_cases h2 : u.val % 3 = 2
          · rw [ite_eq_left h2] at hp
            injection hp with hv; subst hv
            dsimp only
            have hv0 : u.val - 1 ≠ 0 := by omega
            have hvf : u.val - 1 ≤ 3 * ((n - 1) / 3) := by omega
            have hvm : (u.val - 1) % 3 = 1 := by omega
            simp [hv0, hvf, hvm]
          · rw [ite_eq_right h2] at hp
            injection hp with hv; subst hv
            dsimp only
            have hv0 : u.val - 2 ≠ 0 := by omega
            have hvf : u.val - 2 ≤ 3 * ((n - 1) / 3) := by omega
            have hvm : (u.val - 2) % 3 = 1 := by omega
            simp [hv0, hvf, hvm]
      · rw [ite_eq_right huf] at hp ⊢; injection hp with hv; subst hv; simp

/-- Helper: `sharpTree` parent value equation for nonroot vertices. -/
private lemma sharpTree_parent_val {n : ℕ} (hn : 1 ≤ n) {u p : Fin n}
    (hp : (sharpTree n hn).parent u = some p) :
    u.val ≠ 0 ∧
    (if u.val ≤ 3 * ((n - 1) / 3) then
      if u.val % 3 = 1 then p.val = 0
      else if u.val % 3 = 2 then p.val = u.val - 1
      else p.val = u.val - 2
     else p.val = 0) := by
  dsimp only [sharpTree] at hp
  by_cases hu0 : u.val = 0
  · simp [hu0] at hp
  · refine ⟨hu0, ?_⟩
    rw [ite_eq_right hu0] at hp
    split_ifs at hp ⊢ <;> (injection hp with h; exact congrArg Fin.val h.symm)

private lemma sharpTree_children_forkRoot {n : ℕ} (hn : 1 ≤ n) {c : Fin n}
    (hc1 : 1 ≤ c.val) (hc2 : c.val ≤ 3 * ((n - 1) / 3)) (hmod1 : c.val % 3 = 1) :
    (sharpTree n hn).children c =
      {⟨c.val + 1, by omega⟩, ⟨c.val + 2, by omega⟩} := by
  ext w
  simp only [RootedTree.mem_children, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hw
    rcases sharpTree_parent_val hn hw with ⟨hw0, hcond⟩
    split_ifs at hcond with hwf hm1 hm2
    · omega
    · left; apply Fin.ext; change w.val = c.val + 1; omega
    · right; apply Fin.ext; change w.val = c.val + 2; omega
    · omega
  · rintro (rfl | rfl)
    · dsimp only [sharpTree]
      have hle : c.val + 1 ≤ 3 * ((n - 1) / 3) := by omega
      have h2 : (c.val + 1) % 3 = 2 := by omega
      simp [hle, h2]
    · dsimp only [sharpTree]
      have hle : c.val + 2 ≤ 3 * ((n - 1) / 3) := by omega
      have h1 : (c.val + 2) % 3 ≠ 1 := by omega
      have h2 : (c.val + 2) % 3 ≠ 2 := by omega
      simp [hle, h1, h2]

private lemma sharpTree_children_leaf {n : ℕ} (hn : 1 ≤ n) {g : Fin n} (hg0 : g.val ≠ 0)
    (hleaf : (g.val ≤ 3 * ((n - 1) / 3) ∧ g.val % 3 ≠ 1) ∨ 3 * ((n - 1) / 3) < g.val) :
    (sharpTree n hn).children g = ∅ := by
  ext w
  simp only [RootedTree.mem_children, Finset.notMem_empty, iff_false]
  intro hw
  rcases sharpTree_parent_val hn hw with ⟨hw0, hcond⟩
  split_ifs at hcond with hwf hm1 hm2
  · exact hg0 hcond
  · rcases hleaf with ⟨h1, h2⟩ | hgt <;> omega
  · rcases hleaf with ⟨h1, h2⟩ | hgt <;> omega
  · exact hg0 hcond

/-- The extremal stock on `sharpTree n`: `2` on each fork grandchild, `0` everywhere else. -/
def sharpStock (n : ℕ) : Config (Fin n) := fun v =>
  let k := (n - 1) / 3
  if 1 ≤ v.val ∧ v.val ≤ 3 * k ∧ v.val % 3 ≠ 1 then 2 else 0

lemma sharpStock_root_eq_zero (n : ℕ) (hn : 1 ≤ n) :
    sharpStock n (sharpTree n hn).root = 0 := by
  simp [sharpStock, sharpTree]

lemma sharp_contExcess_root_child (n : ℕ) (hn : 1 ≤ n) :
    ∀ c ∈ (sharpTree n hn).children (sharpTree n hn).root,
      (sharpTree n hn).contExcess (sharpStock n) c = 0 := by
  intro c hc
  rw [RootedTree.mem_children] at hc
  set T := sharpTree n hn
  rcases sharpTree_parent_val hn hc with ⟨hcv, hcond⟩
  by_cases hfork : c.val ≤ 3 * ((n - 1) / 3)
  · have hmod1 : c.val % 3 = 1 := by
      rw [ite_eq_left hfork] at hcond
      split_ifs at hcond with h1 h2
      · exact h1
      · dsimp [T, sharpTree] at hcond; omega
      · dsimp [T, sharpTree] at hcond; omega
    let g1 : Fin n := ⟨c.val + 1, by omega⟩
    let g2 : Fin n := ⟨c.val + 2, by omega⟩
    have hch_eq : T.children c = {g1, g2} :=
      sharpTree_children_forkRoot hn (by omega) hfork hmod1
    have hF_g1 : T.contExcess (sharpStock n) g1 = 1 / 2 := by
      rw [T.contExcess_eq, sharpTree_children_leaf hn (by dsimp [g1]; omega)
        (Or.inl ⟨by dsimp [g1]; omega, by dsimp [g1]; omega⟩)]
      simp only [Finset.sum_empty, add_zero]
      have hs : sharpStock n g1 = 2 := by simp [sharpStock, g1]; omega
      rw [hs]; norm_num
    have hF_g2 : T.contExcess (sharpStock n) g2 = 1 / 2 := by
      rw [T.contExcess_eq, sharpTree_children_leaf hn (by dsimp [g2]; omega)
        (Or.inl ⟨by dsimp [g2]; omega, by dsimp [g2]; omega⟩)]
      simp only [Finset.sum_empty, add_zero]
      have hs : sharpStock n g2 = 2 := by simp [sharpStock, g2]; omega
      rw [hs]; norm_num
    have hne : g1 ≠ g2 := fun h => by have := congrArg Fin.val h; dsimp [g1, g2] at this; omega
    have hsc : sharpStock n c = 0 := by simp [sharpStock, hmod1]
    rw [T.contExcess_eq, hch_eq, Finset.sum_pair hne, hF_g1, hF_g2, hsc]
    norm_num
  · have hno : T.children c = ∅ := sharpTree_children_leaf hn hcv (Or.inr (by omega))
    have hsc : sharpStock n c = 0 := by simp [sharpStock]; omega
    rw [T.contExcess_eq, hno, hsc]
    norm_num

lemma sharp_ancClosedCuts (n : ℕ) (hn : 1 ≤ n) :
    (sharpTree n hn).AncClosedCuts (sharpStock n) :=
  ((sharpTree n hn).dyadic_cuts_iff_F_eq_zero (sharpStock n)).mpr
    (sharp_contExcess_root_child n hn)

lemma sharp_harvest_eq (n : ℕ) (hn : 1 ≤ n) :
    (sharpTree n hn).harvest (sharpStock n) (sharpTree n hn).root = (n - 1) / 3 := by
  set T := sharpTree n hn
  have houtput_fork : ∀ c : Fin n, 1 ≤ c.val → c.val ≤ 3 * ((n - 1) / 3) → c.val % 3 = 1 →
      T.harvest (sharpStock n) c / 2 = 1 := by
    intro c hc1 hc2 hmod1
    let g1 : Fin n := ⟨c.val + 1, by omega⟩
    let g2 : Fin n := ⟨c.val + 2, by omega⟩
    have hch_eq : T.children c = {g1, g2} :=
      sharpTree_children_forkRoot hn hc1 hc2 hmod1
    have hh1 : T.harvest (sharpStock n) g1 = 2 := by
      rw [T.harvest_eq, sharpTree_children_leaf hn (by dsimp [g1]; omega)
        (Or.inl ⟨by dsimp [g1]; omega, by dsimp [g1]; omega⟩)]
      simp [sharpStock, g1]; omega
    have hh2 : T.harvest (sharpStock n) g2 = 2 := by
      rw [T.harvest_eq, sharpTree_children_leaf hn (by dsimp [g2]; omega)
        (Or.inl ⟨by dsimp [g2]; omega, by dsimp [g2]; omega⟩)]
      simp [sharpStock, g2]; omega
    have hne : g1 ≠ g2 := fun h => by have := congrArg Fin.val h; dsimp [g1, g2] at this; omega
    have hsc : sharpStock n c = 0 := by simp [sharpStock, hmod1]
    rw [T.harvest_eq, hch_eq, Finset.sum_pair hne, hh1, hh2, hsc]
    norm_num
  have houtput_leaf : ∀ c : Fin n, 3 * ((n - 1) / 3) < c.val → T.harvest (sharpStock n) c / 2 = 0 := by
    intro c hc
    rw [T.harvest_eq, sharpTree_children_leaf hn (by omega) (Or.inr hc)]
    simp only [Finset.sum_empty, add_zero, sharpStock]
    have hnot : ¬ (1 ≤ c.val ∧ c.val ≤ 3 * ((n - 1) / 3) ∧ c.val % 3 ≠ 1) := by omega
    rw [ite_eq_right hnot]
  rw [T.harvest_eq, sharpStock_root_eq_zero n hn, Nat.zero_add]
  let forkRoots : Finset (Fin n) := (Finset.range ((n - 1) / 3)).attach.image fun i =>
    ⟨1 + 3 * i.val, by have := Finset.mem_range.mp i.property; omega⟩
  have hsum_eq : ∑ c ∈ T.children T.root, T.harvest (sharpStock n) c / 2 =
      ∑ c ∈ forkRoots, T.harvest (sharpStock n) c / 2 := by
    symm
    apply Finset.sum_subset
    · intro c hc
      rcases Finset.mem_image.mp hc with ⟨⟨i, hi⟩, _, rfl⟩
      rw [RootedTree.mem_children]
      dsimp only [T, sharpTree]
      have hi' : i < (n - 1) / 3 := Finset.mem_range.mp hi
      have h0 : 1 + 3 * i ≠ 0 := by omega
      have hle : 1 + 3 * i ≤ 3 * ((n - 1) / 3) := by omega
      have h1 : (1 + 3 * i) % 3 = 1 := by omega
      simp [hle, h1]
    · intro c hc hnot
      rw [RootedTree.mem_children] at hc
      rcases sharpTree_parent_val hn hc with ⟨hcv, hcond⟩
      by_cases hfk : c.val ≤ 3 * ((n - 1) / 3)
      · exfalso; apply hnot
        have hm1 : c.val % 3 = 1 := by
          rw [ite_eq_left hfk] at hcond
          split_ifs at hcond with h1 h2
          · exact h1
          · dsimp [T, sharpTree] at hcond; omega
          · dsimp [T, sharpTree] at hcond; omega
        let i := c.val / 3
        have hi : i < (n - 1) / 3 := by omega
        refine Finset.mem_image.mpr ⟨⟨i, Finset.mem_range.mpr hi⟩, Finset.mem_attach _ _, ?_⟩
        apply Fin.ext; change 1 + 3 * (c.val / 3) = c.val; omega
      · exact houtput_leaf c (by omega)
  rw [hsum_eq]
  have hones : ∀ c ∈ forkRoots, T.harvest (sharpStock n) c / 2 = 1 := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨⟨i, hi⟩, _, rfl⟩
    have hi' : i < (n - 1) / 3 := Finset.mem_range.mp hi
    exact houtput_fork _ (by change 1 ≤ 1 + 3 * i; omega)
      (by change 1 + 3 * i ≤ 3 * ((n - 1) / 3); omega)
      (by change (1 + 3 * i) % 3 = 1; omega)
  rw [Finset.sum_congr rfl hones, Finset.sum_const, smul_eq_mul, mul_one]
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    apply Subtype.ext
    have := congrArg Fin.val hab; dsimp at this; omega

/-- **Theorem 5 (Exact sharp extremal gap):**
For every `n ≥ 1`, over all `n`-vertex rooted trees `T` with `C r = 0` satisfying all
ancestor-closed dyadic cuts, the maximum root harvest is **exactly `⌊(n - 1) / 3⌋`**. -/
theorem sharp_dyadic_gap (n : ℕ) (hn : 1 ≤ n) :
    (∀ (T : RootedTree (Fin n)) (C : Config (Fin n)),
      C T.root = 0 → T.AncClosedCuts C → T.harvest C T.root ≤ (n - 1) / 3) ∧
    (∃ (T : RootedTree (Fin n)) (C : Config (Fin n)),
      C T.root = 0 ∧ T.AncClosedCuts C ∧ T.harvest C T.root = (n - 1) / 3) :=
  ⟨fun T C hr hc => by simpa using T.dyadic_gap_upper_bound C hr hc,
   ⟨sharpTree n hn, sharpStock n, sharpStock_root_eq_zero n hn,
    sharp_ancClosedCuts n hn, sharp_harvest_eq n hn⟩⟩

/-- Concrete 4-vertex fork witness: all dyadic cuts hold, yet root harvest is 1. -/
theorem fork_four_vertex_example :
    ∃ (T : RootedTree (Fin 4)) (C : Config (Fin 4)),
      C T.root = 0 ∧ T.AncClosedCuts C ∧ T.harvest C T.root = 1 :=
  ⟨sharpTree 4 (by omega), sharpStock 4,
   sharpStock_root_eq_zero 4 (by omega),
   sharp_ancClosedCuts 4 (by omega),
   by rw [sharp_harvest_eq 4 (by omega)]⟩

end PaperR5
