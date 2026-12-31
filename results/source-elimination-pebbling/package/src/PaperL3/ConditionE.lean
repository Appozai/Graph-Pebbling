import PaperL3.Provenance
import PaperL3.Cost
import PaperL3.Outpost

/-!
# Source Elimination and Condition E

Main theorem: for `r ≠ z` and any initial configuration `C` supported on the
closed neighborhood `N[z]`, ordinary unrestricted reachability `Reachable G C r`
holds if and only if there exists a componentwise-minimal winning demand `b`
at `r` in the source-deleted graph `G - E(z)`, supported on `N(z)`, satisfying

    2 * ∑_{v ∈ N(z)} (b v - C v)_+ ≤ C z + ∑_{v ∈ N(z)} ⌊(C v - b v)_+ / 2⌋.
-/

namespace PaperL3.ConditionE

open PaperL3 PaperL3.Acyclic PaperL3.Provenance PaperL3.Cost PaperL3.Outpost

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Number of original source-site leaves in a token tree. -/
def sourceLeafCount {G : SimpleGraph V} (z : V) : {x : V} → TokenTree G x → ℕ
  | _, .leaf site => if site = z then 1 else 0
  | _, .fire _ left right => sourceLeafCount z left + sourceLeafCount z right

/-- Number of arrivals at `z` represented by internal firing nodes. -/
def sourceArrivalCount {G : SimpleGraph V} (z : V) : {x : V} → TokenTree G x → ℕ
  | _, .leaf _ => 0
  | _, @TokenTree.fire _ _ _ recipient _ left right =>
      sourceArrivalCount z left + sourceArrivalCount z right +
        if recipient = z then 1 else 0

/-- Number of dispatches out of `z` represented by internal firing nodes. -/
def sourceDispatchCount {G : SimpleGraph V} (z : V) : {x : V} → TokenTree G x → ℕ
  | _, .leaf _ => 0
  | _, @TokenTree.fire _ _ donor _ _ left right =>
      sourceDispatchCount z left + sourceDispatchCount z right +
        if donor = z then 1 else 0

/-- Helper-site vector counting each firing whose donor is `z`. -/
def sourceDispatchStock {G : SimpleGraph V} (z : V) : {x : V} → TokenTree G x → Config V
  | _, .leaf _ => fun _ => 0
  | _, @TokenTree.fire _ _ donor recipient _ left right =>
      configAdd (configAdd (sourceDispatchStock z left) (sourceDispatchStock z right))
        (fun v => if donor = z then purePile recipient 1 v else 0)

omit [Fintype V] in
private theorem sourceDispatchStock_zero_of_noDispatch {G : SimpleGraph V} (z : V)
    {x : V} (t : TokenTree G x) (hno : ¬ HasSourceDispatch z t) :
    sourceDispatchStock z t = fun _ => 0 := by
  induction t with
  | leaf _ => rfl
  | @fire donor _ edge left right ihL ihR =>
    have hd : donor ≠ z := fun h => hno (HasSourceDispatch.here edge h)
    have hl : ¬ HasSourceDispatch z left := fun h => hno (HasSourceDispatch.left edge h)
    have hr : ¬ HasSourceDispatch z right := fun h => hno (HasSourceDispatch.right edge h)
    funext v; simp [sourceDispatchStock, hd, ihL hl, ihR hr]

private theorem sum_purePile_one (v : V) : (∑ w : V, purePile v 1 w) = 1 := by
  simp [purePile]

private theorem sum_sourceDispatchStock {G : SimpleGraph V} (z : V)
    {x : V} (t : TokenTree G x) :
    (∑ v, sourceDispatchStock z t v) = sourceDispatchCount z t := by
  induction t with
  | leaf _ => simp [sourceDispatchStock, sourceDispatchCount]
  | @fire donor recipient _ left right ihL ihR =>
    by_cases hd : donor = z
    · simp [sourceDispatchStock, sourceDispatchCount, configAdd, hd,
        Finset.sum_add_distrib, ihL, ihR, sum_purePile_one]
    · simp [sourceDispatchStock, sourceDispatchCount, configAdd, hd,
        Finset.sum_add_distrib, ihL, ihR]

omit [Fintype V] in
theorem treeStock_sourceLeafCount {G : SimpleGraph V} (z : V)
    {x : V} (t : TokenTree G x) :
    treeStock t z = sourceLeafCount z t := by
  induction t with
  | leaf site => simp [treeStock, sourceLeafCount, purePile, eq_comm]
  | fire _ _ _ ihL ihR => simp [treeStock, sourceLeafCount, configAdd, ihL, ihR]

omit [Fintype V] in
/-- Source-vertex token conservation at every node of a token ancestry tree. -/
theorem source_tree_count_balance {G : SimpleGraph V} (z : V)
    {x : V} (t : TokenTree G x) :
    sourceLeafCount z t + sourceArrivalCount z t =
      2 * sourceDispatchCount z t + (if x = z then 1 else 0) := by
  induction t with
  | leaf site => by_cases hs : site = z <;> simp [sourceLeafCount, sourceArrivalCount, sourceDispatchCount, hs]
  | @fire donor recipient _ left right ihL ihR =>
    simp only [sourceLeafCount, sourceArrivalCount, sourceDispatchCount]
    by_cases hd : donor = z <;> by_cases hr : recipient = z <;>
      simp [hd, hr] at ihL ihR ⊢ <;> omega

omit [Fintype V] [DecidableEq V] in
theorem no_sourceDispatch_in_acyclic_tree (G : SimpleGraph V) (z : V)
    (f : V → V → ℕ) (hacyc : Acyclic f) (t : TokenTree G z)
    (hedges : AllFireEdges (Arc f) t) : ¬ HasSourceDispatch z t :=
  fun hd => source_dispatch_in_acyclic_root_tree_impossible (Arc f) (hacyc z) t hedges hd

omit [Fintype V] in
private theorem sourceArrivalCount_zero_of_noDispatch
    (G : SimpleGraph V) (z x : V) (hx : x ≠ z) {t : TokenTree G x}
    (hno : ¬ HasSourceDispatch z t) : sourceArrivalCount z t = 0 := by
  induction t with
  | leaf _ => simp [sourceArrivalCount]
  | @fire donor _ edge left right ihL ihR =>
    have hd : donor ≠ z := fun h => hno (HasSourceDispatch.here edge h)
    have hl : ¬ HasSourceDispatch z left := fun h => hno (HasSourceDispatch.left edge h)
    have hr : ¬ HasSourceDispatch z right := fun h => hno (HasSourceDispatch.right edge h)
    simp [sourceArrivalCount, hx, ihL hd hl, ihR hd hr]

omit [Fintype V] in
theorem sourceArrivalCount_eq_one_of_acyclic_root_fire (G : SimpleGraph V)
    (z : V) (f : V → V → ℕ) (hacyc : Acyclic f) (t : TokenTree G z)
    (hnonleaf : ¬ IsInitialLeaf t) (hedges : AllFireEdges (Arc f) t) :
    sourceArrivalCount z t = 1 := by
  cases t with
  | leaf => exact (hnonleaf (IsInitialLeaf.leaf z)).elim
  | @fire donor _ edge left right =>
    have hd : donor ≠ z := G.ne_of_adj edge
    have hno := no_sourceDispatch_in_acyclic_tree G z f hacyc (.fire edge left right) hedges
    have hl : ¬ HasSourceDispatch z left := fun h => hno (HasSourceDispatch.left edge h)
    have hr : ¬ HasSourceDispatch z right := fun h => hno (HasSourceDispatch.right edge h)
    simp [sourceArrivalCount,
      sourceArrivalCount_zero_of_noDispatch G z donor hd hl,
      sourceArrivalCount_zero_of_noDispatch G z donor hd hr]

omit [Fintype V] in
private theorem leavesIn_drop_source {G : SimpleGraph V} {z : V} {S : Finset V}
    {x : V} (t : TokenTree G x) (hleaves : LeavesIn (insert z S) t)
    (hzero : treeStock t z = 0) : LeavesIn S t := by
  induction t with
  | leaf site =>
    have hs : site ≠ z := by intro h; subst site; simp [treeStock, purePile] at hzero
    simpa [LeavesIn, hs] using hleaves
  | fire _ left right ihL ihR =>
    simp only [treeStock, configAdd_apply] at hzero
    exact ⟨ihL hleaves.1 (by omega), ihR hleaves.2 (by omega)⟩

theorem exists_supported_arrival_cherry (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (f : V → V → ℕ) (hacyc : Acyclic f) (t : TokenTree G z)
    (hnonleaf : ¬ IsInitialLeaf t) (hedges : AllFireEdges (Arc f) t)
    (hleaves : LeavesIn (insert z (G.neighborFinset z)) t) :
    ∃ v ∈ G.neighborFinset z, 2 ≤ treeStock t v := by
  have hzero : treeStock t z = 0 := by
    by_contra hne
    exact hacyc z (origin_transGen_of_noninitial (Arc f) t hedges hnonleaf
      (Nat.pos_of_ne_zero hne))
  exact exists_supported_cherry (G.neighborFinset z) t hnonleaf
    (leavesIn_drop_source t hleaves hzero)

private theorem exists_arrivalCredit (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (f : V → V → ℕ) (hacyc : Acyclic f) (t : TokenTree G z)
    (hedges : AllFireEdges (Arc f) t)
    (hleaves : LeavesIn (insert z (G.neighborFinset z)) t) :
    ∃ credit : Config V,
      (∀ v, 2 * credit v ≤ treeStock t v) ∧
      (∑ v, credit v) = sourceArrivalCount z t ∧
      (∀ v, 0 < credit v → v ∈ G.neighborFinset z) := by
  cases t with
  | leaf => exact ⟨fun _ => 0, fun _ => by simp, by simp [sourceArrivalCount], fun _ h => by simp at h⟩
  | @fire donor _ edge left right =>
    have hnonleaf : ¬ IsInitialLeaf (.fire edge left right) := fun h => by cases h
    obtain ⟨v, hv, hch⟩ :=
      exists_supported_arrival_cherry G z f hacyc (.fire edge left right) hnonleaf hedges hleaves
    refine ⟨purePile v 1, ?_, ?_, ?_⟩
    · intro w
      by_cases hw : w = v
      · subst w; simp [purePile]; omega
      · simp [purePile, hw]
    · rw [sum_purePile_one,
        sourceArrivalCount_eq_one_of_acyclic_root_fire G z f hacyc _ hnonleaf hedges]
    · intro w hw
      have hwv : w = v := by by_contra hne; simp [purePile, hne] at hw
      rwa [hwv]

/-- Cut every source-donor firing in an acyclic ancestry tree, extracting a
source-deleted residual tree together with pairwise disjoint neighbor cherry
credits accounting for every arrival at `z`. -/
theorem exists_cutTree_with_arrivalCredits (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (f : V → V → ℕ) (hacyc : Acyclic f) {x : V} (hx : x ≠ z) (t : TokenTree G x)
    (hedges : AllFireEdges (Arc f) t)
    (hleaves : LeavesIn (insert z (G.neighborFinset z)) t) :
    ∃ residual : TokenTree (sourceDeletedGraph G z) x,
      ∃ dispatch removed kept credit : Config V,
        (∀ v, treeStock t v = kept v + removed v) ∧
        (∀ v, treeStock residual v = kept v + dispatch v) ∧
        LeavesIn (G.neighborFinset z) residual ∧
        dispatch = sourceDispatchStock z t ∧
        (∀ v, 0 < dispatch v → v ∈ G.neighborFinset z) ∧
        (∀ v, 2 * credit v ≤ removed v) ∧
        (∑ v, credit v) = sourceArrivalCount z t ∧
        (∀ v, 0 < credit v → v ∈ G.neighborFinset z) := by
  induction t with
  | leaf site =>
    refine ⟨.leaf site, fun _ => 0, fun _ => 0, purePile site 1, fun _ => 0,
      fun _ => by simp [treeStock], fun _ => by simp [treeStock], ?_,
      rfl, fun _ h => by simp at h, fun _ => by simp, by simp [sourceArrivalCount],
      fun _ h => by simp at h⟩
    simp only [LeavesIn] at hleaves ⊢
    exact (Finset.mem_insert.mp hleaves).resolve_left hx
  | @fire donor recipient edge left right ihL ihR =>
    by_cases hd : donor = z
    · subst donor
      have hr : recipient ≠ z := (G.ne_of_adj edge).symm
      rcases hedges with ⟨_, hlE, hrE⟩
      have hlZ := sourceDispatchStock_zero_of_noDispatch z left
        (no_sourceDispatch_in_acyclic_tree G z f hacyc left hlE)
      have hrZ := sourceDispatchStock_zero_of_noDispatch z right
        (no_sourceDispatch_in_acyclic_tree G z f hacyc right hrE)
      obtain ⟨lc, hlB, hlC, hlS⟩ := exists_arrivalCredit G z f hacyc left hlE hleaves.1
      obtain ⟨rc, hrB, hrC, hrS⟩ := exists_arrivalCredit G z f hacyc right hrE hleaves.2
      refine ⟨.leaf recipient, purePile recipient 1,
        configAdd (treeStock left) (treeStock right), fun _ => 0, configAdd lc rc,
        fun _ => by simp [treeStock, configAdd],
        fun _ => by simp [treeStock, purePile],
        (G.mem_neighborFinset z recipient).2 edge,
        by funext v; simp [sourceDispatchStock, hlZ, hrZ, purePile],
        fun v hv => by
          have : v = recipient := by by_contra hne; simp [purePile, hne] at hv
          subst v; exact (G.mem_neighborFinset z recipient).2 edge,
        fun v => by have := hlB v; have := hrB v; simp only [configAdd_apply]; omega,
        by simp [sourceArrivalCount, hr, hlC, hrC, Finset.sum_add_distrib],
        fun v hv => by
          simp only [configAdd_apply] at hv
          rcases (show 0 < lc v ∨ 0 < rc v by omega) with h | h
          · exact hlS v h
          · exact hrS v h⟩
    · have hadj : (sourceDeletedGraph G z).Adj donor recipient := ⟨hd, hx, edge⟩
      rcases hedges with ⟨_, hlE, hrE⟩
      obtain ⟨lt, ld, lrem, lkept, lcred, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8⟩ :=
        ihL hd hlE hleaves.1
      obtain ⟨rt, rd, rrem, rkept, rcred, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8⟩ :=
        ihR hd hrE hleaves.2
      refine ⟨.fire hadj lt rt, configAdd ld rd, configAdd lrem rrem,
        configAdd lkept rkept, configAdd lcred rcred,
        fun v => by have := hl1 v; have := hr1 v; simp only [treeStock, configAdd_apply] at *; omega,
        fun v => by have := hl2 v; have := hr2 v; simp only [treeStock, configAdd_apply] at *; omega,
        ⟨hl3, hr3⟩,
        by funext v; simp [sourceDispatchStock, hd, hl4, hr4],
        fun v hv => by
          simp only [configAdd_apply] at hv
          rcases (show 0 < ld v ∨ 0 < rd v by omega) with h | h
          · exact hl5 v h
          · exact hr5 v h,
        fun v => by have := hl6 v; have := hr6 v; simp only [configAdd_apply]; omega,
        by simp [sourceArrivalCount, hx, hl7, hr7, Finset.sum_add_distrib],
        fun v hv => by
          simp only [configAdd_apply] at hv
          rcases (show 0 < lcred v ∨ 0 < rcred v by omega) with h | h
          · exact hl8 v h
          · exact hr8 v h⟩

omit [Fintype V] in
private theorem treeStock_zero_of_not_in_leaves {G : SimpleGraph V}
    {S : Finset V} {x v : V} (t : TokenTree G x) (hleaves : LeavesIn S t) (hv : v ∉ S) :
    treeStock t v = 0 := by
  induction t with
  | leaf site =>
    have hne : v ≠ site := fun h => hv (h ▸ hleaves)
    simp [treeStock, purePile, hne]
  | fire _ _ _ ihL ihR =>
    simp only [treeStock, configAdd_apply, ihL hleaves.1, ihR hleaves.2]

/-- Exposed cut data from any ordinary winning play on a closed-neighborhood
initial stock: acyclic firing support, residual source-deleted tree, dispatch
and cherry-credit vectors, exact source balance, and both coordinate budgets. -/
theorem ordinary_winner_cut_budget
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (z r : V) (hzr : z ≠ r) (C : Config V)
    (hreach : Reachable G C r) (hsupport : SupportedOnClosedNbhd G z C) :
    ∃ f : V → V → ℕ, ∃ t : TokenTree G r,
      ∃ residual : TokenTree (sourceDeletedGraph G z) r,
      ∃ dispatch removed kept credit : Config V,
        Acyclic f ∧ AllFireEdges (Arc f) t ∧
        LeavesIn (insert z (G.neighborFinset z)) t ∧
        (∀ v, treeStock t v ≤ C v) ∧
        (∀ v, treeStock t v = kept v + removed v) ∧
        (∀ v, treeStock residual v = kept v + dispatch v) ∧
        dispatch = sourceDispatchStock z t ∧
        LeavesIn (G.neighborFinset z) residual ∧
        (∀ v, 2 * credit v ≤ removed v) ∧
        (∑ v, credit v) = sourceArrivalCount z t ∧
        (∀ v, 0 < credit v → v ∈ G.neighborFinset z) ∧
        (∀ v, 2 * credit v + treeStock residual v ≤ C v + dispatch v) ∧
        treeStock t z + sourceArrivalCount z t = 2 * sourceDispatchCount z t ∧
        2 * (∑ v ∈ G.neighborFinset z, dispatch v) ≤
          C z + ∑ v ∈ G.neighborFinset z, credit v ∧
        Reachable (sourceDeletedGraph G z) (treeStock residual) r := by
  have hsupp : ∀ s, s ∉ insert z (G.neighborFinset z) → C s = 0 := by
    intro s hs
    have hsz : s ≠ z := fun h => hs (by rw [h]; exact Finset.mem_insert_self z _)
    have hnotAdj : ¬ G.Adj z s :=
      fun h => hs (Finset.mem_insert_of_mem ((G.mem_neighborFinset z s).2 h))
    exact (hsupport s hsz).resolve_left hnotAdj
  obtain ⟨f, t, hacyc, hedges, hleaves, hstock⟩ :=
    Reachable.exists_acyclic_targetTree G C r hreach (insert z (G.neighborFinset z)) hsupp
  obtain ⟨residual, dispatch, removed, kept, credit,
    hsplit, hres, hresL, hdisp, hdispS, hcredB, hcredT, hcredS⟩ :=
    exists_cutTree_with_arrivalCredits G z f hacyc hzr.symm t hedges hleaves
  have hdispSum : (∑ v ∈ G.neighborFinset z, dispatch v) = sourceDispatchCount z t := by
    rw [hdisp]
    have hsub : (∑ v ∈ G.neighborFinset z, sourceDispatchStock z t v) =
        ∑ v, sourceDispatchStock z t v :=
      Finset.sum_subset (Finset.subset_univ _) fun v _ hnot => by
        by_contra hne
        exact hnot (hdispS v (by simpa [hdisp] using Nat.pos_of_ne_zero hne))
    rw [hsub, sum_sourceDispatchStock]
  have hcredSum : (∑ v ∈ G.neighborFinset z, credit v) = sourceArrivalCount z t := by
    have hsub : (∑ v ∈ G.neighborFinset z, credit v) = ∑ v, credit v :=
      Finset.sum_subset (Finset.subset_univ _) fun v _ hnot => by
        by_contra hne
        exact hnot (hcredS v (Nat.pos_of_ne_zero hne))
    rw [hsub, hcredT]
  have hcount : treeStock t z + sourceArrivalCount z t = 2 * sourceDispatchCount z t := by
    have hb := source_tree_count_balance z t
    rw [treeStock_sourceLeafCount]
    simpa [hzr.symm] using hb
  have hsrcBudget : 2 * (∑ v ∈ G.neighborFinset z, dispatch v) ≤
      C z + ∑ v ∈ G.neighborFinset z, credit v := by
    rw [hdispSum, hcredSum]; have := hstock z; omega
  have hhlpBudget : ∀ v, 2 * credit v + treeStock residual v ≤ C v + dispatch v := by
    intro v; have := hsplit v; have := hres v; have := hcredB v; have := hstock v; omega
  exact ⟨f, t, residual, dispatch, removed, kept, credit, hacyc, hedges, hleaves, hstock,
    hsplit, hres, hdisp, hresL, hcredB, hcredT, hcredS, hhlpBudget, hcount, hsrcBudget,
    tokenTree_reachable (sourceDeletedGraph G z) residual⟩

/-- Necessity direction of Condition E: every ordinary winner on `N[z]` dominates
a minimal winning demand `b` at `r` in `G - E(z)` supported on `N(z)` satisfying
the separable Condition E budget inequality. -/
theorem ordinary_winner_minimal_neighborhood_conditionE
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (z r : V) (hzr : z ≠ r) (C : Config V)
    (hreach : Reachable G C r) (hsupport : SupportedOnClosedNbhd G z C) :
    C = configAdd (purePile z (C z)) (helperStock G z C) ∧
    ∃ b : Config V,
      IsMinimalDemand (sourceDeletedGraph G z) r b ∧
      (∀ v, G.Adj z v ∨ b v = 0) ∧
      2 * ∑ v ∈ G.neighborFinset z, (b v - C v) ≤
        C z + ∑ v ∈ G.neighborFinset z, (C v - b v) / 2 := by
  have hdecomp := supported_stock_decomposition G z C hsupport
  obtain ⟨_, _, residual, dispatch, _, _, credit,
    _, _, _, _, _, _, _, hresL, _, _, _, hhlpB, _, hsrcB, hwinRes⟩ :=
    ordinary_winner_cut_budget G z r hzr C hreach hsupport
  obtain ⟨b, hbmin, hbelow⟩ :=
    exists_minimal_demand_below (sourceDeletedGraph G z) r (treeStock residual) hwinRes
  have hbSupp : ∀ v, G.Adj z v ∨ b v = 0 := by
    intro v
    by_cases hadj : G.Adj z v
    · exact Or.inl hadj
    · right
      have hnot : v ∉ G.neighborFinset z := fun h => hadj ((G.mem_neighborFinset z v).1 h)
      have hz := treeStock_zero_of_not_in_leaves residual hresL hnot
      have hle := hbelow v
      omega
  have hcondI := conditionE_integer_from_star_schedule
    (S := G.neighborFinset z) (p := (C z : ℤ))
    (fun v => (C v : ℤ)) (fun v => (b v : ℤ))
    (fun v => (credit v : ℤ)) (fun v => (dispatch v : ℤ))
    (fun _ _ => Int.natCast_nonneg _)
    (fun _ _ => Int.natCast_nonneg _)
    (fun v _ => by
      have h1 := hhlpB v
      have h2 := hbelow v
      omega)
    (by
      have hcast_sum : ∀ (S : Finset V) (g : V → ℕ),
          ((∑ v ∈ S, g v : ℕ) : ℤ) = ∑ v ∈ S, (g v : ℤ) := fun S g => by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert x s hxs ih => simp [Finset.sum_insert hxs, ih]
      have hcast : ((2 * ∑ v ∈ G.neighborFinset z, dispatch v : ℕ) : ℤ) ≤
          ((C z + ∑ v ∈ G.neighborFinset z, credit v : ℕ) : ℤ) := by
        exact_mod_cast hsrcB
      rw [Nat.cast_mul, Nat.cast_add, hcast_sum, hcast_sum] at hcast
      simpa using hcast)
  exact ⟨hdecomp, b, hbmin, hbSupp,
    (conditionE_nat_iff_int (G.neighborFinset z) (C z) C b).2 hcondI⟩

/-- **Condition E (Natural-subtraction form).**
For `r ≠ z` and any initial stock `C` supported on the closed neighborhood `N[z]`,
`C` reaches `r` under arbitrary legal plays in `G` (which may visit vertices outside
`N[z]`) if and only if there exists a componentwise-minimal winning demand `b` at `r`
in the source-deleted graph `G - E(z)`, supported on `N(z)`, satisfying
`2 * ∑_{v ∈ N(z)} (b v - C v) ≤ C z + ∑_{v ∈ N(z)} (C v - b v) / 2`. -/
theorem ordinary_winner_iff_minimal_neighborhood_conditionE
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (z r : V) (hzr : z ≠ r) (C : Config V)
    (hsupport : SupportedOnClosedNbhd G z C) :
    Reachable G C r ↔
      ∃ b : Config V,
        IsMinimalDemand (sourceDeletedGraph G z) r b ∧
        (∀ v, G.Adj z v ∨ b v = 0) ∧
        2 * ∑ v ∈ G.neighborFinset z, (b v - C v) ≤
          C z + ∑ v ∈ G.neighborFinset z, (C v - b v) / 2 := by
  constructor
  · intro hreach
    exact (ordinary_winner_minimal_neighborhood_conditionE G z r hzr C hreach hsupport).2
  · rintro ⟨b, hbmin, hbSupp, hcond⟩
    exact conditionE_sufficiency_unrestricted G z r C b hbSupp hbmin.1 hcond

/-- **Condition E (Explicit positive-part `ℤ` form).**
Exact statement using `x_+ = max x 0` over `ℤ`. -/
theorem ordinary_winner_iff_minimal_neighborhood_conditionE_int
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (z r : V) (hzr : z ≠ r) (C : Config V)
    (hsupport : SupportedOnClosedNbhd G z C) :
    Reachable G C r ↔
      ∃ b : Config V,
        IsMinimalDemand (sourceDeletedGraph G z) r b ∧
        (∀ v, G.Adj z v ∨ b v = 0) ∧
        2 * ∑ v ∈ G.neighborFinset z, max ((b v : ℤ) - (C v : ℤ)) 0 ≤
          (C z : ℤ) + ∑ v ∈ G.neighborFinset z, max ((C v : ℤ) - (b v : ℤ)) 0 / 2 := by
  rw [ordinary_winner_iff_minimal_neighborhood_conditionE G z r hzr C hsupport]
  constructor
  · rintro ⟨b, hbmin, hbSupp, hcond⟩
    exact ⟨b, hbmin, hbSupp, (conditionE_nat_iff_int _ _ _ _).1 hcond⟩
  · rintro ⟨b, hbmin, hbSupp, hcond⟩
    exact ⟨b, hbmin, hbSupp, (conditionE_nat_iff_int _ _ _ _).2 hcond⟩

end PaperL3.ConditionE
