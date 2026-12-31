import PaperL3.Acyclic

/-!
# Token ancestry trees and acyclic target-tree extraction

Lifts any legal pebbling execution on an acyclic move program to per-pebble
binary ancestry trees whose firing edges respect the acyclic support relation,
and proves the cherry lemma for non-leaf ancestry trees.
-/

namespace PaperL3.Provenance

open PaperL3 PaperL3.Acyclic

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A binary ancestry tree witnessing how one pebble at `x` was formed from
initial pebbles via legal adjacent firings. -/
inductive TokenTree (G : SimpleGraph V) : V → Type u where
  | leaf (site : V) : TokenTree G site
  | fire {donor recipient : V} (edge : G.Adj donor recipient)
      (left right : TokenTree G donor) : TokenTree G recipient

/-- Initial-pebble multiset consumed by a token ancestry tree. -/
def treeStock {G : SimpleGraph V} {x : V} : TokenTree G x → Config V
  | .leaf site => purePile site 1
  | .fire _ left right => configAdd (treeStock left) (treeStock right)

/-- A cherry is a merge whose two inputs are initial pebbles at the same vertex. -/
inductive HasCherry {G : SimpleGraph V} : {x : V} → TokenTree G x → V → Prop where
  | here {donor recipient : V} (edge : G.Adj donor recipient) :
      HasCherry (.fire edge (.leaf donor) (.leaf donor)) donor
  | left {donor recipient : V} {left right : TokenTree G donor} {site : V}
      (edge : G.Adj donor recipient) (c : HasCherry left site) :
      HasCherry (.fire edge left right) site
  | right {donor recipient : V} {left right : TokenTree G donor} {site : V}
      (edge : G.Adj donor recipient) (c : HasCherry right site) :
      HasCherry (.fire edge left right) site

/-- Predicate asserting all leaves of a tree lie in `S`. -/
def LeavesIn {G : SimpleGraph V} (S : Finset V) : {x : V} → TokenTree G x → Prop
  | _, .leaf site => site ∈ S
  | _, .fire _ left right => LeavesIn S left ∧ LeavesIn S right

/-- Predicate asserting a tree consists of a single initial pebble. -/
inductive IsInitialLeaf {G : SimpleGraph V} : {x : V} → TokenTree G x → Prop where
  | leaf (site : V) : IsInitialLeaf (.leaf site)

/-- Predicate asserting every firing edge in a tree belongs to directed relation `R`. -/
def AllFireEdges {G : SimpleGraph V} (R : V → V → Prop) : {x : V} → TokenTree G x → Prop
  | _, .leaf _ => True
  | _, @TokenTree.fire _ _ donor recipient _ left right =>
      R donor recipient ∧ AllFireEdges R left ∧ AllFireEdges R right

/-- Predicate asserting some firing in a tree uses `z` as its donor. -/
inductive HasSourceDispatch {G : SimpleGraph V} (z : V) : {x : V} → TokenTree G x → Prop where
  | here {donor recipient : V} {left right : TokenTree G donor}
      (edge : G.Adj donor recipient) (hd : donor = z) :
      HasSourceDispatch z (.fire edge left right)
  | left {donor recipient : V} {left right : TokenTree G donor}
      (edge : G.Adj donor recipient) (h : HasSourceDispatch z left) :
      HasSourceDispatch z (.fire edge left right)
  | right {donor recipient : V} {left right : TokenTree G donor}
      (edge : G.Adj donor recipient) (h : HasSourceDispatch z right) :
      HasSourceDispatch z (.fire edge left right)

omit [Fintype V] [DecidableEq V] in
theorem exists_cherry_or_leaf {G : SimpleGraph V} {x : V} (t : TokenTree G x) :
    (∃ site, HasCherry t site) ∨ IsInitialLeaf t := by
  induction t with
  | leaf site => exact Or.inr (IsInitialLeaf.leaf site)
  | @fire donor recipient edge left right ihL ihR =>
    rcases ihL with ⟨site, hc⟩ | hl
    · exact Or.inl ⟨site, HasCherry.left edge hc⟩
    · cases hl with
      | leaf =>
        rcases ihR with ⟨site, hc⟩ | hr
        · exact Or.inl ⟨site, HasCherry.right edge hc⟩
        · cases hr with
          | leaf => exact Or.inl ⟨donor, HasCherry.here edge⟩

omit [Fintype V] in
theorem cherry_stock_lower_bound {G : SimpleGraph V} {x site : V}
    (t : TokenTree G x) (h : HasCherry t site) : 2 ≤ treeStock t site := by
  induction h with
  | @here donor recipient edge =>
    simp [treeStock, configAdd, purePile]
  | @left _ _ _ _ _ _ _ ih =>
    simp only [treeStock, configAdd_apply]; omega
  | @right _ _ _ _ _ _ _ ih =>
    simp only [treeStock, configAdd_apply]; omega

omit [Fintype V] [DecidableEq V] in
theorem cherry_site_in_leaf_support {G : SimpleGraph V} {x site : V}
    (t : TokenTree G x) (h : HasCherry t site) (hs : LeavesIn S t) : site ∈ S := by
  induction h with
  | here _ => exact hs.1
  | left _ _ ih => exact ih hs.1
  | right _ _ ih => exact ih hs.2

omit [Fintype V] in
theorem exists_supported_cherry {G : SimpleGraph V} {x : V} (S : Finset V)
    (t : TokenTree G x) (hnonleaf : ¬ IsInitialLeaf t) (hs : LeavesIn S t) :
    ∃ site ∈ S, 2 ≤ treeStock t site := by
  rcases exists_cherry_or_leaf t with ⟨site, hc⟩ | hl
  · exact ⟨site, cherry_site_in_leaf_support t hc hs, cherry_stock_lower_bound t hc⟩
  · exact (hnonleaf hl).elim

omit [Fintype V] in
theorem origin_transGen_of_noninitial {G : SimpleGraph V} {x s : V}
    (R : V → V → Prop) (t : TokenTree G x) (hedges : AllFireEdges R t)
    (hnoninit : ¬ IsInitialLeaf t) (h : 0 < treeStock t s) :
    Relation.TransGen R s x := by
  induction t with
  | leaf site => exact (hnoninit (IsInitialLeaf.leaf site)).elim
  | @fire donor recipient _ left right ihL ihR =>
    rcases hedges with ⟨he, hlE, hrE⟩
    simp only [treeStock, configAdd_apply] at h
    rcases (show 0 < treeStock left s ∨ 0 < treeStock right s by omega) with hl | hr
    · by_cases hleaf : IsInitialLeaf left
      · cases hleaf with
        | leaf =>
          have hs : s = donor := by
            by_contra hne; simp [treeStock, purePile, hne] at hl
          subst s; exact Relation.TransGen.single he
      · exact (ihL hlE hleaf hl).tail he
    · by_cases hleaf : IsInitialLeaf right
      · cases hleaf with
        | leaf =>
          have hs : s = donor := by
            by_contra hne; simp [treeStock, purePile, hne] at hr
          subst s; exact Relation.TransGen.single he
      · exact (ihR hrE hleaf hr).tail he

omit [Fintype V] [DecidableEq V] in
private theorem dispatch_origin_path {G : SimpleGraph V} {z x : V}
    (R : V → V → Prop) (t : TokenTree G x) (hedges : AllFireEdges R t)
    (h : HasSourceDispatch z t) : ∃ v, R z v ∧ Relation.ReflTransGen R v x := by
  induction h with
  | @here donor recipient _ _ _ hd =>
    subst donor; exact ⟨recipient, hedges.1, Relation.ReflTransGen.refl⟩
  | left _ _ ih =>
    obtain ⟨v, hv, hp⟩ := ih hedges.2.1
    exact ⟨v, hv, hp.tail hedges.1⟩
  | right _ _ ih =>
    obtain ⟨v, hv, hp⟩ := ih hedges.2.2
    exact ⟨v, hv, hp.tail hedges.1⟩

omit [Fintype V] [DecidableEq V] in
theorem source_dispatch_in_acyclic_root_tree_impossible {G : SimpleGraph V} {z : V}
    (R : V → V → Prop) (hacyc : ¬ Relation.TransGen R z z)
    (t : TokenTree G z) (hedges : AllFireEdges R t) (h : HasSourceDispatch z t) : False := by
  obtain ⟨v, hv, hp⟩ := dispatch_origin_path R t hedges h
  exact hacyc (Relation.TransGen.head' hv hp)

omit [Fintype V] in
/-- Every ancestry tree executes legally from its leaf stock to put a pebble at its root. -/
theorem tokenTree_reachable (G : SimpleGraph V) {x : V} (t : TokenTree G x) :
    Reachable G (treeStock t) x := by
  induction t with
  | leaf site =>
    exact ⟨treeStock (.leaf site), Steps.refl _, by simp [treeStock, purePile]⟩
  | @fire donor recipient edge left right ihL ihR =>
    obtain ⟨lf, hl, hlt⟩ := ihL
    obtain ⟨rf, hr, hrt⟩ := ihR
    have hboth : Steps G (configAdd (treeStock left) (treeStock right))
        (configAdd lf rf) :=
      Steps.trans (steps_add_reserve G hl) (steps_add_reserve_left G lf hr)
    have hstock : 2 ≤ configAdd lf rf donor := by simp only [configAdd_apply]; omega
    refine ⟨stepUpdate (configAdd lf rf) donor recipient,
      Steps.trans hboth (Steps.single (stepUpdate_legal G _ edge hstock)), ?_⟩
    rw [stepUpdate_target _ (G.ne_of_adj edge)]; omega

/-! ### History-stock lift over an ordered physical trace -/

/-- A live pebble located at `v`, carrying its exact binary ancestry tree. -/
abbrev HistoryStock (G : SimpleGraph V) := (v : V) → List (TokenTree G v)

private def historyConfig {G : SimpleGraph V} (T : HistoryStock G) : Config V :=
  fun v => (T v).length

private def listTreeCost {G : SimpleGraph V} {v : V} (xs : List (TokenTree G v)) (s : V) : ℕ :=
  (xs.map fun t => treeStock t s).sum

private def totalHistoryCost {G : SimpleGraph V} (T : HistoryStock G) (s : V) : ℕ :=
  ∑ v, listTreeCost (T v) s

private def initialHistoryStock (G : SimpleGraph V) (C : Config V) : HistoryStock G :=
  fun v => List.replicate (C v) (.leaf v)

private def HistoryFireSupported {G : SimpleGraph V} (R : V → V → Prop)
    (T : HistoryStock G) : Prop :=
  ∀ v, ∀ t ∈ T v, AllFireEdges R t

omit [Fintype V] [DecidableEq V] in
private theorem initialHistoryStock_config (G : SimpleGraph V) (C : Config V) :
    historyConfig (initialHistoryStock G C) = C := by
  funext v; simp [historyConfig, initialHistoryStock]

private theorem initialHistoryStock_cost (G : SimpleGraph V) (C : Config V) (s : V) :
    totalHistoryCost (initialHistoryStock G C) s = C s := by
  unfold totalHistoryCost listTreeCost initialHistoryStock
  have hterm : ∀ v : V,
      ((List.replicate (C v) (TokenTree.leaf (G := G) v)).map (fun t => treeStock t s)).sum =
        if v = s then C v else 0 := by
    intro v
    by_cases hvs : v = s
    · subst v; simp [treeStock, purePile]
    · simp [treeStock, purePile, hvs, Ne.symm hvs]
  simp_rw [hterm]
  simp

omit [Fintype V] [DecidableEq V] in
private theorem initialHistoryStock_fireSupported (G : SimpleGraph V) (C : Config V)
    (R : V → V → Prop) : HistoryFireSupported R (initialHistoryStock G C) := by
  intro v t ht
  rcases List.mem_replicate.mp ht with ⟨_, rfl⟩
  trivial

omit [Fintype V] in
private theorem listTreeCost_mem_le {G : SimpleGraph V} {v : V}
    (xs : List (TokenTree G v)) (t : TokenTree G v) (s : V) (ht : t ∈ xs) :
    treeStock t s ≤ listTreeCost xs s := by
  induction xs with
  | nil => simp at ht
  | cons x xs ih =>
    simp only [listTreeCost, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ht with rfl | htail
    · omega
    · have := ih htail; unfold listTreeCost at this; omega

private def fireHistoryStock {G : SimpleGraph V} (T : HistoryStock G)
    (u v : V) (edge : G.Adj u v)
    (a b : TokenTree G u) (rest : List (TokenTree G u)) : HistoryStock G :=
  fun w =>
    if hu : w = u then hu ▸ rest
    else if hv : w = v then hv ▸ (TokenTree.fire edge a b :: T v)
    else T w

private theorem moveTrace_historyStock {G : SimpleGraph V} (R : V → V → Prop)
    {C D : Config V} {moves : List (V × V)}
    (htrace : MoveTrace G C moves D)
    (T : HistoryStock G) (hcfg : historyConfig T = C)
    (hsup : HistoryFireSupported R T)
    (hEdges : ∀ e ∈ moves, R e.1 e.2) :
    ∃ T' : HistoryStock G,
      historyConfig T' = D ∧ HistoryFireSupported R T' ∧
      ∀ s, totalHistoryCost T' s = totalHistoryCost T s := by
  induction htrace generalizing T with
  | nil _ => exact ⟨T, hcfg, hsup, fun _ => rfl⟩
  | @cons C0 E u v ms adj stock _ ih =>
    have hR : R u v := hEdges (u, v) (by simp)
    have hlen : 2 ≤ (T u).length := by
      have := congrFun hcfg u; dsimp [historyConfig] at this; omega
    obtain ⟨a, b, rest, hparts⟩ : ∃ a b rest, T u = a :: b :: rest := by
      cases h : T u with
      | nil => simp [h] at hlen
      | cons a xs =>
        cases xs with
        | nil => simp [h] at hlen
        | cons b rest => exact ⟨a, b, rest, rfl⟩
    let T1 := fireHistoryStock T u v adj a b rest
    have hne : u ≠ v := G.ne_of_adj adj
    have hcfg1 : historyConfig T1 = stepUpdate C0 u v := by
      funext w
      by_cases hu : w = u
      · subst w
        have := congrFun hcfg u; dsimp [historyConfig] at this
        simp [historyConfig, T1, fireHistoryStock, stepUpdate_source, ← this, hparts]
      · by_cases hv : w = v
        · subst w
          have := congrFun hcfg v; dsimp [historyConfig] at this
          simp [historyConfig, T1, fireHistoryStock, hu, stepUpdate_target C0 hne, ← this]
        · have := congrFun hcfg w; dsimp [historyConfig] at this
          simp [historyConfig, T1, fireHistoryStock, hu, hv, stepUpdate_other C0 hu hv, ← this]
    have hsup1 : HistoryFireSupported R T1 := by
      intro w t ht
      by_cases hu : w = u
      · subst w
        simp [T1, fireHistoryStock] at ht
        exact hsup u t (by rw [hparts]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      · by_cases hv : w = v
        · subst w
          simp only [T1, fireHistoryStock, hu, dite_false, dite_true] at ht
          rcases List.mem_cons.mp ht with rfl | hold
          · exact ⟨hR, hsup u a (by rw [hparts]; simp), hsup u b (by rw [hparts]; simp)⟩
          · exact hsup v t hold
        · simp only [T1, fireHistoryStock, hu, hv, dite_false] at ht
          exact hsup w t ht
    have hcost1 : ∀ s, totalHistoryCost T1 s = totalHistoryCost T s := by
      intro s
      unfold totalHistoryCost
      have hsub : ∀ w : V, w ≠ u → w ≠ v → listTreeCost (T1 w) s = listTreeCost (T w) s := by
        intro w hu hv; simp [T1, fireHistoryStock, hu, hv]
      have hsum_eq :
          (∑ w, listTreeCost (T1 w) s) =
            listTreeCost (T1 u) s + listTreeCost (T1 v) s +
              ∑ w ∈ (Finset.univ.erase u).erase v, listTreeCost (T1 w) s := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u)]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩)]
        omega
      have hsum_eq0 :
          (∑ w, listTreeCost (T w) s) =
            listTreeCost (T u) s + listTreeCost (T v) s +
              ∑ w ∈ (Finset.univ.erase u).erase v, listTreeCost (T w) s := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u)]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩)]
        omega
      rw [hsum_eq, hsum_eq0]
      have hrest :
          (∑ w ∈ (Finset.univ.erase u).erase v, listTreeCost (T1 w) s) =
            ∑ w ∈ (Finset.univ.erase u).erase v, listTreeCost (T w) s :=
        Finset.sum_congr rfl fun w hw =>
          hsub w (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1 (Finset.mem_erase.mp hw).1
      rw [hrest]
      have huT1 : listTreeCost (T1 u) s = listTreeCost rest s := by
        simp [T1, fireHistoryStock]
      have hvT1 : listTreeCost (T1 v) s =
          treeStock a s + treeStock b s + listTreeCost (T v) s := by
        simp [T1, fireHistoryStock, hne.symm, listTreeCost, treeStock, configAdd, Nat.add_assoc]
      have huT : listTreeCost (T u) s =
          treeStock a s + treeStock b s + listTreeCost rest s := by
        rw [hparts]; simp [listTreeCost]; omega
      omega
    obtain ⟨Tf, hcfgf, hsupf, hcostf⟩ :=
      ih T1 hcfg1 hsup1 (fun e he => hEdges e (by simp [he]))
    exact ⟨Tf, hcfgf, hsupf, fun s => (hcostf s).trans (hcost1 s)⟩

omit [Fintype V] in
private theorem leavesIn_of_treeStock_supported {G : SimpleGraph V} {S : Finset V}
    {x : V} (t : TokenTree G x) (hsupp : ∀ s, 0 < treeStock t s → s ∈ S) :
    LeavesIn S t := by
  induction t with
  | leaf site => exact hsupp site (by simp [treeStock, purePile])
  | fire _ left right ihL ihR =>
    refine ⟨ihL fun s hs => hsupp s ?_, ihR fun s hs => hsupp s ?_⟩ <;>
      (simp only [treeStock, configAdd_apply]; omega)

/-- Every ordinary winning configuration admits an acyclic count witness and a
target-rooted binary ancestry tree whose firing edges lie in that acyclic support,
whose leaves lie in `S` (whenever `supp(C) ⊆ S`), and whose leaf stock is bounded by `C`. -/
theorem Reachable.exists_acyclic_targetTree
    (G : SimpleGraph V) (C : Config V) (r : V) (hreach : Reachable G C r)
    (S : Finset V) (hsupport : ∀ s, s ∉ S → C s = 0) :
    ∃ f : V → V → ℕ, ∃ t : TokenTree G r,
      Acyclic f ∧ AllFireEdges (Arc f) t ∧ LeavesIn S t ∧
      ∀ s, treeStock t s ≤ C s := by
  obtain ⟨D, hsteps, hroot⟩ := hreach
  obtain ⟨f, E, moves, hacyc, _, htrace, hcnt, hwin⟩ :=
    Steps.exists_acyclic_count_witness (G := G) (C := C) (d := oneAt r)
      ⟨D, hsteps, fun v => by
        by_cases hv : v = r
        · subst v; simpa [oneAt] using hroot
        · simp [oneAt, purePile, hv]⟩
  have hEdges : ∀ e ∈ moves, Arc f e.1 e.2 := by
    intro e he
    change 0 < f e.1 e.2
    rw [← hcnt e.1 e.2]
    exact List.count_pos_iff.mpr he
  obtain ⟨T, hcfg, hsup, hcost⟩ :=
    moveTrace_historyStock (Arc f) htrace (initialHistoryStock G C)
      (initialHistoryStock_config G C) (initialHistoryStock_fireSupported G C (Arc f)) hEdges
  have hlen : 0 < (T r).length := by
    have := congrFun hcfg r; dsimp [historyConfig] at this
    have hr : 1 ≤ E r := by simpa [oneAt] using hwin r
    omega
  obtain ⟨t, rest, hparts⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff_ne_nil.mp hlen)
  have htMem : t ∈ T r := by rw [hparts]; simp
  have hbound : ∀ s, treeStock t s ≤ C s := by
    intro s
    have h1 : treeStock t s ≤ listTreeCost (T r) s := listTreeCost_mem_le (T r) t s htMem
    have h2 : listTreeCost (T r) s ≤ totalHistoryCost T s :=
      Finset.single_le_sum (f := fun v => listTreeCost (T v) s)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    rw [hcost s, initialHistoryStock_cost G C s] at h2
    exact h1.trans h2
  have hleaves : LeavesIn S t :=
    leavesIn_of_treeStock_supported t fun s hs => by
      by_contra hnot
      have := hbound s; rw [hsupport s hnot] at this; omega
  exact ⟨f, t, hacyc, hsup r t htMem, hleaves, hbound⟩

end PaperL3.Provenance
