import PaperX3.Counting
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Rooted-tree harvest formula, criticality-parity characterization, and
exact leading coefficient count `c = Q / 2^{n-1}` for all finite trees in
ordinary pebbling. -/

namespace PaperX3

open scoped Classical

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

section RootedTree

variable (G : SimpleGraph V) (htree : G.IsTree) (t : V)

/-- Children of `v` in the tree `G` rooted at `t`: neighbors strictly farther from `t`. -/
noncomputable def treeChildren (v : V) : Finset V :=
  Finset.univ.filter fun u => G.Adj v u ∧ G.dist u t = G.dist v t + 1

/-- Two distinct paths in a tree from `w` to `t` that are both shortest paths
are equal; reversing them gives identical suffixes from `t`. -/
private theorem getVert_append_cons_eq {a b c d : V} (p : G.Walk a b) (h : G.Adj b c)
    (q : G.Walk c d) :
    (p.append (SimpleGraph.Walk.cons h q)).getVert (p.length + 1) = c := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [SimpleGraph.Walk.getVert_cons_succ, ih h]

include htree in
/-- In a connected tree, every neighbor `u` of `v` has distance differing by `±1`. -/
theorem tree_adj_dist_eq {u v : V} (hadj : G.Adj u v) :
    G.dist u t = G.dist v t + 1 ∨ G.dist v t = G.dist u t + 1 := by
  have h1 : G.dist u t ≤ G.dist v t + 1 := by
    obtain ⟨p, hp⟩ := (htree.connected v t).exists_walk_length_eq_dist
    have hle := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj p)
    rw [SimpleGraph.Walk.length_cons, hp] at hle
    exact hle
  have h2 : G.dist v t ≤ G.dist u t + 1 := by
    obtain ⟨p, hp⟩ := (htree.connected u t).exists_walk_length_eq_dist
    have hle := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj.symm p)
    rw [SimpleGraph.Walk.length_cons, hp] at hle
    exact hle
  rcases Nat.lt_trichotomy (G.dist u t) (G.dist v t) with hlt | heq | hgt
  · right; omega
  · exfalso
    obtain ⟨pu, hpu⟩ := (htree.connected u t).exists_walk_length_eq_dist
    obtain ⟨pv, hpv⟩ := (htree.connected v t).exists_walk_length_eq_dist
    have hu_not_pv : u ∉ pv.support := by
      intro hmem
      have hlen : (pv.takeUntil u hmem).length + (pv.dropUntil u hmem).length = pv.length := by
        rw [← SimpleGraph.Walk.length_append]
        exact congrArg SimpleGraph.Walk.length (pv.take_spec hmem)
      have hge_rest : G.dist u t ≤ (pv.dropUntil u hmem).length :=
        SimpleGraph.dist_le (pv.dropUntil u hmem)
      have hzero : (pv.takeUntil u hmem).length = 0 := by omega
      have hvu : v = u := SimpleGraph.Walk.eq_of_length_eq_zero hzero
      exact G.ne_of_adj hadj hvu.symm
    have hsv : pv.IsPath := SimpleGraph.Walk.isPath_of_length_eq_dist pv hpv
    have hsu : pu.IsPath := SimpleGraph.Walk.isPath_of_length_eq_dist pu hpu
    have hcons_path : (SimpleGraph.Walk.cons hadj pv).IsPath :=
      SimpleGraph.Walk.IsPath.cons hsv hu_not_pv
    have huniq : SimpleGraph.Walk.cons hadj pv = pu :=
      (htree.existsUnique_path u t).unique hcons_path hsu
    have hlen_eq : (SimpleGraph.Walk.cons hadj pv).length = pu.length :=
      congrArg SimpleGraph.Walk.length huniq
    rw [SimpleGraph.Walk.length_cons, hpv, hpu, heq] at hlen_eq
    omega
  · left; omega

/-- Subtree depth bound for terminating recursion on `treeChildren`. -/
noncomputable def maxTreeDist : ℕ :=
  Finset.univ.sup fun v : V => G.dist v t

theorem dist_le_maxTreeDist (v : V) : G.dist v t ≤ maxTreeDist G t :=
  Finset.le_sup (f := fun v : V => G.dist v t) (Finset.mem_univ v)

/-- Inward collected stock at vertex `v`: `col(b, v) = b(v) + ∑_{u ∈ child(v)} ⌊col(b, u) / 2⌋`. -/
noncomputable def treeCollect (b : Config V) (v : V) : ℕ :=
  b v + ∑ u ∈ (treeChildren G t v).attach, treeCollect b u.1 / 2
termination_by maxTreeDist G t - G.dist v t
decreasing_by
  have hu : G.dist u.1 t = G.dist v t + 1 := (Finset.mem_filter.mp u.2).2.2
  have hm := dist_le_maxTreeDist G t u.1
  omega

theorem treeCollect_eq (b : Config V) (v : V) :
    treeCollect G t b v = b v + ∑ u ∈ treeChildren G t v, treeCollect G t b u / 2 := by
  conv_lhs => rw [treeCollect]
  congr 1
  exact Finset.sum_attach (treeChildren G t v) fun u => treeCollect G t b u / 2

theorem treeCollect_add_eq (b : Config V) (v : V) :
    treeCollect G t b v = b v + ∑ u ∈ treeChildren G t v, treeCollect G t b u / 2 :=
  treeCollect_eq G t b v

/-- Exact harvest formula on any finite rooted tree in ordinary pebbling:
`h(b) = treeCollect(b, t)`. -/
theorem tree_harvest_eq (b : Config V) :
    harvest (ordinaryGraph G htree.connected) t b = treeCollect G t b t := by
  set W := ordinaryGraph G htree.connected
  apply Nat.le_antisymm
  · -- Upper bound: `treeCollect(·, t)` is nonincreasing under every legal move.
    have hparent_uniq : ∀ {u p₁ p₂ : V},
        u ∈ treeChildren G t p₁ → u ∈ treeChildren G t p₂ → p₁ = p₂ := by
      intro u p₁ p₂ h1 h2
      obtain ⟨ha1, hd1⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨ha2, hd2⟩ := (Finset.mem_filter.mp h2).2
      obtain ⟨q₁, hq₁⟩ := (htree.connected p₁ t).exists_walk_length_eq_dist
      obtain ⟨q₂, hq₂⟩ := (htree.connected p₂ t).exists_walk_length_eq_dist
      have hp1 : (SimpleGraph.Walk.cons ha1.symm q₁).IsPath :=
        SimpleGraph.Walk.isPath_of_length_eq_dist _ (by simp [hq₁, hd1])
      have hp2 : (SimpleGraph.Walk.cons ha2.symm q₂).IsPath :=
        SimpleGraph.Walk.isPath_of_length_eq_dist _ (by simp [hq₂, hd2])
      have huniq : SimpleGraph.Walk.cons ha1.symm q₁ = SimpleGraph.Walk.cons ha2.symm q₂ :=
        (htree.existsUnique_path u t).unique hp1 hp2
      cases huniq
      rfl
    -- Show `treeCollect(B, t) ≤ treeCollect(A, t)` for every move `A → B`.
    have hstep_le : ∀ {A B : Config V}, PebblingStep W A B →
        treeCollect G t B t ≤ treeCollect G t A t := by
      intro A B hs
      cases hs with
      | move u v A adj stock =>
        rcases tree_adj_dist_eq G htree t adj with hup | hdown
        · -- Inward move: `u` is a child of `v`, `col(u)` drops by 2, `col(v)` unchanged.
          have hmem : u ∈ treeChildren G t v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, adj.symm, hup⟩
          have hcol : ∀ d : ℕ, ∀ w : V, maxTreeDist G t - G.dist w t = d →
              treeCollect G t (stepUpdate 2 A u v) w ≤
              if w = u then treeCollect G t A u - 2 else treeCollect G t A w := by
            intro d
            induction d using Nat.strong_induction_on with
            | ind d ih =>
              intro w hd
              rw [treeCollect_eq, treeCollect_eq]
              have hch : ∀ c ∈ treeChildren G t w,
                  treeCollect G t (stepUpdate 2 A u v) c ≤
                  if c = u then treeCollect G t A u - 2 else treeCollect G t A c := by
                intro c hc
                have hdc : G.dist c t = G.dist w t + 1 := (Finset.mem_filter.mp hc).2.2
                have hm := dist_le_maxTreeDist G t c
                exact ih (maxTreeDist G t - G.dist c t) (by omega) c rfl
              by_cases hwu : w = u
              · subst hwu
                have hno_w : w ∉ treeChildren G t w := by simp [treeChildren]
                have hsum : ∑ c ∈ treeChildren G t w,
                      treeCollect G t (stepUpdate 2 A w v) c / 2 ≤
                    ∑ c ∈ treeChildren G t w, treeCollect G t A c / 2 :=
                  Finset.sum_le_sum fun c hc => by
                    have hne : c ≠ w := fun h => hno_w (h ▸ hc)
                    exact Nat.div_le_div_right (by simpa [hne] using hch c hc)
                simp only [ite_true]
                rw [stepUpdate_source]
                have hge2 : 2 ≤ A w := stock
                omega
              · by_cases hwv : w = v
                · subst hwv
                  simp only [ite_eq_right hwu]
                  rw [stepUpdate_target 2 A (G.ne_of_adj adj)]
                  rw [treeCollect_eq G t A w]
                  have hsplit := Finset.add_sum_erase (treeChildren G t w)
                    (fun c => treeCollect G t (stepUpdate 2 A u w) c / 2) hmem
                  have hsplitA := Finset.add_sum_erase (treeChildren G t w)
                    (fun c => treeCollect G t A c / 2) hmem
                  rw [← hsplit, ← hsplitA]
                  have hu_le : treeCollect G t (stepUpdate 2 A u w) u / 2 ≤
                      (treeCollect G t A u - 2) / 2 :=
                    Nat.div_le_div_right (by simpa using hch u hmem)
                  have hrest : ∑ c ∈ (treeChildren G t w).erase u,
                        treeCollect G t (stepUpdate 2 A u w) c / 2 ≤
                      ∑ c ∈ (treeChildren G t w).erase u, treeCollect G t A c / 2 :=
                    Finset.sum_le_sum fun c hc => by
                      have hne : c ≠ u := (Finset.mem_erase.mp hc).1
                      have hm' : c ∈ treeChildren G t w := (Finset.mem_erase.mp hc).2
                      exact Nat.div_le_div_right (by simpa [hne] using hch c hm')
                  have hge2 : 2 ≤ treeCollect G t A u := by
                    rw [treeCollect_eq]; exact Nat.le_trans stock (Nat.le_add_right _ _)
                  omega
                · simp only [ite_eq_right hwu]
                  rw [stepUpdate_other 2 A hwu hwv]
                  rw [treeCollect_eq G t A w]
                  have hno_u : u ∉ treeChildren G t w := fun hm' => hwv (hparent_uniq hm' hmem)
                  have hsum : ∑ c ∈ treeChildren G t w,
                        treeCollect G t (stepUpdate 2 A u v) c / 2 ≤
                      ∑ c ∈ treeChildren G t w, treeCollect G t A c / 2 :=
                    Finset.sum_le_sum fun c hc => by
                      have hne : c ≠ u := fun h => hno_u (h ▸ hc)
                      exact Nat.div_le_div_right (by simpa [hne] using hch c hc)
                  omega
          have htne : t ≠ u := by
            intro h; subst h; simp at hup
          change treeCollect G t (stepUpdate 2 A u v) t ≤ treeCollect G t A t
          simpa [htne] using hcol (maxTreeDist G t - G.dist t t) t rfl
        · -- Outward move: `v` is a child of `u`, `col(v)` rises by ≤ 1, `col(u)` drops by ≥ 1.
          have hmem : v ∈ treeChildren G t u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, adj, hdown⟩
          have hcol : ∀ d : ℕ, ∀ w : V, maxTreeDist G t - G.dist w t = d →
              treeCollect G t (stepUpdate 2 A u v) w ≤
              if w = v then treeCollect G t A v + 1 else treeCollect G t A w := by
            intro d
            induction d using Nat.strong_induction_on with
            | ind d ih =>
              intro w hd
              rw [treeCollect_eq, treeCollect_eq]
              have hch : ∀ c ∈ treeChildren G t w,
                  treeCollect G t (stepUpdate 2 A u v) c ≤
                  if c = v then treeCollect G t A v + 1 else treeCollect G t A c := by
                intro c hc
                have hdc : G.dist c t = G.dist w t + 1 := (Finset.mem_filter.mp hc).2.2
                have hm := dist_le_maxTreeDist G t c
                exact ih (maxTreeDist G t - G.dist c t) (by omega) c rfl
              by_cases hwv : w = v
              · subst hwv
                have hno_w : w ∉ treeChildren G t w := by simp [treeChildren]
                have hsum : ∑ c ∈ treeChildren G t w,
                      treeCollect G t (stepUpdate 2 A u w) c / 2 ≤
                    ∑ c ∈ treeChildren G t w, treeCollect G t A c / 2 :=
                  Finset.sum_le_sum fun c hc => by
                    have hne : c ≠ w := fun h => hno_w (h ▸ hc)
                    exact Nat.div_le_div_right (by simpa [hne] using hch c hc)
                simp only [ite_true]
                rw [stepUpdate_target 2 A (G.ne_of_adj adj)]
                omega
              · by_cases hwu : w = u
                · subst hwu
                  simp only [ite_eq_right hwv]
                  rw [stepUpdate_source]
                  rw [treeCollect_eq G t A w]
                  have hsplit := Finset.add_sum_erase (treeChildren G t w)
                    (fun c => treeCollect G t (stepUpdate 2 A w v) c / 2) hmem
                  have hsplitA := Finset.add_sum_erase (treeChildren G t w)
                    (fun c => treeCollect G t A c / 2) hmem
                  rw [← hsplit, ← hsplitA]
                  have hv_le : treeCollect G t (stepUpdate 2 A w v) v / 2 ≤
                      treeCollect G t A v / 2 + 1 := by
                    have := Nat.div_le_div_right (c := 2) (by simpa using hch v hmem)
                    omega
                  have hrest : ∑ c ∈ (treeChildren G t w).erase v,
                        treeCollect G t (stepUpdate 2 A w v) c / 2 ≤
                      ∑ c ∈ (treeChildren G t w).erase v, treeCollect G t A c / 2 :=
                    Finset.sum_le_sum fun c hc => by
                      have hne : c ≠ v := (Finset.mem_erase.mp hc).1
                      have hm' : c ∈ treeChildren G t w := (Finset.mem_erase.mp hc).2
                      exact Nat.div_le_div_right (by simpa [hne] using hch c hm')
                  have hge2 : 2 ≤ A w := stock
                  omega
                · simp only [ite_eq_right hwv]
                  rw [stepUpdate_other 2 A hwu hwv]
                  rw [treeCollect_eq G t A w]
                  have hno_v : v ∉ treeChildren G t w := fun hm' => hwu (hparent_uniq hm' hmem)
                  have hsum : ∑ c ∈ treeChildren G t w,
                        treeCollect G t (stepUpdate 2 A u v) c / 2 ≤
                      ∑ c ∈ treeChildren G t w, treeCollect G t A c / 2 :=
                    Finset.sum_le_sum fun c hc => by
                      have hne : c ≠ v := fun h => hno_v (h ▸ hc)
                      exact Nat.div_le_div_right (by simpa [hne] using hch c hc)
                  omega
          have htnv : t ≠ v := by
            intro h; subst h; simp at hdown
          change treeCollect G t (stepUpdate 2 A u v) t ≤ treeCollect G t A t
          simpa [htnv] using hcol (maxTreeDist G t - G.dist t t) t rfl
    have hsteps : ∀ {A B : Config V}, Steps W A B →
        treeCollect G t B t ≤ treeCollect G t A t := by
      intro A B hs
      induction hs with
      | refl => exact Nat.le_refl _
      | step h _ ih => exact Nat.le_trans ih (hstep_le h)
    obtain ⟨D, sD, hD⟩ := harvest_canReachK W t b
    have hDt : D t ≤ treeCollect G t D t := by rw [treeCollect_eq]; exact Nat.le_add_right _ _
    exact Nat.le_trans hD (Nat.le_trans hDt (hsteps sD))
  · -- Lower bound: by induction from leaves upward, the subtree rooted at `v`
    -- delivers `treeCollect(b, v)` pebbles to `v` using only stock in that subtree.
    let subStock : V → Config V := fun v w =>
      if G.dist w t ≥ G.dist v t ∧
          (∃ p : G.Walk w v, p.length + G.dist v t = G.dist w t)
      then b w else 0
    -- Use `b`-supported disjoint child subtrees directly.
    have hsub_reach : ∀ d : ℕ, ∀ v : V, maxTreeDist G t - G.dist v t = d →
        CanReachK W (subStock v) v (treeCollect G t b v) := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro v hd
        -- Children subtrees are pairwise disjoint and disjoint from `{v}`.
        have hdisj_self : ∀ c ∈ treeChildren G t v, subStock c v = 0 := by
          intro c hc
          have hcd := (Finset.mem_filter.mp hc).2.2
          simp [subStock]; omega
        have hdisj_pair : ∀ c₁ ∈ treeChildren G t v, ∀ c₂ ∈ treeChildren G t v,
            c₁ ≠ c₂ → ∀ w : V, subStock c₁ w = 0 ∨ subStock c₂ w = 0 := by
          intro c₁ hc₁ c₂ hc₂ hne w
          by_contra hboth
          push Not at hboth
          simp only [subStock] at hboth
          split_ifs at hboth with h1 h2
          · obtain ⟨p₁, hp₁⟩ := h1.2
            obtain ⟨p₂, hp₂⟩ := h2.2
            have ha1 := (Finset.mem_filter.mp hc₁).2.1
            have hd1 := (Finset.mem_filter.mp hc₁).2.2
            have ha2 := (Finset.mem_filter.mp hc₂).2.1
            have hd2 := (Finset.mem_filter.mp hc₂).2.2
            obtain ⟨pv, hpv⟩ := (htree.connected v t).exists_walk_length_eq_dist
            have hw1 : (p₁.append (SimpleGraph.Walk.cons ha1.symm pv)).IsPath :=
              SimpleGraph.Walk.isPath_of_length_eq_dist _ (by
                rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, hpv]; omega)
            have hw2 : (p₂.append (SimpleGraph.Walk.cons ha2.symm pv)).IsPath :=
              SimpleGraph.Walk.isPath_of_length_eq_dist _ (by
                rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, hpv]; omega)
            have heq := (htree.existsUnique_path w t).unique hw1 hw2
            have hrev : pv.reverse.append (SimpleGraph.Walk.cons ha1 p₁.reverse) =
                pv.reverse.append (SimpleGraph.Walk.cons ha2 p₂.reverse) := by
              have hr := congrArg SimpleGraph.Walk.reverse heq
              rw [SimpleGraph.Walk.reverse_append, SimpleGraph.Walk.reverse_append,
                  SimpleGraph.Walk.reverse_cons, SimpleGraph.Walk.reverse_cons,
                  ← SimpleGraph.Walk.append_assoc, ← SimpleGraph.Walk.append_assoc] at hr
              simpa [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.nil_append] using hr
            have hgv := congrArg (fun p => p.getVert (pv.reverse.length + 1)) hrev
            rw [getVert_append_cons_eq G pv.reverse ha1 p₁.reverse,
                getVert_append_cons_eq G pv.reverse ha2 p₂.reverse] at hgv
            exact hne hgv
          · exact hboth.2 rfl
          · exact hboth.1 rfl
          · exact hboth.1 rfl
        have hfit : ∀ s : Finset V, s ⊆ treeChildren G t v →
            CanReachK W (fun w => if w = v then b v else
              ∑ c ∈ s, subStock c w) v (b v + ∑ c ∈ s, treeCollect G t b c / 2) := by
          intro s hs
          induction s using Finset.induction_on with
          | empty =>
            simp; exact canReachK_of_stock W _ _ (by simp)
          | @insert c s hc ihs =>
            have hcm : c ∈ treeChildren G t v := hs (Finset.mem_insert_self c s)
            have hss : s ⊆ treeChildren G t v := (Finset.subset_insert c s).trans hs
            have hsplit : (fun w => if w = v then b v else ∑ c' ∈ insert c s, subStock c' w) =
                configAdd (subStock c) (fun w => if w = v then b v else ∑ c' ∈ s, subStock c' w) := by
              funext w
              by_cases hwv : w = v
              · subst hwv; simp [hdisj_self c hcm]
              · simp [hwv, Finset.sum_insert hc]
            have hc_reach : CanReachK W (subStock c) v (treeCollect G t b c / 2) := by
              have hcd := (Finset.mem_filter.mp hcm).2.2
              have hadj := (Finset.mem_filter.mp hcm).2.1
              have hcr := ih (maxTreeDist G t - G.dist c t) (by
                have := dist_le_maxTreeDist G t c; omega) c rfl
              obtain ⟨D, sD, hD⟩ := hcr
              have hp : CanReachK W D v (treeCollect G t b c / 2) := by
                have hpure : CanReachK W (pureConfig c (treeCollect G t b c)) v
                    (treeCollect G t b c / 2) := by
                  have h1 := walk_delivers W (SimpleGraph.Walk.cons hadj.symm .nil)
                    (treeCollect G t b c / 2)
                  refine canReachK_monotone W h1 ?_
                  intro w
                  by_cases hwc : w = c
                  · subst hwc; simp [walkWeight, W, ordinaryGraph]; omega
                  · simp [pureConfig_ne _ hwc]
                exact canReachK_monotone W hpure fun w => by
                  by_cases hwc : w = c
                  · subst hwc; simpa using hD
                  · simp [pureConfig_ne _ hwc]
              obtain ⟨E, sE, hE⟩ := hp
              exact ⟨E, sD.trans sE, hE⟩
            rw [hsplit, Finset.sum_insert hc]
            have hadd := canReachK_add W hc_reach (ihs hss)
            exact canReachK_mono_k W hadd (by omega)
        have hle_sub : ConfigLe (fun w => if w = v then b v else
            ∑ c ∈ treeChildren G t v, subStock c w) (subStock v) := by
          intro w
          by_cases hwv : w = v
          · subst hwv; simp [subStock]
          · simp only [hwv, ite_false]
            by_cases hex : ∃ c ∈ treeChildren G t v, subStock c w ≠ 0
            · obtain ⟨c, hcm, hne⟩ := hex
              have hsum_eq : ∑ c' ∈ treeChildren G t v, subStock c' w = subStock c w :=
                Finset.sum_eq_single c
                  (fun c' hc' hneq => (hdisj_pair c hcm c' hc' (Ne.symm hneq) w).resolve_left hne)
                  (fun h => absurd hcm h)
              rw [hsum_eq]
              simp only [subStock] at hne ⊢
              split_ifs at hne with hcond
              · obtain ⟨p, hp⟩ := hcond.2
                have ha := (Finset.mem_filter.mp hcm).2.1
                have hdv := (Finset.mem_filter.mp hcm).2.2
                have hcond_v : G.dist w t ≥ G.dist v t ∧
                    ∃ q : G.Walk w v, q.length + G.dist v t = G.dist w t :=
                  ⟨by omega, p.append (SimpleGraph.Walk.cons ha.symm .nil), by simp; omega⟩
                rw [ite_eq_left hcond_v]
                split_ifs <;> simp
              · exact absurd rfl hne
            · push Not at hex
              rw [Finset.sum_eq_zero fun c hc => hex c hc]
              exact Nat.zero_le _
        rw [treeCollect_eq]
        exact canReachK_monotone W (hfit (treeChildren G t v) (Finset.Subset.refl _)) hle_sub
    have ht_le : ConfigLe (subStock t) b := fun w => by
      dsimp only [subStock]; split_ifs <;> simp
    rw [le_harvest_iff]
    exact canReachK_monotone W (hsub_reach (maxTreeDist G t - G.dist t t) t rfl) ht_le

include htree in
/-- Adding 1 to vertex `v` in a rooted tree raises `treeCollect` at an ancestor `w`
(i.e. `w` lies on the unique path from `v` to `t`, with `v ∈ subtree(w)`). -/
theorem treeCollect_add_unit_eq (b : Config V) (v : V) :
    ∀ d : ℕ, ∀ w : V, maxTreeDist G t - G.dist w t = d →
    treeCollect G t (configAdd b (unitConfig v)) w =
      treeCollect G t b w +
        if (∃ p : G.Walk v w, p.length + G.dist w t = G.dist v t) ∧
           (∀ x : V, x ≠ w →
            (∃ p1 : G.Walk v x, p1.length + G.dist x t = G.dist v t) →
            (∃ p2 : G.Walk x w, p2.length + G.dist w t = G.dist x t) →
            treeCollect G t b x % 2 = 1)
        then 1 else 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro w hd
    have hch : ∀ c ∈ treeChildren G t w,
        treeCollect G t (configAdd b (unitConfig v)) c =
          treeCollect G t b c +
            if (∃ p : G.Walk v c, p.length + G.dist c t = G.dist v t) ∧
               (∀ x : V, x ≠ c →
                (∃ p1 : G.Walk v x, p1.length + G.dist x t = G.dist v t) →
                (∃ p2 : G.Walk x c, p2.length + G.dist c t = G.dist x t) →
                treeCollect G t b x % 2 = 1)
            then 1 else 0 := fun c hc => by
      have hdc : G.dist c t = G.dist w t + 1 := (Finset.mem_filter.mp hc).2.2
      exact ih (maxTreeDist G t - G.dist c t) (by have := dist_le_maxTreeDist G t c; omega) c rfl
    have huniq_child : ∀ {c₁ c₂ : V}, c₁ ∈ treeChildren G t w → c₂ ∈ treeChildren G t w →
        (∃ p : G.Walk v c₁, p.length + G.dist c₁ t = G.dist v t) →
        (∃ p : G.Walk v c₂, p.length + G.dist c₂ t = G.dist v t) → c₁ = c₂ := by
      rintro c₁ c₂ hc₁ hc₂ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
      have ha1 := (Finset.mem_filter.mp hc₁).2.1
      have hd1 := (Finset.mem_filter.mp hc₁).2.2
      have ha2 := (Finset.mem_filter.mp hc₂).2.1
      have hd2 := (Finset.mem_filter.mp hc₂).2.2
      obtain ⟨pw, hpw⟩ := (htree.connected w t).exists_walk_length_eq_dist
      have hw1 : (p₁.append (SimpleGraph.Walk.cons ha1.symm pw)).IsPath :=
        SimpleGraph.Walk.isPath_of_length_eq_dist _ (by
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, hpw]; omega)
      have hw2 : (p₂.append (SimpleGraph.Walk.cons ha2.symm pw)).IsPath :=
        SimpleGraph.Walk.isPath_of_length_eq_dist _ (by
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, hpw]; omega)
      have heq := (htree.existsUnique_path v t).unique hw1 hw2
      have hrev : pw.reverse.append (SimpleGraph.Walk.cons ha1 p₁.reverse) =
          pw.reverse.append (SimpleGraph.Walk.cons ha2 p₂.reverse) := by
        have hr := congrArg SimpleGraph.Walk.reverse heq
        rw [SimpleGraph.Walk.reverse_append, SimpleGraph.Walk.reverse_append,
            SimpleGraph.Walk.reverse_cons, SimpleGraph.Walk.reverse_cons,
            ← SimpleGraph.Walk.append_assoc, ← SimpleGraph.Walk.append_assoc] at hr
        simpa [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.nil_append] using hr
      have hgv := congrArg (fun p => p.getVert (pw.reverse.length + 1)) hrev
      rw [getVert_append_cons_eq G pw.reverse ha1 p₁.reverse,
          getVert_append_cons_eq G pw.reverse ha2 p₂.reverse] at hgv
      exact hgv
    rw [treeCollect_eq, treeCollect_eq]
    by_cases hvw : v = w
    · subst hvw
      have hno : ∀ c ∈ treeChildren G t v,
          ¬ ∃ p : G.Walk v c, p.length + G.dist c t = G.dist v t := by
        rintro c hc ⟨_, hp⟩
        have := (Finset.mem_filter.mp hc).2.2; omega
      have hsum : ∑ c ∈ treeChildren G t v,
            treeCollect G t (configAdd b (unitConfig v)) c / 2 =
          ∑ c ∈ treeChildren G t v, treeCollect G t b c / 2 :=
        Finset.sum_congr rfl fun c hc => by rw [hch c hc, ite_eq_right (fun h => hno c hc h.1)]; simp
      have hcond : (∃ p : G.Walk v v, p.length + G.dist v t = G.dist v t) ∧
          (∀ x : V, x ≠ v →
            (∃ p1 : G.Walk v x, p1.length + G.dist x t = G.dist v t) →
            (∃ p2 : G.Walk x v, p2.length + G.dist v t = G.dist x t) →
            treeCollect G t b x % 2 = 1) :=
        ⟨⟨.nil, by simp⟩, fun x hx ⟨p1, h1⟩ ⟨p2, h2⟩ => by
          have heqx : G.dist x t = G.dist v t := by omega
          have hp1_zero : p1.length = 0 := by omega
          exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero hp1_zero).symm hx⟩
      rw [hsum, ite_eq_left hcond]
      simp only [configAdd_apply, unitConfig_self]; omega
    · simp only [configAdd_apply, unitConfig_ne (Ne.symm hvw), Nat.add_zero]
      by_cases hdesc : ∃ p : G.Walk v w, p.length + G.dist w t = G.dist v t
      · obtain ⟨p, hp⟩ := hdesc
        -- Extract the unique child `c` of `w` on `p` (since `v ≠ w`).
        have hlen_pos : 0 < p.length := by
          by_contra hz
          exact hvw (SimpleGraph.Walk.eq_of_length_eq_zero (p := p) (by omega))
        have ⟨c, hc_mem, p', hp'⟩ : ∃ c ∈ treeChildren G t w,
            ∃ p' : G.Walk v c, p'.length + G.dist c t = G.dist v t := by
          generalize hpr : p.reverse = r
          cases r with
          | nil => exfalso; have := congrArg SimpleGraph.Walk.length hpr; simp at this; omega
          | @cons _ c _ hadj rest =>
            have hc_len : rest.length + 1 = p.length := by
              have := congrArg SimpleGraph.Walk.length hpr
              simp at this; omega
            have hc_dist : G.dist c t = G.dist w t + 1 := by
              have hle1 : G.dist c t ≤ G.dist w t + 1 := by
                obtain ⟨qw, hqw⟩ := (htree.connected w t).exists_walk_length_eq_dist
                exact (SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj.symm qw)).trans (by simp [hqw])
              have hle2 : G.dist v t ≤ rest.length + G.dist c t := by
                obtain ⟨qc, hqc⟩ := (htree.connected c t).exists_walk_length_eq_dist
                have hle := SimpleGraph.dist_le (rest.reverse.append qc)
                rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hqc] at hle
                exact hle
              omega
            exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hc_dist⟩,
              rest.reverse, by simp; omega⟩
        have hsplit_new := Finset.add_sum_erase (treeChildren G t w)
          (fun x => treeCollect G t (configAdd b (unitConfig v)) x / 2) hc_mem
        have hsplit_old := Finset.add_sum_erase (treeChildren G t w)
          (fun x => treeCollect G t b x / 2) hc_mem
        rw [← hsplit_new, ← hsplit_old]
        have hrest : ∑ x ∈ (treeChildren G t w).erase c,
              treeCollect G t (configAdd b (unitConfig v)) x / 2 =
            ∑ x ∈ (treeChildren G t w).erase c, treeCollect G t b x / 2 :=
          Finset.sum_congr rfl fun x hx => by
            have hne : x ≠ c := (Finset.mem_erase.mp hx).1
            have hxm : x ∈ treeChildren G t w := (Finset.mem_erase.mp hx).2
            rw [hch x hxm, ite_eq_right (fun h => hne (huniq_child hxm hc_mem h.1 ⟨p', hp'⟩))]
            simp
        rw [hrest, hch c hc_mem]
        have hodd_c_iff :
            ((∃ p : G.Walk v c, p.length + G.dist c t = G.dist v t) ∧
             (∀ x : V, x ≠ c →
              (∃ p1 : G.Walk v x, p1.length + G.dist x t = G.dist v t) →
              (∃ p2 : G.Walk x c, p2.length + G.dist c t = G.dist x t) →
              treeCollect G t b x % 2 = 1)) ∧ treeCollect G t b c % 2 = 1 ↔
            ((∃ p : G.Walk v w, p.length + G.dist w t = G.dist v t) ∧
             (∀ x : V, x ≠ w →
              (∃ p1 : G.Walk v x, p1.length + G.dist x t = G.dist v t) →
              (∃ p2 : G.Walk x w, p2.length + G.dist w t = G.dist x t) →
              treeCollect G t b x % 2 = 1)) := by
          have ha_cw := (Finset.mem_filter.mp hc_mem).2.1
          have hd_cw := (Finset.mem_filter.mp hc_mem).2.2
          constructor
          · rintro ⟨⟨_, hall_c⟩, hodd_c⟩
            refine ⟨⟨p, hp⟩, fun x hxw hx1 hx2 => ?_⟩
            by_cases hxc : x = c
            · exact hxc ▸ hodd_c
            · obtain ⟨q1, hq1⟩ := hx1
              obtain ⟨q2, hq2⟩ := hx2
              -- `q2` ends at `w` with length ≥ 1; its last edge must come from `c`.
              have ⟨q2', hq2'⟩ : ∃ q2' : G.Walk x c, q2'.length + G.dist c t = G.dist x t := by
                generalize hqr : q2.reverse = r
                cases r with
                | nil => exfalso; exact hxw rfl
                | @cons _ c' _ hadj' rest' =>
                  have hc'_len : rest'.length + 1 = q2.length := by
                    have := congrArg SimpleGraph.Walk.length hqr
                    simp at this; omega
                  have hc'_dist : G.dist c' t = G.dist w t + 1 := by
                    have hle1 : G.dist c' t ≤ G.dist w t + 1 := by
                      obtain ⟨qw, hqw⟩ := (htree.connected w t).exists_walk_length_eq_dist
                      exact (SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj'.symm qw)).trans (by simp [hqw])
                    have hle2 : G.dist x t ≤ rest'.length + G.dist c' t := by
                      obtain ⟨qc', hqc'⟩ := (htree.connected c' t).exists_walk_length_eq_dist
                      have := SimpleGraph.dist_le (rest'.reverse.append qc')
                      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hqc'] at this
                      exact this
                    omega
                  have hcm' : c' ∈ treeChildren G t w :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj', hc'_dist⟩
                  have hceq : c' = c := huniq_child hcm' hc_mem
                    ⟨q1.append rest'.reverse, by simp; omega⟩ ⟨p', hp'⟩
                  subst hceq
                  exact ⟨rest'.reverse, by simp; omega⟩
              exact hall_c x hxc ⟨q1, hq1⟩ ⟨q2', hq2'⟩
          · rintro ⟨_, hall_w⟩
            have hcw_ne : c ≠ w := fun h => by subst h; omega
            have hodd_c := hall_w c hcw_ne ⟨p', hp'⟩ ⟨.cons ha_cw.symm .nil, by simp [hd_cw]; omega⟩
            refine ⟨⟨⟨p', hp'⟩, fun x hxc hx1 hx2 => ?_⟩, hodd_c⟩
            obtain ⟨q2, hq2⟩ := hx2
            have hxw : x ≠ w := fun h => by subst h; omega
            exact hall_w x hxw hx1 ⟨q2.append (.cons ha_cw.symm .nil), by simp; omega⟩
        by_cases hC : ((∃ p : G.Walk v c, p.length + G.dist c t = G.dist v t) ∧
            (∀ x : V, x ≠ c →
              (∃ p1 : G.Walk v x, p1.length + G.dist x t = G.dist v t) →
              (∃ p2 : G.Walk x c, p2.length + G.dist c t = G.dist x t) →
              treeCollect G t b x % 2 = 1))
        · rw [ite_eq_left hC]
          by_cases ho : treeCollect G t b c % 2 = 1
          · rw [ite_eq_left (hodd_c_iff.mp ⟨hC, ho⟩)]
            have hd : (treeCollect G t b c + 1) / 2 = treeCollect G t b c / 2 + 1 := by omega
            omega
          · rw [ite_eq_right (fun h => ho (hodd_c_iff.mpr h).2)]
            have hd : (treeCollect G t b c + 1) / 2 = treeCollect G t b c / 2 := by omega
            omega
        · rw [ite_eq_right hC, ite_eq_right (fun h => hC (hodd_c_iff.mpr h).1)]; simp
      · have hno : ∀ c ∈ treeChildren G t w,
            ¬ ∃ p : G.Walk v c, p.length + G.dist c t = G.dist v t := by
          rintro c hc ⟨p, hp⟩
          have ha := (Finset.mem_filter.mp hc).2.1
          have hcd := (Finset.mem_filter.mp hc).2.2
          exact hdesc ⟨p.append (.cons ha.symm .nil), by simp; omega⟩
        have hsum : ∑ c ∈ treeChildren G t w,
              treeCollect G t (configAdd b (unitConfig v)) c / 2 =
            ∑ c ∈ treeChildren G t w, treeCollect G t b c / 2 :=
          Finset.sum_congr rfl fun c hc => by rw [hch c hc, ite_eq_right (fun h => hno c hc h.1)]; simp
        rw [hsum, ite_eq_right (fun h => hdesc h.1)]; simp

/-- **Rooted-tree criticality characterization (Theorem 12):** in ordinary pebbling
on a finite tree rooted at `t`, a board `b` is critical if and only if every
nonroot vertex has odd inward-collected stock. -/
theorem tree_isCritical_iff_odd (b : Config V) :
    IsCritical (ordinaryGraph G htree.connected) t b ↔
      ∀ v : V, v ≠ t → treeCollect G t b v % 2 = 1 := by
  constructor
  · intro hcrit v hvt
    have hv := hcrit v
    rw [tree_harvest_eq G htree t, tree_harvest_eq G htree t,
        treeCollect_add_unit_eq G htree t b v (maxTreeDist G t - G.dist t t) t rfl] at hv
    by_contra hne
    have hnot : ¬ ((∃ p : G.Walk v t, p.length + G.dist t t = G.dist v t) ∧
        (∀ x : V, x ≠ t →
          (∃ p1 : G.Walk v x, p1.length + G.dist x t = G.dist v t) →
          (∃ p2 : G.Walk x t, p2.length + G.dist t t = G.dist x t) →
          treeCollect G t b x % 2 = 1)) := by
      rintro ⟨_, hall⟩
      obtain ⟨pvt, hpvt⟩ := (htree.connected v t).exists_walk_length_eq_dist
      exact hne (hall v hvt ⟨.nil, by simp⟩ ⟨pvt, by simp [hpvt]⟩)
    rw [ite_eq_right hnot] at hv
    omega
  · intro hodd v
    rw [tree_harvest_eq G htree t, tree_harvest_eq G htree t,
        treeCollect_add_unit_eq G htree t b v (maxTreeDist G t - G.dist t t) t rfl]
    obtain ⟨pvt, hpvt⟩ := (htree.connected v t).exists_walk_length_eq_dist
    have hcond : (∃ p : G.Walk v t, p.length + G.dist t t = G.dist v t) ∧
        (∀ x : V, x ≠ t →
          (∃ p1 : G.Walk v x, p1.length + G.dist x t = G.dist v t) →
          (∃ p2 : G.Walk x t, p2.length + G.dist t t = G.dist x t) →
          treeCollect G t b x % 2 = 1) :=
      ⟨⟨pvt, by simp [hpvt]⟩, fun x hxt _ _ => hodd x hxt⟩
    rw [ite_eq_left hcond]


end RootedTree

end PaperX3
