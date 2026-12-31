import PaperX3.RootedTrees
import PaperX3.EventualPoly

/-! Exact leading coefficient count `c = Q / 2^{n-1}` for all finite rooted trees
in ordinary pebbling (Theorem 12). -/

namespace PaperX3

open scoped Classical

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

section RootedTreeCount

variable (G : SimpleGraph V) (htree : G.IsTree) (t : V)

/-- **All rooted trees theorem (Theorem 12):** for every finite tree `G` on `n ≥ 1`
vertices rooted at `t`, the leading coefficient count of componentwise maximal
losing configurations in ordinary pebbling is exactly `c = Q / 2^{n-1}`. -/
theorem tree_critActiveCount :
    let W := ordinaryGraph G htree.connected
    critActiveCount W t (elemCutoff W t) =
      priceProd W t / 2 ^ (Fintype.card V - 1) := by
  set W := ordinaryGraph G htree.connected
  set T := elemCutoff W t
  -- Every nonroot vertex has even pure price `q_v = 2^{d(v,t)}` (`d(v,t) ≥ 1`).
  have hq_eq : ∀ v : V, purePrice W t v = 2 ^ G.dist v t :=
    fun v => purePrice_ordinary G htree.connected t v
  have hq_even : ∀ v : V, v ≠ t → 2 ∣ purePrice W t v := by
    intro v hvt
    rw [hq_eq]
    have hd : 1 ≤ G.dist v t := by
      by_contra hz
      exact hvt (htree.connected.dist_eq_zero_iff.mp (by omega))
    exact dvd_pow_self 2 (by omega)
  -- The exact parity count for a single vertex given fixed child sums:
  -- among `q_v` consecutive integers (`2 ∣ q_v`), exactly `q_v / 2` make `b_v + s` odd.
  have hhalf : ∀ (lo q s : ℕ), 2 ∣ q →
      ((Finset.range q).filter fun r => (lo + r + s) % 2 = 1).card = q / 2 := by
    intro lo q s ⟨k, hk⟩
    subst hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.range (2 * (k + 1)) =
          insert (2 * k + 1) (insert (2 * k) (Finset.range (2 * k))) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega
      rw [hsplit]
      have h1 : 2 * k + 1 ∉ insert (2 * k) (Finset.range (2 * k)) := by simp
      have h2 : 2 * k ∉ Finset.range (2 * k) := by simp
      have hcard_ins : ((insert (2 * k + 1) (insert (2 * k) (Finset.range (2 * k)))).filter
          fun r => (lo + r + s) % 2 = 1).card =
          ((Finset.range (2 * k)).filter fun r => (lo + r + s) % 2 = 1).card + 1 := by
        rw [Finset.filter_insert, Finset.filter_insert]
        by_cases hp : (lo + 2 * k + s) % 2 = 1
        · have hp1 : (lo + (2 * k + 1) + s) % 2 ≠ 1 := by omega
          rw [ite_eq_right hp1, ite_eq_left hp,
              Finset.card_insert_of_notMem (by intro hm; exact h2 (Finset.mem_filter.mp hm).1)]
        · have hp1 : (lo + (2 * k + 1) + s) % 2 = 1 := by omega
          rw [ite_eq_left hp1, ite_eq_right hp,
              Finset.card_insert_of_notMem (by intro hm; exact h1 (by
                have := (Finset.mem_filter.mp hm).1; simp [this]))]
      rw [hcard_ins, ih]; omega
  -- Compute the cardinality by induction on `s` ordered by decreasing distance.
  let nonroot : Finset V := Finset.univ.erase t
  have hprod_even : ∏ v ∈ nonroot, purePrice W t v = priceProd W t := by
    unfold priceProd
    rw [← Finset.mul_prod_erase Finset.univ (fun v => purePrice W t v) (Finset.mem_univ t),
        purePrice_self, Nat.one_mul]
  have h2pow_prod : 2 ^ (Fintype.card V - 1) * ∏ v ∈ nonroot, (purePrice W t v / 2) = priceProd W t := by
    rw [← hprod_even]
    have hcard_nr : nonroot.card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ]
    rw [← hcard_nr, ← Finset.prod_const 2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v hv => ?_
    exact Nat.mul_div_cancel' (hq_even v (Finset.mem_erase.mp hv).1)
  have hgoal_eq : priceProd W t / 2 ^ (Fintype.card V - 1) =
      ∏ v ∈ nonroot, (purePrice W t v / 2) := by
    rw [← h2pow_prod, Nat.mul_div_right _ (pow_pos (by decide : 0 < 2) _)]
  dsimp only
  rw [hgoal_eq]
  -- Count active residue vectors `r : ∀ v, Fin (q_v)` such that all `v ∈ nonroot` have odd collection.
  -- Process `S ⊆ nonroot` that is downward-closed (all children of `v ∈ S` lie in `S`).
  let colOf (r : ∀ v : V, Fin (purePrice W t v)) : Config V := fun v => T v + (r v).val
  have hcard_eq_res : critActiveCount W t T =
      ((Finset.univ : Finset (∀ v : V, Fin (purePrice W t v))).filter
        fun r => ∀ v ∈ nonroot, treeCollect G t (colOf r) v % 2 = 1).card := by
    unfold critActiveCount
    have e : {b : Box W t T // IsFullyActive b ∧ IsCritical W t b.toConfig} ≃
        {r : ∀ v : V, Fin (purePrice W t v) // ∀ v ∈ nonroot, treeCollect G t (colOf r) v % 2 = 1} :=
      { toFun := fun ⟨b, hfa, hcrit⟩ =>
          ⟨fun v => ⟨(b v).val - T v, by have := (b v).isLt; have := hfa v; omega⟩, fun v hv => by
            have heq : colOf (fun w => ⟨(b w).val - T w, by have := (b w).isLt; have := hfa w; omega⟩) =
                b.toConfig := funext fun w => by dsimp only [colOf, Box.toConfig]; have := hfa w; omega
            rw [heq]
            exact (tree_isCritical_iff_odd G htree t b.toConfig).mp hcrit v (Finset.mem_erase.mp hv).1⟩
        invFun := fun ⟨r, hodd⟩ =>
          let b : Box W t T := fun v => ⟨T v + (r v).val, Nat.add_lt_add_left (r v).isLt (T v)⟩
          ⟨b, fun v => Nat.le_add_right _ _,
           (tree_isCritical_iff_odd G htree t b.toConfig).mpr fun v hvt =>
             hodd v (Finset.mem_erase.mpr ⟨hvt, Finset.mem_univ v⟩)⟩
        left_inv := fun ⟨b, hfa, _⟩ => by
          apply Subtype.ext; funext v; apply Fin.ext
          have := hfa v; dsimp only; omega
        right_inv := fun ⟨r, _⟩ => by
          apply Subtype.ext; funext v; apply Fin.ext; dsimp only; omega }
    exact (Fintype.card_congr e).trans (Fintype.card_subtype _)
  rw [hcard_eq_res]
  -- Eliminate `r t` (unique choice `0` since `q_t = 1` and `t ∉ nonroot`).
  have hcol_indep_t : ∀ (r₁ r₂ : ∀ v : V, Fin (purePrice W t v)),
      (∀ v ∈ nonroot, r₁ v = r₂ v) → ∀ v ∈ nonroot,
        treeCollect G t (colOf r₁) v = treeCollect G t (colOf r₂) v := by
    intro r₁ r₂ hsame v hv
    have aux : ∀ d : ℕ, ∀ w : V, maxTreeDist G t - G.dist w t = d → w ∈ nonroot →
        treeCollect G t (colOf r₁) w = treeCollect G t (colOf r₂) w := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro w hd hwm
        rw [treeCollect_eq, treeCollect_eq]
        have hself : colOf r₁ w = colOf r₂ w := by simp [colOf, hsame w hwm]
        have hsum : ∑ c ∈ treeChildren G t w, treeCollect G t (colOf r₁) c / 2 =
            ∑ c ∈ treeChildren G t w, treeCollect G t (colOf r₂) c / 2 :=
          Finset.sum_congr rfl fun c hc => by
            have hcd := (Finset.mem_filter.mp hc).2.2
            have hcm : c ∈ nonroot := Finset.mem_erase.mpr
              ⟨fun h => by subst h; simp at hcd, Finset.mem_univ c⟩
            rw [ih (maxTreeDist G t - G.dist c t) (by have := dist_le_maxTreeDist G t c; omega) c rfl hcm]
        rw [hself, hsum]
    exact aux (maxTreeDist G t - G.dist v t) v rfl hv
  -- Induct on downward-closed subsets `S ⊆ nonroot`.
  have hdown_count : ∀ (k : ℕ) (S : Finset V), S.card = k → S ⊆ nonroot →
      (∀ v ∈ S, treeChildren G t v ⊆ S) →
      ((Finset.univ : Finset (∀ v : S, Fin (purePrice W t v.1))).filter fun r =>
        ∀ v ∈ S, treeCollect G t (fun w => if hw : w ∈ S then T w + (r ⟨w, hw⟩).val else 0) v % 2 = 1).card =
      ∏ v ∈ S, (purePrice W t v / 2) := by
    intro k
    induction k with
    | zero =>
      intro S hcard _ _
      rw [Finset.card_eq_zero.mp hcard]
      simp
    | succ k ih =>
      intro S hcard hsub hdown
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      -- Pick a vertex `v0 ∈ S` of minimum distance to `t` (so no vertex in `S` is a parent of `v0`).
      obtain ⟨v0, hv0, hv0_min⟩ := Finset.exists_min_image S (fun v => G.dist v t) hSne
      let S' := S.erase v0
      have hS'_card : S'.card = k := by rw [Finset.card_erase_of_mem hv0, hcard]; omega
      have hS'_sub : S' ⊆ nonroot := (Finset.erase_subset v0 S).trans hsub
      have hS'_down : ∀ v ∈ S', treeChildren G t v ⊆ S' := fun v hv c hc => by
        have hvm : v ∈ S := (Finset.mem_erase.mp hv).2
        have hcm : c ∈ S := hdown v hvm hc
        have hne : c ≠ v0 := fun heq => by
          have hcd := (Finset.mem_filter.mp hc).2.2
          have hle := hv0_min v hvm
          subst heq; omega
        exact Finset.mem_erase.mpr ⟨hne, hcm⟩
      -- `treeCollect` on `S'` does not depend on `v0`.
      have hcol_S' : ∀ (r : ∀ v : S, Fin (purePrice W t v.1)) (w : V), w ∈ S' →
          treeCollect G t (fun x => if hx : x ∈ S then T x + (r ⟨x, hx⟩).val else 0) w =
          treeCollect G t (fun x => if hx : x ∈ S' then T x + (r ⟨x, (Finset.mem_erase.mp hx).2⟩).val else 0) w := by
        intro r w hw
        have aux : ∀ d : ℕ, ∀ u : V, maxTreeDist G t - G.dist u t = d → u ∈ S' →
            treeCollect G t (fun x => if hx : x ∈ S then T x + (r ⟨x, hx⟩).val else 0) u =
            treeCollect G t (fun x => if hx : x ∈ S' then T x + (r ⟨x, (Finset.mem_erase.mp hx).2⟩).val else 0) u := by
          intro d
          induction d using Nat.strong_induction_on with
          | ind d ihd =>
            intro u hd hu
            rw [treeCollect_eq, treeCollect_eq]
            have hum : u ∈ S := (Finset.mem_erase.mp hu).2
            rw [dite_eq_left hum, dite_eq_left hu]
            congr 1
            refine Finset.sum_congr rfl fun c hc => ?_
            have hcm : c ∈ S' := hS'_down u hu hc
            have hcd := (Finset.mem_filter.mp hc).2.2
            rw [ihd (maxTreeDist G t - G.dist c t) (by have := dist_le_maxTreeDist G t c; omega) c rfl hcm]
        exact aux (maxTreeDist G t - G.dist w t) w rfl hw
      -- Split `r : ∀ v : S, Fin q_v` into `(r' : ∀ v : S', Fin q_v)` and `r0 : Fin q_{v0}`.
      have hq_v0 : 2 ∣ purePrice W t v0 := hq_even v0 (Finset.mem_erase.mp (hsub hv0)).1
      let goodS' := (Finset.univ : Finset (∀ v : S', Fin (purePrice W t v.1))).filter fun r' =>
        ∀ v ∈ S', treeCollect G t (fun w => if hw : w ∈ S' then T w + (r' ⟨w, hw⟩).val else 0) v % 2 = 1
      let childSum (r' : ∀ v : S', Fin (purePrice W t v.1)) : ℕ :=
        ∑ c ∈ treeChildren G t v0,
          treeCollect G t (fun w => if hw : w ∈ S' then T w + (r' ⟨w, hw⟩).val else 0) c / 2
      have hfib : ((Finset.univ : Finset (∀ v : S, Fin (purePrice W t v.1))).filter fun r =>
            ∀ v ∈ S, treeCollect G t (fun w => if hw : w ∈ S then T w + (r ⟨w, hw⟩).val else 0) v % 2 = 1).card =
          ∑ r' ∈ goodS',
            ((Finset.range (purePrice W t v0)).filter fun x => (T v0 + x + childSum r') % 2 = 1).card := by
        let goodS := (Finset.univ : Finset (∀ v : S, Fin (purePrice W t v.1))).filter fun r =>
          ∀ v ∈ S, treeCollect G t (fun w => if hw : w ∈ S then T w + (r ⟨w, hw⟩).val else 0) v % 2 = 1
        let target := goodS'.sigma fun r' =>
          (Finset.range (purePrice W t v0)).filter fun x => (T v0 + x + childSum r') % 2 = 1
        rw [← Finset.card_sigma]
        refine Finset.card_bij
          (fun r _ => ⟨fun v => r ⟨v.1, (Finset.mem_erase.mp v.2).2⟩, (r ⟨v0, hv0⟩).val⟩)
          (fun r hr => ?_) (fun r₁ _ r₂ _ heq => ?_) (fun p hp => ?_)
        · have hall := (Finset.mem_filter.mp hr).2
          refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (r ⟨v0, hv0⟩).isLt, ?_⟩⟩
          · rw [← hcol_S' r v hv]; exact hall v (Finset.mem_erase.mp hv).2
          · have hv0_odd := hall v0 hv0
            rw [treeCollect_eq, dite_eq_left hv0] at hv0_odd
            have hcs : ∑ c ∈ treeChildren G t v0,
                  treeCollect G t (fun w => if hw : w ∈ S then T w + (r ⟨w, hw⟩).val else 0) c / 2 =
                childSum (fun v => r ⟨v.1, (Finset.mem_erase.mp v.2).2⟩) :=
              Finset.sum_congr rfl fun c hc => by
                have hcm : c ∈ S' := Finset.mem_erase.mpr
                  ⟨fun h => by have := (Finset.mem_filter.mp hc).2.2; subst h; omega, hdown v0 hv0 hc⟩
                rw [hcol_S' r c hcm]
            rw [hcs] at hv0_odd; exact hv0_odd
        · have h1 := congrArg Sigma.fst heq
          have h2 := congrArg Sigma.snd heq
          funext v; apply Fin.ext
          by_cases hvv : v.1 = v0
          · have hv_eq : v = ⟨v0, hv0⟩ := Subtype.ext hvv
            rw [hv_eq]; exact h2
          · have hv' : v.1 ∈ S' := Finset.mem_erase.mpr ⟨hvv, v.2⟩
            exact congrArg Fin.val (congrFun h1 ⟨v.1, hv'⟩)
        · obtain ⟨hr', hx⟩ := Finset.mem_sigma.mp hp
          have hx_lt : p.2 < purePrice W t v0 := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
          have hx_odd : (T v0 + p.2 + childSum p.1) % 2 = 1 := (Finset.mem_filter.mp hx).2
          let r : ∀ v : S, Fin (purePrice W t v.1) := fun v =>
            if hvv : v.1 = v0 then ⟨p.2, hvv ▸ hx_lt⟩
            else p.1 ⟨v.1, Finset.mem_erase.mpr ⟨hvv, v.2⟩⟩
          refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩, ?_⟩
          · have hreq : (fun w => if hw : w ∈ S' then T w + (r ⟨w, (Finset.mem_erase.mp hw).2⟩).val else 0) =
                (fun w => if hw : w ∈ S' then T w + (p.1 ⟨w, hw⟩).val else 0) :=
              funext fun w => by
                by_cases hw : w ∈ S'
                · rw [dite_eq_left hw, dite_eq_left hw]
                  dsimp only [r]; rw [dite_eq_right (Finset.mem_erase.mp hw).1]
                · rw [dite_eq_right hw, dite_eq_right hw]
            by_cases hvv : v = v0
            · subst hvv
              rw [treeCollect_eq, dite_eq_left hv0]
              have hcs : ∑ c ∈ treeChildren G t v,
                    treeCollect G t (fun w => if hw : w ∈ S then T w + (r ⟨w, hw⟩).val else 0) c / 2 =
                  childSum p.1 :=
                Finset.sum_congr rfl fun c hc => by
                  have hcm : c ∈ S' := Finset.mem_erase.mpr
                    ⟨fun h => by have := (Finset.mem_filter.mp hc).2.2; subst h; omega, hdown v hv0 hc⟩
                  rw [hcol_S' r c hcm, hreq]
              rw [hcs]; dsimp only [r]; rw [dite_eq_left rfl]; exact hx_odd
            · have hv' : v ∈ S' := Finset.mem_erase.mpr ⟨hvv, hv⟩
              rw [hcol_S' r v hv', hreq]
              exact (Finset.mem_filter.mp hr').2 v hv'
          · apply Sigma.ext
            · funext x; dsimp only [r]; rw [dite_eq_right (Finset.mem_erase.mp x.2).1]
            · apply heq_of_eq; dsimp only [r]; rw [dite_eq_left rfl]
      rw [hfib]
      have hconst : ∑ r' ∈ goodS',
            ((Finset.range (purePrice W t v0)).filter fun x => (T v0 + x + childSum r') % 2 = 1).card =
          goodS'.card * (purePrice W t v0 / 2) := by
        rw [Finset.sum_congr rfl fun r' _ => hhalf (T v0) (purePrice W t v0) (childSum r') hq_v0]
        simp
      rw [hconst, ih S' hS'_card hS'_sub hS'_down, mul_comm,
          ← Finset.mul_prod_erase S (fun v => purePrice W t v / 2) hv0]
  -- Apply `hdown_count` to `S = nonroot`, using `q_t = 1` so `r t = 0` is unique.
  have hnr_down : ∀ v ∈ nonroot, treeChildren G t v ⊆ nonroot := fun v _ c hc =>
    Finset.mem_erase.mpr ⟨fun h => by have hcd := (Finset.mem_filter.mp hc).2.2; subst h; simp at hcd, Finset.mem_univ c⟩
  have hbij_nr :
      ((Finset.univ : Finset (∀ v : V, Fin (purePrice W t v))).filter
        fun r => ∀ v ∈ nonroot, treeCollect G t (colOf r) v % 2 = 1).card =
      ((Finset.univ : Finset (∀ v : nonroot, Fin (purePrice W t v.1))).filter fun r =>
        ∀ v ∈ nonroot, treeCollect G t (fun w => if hw : w ∈ nonroot then T w + (r ⟨w, hw⟩).val else 0) v % 2 = 1).card := by
    have hcol_nr : ∀ (r : ∀ v : V, Fin (purePrice W t v)) (v : V), v ∈ nonroot →
        treeCollect G t (colOf r) v =
        treeCollect G t (fun w => if hw : w ∈ nonroot then T w + (r w).val else 0) v := by
      intro r v hv
      have aux : ∀ d : ℕ, ∀ u : V, maxTreeDist G t - G.dist u t = d → u ∈ nonroot →
          treeCollect G t (colOf r) u =
          treeCollect G t (fun w => if hw : w ∈ nonroot then T w + (r w).val else 0) u := by
        intro d
        induction d using Nat.strong_induction_on with
        | ind d ihd =>
          intro u hd hu
          rw [treeCollect_eq, treeCollect_eq, dite_eq_left hu]
          dsimp only [colOf]; congr 1
          refine Finset.sum_congr rfl fun c hc => ?_
          have hcm : c ∈ nonroot := hnr_down u hu hc
          have hcd := (Finset.mem_filter.mp hc).2.2
          rw [ihd (maxTreeDist G t - G.dist c t) (by have := dist_le_maxTreeDist G t c; omega) c rfl hcm]
      exact aux (maxTreeDist G t - G.dist v t) v rfl hv
    refine Finset.card_bij
      (fun r _ => fun v : nonroot => r v.1)
      (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => by
        rw [← hcol_nr r v hv]; exact (Finset.mem_filter.mp hr).2 v hv⟩)
      (fun r₁ _ r₂ _ heq => by
        funext v; apply Fin.ext
        by_cases hvt : v = t
        · subst hvt
          have h1 := (r₁ v).isLt; have h2 := (r₂ v).isLt
          have hq : purePrice W v v = 1 := purePrice_self W v
          omega
        · exact congrArg Fin.val (congrFun heq ⟨v, Finset.mem_erase.mpr ⟨hvt, Finset.mem_univ v⟩⟩))
      (fun r' hr' => by
        let r : ∀ v : V, Fin (purePrice W t v) := fun v =>
          if hv : v ∈ nonroot then r' ⟨v, hv⟩ else ⟨0, purePrice_pos W t v⟩
        refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => by
          rw [hcol_nr r v hv]
          have hreq : (fun w => if hw : w ∈ nonroot then T w + (r w).val else 0) =
              (fun w => if hw : w ∈ nonroot then T w + (r' ⟨w, hw⟩).val else 0) :=
            funext fun w => by
              by_cases hw : w ∈ nonroot
              · rw [dite_eq_left hw, dite_eq_left hw]; dsimp only [r]; rw [dite_eq_left hw]
              · rw [dite_eq_right hw, dite_eq_right hw]
          rw [hreq]; exact (Finset.mem_filter.mp hr').2 v hv⟩,
          funext fun v => by dsimp only [r]; rw [dite_eq_left v.2]⟩)
  rw [hbij_nr]
  exact hdown_count nonroot.card nonroot rfl (Finset.Subset.refl _) hnr_down

end RootedTreeCount

end PaperX3
