import FactorPrice

/- Adapted from the internal cases of Paper A, FactorPrice.lean.
The endpoint arguments here only see the word piles and the origin.
The cut argument now takes an arbitrary budget. -/
namespace BipartiteSquare
set_option maxHeartbeats 1500000

theorem word_reverse {L : Nat} (hL : 4 ≤ L) (C' : Board (JVert L))
    (_hres : ∀ v ∈ allWordVerts L, C' v ≤ redGroupSize v - 1)
    (hr_2h : 2 * BipartiteBalance.total (allWordVerts L) C' < 2 ^ hParam L)
    (hr_pos : 0 < BipartiteBalance.total (allWordVerts L) C')
    (hCpD : FParam L ≤ C' (pD L) + 2 * BipartiteBalance.total (allWordVerts L) C') :
    Solves (JGraph L hL) C' (p0 L) := by
  have hD := DParam_ge hL
  have hh := hParam_ge hL
  have hm := mParam_ge_eight hL
  let r := BipartiteBalance.total (allWordVerts L) C'
  change 2 * r < 2 ^ hParam L at hr_2h
  change 0 < r at hr_pos
  change FParam L ≤ C' (pD L) + 2 * r at hCpD
  by_cases hhigh : ∃ v ∈ allWordVerts L, 1 ≤ C' v ∧ hParam L ≤ DParam L - v.rank
  · rcases hhigh with ⟨v, hv_mem, hv_occ, hv_rank⟩
    have hv_word : ∃ j hj7 hjD w hlen, v = JVert.word j hj7 hjD w hlen := by
      unfold allWordVerts at hv_mem; rw [List.mem_flatMap] at hv_mem
      rcases hv_mem with ⟨j, _, hm⟩; split at hm
      · rw [mem_wordsAtRank_iff] at hm; rcases hm with ⟨w, hlen, _, rfl⟩
        exact ⟨j.val, ‹_›, by have := j.isLt; omega, w, hlen, rfl⟩
      · cases hm
    rcases hv_word with ⟨j, hj7, hjD, w, hlen, rfl⟩
    -- Use `hub_delivery` with `o = pD`, `z = v`, `b = p0`, `f = D - j`, `toks = [(v, D - j)]`!
    have hf_le : DParam L - j ≤ DParam L := Nat.sub_le _ _
    have h1 := reverse_jUpPath hL (jUpPath_to_pD (JVert.word j hj7 hjD w hlen))
    rcases h1 with ⟨oz_rest, hoz_nd, hoz_ch, hoz_len, hoz_last⟩
    have h2 := reverse_jUpPath hL (jUpPath_from_p0 hL (JVert.word j hj7 hjD w hlen))
    rcases h2 with ⟨zb_rest, hzb_nd, hzb_ch, hzb_len, hzb_last⟩
    have hoz_len' : oz_rest.length = DParam L - j := hoz_len
    have hzb_len' : zb_rest.length = DParam L - (DParam L - j) := by
      simp only [JVert.rank, p0] at hzb_len; omega
    have hlast_idx : (pD L :: oz_rest)[DParam L - j]'(by simp [hoz_len']) = JVert.word j hj7 hjD w hlen := by
      have heq : (pD L :: oz_rest)[oz_rest.length]'(by simp) = (pD L :: oz_rest).getLast (by simp) := by
        rw [List.getLast_eq_getElem]; simp
      calc (pD L :: oz_rest)[DParam L - j]'(by simp [hoz_len'])
          = (pD L :: oz_rest)[oz_rest.length]'(by simp) := by congr 1; exact hoz_len'.symm
        _ = JVert.word j hj7 hjD w hlen := heq.trans hoz_last
    apply hub_delivery (o := pD L) (z := JVert.word j hj7 hjD w hlen) (b := p0 L)
      (D := DParam L) (f := DParam L - j) hf_le
      hoz_nd hoz_ch hoz_len' hoz_last hzb_nd hzb_ch hzb_len' hzb_last
      [(JVert.word j hj7 hjD w hlen, DParam L - j)]
    · simp only [List.length_singleton]; exact two_pow_pos _
    · intro p hp; simp only [List.mem_singleton] at hp; subst hp; intro h; cases h
    · intro x; simp only [tokenBoard, boardAdd, unitBoard]
      by_cases hx : x = JVert.word j hj7 hjD w hlen
      · subst hx; simp only [ite_true, Nat.add_zero]; exact hv_occ
      · simp [hx]
    · intro p hp; simp only [List.mem_singleton] at hp; subst hp
      refine ⟨by omega, Nat.le_refl _, oz_rest, hoz_nd, hoz_ch, hoz_len', hoz_last,
              by simp [hoz_len'], hlast_idx⟩
    · simp only [total_cons, total_nil, Nat.add_zero]
      have hpow_ge : 2 ^ hParam L ≤ 2 ^ (DParam L - j) :=
        Nat.pow_le_pow_right (by omega) hv_rank
      unfold FParam at hCpD
      omega
  · -- Every residual word pebble has `D - j < h`, so `j > D - h > 8`: use hub `z = p_h`!
    let zh : JVert L := JVert.spine (hParam L) (by omega)
    have hzh_p0 := reverse_jUpPath hL (jUpPath_spine (L := L) (a := 0) (b := hParam L) (Nat.zero_le _) (by omega))
    rcases hzh_p0 with ⟨zb_rest, hzb_nd, hzb_ch, hzb_len, hzb_last⟩
    have hpD_zh := reverse_jUpPath hL (jUpPath_spine (L := L) (a := hParam L) (b := DParam L) (by omega) (Nat.le_refl _))
    rcases hpD_zh with ⟨oz_rest, hoz_nd, hoz_ch, hoz_len, hoz_last⟩
    -- Build token list containing `C' v` copies of `(v, D - v.rank)` for every `v ∈ allWordVerts L`!
    let toks : List (JVert L × Nat) :=
      (allWordVerts L).flatMap (fun v => List.replicate (C' v) (v, DParam L - v.rank))
    have htoks_len : toks.length = r := by
      rw [← total_const_one]
      simp only [toks, total_flatMap]
      apply total_congr; intro v _
      rw [total_const_one, List.length_replicate]
    have htoks_sub : boardLe (tokenBoard toks) C' := by
      -- Prove for any Nodup list `ws` of vertices, `tokenBoard (ws.flatMap (fun v => replicate (C' v) (v, _))) x ≤ C' x`
      have haux : ∀ (ws : List (JVert L)) (x : JVert L), ws.Nodup →
          tokenBoard (ws.flatMap (fun v => List.replicate (C' v) (v, DParam L - v.rank))) x =
          if x ∈ ws then C' x else 0 := by
        intro ws x hnd
        have htb_app : ∀ (l₁ l₂ : List (JVert L × Nat)),
            tokenBoard (l₁ ++ l₂) x = tokenBoard l₁ x + tokenBoard l₂ x := by
          intro l₁ l₂; induction l₁ with
          | nil => simp [tokenBoard]
          | cons p t ih => simp only [List.cons_append, tokenBoard, boardAdd, ih, Nat.add_assoc]
        have htb_rep : ∀ (n : Nat) (v : JVert L) (d : Nat),
            tokenBoard (List.replicate n (v, d)) x = if x = v then n else 0 := by
          intro n v d; induction n with
          | zero => simp [tokenBoard]
          | succ k ih =>
            simp only [List.replicate_succ, tokenBoard, boardAdd, unitBoard, ih]
            by_cases hxv : x = v <;> simp [hxv] <;> omega
        induction ws with
        | nil => simp [tokenBoard]
        | cons v rest ih =>
          rw [List.nodup_cons] at hnd
          rw [List.flatMap_cons, htb_app, htb_rep, ih hnd.2]
          by_cases hxv : x = v
          · subst hxv; simp [hnd.1]
          · simp [hxv]
      intro x
      rw [haux (allWordVerts L) x (allWordVerts_nodup L)]
      split <;> omega
    have htoks_wsum : 2 * r ≤ BipartiteBalance.total toks (fun p => 2 ^ p.2) := by
      have h2each : ∀ p ∈ toks, 2 ≤ 2 ^ p.2 := by
        intro p hp
        simp only [toks, List.mem_flatMap, List.mem_replicate] at hp
        rcases hp with ⟨v, hv_mem, _, rfl⟩
        have hv_lt : v.rank ≤ DParam L - 1 := by
          unfold allWordVerts at hv_mem; rw [List.mem_flatMap] at hv_mem
          rcases hv_mem with ⟨j, _, hm⟩; split at hm
          · rw [mem_wordsAtRank_iff] at hm; rcases hm with ⟨_, _, _, rfl⟩
            simp only [JVert.rank]; have := j.isLt; omega
          · cases hm
        have h1 : 1 ≤ DParam L - v.rank := by omega
        have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) h1
        simpa using hpow
      have hle : BipartiteBalance.total toks (fun _ => 2 * 1) ≤ BipartiteBalance.total toks (fun p => 2 ^ p.2) :=
        total_le_total toks _ _ (fun p hp => h2each p hp)
      rw [total_scale_left, total_const_one, htoks_len] at hle
      exact hle
    apply hub_delivery (o := pD L) (z := zh) (b := p0 L)
      (D := DParam L) (f := DParam L - hParam L) (Nat.sub_le _ _)
      hoz_nd hoz_ch hoz_len hoz_last hzb_nd hzb_ch (by simp only [JVert.rank] at hzb_len ⊢; omega) hzb_last
      toks
    · rw [htoks_len]
      have hsub : DParam L - (DParam L - hParam L) = hParam L := by omega
      rw [hsub]; omega
    · intro p hp
      simp only [toks, List.mem_flatMap, List.mem_replicate] at hp
      rcases hp with ⟨v, hv_mem, _, rfl⟩
      unfold allWordVerts at hv_mem; rw [List.mem_flatMap] at hv_mem
      rcases hv_mem with ⟨j, _, hm⟩; split at hm
      · rw [mem_wordsAtRank_iff] at hm; rcases hm with ⟨_, _, _, rfl⟩; intro h; cases h
      · cases hm
    · exact htoks_sub
    · intro p hp
      simp only [toks, List.mem_flatMap, List.mem_replicate] at hp
      rcases hp with ⟨v, hv_mem, hne0, rfl⟩
      have hlow_rev : DParam L - v.rank < hParam L := by
        apply Classical.byContradiction; intro hge
        exact hhigh ⟨v, hv_mem, by omega, by omega⟩
      have hv_word : ∃ j hj7 hjD w hlen, v = JVert.word j hj7 hjD w hlen := by
        unfold allWordVerts at hv_mem; rw [List.mem_flatMap] at hv_mem
        rcases hv_mem with ⟨j, _, hm⟩; split at hm
        · rw [mem_wordsAtRank_iff] at hm; rcases hm with ⟨w, hlen, _, rfl⟩
          exact ⟨j.val, ‹_›, by have := j.isLt; omega, w, hlen, rfl⟩
        · cases hm
      rcases hv_word with ⟨j, hj7, hjD, w, hlen, rfl⟩
      have hj_gt : hParam L < j - 1 := by simp only [JVert.rank] at hlow_rev; omega
      have hj8 : j ≠ 8 := by omega
      -- Increasing path `zh -> ... -> p_{j-1} -> [j, w] -> ... -> p_D`, then reverse!
      have hp1 : JUpPath L zh (JVert.word j hj7 hjD w hlen) :=
        (jUpPath_spine (L := L) (a := hParam L) (b := j - 1) (by omega) (by omega)).trans
          (JUpPath.step (JUp.spine_to_word j hj7 hjD hj8 w hlen) (JUpPath.refl _))
      have hp2 : JUpPath L (JVert.word j hj7 hjD w hlen) (pD L) := jUpPath_to_pD _
      rcases concat_jUpPaths hL hp1 hp2 with ⟨fwd_rest, hnd_f, hch_f, hlen_f, hlast_f, hr_f, hvat_f⟩
      rcases reverse_chain_with_mid hnd_f hch_f hlast_f hr_f hvat_f with
        ⟨rev_rest, hnd_r, hch_r, hlen_r, hlast_r, hr_r, hvat_r⟩
      have hidx_eq : fwd_rest.length - ((JVert.word j hj7 hjD w hlen).rank - zh.rank) = DParam L - j := by
        simp only [zh, pD, JVert.rank] at hlen_f ⊢; omega
      refine ⟨by simp [JVert.rank]; omega, by simp [JVert.rank]; omega,
              rev_rest, hnd_r, hch_r, by rw [hlen_r, hlen_f]; rfl, hlast_r,
              by simp only [JVert.rank]; rw [← hidx_eq]; exact hr_r, ?_⟩
      calc (pD L :: rev_rest)[DParam L - j]'(by rw [← hidx_eq]; exact hr_r)
          = (pD L :: rev_rest)[fwd_rest.length - ((JVert.word j hj7 hjD w hlen).rank - zh.rank)]'hr_r := by
              congr 1; exact hidx_eq.symm
        _ = JVert.word j hj7 hjD w hlen := hvat_r
    · unfold FParam at hCpD; omega

theorem word_forward {L : Nat} (hL : 4 ≤ L) (C' : Board (JVert L))
    (hres : ∀ v ∈ allWordVerts L, C' v ≤ redGroupSize v - 1)
    (hr_2h : 2 * BipartiteBalance.total (allWordVerts L) C' < 2 ^ hParam L)
    (hr_pos : 0 < BipartiteBalance.total (allWordVerts L) C')
    (hCp0 : FParam L ≤ C' (p0 L) + 2 * BipartiteBalance.total (allWordVerts L) C') :
    Solves (JGraph L hL) C' (pD L) := by
  have hD := DParam_ge hL
  have hh := hParam_ge hL
  have hm := mParam_ge_eight hL
  let r := BipartiteBalance.total (allWordVerts L) C'
  change 2 * r < 2 ^ hParam L at hr_2h
  change 0 < r at hr_pos
  change FParam L ≤ C' (p0 L) + 2 * r at hCp0
  by_cases hhigh : ∃ v ∈ allWordVerts L, 1 ≤ C' v ∧ hParam L ≤ v.rank
  · rcases hhigh with ⟨v, hv_mem, hv_occ, hv_rank⟩
    have hv_word : ∃ j hj7 hjD w hlen, v = JVert.word j hj7 hjD w hlen := by
      unfold allWordVerts at hv_mem; rw [List.mem_flatMap] at hv_mem
      rcases hv_mem with ⟨j, _, hm⟩; split at hm
      · rw [mem_wordsAtRank_iff] at hm; rcases hm with ⟨w, hlen, _, rfl⟩
        exact ⟨j.val, ‹_›, by have := j.isLt; omega, w, hlen, rfl⟩
      · cases hm
    rcases hv_word with ⟨j, hj7, hjD, w, hlen, rfl⟩
    rcases jUpPath_to_chain hL (jUpPath_from_p0 hL (JVert.word j hj7 hjD w hlen)) with
      ⟨oz_rest, hoz_nd, hoz_ch, hoz_len, hoz_last, _, _⟩
    rcases jUpPath_to_chain hL (jUpPath_to_pD (JVert.word j hj7 hjD w hlen)) with
      ⟨zb_rest, hzb_nd, hzb_ch, hzb_len, hzb_last, _, _⟩
    have hlast_idx : (p0 L :: oz_rest)[j]'(by simp [hoz_len, p0, JVert.rank]) = JVert.word j hj7 hjD w hlen := by
      have heq : (p0 L :: oz_rest)[oz_rest.length]'(by simp) = (p0 L :: oz_rest).getLast (by simp) := by
        rw [List.getLast_eq_getElem]; simp
      calc (p0 L :: oz_rest)[j]'(by simp [hoz_len, p0, JVert.rank])
          = (p0 L :: oz_rest)[oz_rest.length]'(by simp) := by congr 1; simp [hoz_len, p0, JVert.rank]
        _ = JVert.word j hj7 hjD w hlen := heq.trans hoz_last
    apply hub_delivery (o := p0 L) (z := JVert.word j hj7 hjD w hlen) (b := pD L)
      (D := DParam L) (f := j) (by omega)
      hoz_nd hoz_ch (by simpa [p0, JVert.rank] using hoz_len) hoz_last
      hzb_nd hzb_ch (by simpa [pD, JVert.rank] using hzb_len) hzb_last
      [(JVert.word j hj7 hjD w hlen, j)]
    · simp only [List.length_singleton]; exact two_pow_pos _
    · intro p hp; simp only [List.mem_singleton] at hp; subst hp; intro h; cases h
    · intro x; simp only [tokenBoard, boardAdd, unitBoard]
      by_cases hx : x = JVert.word j hj7 hjD w hlen
      · subst hx; simp only [ite_true, Nat.add_zero]; exact hv_occ
      · simp [hx]
    · intro p hp; simp only [List.mem_singleton] at hp; subst hp
      refine ⟨by omega, Nat.le_refl _, oz_rest, hoz_nd, hoz_ch,
              by simpa [p0, JVert.rank] using hoz_len, hoz_last,
              by simp [hoz_len, p0, JVert.rank], hlast_idx⟩
    · simp only [total_cons, total_nil, Nat.add_zero]
      have hpow_ge : 2 ^ hParam L ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hv_rank
      unfold FParam at hCp0; omega
  · -- ALL residual word pebbles lie at ranks `7 ≤ j < h < 2h`!
    -- Define `r_j := sum of C' on word vertices at rank j` (only 1-letter words `[j, [a]]`!)
    let singleAt (j : Nat) (hj7 : 7 ≤ j) (hjD : j ≤ DParam L - 1) (a : Letter L) : JVert L :=
      JVert.word j hj7 hjD (singleWord a) (singleWord_len_le a _)
    let rAt (j : Nat) : Nat :=
      if hj7 : 7 ≤ j then
        if hjh : j < hParam L then
          BipartiteBalance.total (allLetters L) (fun a => C' (singleAt j hj7 (by omega) a))
        else 0
      else 0
    -- Prove `r = ∑_{j < h} rAt j`!
    have hr_eq_sum : r = BipartiteBalance.total (finList (hParam L)) (fun i => rAt i.val) := by
      -- Split `allWordVerts L` by rank `j : Fin (DParam L)`
      have hsplit_all : r = BipartiteBalance.total (finList (DParam L)) (fun j =>
          if hj7 : 7 ≤ j.val then
            BipartiteBalance.total (wordsAtRank j.val hj7 (by have := j.isLt; omega) (allWords L)) C'
          else 0) := by
        simp only [r, allWordVerts, total_flatMap]
        apply total_congr; intro j _
        split
        · rfl
        · rfl
      rw [hsplit_all]
      -- Ranks `j ≥ h` contribute 0 (by `¬ hhigh`)
      have hhigh0 : ∀ (j : Fin (DParam L)), hParam L ≤ j.val →
          (if hj7 : 7 ≤ j.val then
            BipartiteBalance.total (wordsAtRank j.val hj7 (by have := j.isLt; omega) (allWords L)) C'
          else 0) = 0 := by
        intro j hjh
        split
        · apply total_eq_zero_of_all_zero; intro v hv
          have hv_in : v ∈ allWordVerts L := by
            unfold allWordVerts; rw [List.mem_flatMap]
            refine ⟨j, mem_finList j, ?_⟩
            simp only [‹7 ≤ j.val›, dite_true]; exact hv
          have hvr : v.rank = j.val := by
            rw [mem_wordsAtRank_iff] at hv
            rcases hv with ⟨_, _, _, rfl⟩; rfl
          by_cases hc0 : C' v = 0
          · exact hc0
          · exfalso; exact hhigh ⟨v, hv_in, by omega, by omega⟩
        · rfl
      -- For `7 ≤ j < h`, `wordsAtRank` consists of exact 1-letter words `[j, singleWord a]`,
      -- so its sum equals `rAt j`!
      have hlow_eq : ∀ (j : Nat) (hj7 : 7 ≤ j) (hjh : j < hParam L),
          BipartiteBalance.total (wordsAtRank j hj7 (by omega) (allWords L)) C' = rAt j := by
        intro j hj7 hjh
        simp only [rAt, hj7, hjh, dite_true]
        -- Bijection between `wordsAtRank j ... (allWords L)` and `(allLetters L).map (singleAt j ...)`
        let sList := (allLetters L).map (singleAt j hj7 (by omega))
        have hs_nd : sList.Nodup :=
          nodup_map_inj (fun a₁ a₂ heq => by cases heq; rfl) (allLetters_nodup L)
        have hw_nd : (wordsAtRank j hj7 (by omega) (allWords L)).Nodup :=
          wordsAtRank_nodup _ _ _ (allWords_nodup L)
        have hmem_iff : ∀ v, v ∈ wordsAtRank j hj7 (by omega) (allWords L) ↔ v ∈ sList := by
          intro v
          rw [mem_wordsAtRank_iff]
          constructor
          · rintro ⟨w, hlen, _, rfl⟩
            have hlen1 := word_len_one_of_lt_2h hL (by omega) w hlen
            cases hwl : w.letters with
            | nil => exact absurd hwl w.ne_nil
            | cons a tl =>
              cases tl with
              | cons _ _ => simp [hwl] at hlen1
              | nil =>
                have hweq : w = singleWord a := Word.ext hwl
                subst hweq
                rw [List.mem_map]
                exact ⟨a, mem_allLetters a, rfl⟩
          · intro hv
            rw [List.mem_map] at hv
            rcases hv with ⟨a, _, rfl⟩
            exact ⟨singleWord a, singleWord_len_le a _, mem_allWords (by omega) _, rfl⟩
        -- Same elements & both Nodup => equal `BipartiteBalance.total`!
        have hperm_sum : ∀ (l₁ l₂ : List (JVert L)), l₁.Nodup → l₂.Nodup →
            (∀ x, x ∈ l₁ ↔ x ∈ l₂) → BipartiteBalance.total l₁ C' = BipartiteBalance.total l₂ C' := by
          intro l₁ l₂ h1 h2 hiff
          induction l₁ generalizing l₂ with
          | nil =>
            cases l₂ with
            | nil => rfl
            | cons b _ => exfalso; exact absurd ((hiff b).mpr (List.Mem.head _)) (by simp)
          | cons a t ih =>
            rw [List.nodup_cons] at h1
            have ha2 : a ∈ l₂ := (hiff a).mp (List.Mem.head t)
            rcases List.append_of_mem ha2 with ⟨p, q, rfl⟩
            have hpq_nd : (p ++ q).Nodup := by
              rw [List.nodup_append] at h2 ⊢
              rw [List.nodup_cons] at h2
              exact ⟨h2.1, h2.2.1.2, fun x hx y hy => h2.2.2 x hx y (List.Mem.tail a hy)⟩
            have hiff' : ∀ x, x ∈ t ↔ x ∈ p ++ q := by
              intro x
              constructor
              · intro hx
                have hx2 := (hiff x).mp (List.Mem.tail a hx)
                rw [List.mem_append, List.mem_cons] at hx2
                rw [List.mem_append]
                rcases hx2 with h_l | rfl | h_r
                · exact Or.inl h_l
                · exact absurd hx h1.1
                · exact Or.inr h_r
              · intro hx
                have hxa : x ≠ a := by
                  rw [List.nodup_append] at h2
                  rw [List.nodup_cons] at h2
                  rw [List.mem_append] at hx
                  rintro rfl
                  rcases hx with h_l | h_r
                  · exact h2.2.2 x h_l x (List.Mem.head q) rfl
                  · exact h2.2.1.1 h_r
                have hx2 : x ∈ p ++ a :: q := by
                  rw [List.mem_append] at hx ⊢
                  rcases hx with h_l | h_r
                  · exact Or.inl h_l
                  · exact Or.inr (List.Mem.tail a h_r)
                have hxt := (hiff x).mpr hx2
                cases hxt with
                | head => exact absurd rfl hxa
                | tail _ hm => exact hm
            rw [total_cons, total_append, total_cons, ih (p ++ q) h1.2 hpq_nd hiff', total_append]
            omega
        rw [hperm_sum _ sList hw_nd hs_nd hmem_iff, total_map]
      -- Truncate `finList (DParam L)` at `hParam L`
      have htrunc : ∀ (n m : Nat) (g : Nat → Nat),
          (∀ k, n ≤ k → g k = 0) →
          BipartiteBalance.total (finList (n + m)) (fun i => g i.val) =
          BipartiteBalance.total (finList n) (fun i => g i.val) := by
        intro n m g hg
        induction m with
        | zero => rfl
        | succ k ih =>
          have heq : n + (k + 1) = (n + k) + 1 := by omega
          have hstep : BipartiteBalance.total (finList ((n + k) + 1)) (fun i => g i.val) =
              BipartiteBalance.total (finList (n + k)) (fun i => g i.val) + g (n + k) := by
            simp [finList, total_append, total_map]
          rw [total_finList_cast (by omega : n + (k + 1) = (n + k) + 1), hstep, hg (n + k) (by omega), Nat.add_zero, ih]
      let gRank : Nat → Nat := fun j =>
        if hjD' : j < DParam L then
          if hj7 : 7 ≤ j then BipartiteBalance.total (wordsAtRank j hj7 (by omega) (allWords L)) C' else 0
        else 0
      have hD_add : hParam L + (DParam L - hParam L) = DParam L := by omega
      have hL_eq : BipartiteBalance.total (finList (DParam L)) (fun j =>
          if hj7 : 7 ≤ j.val then BipartiteBalance.total (wordsAtRank j.val hj7 (by have := j.isLt; omega) (allWords L)) C' else 0) =
          BipartiteBalance.total (finList (hParam L + (DParam L - hParam L))) (fun i => gRank i.val) := by
        have hc1 : BipartiteBalance.total (finList (DParam L)) (fun j =>
            if hj7 : 7 ≤ j.val then BipartiteBalance.total (wordsAtRank j.val hj7 (by have := j.isLt; omega) (allWords L)) C' else 0) =
            BipartiteBalance.total (finList (DParam L)) (fun i => gRank i.val) := by
          apply total_congr; intro j _
          simp only [gRank, j.isLt, dite_true]
        rw [hc1, total_finList_cast hD_add.symm]
      rw [hL_eq, htrunc (hParam L) (DParam L - hParam L) gRank (fun k hk => by
        simp only [gRank]
        split
        · exact hhigh0 ⟨k, ‹_›⟩ hk
        · rfl)]
      apply total_congr; intro i _
      simp only [gRank]
      have hiD : i.val < DParam L := by have := i.isLt; omega
      simp only [hiD, dite_true]
      by_cases hi7 : 7 ≤ i.val
      · simp only [hi7, dite_true]; exact hlow_eq i.val hi7 i.isLt
      · simp only [hi7, dite_false, rAt]
    -- Apply `dominant_rank_exists` to `rAt`!
    rcases dominant_rank_exists (by omega : 8 ≤ hParam L) rAt (fun j hj => by
      simp [rAt, show ¬ (7 ≤ j) by omega]) with ⟨j₀, hj0_7, hj0_h, hdom⟩
    rw [← hr_eq_sum] at hdom
    -- Occupied letters `A` at rank `j₀`
    let A := (allLetters L).filter (fun a => decide (1 ≤ C' (singleAt j₀ hj0_7 (by omega) a)))
    have hA_nd : A.Nodup := nodup_filter_list _ (allLetters_nodup L)
    -- `rAt j₀ ≤ 3 * A.length` since each occupied site holds `≤ 3` pebbles!
    have hr0_le : rAt j₀ ≤ 3 * A.length := by
      simp only [rAt, hj0_7, hj0_h, dite_true]
      have hfilt_len : 3 * A.length = BipartiteBalance.total (allLetters L)
          (fun a => if 1 ≤ C' (singleAt j₀ hj0_7 (by omega) a) then 3 else 0) := by
        have haux : ∀ (ls : List (Letter L)),
            3 * (ls.filter (fun a => decide (1 ≤ C' (singleAt j₀ hj0_7 (by omega) a)))).length =
            BipartiteBalance.total ls (fun a => if 1 ≤ C' (singleAt j₀ hj0_7 (by omega) a) then 3 else 0) := by
          intro ls; induction ls with
          | nil => rfl
          | cons a rest ih =>
            rw [List.filter_cons, total_cons]
            by_cases ha : 1 ≤ C' (singleAt j₀ hj0_7 (by omega) a)
            · rw [decide_eq_true ha]; simp only [ite_true, List.length_cons, ha]
              rw [Nat.mul_add, Nat.mul_one, ih]; omega
            · rw [decide_eq_false ha]; simp only [Bool.false_eq_true, ite_false, ha, Nat.zero_add, ih]
        exact haux (allLetters L)
      rw [hfilt_len]
      apply total_le_total; intro a _
      by_cases ha : 1 ≤ C' (singleAt j₀ hj0_7 (by omega) a)
      · simp only [ha, ite_true]
        have hmem_w : singleAt j₀ hj0_7 (by omega) a ∈ allWordVerts L := by
          unfold allWordVerts; rw [List.mem_flatMap]
          refine ⟨⟨j₀, by omega⟩, mem_finList _, ?_⟩
          simp only [hj0_7, dite_true, mem_wordsAtRank_iff]
          exact ⟨singleWord a, singleWord_len_le a _, mem_allWords (by omega) _, rfl⟩
        have hle3 := hres _ hmem_w
        simp only [singleAt] at hle3 ⊢
        simp only [redGroupSize] at hle3
        split at hle3 <;> omega
      · simp only [ha, ite_false]; omega
    have hA_ne : A ≠ [] := by
      intro hnil
      have hlen0 : A.length = 0 := by rw [hnil]; rfl
      rw [hlen0, Nat.mul_zero] at hr0_le
      have hr0_eq0 : rAt j₀ = 0 := by omega
      rw [hr0_eq0, Nat.mul_zero] at hdom
      omega
    -- Apply Selection Lemma to `A`!
    rcases selection_lemma A hA_ne hA_nd with ⟨w, hw_sub, hw_len4⟩
    have h2r_le : 2 * r ≤ w.letters.length * 2 ^ j₀ := by
      have h12 : rAt j₀ ≤ 12 * w.letters.length := by omega
      have hmul : 2 ^ j₀ * rAt j₀ ≤ 2 ^ j₀ * (12 * w.letters.length) :=
        Nat.mul_le_mul_left _ h12
      have h64 : 64 * r ≤ 12 * (w.letters.length * 2 ^ j₀) := by
        have heq : 2 ^ j₀ * (12 * w.letters.length) = 12 * (w.letters.length * 2 ^ j₀) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ j₀) 12, Nat.mul_assoc, Nat.mul_comm (2 ^ j₀) w.letters.length]
        omega
      omega
    -- Hub `z = [D - h, w]` at rank `f = D - h`!
    have hw_len_Dh : w.letters.length ≤ max 1 ((DParam L - hParam L) / hParam L) := by
      have hw_m : w.letters.length ≤ mParam L := w.length_le_m (by omega)
      have hDh_eq : DParam L - hParam L = (mParam L + 2) * hParam L := by
        unfold DParam; rw [Nat.add_mul, Nat.add_mul]; omega
      have hdiv : (DParam L - hParam L) / hParam L = mParam L + 2 := by
        rw [hDh_eq]; exact Nat.mul_div_cancel (mParam L + 2) (by omega)
      omega
    let zw := JVert.word (DParam L - hParam L) (by omega) (by omega) w hw_len_Dh
    rcases jUpPath_to_chain hL (jUpPath_from_p0 hL zw) with
      ⟨oz_rest, hoz_nd, hoz_ch, hoz_len, hoz_last, _, _⟩
    rcases jUpPath_to_chain hL (jUpPath_to_pD zw) with
      ⟨zb_rest, hzb_nd, hzb_ch, hzb_len, hzb_last, _, _⟩
    -- Build 1 chosen token `(singleAt j₀ a, j₀)` for each `a ∈ w.letters`!
    let toks : List (JVert L × Nat) := w.letters.map (fun a => (singleAt j₀ hj0_7 (by omega) a, j₀))
    have htoks_len : toks.length = w.letters.length := List.length_map _
    have hw_le_r : w.letters.length ≤ r := by
      have hA_le_r0 : A.length ≤ rAt j₀ := by
        simp only [rAt, hj0_7, hj0_h, dite_true]
        have hfilt_len : A.length = BipartiteBalance.total (allLetters L)
            (fun a => if 1 ≤ C' (singleAt j₀ hj0_7 (by omega) a) then 1 else 0) := by
          have haux : ∀ (ls : List (Letter L)),
              (ls.filter (fun a => decide (1 ≤ C' (singleAt j₀ hj0_7 (by omega) a)))).length =
              BipartiteBalance.total ls (fun a => if 1 ≤ C' (singleAt j₀ hj0_7 (by omega) a) then 1 else 0) := by
            intro ls; induction ls with
            | nil => rfl
            | cons a rest ih =>
              rw [List.filter_cons, total_cons]
              by_cases ha : 1 ≤ C' (singleAt j₀ hj0_7 (by omega) a)
              · rw [decide_eq_true ha]; simp only [ite_true, List.length_cons, ha, ih]; omega
              · rw [decide_eq_false ha]; simp only [Bool.false_eq_true, ite_false, ha, Nat.zero_add, ih]
          exact haux (allLetters L)
        rw [hfilt_len]
        apply total_le_total; intro a _
        by_cases ha : 1 ≤ C' (singleAt j₀ hj0_7 (by omega) a) <;> simp [ha]
      have hr0_le_r : rAt j₀ ≤ r := by
        rw [hr_eq_sum]
        exact single_le_total (mem_finList ⟨j₀, hj0_h⟩) (fun i => rAt i.val)
      -- Also `w.letters.length ≤ A.length` since `w.letters ⊆ A` and both Nodup!
      have hw_le_A : w.letters.length ≤ A.length := by
        have haux : ∀ (us vs : List (Letter L)), us.Nodup → vs.Nodup → (∀ x ∈ us, x ∈ vs) →
            us.length ≤ vs.length := by
          intro us vs hus hvs hsub
          induction us generalizing vs with
          | nil => exact Nat.zero_le _
          | cons u ur ih =>
            rw [List.nodup_cons] at hus
            rcases List.append_of_mem (hsub u (List.Mem.head ur)) with ⟨p, q, rfl⟩
            have hpq_nd : (p ++ q).Nodup := by
              rw [List.nodup_append] at hvs ⊢
              rw [List.nodup_cons] at hvs
              exact ⟨hvs.1, hvs.2.1.2, fun x hx y hy => hvs.2.2 x hx y (List.Mem.tail u hy)⟩
            have hrec := ih (p ++ q) hus.2 hpq_nd (fun x hx => by
              have hm := hsub x (List.Mem.tail u hx)
              rw [List.mem_append, List.mem_cons] at hm
              rw [List.mem_append]
              rcases hm with h1 | rfl | h2
              · exact Or.inl h1
              · exact absurd hx hus.1
              · exact Or.inr h2)
            simp only [List.length_cons, List.length_append] at hrec ⊢
            omega
        exact haux w.letters A w.nodup hA_nd hw_sub
      omega
    apply hub_delivery (o := p0 L) (z := zw) (b := pD L)
      (D := DParam L) (f := DParam L - hParam L) (Nat.sub_le _ _)
      hoz_nd hoz_ch (by simpa [p0, zw, JVert.rank] using hoz_len) hoz_last
      hzb_nd hzb_ch (by simpa [pD, zw, JVert.rank] using hzb_len) hzb_last
      toks
    · rw [htoks_len]
      have hsub : DParam L - (DParam L - hParam L) = hParam L := by omega
      rw [hsub]; omega
    · intro p hp
      rw [List.mem_map] at hp; rcases hp with ⟨a, _, rfl⟩
      intro h; cases h
    · -- `tokenBoard toks ≤ C'`: `toks` has distinct vertices `singleAt j₀ a`, each with `1 ≤ C'`!
      have htb_map : ∀ (ls : List (Letter L)) (x : JVert L), ls.Nodup →
          tokenBoard (ls.map (fun a => (singleAt j₀ hj0_7 (by omega) a, j₀))) x =
          if ∃ a ∈ ls, x = singleAt j₀ hj0_7 (by omega) a then 1 else 0 := by
        intro ls x hnd
        induction ls with
        | nil => simp [tokenBoard]
        | cons a rest ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, tokenBoard, boardAdd, unitBoard, ih hnd.2]
          by_cases hxa : x = singleAt j₀ hj0_7 (by omega) a
          · subst hxa
            have hnot : ¬ ∃ b ∈ rest, singleAt j₀ hj0_7 (by omega) a = singleAt j₀ hj0_7 (by omega) b := by
              rintro ⟨b, hb, heq⟩
              have hab : a = b := by cases heq; rfl
              exact hnd.1 (hab ▸ hb)
            simp [hnot]
          · have hiff : (∃ b ∈ a :: rest, x = singleAt j₀ hj0_7 (by omega) b) ↔
                        (∃ b ∈ rest, x = singleAt j₀ hj0_7 (by omega) b) := by
              constructor
              · rintro ⟨b, hb, rfl⟩; cases hb with
                | head => exact absurd rfl hxa
                | tail _ hm => exact ⟨b, hm, rfl⟩
              · rintro ⟨b, hb, rfl⟩; exact ⟨b, List.Mem.tail a hb, rfl⟩
            by_cases hr' : ∃ b ∈ rest, x = singleAt j₀ hj0_7 (by omega) b
            · simp [hxa, hr']
            · simp [hxa, hr']
      intro x
      rw [htb_map w.letters x w.nodup]
      split
      · rcases ‹∃ a ∈ w.letters, x = singleAt j₀ hj0_7 (by omega) a› with ⟨a, ha, rfl⟩
        have haA := hw_sub a ha
        rw [List.mem_filter] at haA
        exact of_decide_eq_true haA.2
      · exact Nat.zero_le _
    · -- For each `a ∈ w.letters`, build increasing path `p_0 -> [j₀, a] -> [m*h, a] -> [m*h+|w|-1, w] -> [D-h, w]`!
      intro p hp
      rw [List.mem_map] at hp; rcases hp with ⟨a, ha, rfl⟩
      have hp1 : JUpPath L (p0 L) (singleAt j₀ hj0_7 (by omega) a) := jUpPath_from_p0 hL _
      rcases word_insert_from_single hL w ha with ⟨hj0m, hjDm, hlen0m, hj7f, hjDf, hlenf, hins_path⟩
      have hj0_le_mh : j₀ ≤ mParam L * hParam L := by
        have h1 : 1 * hParam L ≤ mParam L * hParam L := Nat.mul_le_mul_right _ (by omega)
        omega
      rcases word_repeat_path hj0_7 hj0_le_mh hjDm (singleWord a) (singleWord_len_le a _) with
        ⟨hlen_mh, hrep1⟩
      have hwf_le_Dh : mParam L * hParam L + (w.letters.length - 1) ≤ DParam L - hParam L := by
        have hD_eq : DParam L = mParam L * hParam L + 3 * hParam L := by
          unfold DParam; exact Nat.add_mul _ _ _
        have hwm : w.letters.length ≤ mParam L := w.length_le_m (by omega)
        have hmh : mParam L ≤ hParam L := by
          have hsq : mParam L ≤ mParam L * mParam L := Nat.le_mul_self _
          unfold hParam; rw [Nat.pow_two]; omega
        omega
      rcases word_repeat_path hj7f hwf_le_Dh (by omega) w hlenf with ⟨hlen_Dh', hrep2⟩
      have hmid_eq : JVert.word (mParam L * hParam L) (by omega) hjDm (singleWord a) hlen_mh =
                     JVert.word (mParam L * hParam L) hj0m hjDm (singleWord a) hlen0m :=
        JVert.word_eq_cast rfl rfl
      have hzw_eq : JVert.word (DParam L - hParam L) (by omega) (by omega) w hlen_Dh' = zw :=
        JVert.word_eq_cast rfl rfl
      have hp2 : JUpPath L (singleAt j₀ hj0_7 (by omega) a) zw :=
        (hmid_eq ▸ hrep1).trans (hins_path.trans (hzw_eq ▸ hrep2))
      rcases concat_jUpPaths hL hp1 hp2 with ⟨rest, hnd, hch, hlen_r, hlast_r, hr_lt, hvat⟩
      refine ⟨by omega, by omega, rest, hnd, hch, by simpa [p0, zw, JVert.rank] using hlen_r,
              hlast_r, by simpa [p0, singleAt, JVert.rank] using hr_lt,
              by simpa [p0, singleAt, JVert.rank] using hvat⟩
    · -- Budget check: `2^D ≤ C' p0 + ∑ 2^j₀`
      have hsum_toks : BipartiteBalance.total toks (fun p => 2 ^ p.2) = w.letters.length * 2 ^ j₀ := by
        simp only [toks, total_map]
        have hconst : BipartiteBalance.total w.letters (fun _ => 2 ^ j₀) =
                      BipartiteBalance.total w.letters (fun _ => 1 * 2 ^ j₀) := by
          apply total_congr; intro _ _; simp
        rw [hconst, total_scale_right, total_const_one]
      rw [hsum_toks]
      unfold FParam at hCp0; omega

theorem reach_spine_budget {budget L : Nat} (hL : 4 ≤ L) {C' : Board (JVert L)} {c e r : Nat}
    (hc0 : 0 < c) (hcD : c < DParam L)
    (hcut : budget ≤ pathWeight C' (spineList 0 c (by omega)) +
            BipartiteBalance.total (finList (DParam L - c)) (fun i =>
              C' (JVert.spine (c + 1 + i.val) (by omega)) * 2 ^ (DParam L - (c + 1 + i.val))) + r)
    (hgap : 2 ^ (c + e) + 2 ^ (DParam L - c + e) ≤ budget - r) :
    ∃ D', Reach (JGraph L hL) C' D' ∧ 2 ^ e ≤ D' (JVert.spine c (by omega)) := by
  let U := pathWeight C' (spineList 0 c (by omega))
  let V := BipartiteBalance.total (finList (DParam L - c)) (fun i =>
    C' (JVert.spine (c + 1 + i.val) (by omega)) * 2 ^ (DParam L - (c + 1 + i.val)))
  by_cases hU : 2 ^ (c + e) ≤ U
  · -- Push from `p_0` up to `p_c`
    have hsp : spineList (L := L) 0 c (by omega) = p0 L :: (spineList (L := L) 0 c (by omega)).tail := by
      cases c with | zero => omega | succ _ => rfl
    rcases path_push (spineList (L := L) 0 c (by omega)).tail (p0 L) C'
        (by rw [← hsp]; exact spineList_nodup 0 c (by omega))
        (by rw [← hsp]; exact spineList_adjChain hL 0 c (by omega)) with ⟨D', hr, _, hdel⟩
    have hlen : (spineList (L := L) 0 c (by omega)).tail.length = c := by
      have h := spineList_length (L := L) 0 c (by omega)
      rw [hsp, List.length_cons] at h; omega
    have hlast : (p0 L :: (spineList (L := L) 0 c (by omega)).tail).getLast (by simp) = JVert.spine c (by omega) := by
      calc (p0 L :: (spineList (L := L) 0 c (by omega)).tail).getLast (by simp)
          = (spineList (L := L) 0 c (by omega)).getLast (by cases c <;> simp [spineList]) :=
              getLast_eq_of_eq hsp.symm _ _
        _ = JVert.spine (0 + c) (by omega) := spineList_last 0 c (by omega)
        _ = JVert.spine c (by omega) := JVert.spine_eq_cast (Nat.zero_add c)
    rw [hlen, hlast, ← hsp] at hdel
    have hpos : 0 < 2 ^ c := two_pow_pos c
    have hdiv : 2 ^ e ≤ U / 2 ^ c := by
      rw [Nat.le_div_iff_mul_le hpos, ← Nat.pow_add, Nat.add_comm e c]; exact hU
    exact ⟨D', hr, Nat.le_trans hdiv hdel⟩
  · -- Then `2 ^ (D - c + e) ≤ V`, so push from `p_D` down to `p_c`!
    have hV : 2 ^ (DParam L - c + e) ≤ V := by omega
    let revL := (spineList (L := L) c (DParam L - c) (by omega)).reverse
    have hrev_ne : revL ≠ [] := by
      intro h; have hl := congrArg List.length h
      rw [List.length_reverse, spineList_length] at hl; simp at hl
    cases hrev_eq : revL with
    | nil => exact absurd hrev_eq hrev_ne
    | cons hd tl =>
      have hnd : (hd :: tl).Nodup := by
        rw [← hrev_eq]; exact nodup_reverse_of_nodup (spineList_nodup c (DParam L - c) (by omega))
      have hch : AdjChain (JGraph L hL) (hd :: tl) := by
        rw [← hrev_eq]; exact adjChain_reverse (spineList_adjChain hL c (DParam L - c) (by omega))
      rcases path_push tl hd C' hnd hch with ⟨D', hr, _, hdel⟩
      have hlen : tl.length = DParam L - c := by
        have h := congrArg List.length hrev_eq
        simp only [revL, List.length_reverse, spineList_length, List.length_cons] at h; omega
      have hlast : (hd :: tl).getLast (by simp) = JVert.spine c (by omega) := by
        have h := List.getLast_reverse (l := spineList (L := L) c (DParam L - c) (by omega)) hrev_ne
        calc (hd :: tl).getLast (by simp)
            = revL.getLast hrev_ne := getLast_eq_of_eq hrev_eq.symm _ _
          _ = (spineList (L := L) c (DParam L - c) (by omega)).head _ := h
          _ = JVert.spine c (by omega) := spineList_head c (DParam L - c) (by omega)
      rw [hlen, hlast, ← hrev_eq] at hdel
      have hV_le_pw : V ≤ pathWeight C' revL := by
        simp only [revL, pathWeight_spineList_reverse]
        have hle : BipartiteBalance.total (finList (DParam L - c)) (fun i =>
              C' (JVert.spine (c + (i.val + 1)) (by omega)) * 2 ^ (DParam L - c - (i.val + 1))) ≤
            BipartiteBalance.total (finList (DParam L - c + 1)) (fun j =>
              C' (JVert.spine (c + j.val) (by omega)) * 2 ^ (DParam L - c - j.val)) := by
          rw [total_finList_head_split (DParam L - c)]
          exact Nat.le_add_left _ _
        have hVeq : V = BipartiteBalance.total (finList (DParam L - c)) (fun i =>
            C' (JVert.spine (c + (i.val + 1)) (by omega)) * 2 ^ (DParam L - c - (i.val + 1))) := by
          apply total_congr; intro i _
          have h2 : DParam L - (c + 1 + i.val) = DParam L - c - (i.val + 1) := by omega
          rw [h2]; congr 2; exact JVert.spine_eq_cast (by omega)
        rw [hVeq]; exact hle
      have hpos : 0 < 2 ^ (DParam L - c) := two_pow_pos _
      have hdiv : 2 ^ e ≤ pathWeight C' revL / 2 ^ (DParam L - c) := by
        rw [Nat.le_div_iff_mul_le hpos, ← Nat.pow_add, Nat.add_comm e (DParam L - c)]
        exact Nat.le_trans hV hV_le_pw
      exact ⟨D', hr, Nat.le_trans hdiv hdel⟩

def insidePrice (L : Nat) := 2 ^ (DParam L - 1) + 2 ^ (DParam L - 4) + 2 ^ hParam L

theorem inside_solve {L : Nat} (hL : 4 ≤ L) (C : Board (JVert L)) (t : JVert L)
    (ha : t ≠ p0 L) (hb : t ≠ pD L)
    (hmass : insidePrice L ≤ mass (JGraph L hL) C) : Solves (JGraph L hL) C t := by
  have hD := DParam_ge hL; have hh := hParam_ge hL; have hm := mParam_ge_eight hL
  rcases initial_word_reduction hL C with ⟨C', hr, hres, _, _, hr_lt, hcut, hfwd, hrev⟩
  let r := BipartiteBalance.total (allWordVerts L) C'
  have hr_2h : 2 * r < 2 ^ hParam L := hr_lt
  -- Note: it suffices to show `Solves (JGraph L hL) C' t`, since `hr : Reach C C'`!
  suffices hsolve' : Solves (JGraph L hL) C' t by
    rcases hsolve' with ⟨C_fin, hr_fin, ht_fin⟩
    exact ⟨C_fin, hr.trans hr_fin, ht_fin⟩
  unfold insidePrice at hmass
  have hF_big : 2 ^ (DParam L - 1) + 2 ^ (DParam L - 4) + r ≤ mass (JGraph L hL) C := by omega
  cases t with
  | word j hj7 hjD w hlen =>
    -- Internal word target `[j, w]`!
    by_cases hj8 : j = 8
    · -- Rank-8 word `[8, a]`: deliver `4 = 2^2` pebbles to `p_6`, then `p_6 -> [7, a] -> [8, a]`!
      subst hj8
      have hlen1 := word_len_one_of_lt_2h hL (by omega) w hlen
      cases hwl : w.letters with
      | nil => exact absurd hwl w.ne_nil
      | cons a rest =>
        cases rest with
        | cons _ _ => simp [hwl] at hlen1
        | nil =>
          have hweq : w = singleWord a := Word.ext hwl
          subst hweq
          have hgap8 : 2 ^ (6 + 2) + 2 ^ (DParam L - 6 + 2) ≤ mass (JGraph L hL) C - r := by
            have h1 : 2 ^ (6 + 2) ≤ 2 ^ (DParam L - 4) := Nat.pow_le_pow_right (by omega) (by omega)
            have h2 : 2 ^ (DParam L - 6 + 2) = 2 ^ (DParam L - 4) := by congr 1; omega
            have h3 : 2 ^ (DParam L - 4) ≤ 2 ^ (DParam L - 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          rcases reach_spine_budget hL (c := 6) (e := 2) (by omega) (by omega)
              (hcut 6 (by omega) (by omega)) hgap8 with ⟨D₁, hr1, hp6⟩
          -- Push 4 pebbles from `p_6` along `[p_6, [7, a], [8, a]]`!
          let v6 : JVert L := JVert.spine 6 (by omega)
          let v7 : JVert L := word7 hL a
          let v8 : JVert L := JVert.word 8 hj7 hjD (singleWord a) hlen
          have hadj1 : (JGraph L hL).adj v6 v7 :=
            Or.inl (JUp.spine_to_word 7 (Nat.le_refl 7) (by omega) (by omega) (singleWord a) (singleWord_len_le a _))
          have hadj2 : (JGraph L hL).adj v7 v8 :=
            Or.inl (JUp.word_repeat 7 (Nat.le_refl 7) hjD (singleWord a) (singleWord_len_le a _) hlen)
          have hne67 : v6 ≠ v7 := by intro h; simp only [v6, v7, word7] at h; cases h
          have hne68 : v6 ≠ v8 := by intro h; simp only [v6, v8] at h; cases h
          have hne78 : v7 ≠ v8 := by
            intro h; have hr := congrArg JVert.rank h; simp [v7, v8, word7, JVert.rank] at hr
          have hnd : ([v6, v7, v8]).Nodup := by simp [hne67, hne68, hne78]
          have hch : AdjChain (JGraph L hL) [v6, v7, v8] := ⟨hadj1, hadj2, trivial⟩
          rcases path_push [v7, v8] v6 D₁ hnd hch with ⟨D₂, hr2, _, hdel⟩
          simp only [List.length_cons, List.length_nil, pathWeight] at hdel
          have hgetLast : ([v6, v7, v8]).getLast (by simp) = v8 := rfl
          rw [hgetLast] at hdel
          have hp6' : 4 ≤ D₁ v6 := hp6
          have hwin : 1 ≤ D₂ v8 := by omega
          exact ⟨D₂, hr1.trans hr2, hwin⟩
    · -- Word target `[j, w]` with `j ≠ 8`: deliver `2 = 2^1` pebbles to `p_{j-1}`, then 1 step!
      have hc0 : 0 < j - 1 := by omega
      have hcD : j - 1 < DParam L := by omega
      have hgap : 2 ^ ((j - 1) + 1) + 2 ^ (DParam L - (j - 1) + 1) ≤ mass (JGraph L hL) C - r := by
        -- Note `6 ≤ j - 1 ≤ D - 2`, so `j ≤ D - 1` and `D - j + 2 ≤ D - 5`!
        have h1 : 2 ^ ((j - 1) + 1) ≤ 2 ^ (DParam L - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 2 ^ (DParam L - (j - 1) + 1) ≤ 2 ^ (DParam L - 4) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rcases reach_spine_budget hL (c := j - 1) (e := 1) hc0 hcD
          (hcut (j - 1) hc0 hcD) hgap with ⟨D₁, hr1, hpc⟩
      let pc : JVert L := JVert.spine (j - 1) (by omega)
      let vw : JVert L := JVert.word j hj7 hjD w hlen
      have hadj : (JGraph L hL).adj pc vw := Or.inl (JUp.spine_to_word j hj7 hjD hj8 w hlen)
      have hne : pc ≠ vw := by intro h; simp only [pc, vw] at h; cases h
      rcases path_push [vw] pc D₁ (by simp [hne]) ⟨hadj, trivial⟩ with ⟨D₂, hr2, _, hdel⟩
      simp only [List.length_singleton, pathWeight] at hdel
      have hgetLast : ([pc, vw]).getLast (by simp) = vw := rfl
      rw [hgetLast] at hdel
      have hpc' : 2 ≤ D₁ pc := hpc
      have hwin : 1 ≤ D₂ vw := by omega
      exact ⟨D₂, hr1.trans hr2, hwin⟩
  | spine c hc =>
    have hc0 : c ≠ 0 := by intro h; subst c; exact ha rfl
    have hcD : c ≠ DParam L := by intro h; subst c; exact hb rfl
    have hgap : 2 ^ (c + 0) + 2 ^ (DParam L - c + 0) ≤ mass (JGraph L hL) C - r := by
      have hconv : 2 ^ c + 2 ^ (DParam L - c) ≤ 2 ^ (DParam L - 1) + 2 ^ (DParam L - 4) := by
        by_cases hc1 : c = 1
        · subst hc1
          have h1 : 2 ^ 1 ≤ 2 ^ (DParam L - 4) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        · by_cases hcD1 : c = DParam L - 1
          · subst hcD1
            have h1 : 2 ^ (DParam L - (DParam L - 1)) ≤ 2 ^ (DParam L - 4) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            omega
          · have h1 : 2 ^ c ≤ 2 ^ (DParam L - 2) := Nat.pow_le_pow_right (by omega) (by omega)
            have h2 : 2 ^ (DParam L - c) ≤ 2 ^ (DParam L - 2) := Nat.pow_le_pow_right (by omega) (by omega)
            have h3 : 2 ^ (DParam L - 1) = 2 * 2 ^ (DParam L - 2) := by
              have heq : DParam L - 1 = (DParam L - 2) + 1 := by omega
              rw [heq, Nat.pow_succ, Nat.mul_comm]
            have h4 : 0 ≤ 2 ^ (DParam L - 4) := Nat.zero_le _
            omega
      simp only [Nat.add_zero]
      omega
    rcases reach_spine_budget hL (c := c) (e := 0) (by omega) (by omega)
        (hcut c (by omega) (by omega)) hgap with ⟨D', hr', hwin⟩
    exact ⟨D', hr', hwin⟩

end BipartiteSquare
