import WordCredit

namespace BipartiteSquare
set_option maxHeartbeats 1500000

theorem binary_reverse_far {L : Nat} (hL : 4 ≤ L) (C' : Board (JVert L))
    (hb : FParam L ≤ C' (pD L) + 2 ^ hParam L)
    (hhigh : ∃ v ∈ allWordVerts L, 1 ≤ C' v ∧ hParam L ≤ DParam L - v.rank) :
    Solves (JGraph L hL) C' (p0 L) := by
  have hD := DParam_ge hL
  have hh := hParam_ge hL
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
      unfold FParam at hb
      omega

theorem binary_forward {L : Nat} (hL : 4 ≤ L) (C' : Board (JVert L))
    (hres : ∀ v ∈ allWordVerts L, C' v ≤ 1)
    (hr_2h : 6 * BipartiteBalance.total (allWordVerts L) C' < 2 ^ hParam L)
    (hr_pos : 0 < BipartiteBalance.total (allWordVerts L) C')
    (hCp0 : FParam L ≤ C' (p0 L) + 6 * BipartiteBalance.total (allWordVerts L) C') :
    Solves (JGraph L hL) C' (pD L) := by
  have hD := DParam_ge hL
  have hh := hParam_ge hL
  have hm := mParam_ge_eight hL
  let r := BipartiteBalance.total (allWordVerts L) C'
  change 6 * r < 2 ^ hParam L at hr_2h
  change 0 < r at hr_pos
  change FParam L ≤ C' (p0 L) + 6 * r at hCp0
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
    -- `rAt j₀ ≤ 1 * A.length` since each occupied site holds `≤ 1` pebble!
    have hr0_le : rAt j₀ ≤ 1 * A.length := by
      simp only [rAt, hj0_7, hj0_h, dite_true]
      have hfilt_len : 1 * A.length = BipartiteBalance.total (allLetters L)
          (fun a => if 1 ≤ C' (singleAt j₀ hj0_7 (by omega) a) then 1 else 0) := by
        have haux : ∀ (ls : List (Letter L)),
            1 * (ls.filter (fun a => decide (1 ≤ C' (singleAt j₀ hj0_7 (by omega) a)))).length =
            BipartiteBalance.total ls (fun a => if 1 ≤ C' (singleAt j₀ hj0_7 (by omega) a) then 1 else 0) := by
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
        omega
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
    have h2r_le : 6 * r ≤ w.letters.length * 2 ^ j₀ := by
      have h12 : rAt j₀ ≤ 4 * w.letters.length := by omega
      have hmul : 2 ^ j₀ * rAt j₀ ≤ 2 ^ j₀ * (4 * w.letters.length) :=
        Nat.mul_le_mul_left _ h12
      have h64 : 64 * r ≤ 4 * (w.letters.length * 2 ^ j₀) := by
        have heq : 2 ^ j₀ * (4 * w.letters.length) = 4 * (w.letters.length * 2 ^ j₀) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ j₀) 4, Nat.mul_assoc, Nat.mul_comm (2 ^ j₀) w.letters.length]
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

end BipartiteSquare
