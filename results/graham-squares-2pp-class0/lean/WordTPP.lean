import PathReserve
import WordCredit

namespace BipartiteSquare

theorem word_size {L : Nat} (hL : 4 ≤ L) :
    2 * (JGraph L hL).verts.length ≤ FParam L ∧
    2 * insidePrice L + (JGraph L hL).verts.length ≤ 2 * FParam L ∧
    2 ^ hParam L ≤ FParam L := by
  have hD := DParam_ge hL
  have hh := hParam_ge hL
  have hw := allWordVerts_length_le hL
  have hb := size_bound_one hL
  rw [Nat.mul_assoc] at hb
  have hm : 1 ≤ (mParam L) ^ (mParam L + 1) :=
    Nat.one_le_pow _ _ (by have := mParam_ge_eight hL; omega)
  have hprod := Nat.mul_le_mul_left (DParam L) hm
  rw [Nat.mul_one] at hprod
  have hv : (JGraph L hL).verts.length = DParam L + 1 + (allWordVerts L).length := by
    change (allSpineVerts L ++ allWordVerts L).length = _
    rw [List.length_append, allSpineVerts, List.length_map, finList_length]
  have hpow1 : FParam L = 2 * 2 ^ (DParam L - 1) := two_pow_pred_double (by omega)
  have hpow4 : 2 ^ (DParam L - 1) = 8 * 2 ^ (DParam L - 4) := by
    have heq : DParam L - 1 = (DParam L - 4) + 3 := by omega
    rw [heq, Nat.pow_add, Nat.mul_comm]
  have hhr : 2 ^ hParam L ≤ 2 ^ (DParam L - 4) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold insidePrice
  omega

/-- Use the specialized one-delivery lemma exactly once, on a separate subboard. -/
theorem word_end {L : Nat} (hL : 4 ≤ L) (C A : Board (JVert L))
    {o z : JVert L} {k : Nat} (hk : 2 ≤ k)
    (hbudget : k * FParam L + 1 ≤ mass (JGraph L hL) C + occupied (JGraph L hL) C)
    (hr : Reach (JGraph L hL) C A) (ho : A o = C o)
    (hres : ∀ v ∈ allWordVerts L, A v ≤ redGroupSize v - 1)
    (hrb : 2 * BipartiteBalance.total (allWordVerts L) A < 2 ^ hParam L)
    (p : List (JVert L)) (hd : p.Nodup) (hc : AdjChain (JGraph L hL) p)
    (hne : p ≠ []) (hh : p.head hne = o) (hl : p.getLast hne = z)
    (hlen : p.length = DParam L + 1)
    (hsp : ∀ v ∈ p, ∃ j hj, v = JVert.spine j hj)
    (hw : A o + 2 * mass (JGraph L hL) C ≤ pathWeight A p + 2 * A o +
      2 * BipartiteBalance.total (allWordVerts L) A)
    (helper : ∀ R : Board (JVert L),
      (∀ v ∈ allWordVerts L, R v ≤ redGroupSize v - 1) →
      2 * BipartiteBalance.total (allWordVerts L) R < 2 ^ hParam L →
      0 < BipartiteBalance.total (allWordVerts L) R →
      FParam L ≤ R o + 2 * BipartiteBalance.total (allWordVerts L) R →
      Solves (JGraph L hL) R z) :
    Supplies (JGraph L hL) C z k := by
  have hs := occupied_le_order (JGraph L hL) C
  rcases word_size hL with ⟨hs₁,_,hs₂⟩
  refine path_reserve hk (by omega) hbudget hr ho hd hc hne hh hl
    (by rw [hlen, Nat.add_sub_cancel]; rfl) hw (by omega) ?_
  intro hpos R hR hrout
  have he : ∀ v ∈ allWordVerts L, R v = A v := by
    intro v hv
    apply hrout
    intro hm
    rcases hsp v hm with ⟨j,hj,rfl⟩
    unfold allWordVerts at hv
    rw [List.mem_flatMap] at hv
    rcases hv with ⟨i, _, hi⟩
    split at hi
    · rw [mem_wordsAtRank_iff] at hi
      rcases hi with ⟨w, _, _, h⟩
      cases h
    · cases hi
  have heq := total_congr _ _ _ he
  apply helper R
  · intro v hv; rw [he v hv]; exact hres v hv
  · rw [heq]; exact hrb
  · rw [heq]; omega
  · rw [heq]; omega

/-- For every demand of at least two the ordinary support bonus is valid
at every target, with the exact global price of Paper A. -/
theorem word_all_demands {L : Nat} (hL : 4 ≤ L) {k : Nat} (hk : 2 ≤ k) :
    StandardTPP (JGraph L hL) (FParam L) k := by
  intro t C hm
  rcases initial_word_reduction hL C with ⟨A,hr,hres,ha,hb,hrb,_,hf,hrv⟩
  let p := spineList (L := L) 0 (DParam L) (by omega)
  have hd : p.Nodup := spineList_nodup 0 _ _
  have hc : AdjChain (JGraph L hL) p := spineList_adjChain hL 0 _ _
  have hne : p ≠ [] := spineList_ne_nil 0 _ _
  have hh : p.head hne = p0 L := spineList_head 0 _ _
  have hl : p.getLast hne = pD L :=
    (spineList_last 0 _ _).trans (JVert.spine_eq_cast (Nat.zero_add _))
  have hlen : p.length = DParam L + 1 := spineList_length 0 _ _
  have hsp : ∀ v ∈ p, ∃ j hj, v = JVert.spine j hj := by
    intro v hv
    rcases mem_spineList_iff.mp hv with ⟨j,hj,_,_,h⟩
    exact ⟨j,hj,h⟩
  by_cases hz : t = pD L
  · subst t
    exact word_end hL C A hk hm hr ha hres hrb p hd hc hne hh hl hlen hsp hf (word_forward hL)
  by_cases ho : t = p0 L
  · subst t
    have hn : p.reverse ≠ [] := by simp [hne]
    exact word_end hL C A hk hm hr hb hres hrb p.reverse
      (nodup_reverse_of_nodup hd) (adjChain_reverse hc) hn
      (by rw [List.head_reverse]; exact hl) (by rw [List.getLast_reverse]; exact hh)
      (by rw [List.length_reverse]; exact hlen)
      (fun v hv => hsp v (List.mem_reverse.mp hv)) hrv (word_reverse hL)
  apply split_price (fun B => inside_solve hL B t ho hz)
  have hs := occupied_le_order (JGraph L hL) C
  have hi := (word_size hL).2.1
  have hsmall : insidePrice L ≤ FParam L := by omega
  have hmore := Nat.mul_le_mul_left (k - 2) hsmall
  rw [Nat.sub_mul, Nat.sub_mul] at hmore
  have h1 := Nat.mul_le_mul_right (insidePrice L) hk
  have h2 := Nat.mul_le_mul_right (FParam L) hk
  omega

end BipartiteSquare
