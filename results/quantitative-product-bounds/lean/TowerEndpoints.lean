import WordPorts
open GraphPebbling.Core LayerMoves LayerMoves.Chain CliqueLift
open BipartiteSquare (JVert Word FParam DParam hParam p0 pD allWordVerts
  hParam_ge DParam_ge JGraph redGroupSize)
namespace Tower
set_option maxHeartbeats 1800000
variable {L : Nat} (hL : 4 ≤ L)

theorem word_mem {v : JVert L} (hv : v ∈ allWordVerts L) :
    ∃ j h7 hd u len, v = JVert.word j h7 hd u len := by
  unfold allWordVerts at hv
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp hv
  split at h
  · obtain ⟨w,hw,_,rfl⟩ := (BipartiteSquare.mem_wordsAtRank_iff ..).mp h
    exact ⟨_,_,_,_,_,rfl⟩
  contradiction

theorem total_eq {V : Type} (l : List V) (C : Board V) :
    total l C = BipartiteBalance.total l C := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [total_cons,BipartiteBalance.total_cons,ih]

include hL in
/-- Choose an occupied representative of each nonempty fibre. -/
theorem choose (C : Board (X L)) :
    ∃ s : JVert L → X L, (∀ v, (s v).1 = v) ∧
      ∀ v, ∀ x ∈ fibre copies v, 0 < C x → 0 < C (s v) := by
  have aux (v : JVert L) : ∃ y : X L, y.1 = v ∧
      ∀ x ∈ fibre copies v, 0 < C x → 0 < C y := by
    by_cases h : ∃ x ∈ fibre copies v, 0 < C x
    · obtain ⟨x,hx,he⟩ := h
      exact ⟨x,(mem copies _ _).mp hx,fun _ _ _ => he⟩
    exact ⟨first copies (pos hL) v,rfl,fun x hx e => False.elim (h ⟨x,hx,e⟩)⟩
  exact ⟨fun v => Classical.choose (aux v),fun v => (Classical.choose_spec (aux v)).1,
    fun v => (Classical.choose_spec (aux v)).2⟩

theorem reduce (C : Board (X L)) :
    ∃ B : Board (JVert L),
      B (p0 L) = C (path hL).o ∧ B (pD L) = C (path hL).z ∧
      (∀ v ∈ allWordVerts L, B v ≤ 1) ∧
      words (cap C) ≤ 5 * total (allWordVerts L) B ∧
      ((¬ ∃ v ∈ allWordVerts L, 1 ≤ B v ∧ hParam L ≤ DParam L - v.rank) →
        words (cap C) ≤ total (allWordVerts L) B) ∧
      (Solves (J hL) B (pD L) → Solves (H hL) C (path hL).z) ∧
      (Solves (J hL) B (p0 L) → Solves (H hL) C (path hL).o) := by
  obtain ⟨s,hs,hp⟩ := choose hL C
  let B (v : JVert L) := match v with
    | .spine .. => C (s v)
    | .word .. => min 1 (C (s v))
  have he : ∀ v, B v ≤ C (s v) := by
    intro v; cases v <;> simp [B] <;> omega
  have h0 : s (p0 L) = (path hL).o := by
    have h := (mem copies _ _).mpr (hs (p0 L))
    have e : fibre copies (p0 L) = [(path hL).o] :=
      singleton copies _ rfl (by simp [copies,p0])
    rw [e] at h; exact List.mem_singleton.mp h
  have hd : s (pD L) = (path hL).z := by
    have h := (mem copies _ _).mpr (hs (pD L))
    have e : fibre copies (pD L) = [(path hL).z] :=
      singleton copies _ rfl (by simp [copies,pD])
    rw [e] at h; exact List.mem_singleton.mp h
  have unit (v) (hv : v ∈ allWordVerts L) : B v = min 1 (C (s v)) := by
    obtain ⟨_,_,_,_,_,rfl⟩ := word_mem hv
    rfl
  have aux (v) (hv : v ∈ allWordVerts L) :
      total (fibre copies v) (cap C) ≤ 5 * B v ∧
      ((1 ≤ B v → DParam L - v.rank < hParam L) →
        total (fibre copies v) (cap C) ≤ B v) := by
    by_cases h : B v = 0
    · have hz : total (fibre copies v) (cap C) = 0 := by
        apply total_zero_of_all_zero
        intro x hx
        have hc : C x = 0 := Nat.eq_zero_of_not_pos (fun he => by
          have := hp v x hx he; rw [unit v hv] at h; omega)
        simp [cap,hc]
      simp [hz]
    have e := total_le_total (xs:=fibre copies v) (f:=cap C)
        (g:=fun _ => if v.rank = 8 then 5 else 1) (by
      intro x hx; unfold cap; rw [(mem copies _ _).mp hx]; exact Nat.min_le_left ..)
    rw [total_const,length] at e
    have hc : copies v = if v.rank = 7 then 4 else 1 := by
      obtain ⟨_,_,_,_,_,rfl⟩ := word_mem hv; rfl
    rw [hc] at e
    have := DParam_ge hL
    have := hParam_ge hL
    split at e <;> split at e <;> omega
  refine ⟨B,congrArg C h0,congrArg C hd,fun v hv => by rw [unit v hv]; omega,?_,?_,?_,?_⟩
  · rw [← total_scale_left]
    exact total_le_total fun v hv => (aux v hv).1
  · intro hn
    exact total_le_total fun v hv => (aux v hv).2 (fun h => Nat.lt_of_not_ge
      (fun e => hn ⟨v,hv,h,e⟩))
  · rw [← hd]
    exact lift_play copies s hs he
  · rw [← h0]
    exact lift_play copies s hs he

theorem stack {B : Board (JVert L)} {x : JVert L}
    (big : FParam L ≤ B x) (y : JVert L) : Solves (J hL) B y := by
  have hc := WordBridge.connected (BipartiteSquare.JGraph_connected hL)
  apply (piK_spec (J hL) hc 1).1
  rw [WordBridge.exact_one hL hc]
  exact Nat.le_trans big (le_total_of_mem ((J hL).complete _))

theorem extremes (C : Board (X L)) :
    (FParam L < C (path hL).o + 2*words (cap C) → Solves (H hL) C (path hL).z) ∧
    (FParam L < C (path hL).z + 2*words (cap C) → Solves (H hL) C (path hL).o) := by
  obtain ⟨B,h0,hd,hu,hfive,hnear,hf,hb⟩ := reduce hL C
  have ht := total_le_total (xs:=allWordVerts L) (f:=B) (g:=fun _ => 1) hu
  rw [total_const,Nat.mul_one] at ht
  have sm := small hL
  rw [total_eq] at ht hfive
  have bnd : 10 * BipartiteBalance.total (allWordVerts L) B < 2^hParam L := by omega
  constructor
  · intro h
    apply hf
    by_cases large : FParam L ≤ B (p0 L)
    · exact stack hL large _
    apply WordBridge.delivers_iff.mpr
    exact BipartiteSquare.ten_forward hL B hu bnd (by omega) (by omega)
  · intro h
    apply hb
    by_cases large : FParam L ≤ B (pD L)
    · exact stack hL large _
    apply WordBridge.delivers_iff.mpr
    by_cases far : ∃ v ∈ allWordVerts L, 1 ≤ B v ∧ hParam L ≤ DParam L - v.rank
    · exact BipartiteSquare.binary_reverse_far hL B (by omega) far
    have near := hnear far
    rw [total_eq] at near
    apply BipartiteSquare.word_reverse hL B _ (by omega) (by omega) (by omega)
    intro v hv
    have := hu v hv
    obtain ⟨_,_,_,_,_,rfl⟩ := word_mem hv
    simp only [redGroupSize]; split <;> omega

theorem upper : HasUpperPrice (H hL) (H hL).order := by
  obtain ⟨ps,layout,loss⟩ := arrangement hL
  apply layout.upper
  · intro C h
    apply (extremes hL C).1
    have := loss C
    unfold FParam; omega
  · intro C h
    apply (extremes hL C).2
    have := loss C
    unfold FParam; omega

end Tower
