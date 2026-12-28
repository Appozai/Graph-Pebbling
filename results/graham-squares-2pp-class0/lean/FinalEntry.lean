import FinalFlow

/- Adapted from Paper A (`ProductLoss` and `FixedLoss`). The last-entry argument
   and unrestricted pile replace the high-region cut and its numerical hypotheses. -/
namespace BipartiteSquare.FinalEntry
noncomputable section

def stock (P : Nat) {L : Nat} (hL : 4 ≤ L) : Board (PVert L) := fun p =>
  if p = (p0 L, p0 L) then P
  else if @decide (isCenter hL p) (Classical.propDecidable _) then 3
  else 0

variable (P : Nat)

theorem stock_at_origin {L : Nat} (hL : 4 ≤ L) : stock P hL (p0 L, p0 L) = P := by
  simp [stock]

theorem stock_at_center {L : Nat} (hL : 4 ≤ L) {a b : Letter L} (hcomp : Comp L a b) :
    stock P hL (centerVert hL a b) = 3 := by
  have hne : centerVert hL a b ≠ (p0 L, p0 L) := by
    intro h; have h1 := (Prod.mk.inj h).1; cases h1
  have hc : isCenter hL (centerVert hL a b) := ⟨a, b, hcomp, rfl⟩
  simp [stock, hne, hc]

theorem stock_zero_of_other {L : Nat} (hL : 4 ≤ L) {p : PVert L}
    (h1 : p ≠ (p0 L, p0 L)) (h2 : ¬ isCenter hL p) : stock P hL p = 0 := by
  simp [stock, h1, h2]

/-- Support property: every occupied vertex of `X0` holds `3` or `P0 > 2` pebbles (no 1 or 2). -/

theorem stock_mass {L : Nat} (hL : 4 ≤ L) :
    mass (Cart (JGraph L hL) (JGraph L hL)) (stock P hL) = P + 3 * (L * BParam L) := by
  let G := Cart (JGraph L hL) (JGraph L hL)
  let origFn : PVert L → Nat := fun p => if p = (p0 L, p0 L) then P else 0
  let centFn : PVert L → Nat := fun p => if @decide (isCenter hL p) (Classical.propDecidable _) then 3 else 0
  have hsplit : ∀ p, stock P hL p = origFn p + centFn p := by
    intro p
    simp only [stock, origFn, centFn]
    by_cases ho : p = (p0 L, p0 L)
    · subst ho
      have hnc := p0_not_center hL
      simp [hnc]
    · simp [ho]
  have hmass1 : mass G (stock P hL) = P + 3 * (L * BParam L) := by
    unfold mass
    rw [total_congr G.verts (stock P hL) (fun p => origFn p + centFn p) (fun p _ => hsplit p)]
    rw [total_add_fn]
    have ho_sum : BipartiteBalance.total G.verts origFn = P :=
      total_ite_eq G.nodup (G.complete (p0 L, p0 L)) (P)
    have hc_sum : BipartiteBalance.total G.verts centFn = 3 * (L * BParam L) := by
      rw [total_over_centers hL centFn (fun p hnc => by simp [centFn, hnc])]
      have h3 : BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b => if Comp L a b then centFn (centerVert hL a b) else 0)) =
          BipartiteBalance.total (allLetters L) (fun a =>
            BipartiteBalance.total (allLetters L) (fun b => 3 * (if Comp L a b then 1 else 0))) := by
        apply total_congr; intro a _; apply total_congr; intro b _
        by_cases hc : Comp L a b
        · have hisc : isCenter hL (centerVert hL a b) := ⟨a, b, hc, rfl⟩
          simp [centFn, hc, hisc]
        · simp [hc]
      rw [h3]
      have hscale : BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b => 3 * (if Comp L a b then 1 else 0))) =
          3 * BipartiteBalance.total (allLetters L) (fun a =>
            BipartiteBalance.total (allLetters L) (fun b => if Comp L a b then 1 else 0)) := by
        rw [← total_scale_left]
        apply total_congr; intro a _
        exact total_scale_left _ 3 _
      rw [hscale, total_comp_pairs L]
    rw [ho_sum, hc_sum]
  exact hmass1

/-- Read the first unfinished coordinate at the predecessor of the target. -/
def matchesFinal {L : Nat} (s : PVert L) (a b : Letter L) : Prop :=
  if s.1.rank ≤ DParam L - 1 then
    match s.1 with
    | .spine _ _ => False
    | .word _ _ _ w _ => a ∈ w.letters
  else
    match s.2 with
    | .spine _ _ => False
    | .word _ _ _ w _ => b ∈ w.letters

/-- Each final source matches at most `B` complementary pairs `(a, b)`. -/
theorem matchesFinal_count_le {L : Nat} (s : PVert L) :
    BipartiteBalance.total (allLetters L) (fun a =>
      BipartiteBalance.total (allLetters L) (fun b =>
        if Comp L a b ∧ @decide (matchesFinal s a b) (Classical.propDecidable _) then 1 else 0)) ≤
    BParam L := by
  by_cases h1 : s.1.rank ≤ DParam L - 1
  · cases hs1 : s.1 with
    | spine j hj =>
      have hz : BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b =>
            if Comp L a b ∧ @decide (matchesFinal s a b) (Classical.propDecidable _) then 1 else 0)) = 0 := by
        apply total_eq_zero_of_all_zero; intro a _
        apply total_eq_zero_of_all_zero; intro b _
        have hnm : ¬ matchesFinal s a b := by
          unfold matchesFinal; simp only [h1, ite_true]; rw [hs1]; exact id
        simp [hnm]
      rw [hz]; exact Nat.zero_le _
    | word j hj7 hjD w hlen =>
      have heq : BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b =>
            if Comp L a b ∧ @decide (matchesFinal s a b) (Classical.propDecidable _) then 1 else 0)) =
          BipartiteBalance.total (allLetters L) (fun a =>
            BipartiteBalance.total (allLetters L) (fun b => if Comp L a b ∧ a ∈ w.letters then 1 else 0)) := by
        apply total_congr; intro a _; apply total_congr; intro b _
        have hiff : matchesFinal s a b ↔ a ∈ w.letters := by
          unfold matchesFinal; simp only [h1, ite_true]; rw [hs1]
        by_cases hc : Comp L a b <;> by_cases ha : a ∈ w.letters <;> simp [hc, ha, hiff]
      rw [heq]; exact word_comp_first_le w
  · cases hs2 : s.2 with
    | spine j hj =>
      have hz : BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b =>
            if Comp L a b ∧ @decide (matchesFinal s a b) (Classical.propDecidable _) then 1 else 0)) = 0 := by
        apply total_eq_zero_of_all_zero; intro a _
        apply total_eq_zero_of_all_zero; intro b _
        have hnm : ¬ matchesFinal s a b := by
          unfold matchesFinal; simp only [h1, ite_false]; rw [hs2]; exact id
        simp [hnm]
      rw [hz]; exact Nat.zero_le _
    | word j hj7 hjD w hlen =>
      have heq : BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b =>
            if Comp L a b ∧ @decide (matchesFinal s a b) (Classical.propDecidable _) then 1 else 0)) =
          BipartiteBalance.total (allLetters L) (fun a =>
            BipartiteBalance.total (allLetters L) (fun b => if Comp L a b ∧ b ∈ w.letters then 1 else 0)) := by
        apply total_congr; intro a _; apply total_congr; intro b _
        have hiff : matchesFinal s a b ↔ b ∈ w.letters := by
          unfold matchesFinal; simp only [h1, ite_false]; rw [hs2]
        by_cases hc : Comp L a b <;> by_cases hb : b ∈ w.letters <;> simp [hc, hb, hiff]
      rw [heq]; exact word_comp_second_le w

/-- Union bound: any list `cs` of final sources retains at most `cs.length * B` centers. -/
theorem final_count_le {L : Nat} (cs : List (PVert L)) :
    BipartiteBalance.total (allLetters L) (fun a =>
      BipartiteBalance.total (allLetters L) (fun b =>
        if Comp L a b ∧ @decide (∃ s ∈ cs, matchesFinal s a b) (Classical.propDecidable _) then 1 else 0)) ≤
    cs.length * BParam L := by
  induction cs with
  | nil =>
    have hz : BipartiteBalance.total (allLetters L) (fun a =>
        BipartiteBalance.total (allLetters L) (fun b =>
          if Comp L a b ∧ @decide (∃ s ∈ ([] : List (PVert L)), matchesFinal s a b) (Classical.propDecidable _) then 1 else 0)) = 0 := by
      apply total_eq_zero_of_all_zero; intro a _
      apply total_eq_zero_of_all_zero; intro b _; simp
    rw [hz]; exact Nat.zero_le _
  | cons s rest ih =>
    have hle : BipartiteBalance.total (allLetters L) (fun a =>
        BipartiteBalance.total (allLetters L) (fun b =>
          if Comp L a b ∧ @decide (∃ x ∈ s :: rest, matchesFinal x a b) (Classical.propDecidable _) then 1 else 0)) ≤
        BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b =>
            if Comp L a b ∧ @decide (matchesFinal s a b) (Classical.propDecidable _) then 1 else 0)) +
        BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b =>
            if Comp L a b ∧ @decide (∃ x ∈ rest, matchesFinal x a b) (Classical.propDecidable _) then 1 else 0)) := by
      rw [← total_add_fn]
      apply total_le_total; intro a _
      rw [← total_add_fn]
      apply total_le_total; intro b _
      by_cases hc : Comp L a b
      · by_cases hms : matchesFinal s a b
        · simp [hc, hms]
        · by_cases hmr : ∃ x ∈ rest, matchesFinal x a b
          · simp [hc, hms, hmr]
          · simp [hc, hms, hmr]
      · simp [hc]
    have h1 := matchesFinal_count_le s
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Separation: if `p ∈ N[centerVert a b]` and there is an increasing path `ProdUpPath p s`
    to a final source `s` of rank `2D - 1`, then `matchesFinal s a b` holds! -/
theorem final_separation {L : Nat} (hL : 4 ≤ L) {a b : Letter L} {p s : PVert L}
    (hp : inClosedNbhd hL (centerVert hL a b) p)
    (hs : prodRank s = 2 * DParam L - 1)
    (hpath : ProdUpPath hL p s) :
    matchesFinal s a b := by
  have ⟨hc1, hc2⟩ := inClosedNbhd_center_coords hL hp
  have ⟨hp1, hp2⟩ := hpath.proj hL
  have hs1_le : s.1.rank ≤ DParam L := by
    cases s.1 with
    | spine j hj => exact hj
    | word j _ hjD _ _ => simp only [JVert.rank]; omega
  have hs2_le : s.2.rank ≤ DParam L := by
    cases s.2 with
    | spine j hj => exact hj
    | word j _ hjD _ _ => simp only [JVert.rank]; omega
  have hD := DParam_ge hL
  have hh := hParam_ge hL
  unfold matchesFinal
  by_cases h1 : s.1.rank ≤ DParam L - 1
  · simp only [h1, ite_true]
    have hpersist : ∃ j hj7 hjD w hlen, s.1 = JVert.word j hj7 hjD w hlen ∧ a ∈ w.letters := by
      rcases hc1 with heq | heq | heq
      · rcases letter_persistence hL hp1 heq (by omega) with ⟨j, hj7, hjD, w, hlen, hs1, hsub⟩
        exact ⟨j, hj7, hjD, w, hlen, hs1, hsub a (by simp [singleWord])⟩
      · rcases letter_persistence hL hp1 heq (by omega) with ⟨j, hj7, hjD, w, hlen, hs1, hsub⟩
        exact ⟨j, hj7, hjD, w, hlen, hs1, hsub a (by simp [singleWord])⟩
      · rcases letter_persistence hL hp1 heq (by omega) with ⟨j, hj7, hjD, w, hlen, hs1, hsub⟩
        exact ⟨j, hj7, hjD, w, hlen, hs1, hsub a (by simp [singleWord])⟩
    rcases hpersist with ⟨j, hj7, hjD, w, hlen, hs1, hamem⟩
    rw [hs1]; exact hamem
  · simp only [h1, ite_false]
    have h2 : s.2.rank ≤ DParam L - 1 := by
      unfold prodRank at hs; omega
    have hpersist : ∃ j hj7 hjD w hlen, s.2 = JVert.word j hj7 hjD w hlen ∧ b ∈ w.letters := by
      rcases hc2 with heq | heq | heq
      · rcases letter_persistence hL hp2 heq (by omega) with ⟨j, hj7, hjD, w, hlen, hs2, hsub⟩
        exact ⟨j, hj7, hjD, w, hlen, hs2, hsub b (by simp [singleWord])⟩
      · rcases letter_persistence hL hp2 heq (by omega) with ⟨j, hj7, hjD, w, hlen, hs2, hsub⟩
        exact ⟨j, hj7, hjD, w, hlen, hs2, hsub b (by simp [singleWord])⟩
      · rcases letter_persistence hL hp2 heq (by omega) with ⟨j, hj7, hjD, w, hlen, hs2, hsub⟩
        exact ⟨j, hj7, hjD, w, hlen, hs2, hsub b (by simp [singleWord])⟩
    rcases hpersist with ⟨j, hj7, hjD, w, hlen, hs2, hbmem⟩
    rw [hs2]; exact hbmem


theorem last_arc {L : Nat} (hL : 4 ≤ L) {y : PVert L → PVert L → Nat}
    (supp : ∀ u v, 0 < y u v → (Cart (JGraph L hL) (JGraph L hL)).adj u v)
    {k : PVert L → BipartiteBalance.Kind} {u v : PVert L}
    (path : IncPosPath (Cart (JGraph L hL) (JGraph L hL)) prodRank y k u v) :
    ∃ s, 0 < y s v ∧ prodRank v = prodRank s + 1 ∧ ProdUpPath hL u s := by
  induction path with
  | single _ p e => exact ⟨_,p,e,.refl _⟩
  | step _ p e _ ih =>
    obtain ⟨s,a,b,c⟩ := ih
    exact ⟨s,a,b,.step (supp _ _ p) e c⟩

/- No restriction on L beyond the graph definition, or on the pile P.
    Each requested target unit retains at most B centers. -/
set_option maxHeartbeats 3000000 in
theorem necessary {L : Nat} (hL : 4 ≤ L) (K : Nat)
    (win : Many.Delivers (Cart (JGraph L hL) (JGraph L hL)) (stock P hL) (pD L, pD L) K) :
    K * 2 ^ (2 * DParam L) ≤ P + 3 * UParam * (K * BParam L) := by
  have hD := DParam_ge hL
  have hh := hParam_ge hL
  let G := Cart (JGraph L hL) (JGraph L hL)
  let t : PVert L := (pD L, pD L)
  let d : Nat := 2 * DParam L
  let g : PVert L → Nat := fun i => if i = t then K else 0
  have ht_rank : prodRank t = d := by
    change DParam L + DParam L = 2 * DParam L; omega
  obtain ⟨cs,y,hsupp,hbal,entries,hcs_len⟩ := FinalFlow.stacked win
  let isRetained : Letter L → Letter L → Prop := fun a b => ∃ s ∈ cs, matchesFinal s a b
  let isUnretCenter : PVert L → Prop := fun c =>
    ∃ a b, Comp L a b ∧ ¬ isRetained a b ∧ c = centerVert hL a b
  let isDormant : PVert L → Prop := fun c => isUnretCenter c ∧ BipartiteBalance.arrivals G.verts y c = 0
  let isActive : PVert L → Prop := fun c => isUnretCenter c ∧ 1 ≤ BipartiteBalance.arrivals G.verts y c
  let isReceiver : PVert L → Prop := fun v => ∃ c, isDormant c ∧ 0 < y c v
  -- Dormant center has out-degree ≤ 1 (by integrality `2 * out ≤ 3`), hence at most one outgoing arc of value 1!
  have hdorm_out_le : ∀ c, isDormant c → BipartiteBalance.total G.verts (y c) ≤ 1 := by
    intro c ⟨⟨a, b, hcomp, _, hc_eq⟩, harr0⟩
    subst hc_eq
    have hb_c := hbal (centerVert hL a b)
    have hXc : stock P hL (centerVert hL a b) = 3 := stock_at_center P hL hcomp
    have hne_t : centerVert hL a b ≠ (pD L, pD L) := by
      intro heq; have hr := congrArg prodRank heq
      rw [centerVert_rank, ht_rank] at hr; omega
    change 2 * BipartiteBalance.total G.verts (y (centerVert hL a b)) +
           (if centerVert hL a b = (pD L, pD L) then K else 0) ≤
           stock P hL (centerVert hL a b) + BipartiteBalance.arrivals G.verts y (centerVert hL a b) at hb_c
    rw [hXc, harr0] at hb_c
    simp only [hne_t, ite_false] at hb_c
    omega
  have hdorm_arc_eq_one : ∀ c v, isDormant c → 0 < y c v → y c v = 1 := by
    intro c v hd hy
    have hle := single_le_total (G.complete v) (y c)
    have hout := hdorm_out_le c hd
    omega
  -- Unique dormant source for any receiver (by `N[c]`-disjointness!)
  have hdorm_unique : ∀ c₁ c₂ v, isDormant c₁ → isDormant c₂ → 0 < y c₁ v → 0 < y c₂ v → c₁ = c₂ := by
    intro c₁ c₂ v ⟨⟨a₁, b₁, _, _, hc1⟩, _⟩ ⟨⟨a₂, b₂, _, _, hc2⟩, _⟩ hy1 hy2
    subst hc1; subst hc2
    have hnb1 : inClosedNbhd hL (centerVert hL a₁ b₁) v := Or.inr (hsupp _ _ hy1)
    have hnb2 : inClosedNbhd hL (centerVert hL a₂ b₂) v := Or.inr (hsupp _ _ hy2)
    have ⟨ha, hb⟩ := closedNbhd_disjoint hL hnb1 hnb2
    subst ha; subst hb; rfl
  -- Receiver is never a center, never `(p0, p0)`, and never `t`!
  have hrec_props : ∀ v, isReceiver v → ¬ isCenter hL v ∧ v ≠ (p0 L, p0 L) ∧ v ≠ t := by
    intro v ⟨c, ⟨⟨a, b, _, _, hc_eq⟩, _⟩, hy⟩
    subst hc_eq
    have hadj := hsupp _ _ hy
    have hnb : inClosedNbhd hL (centerVert hL a b) v := Or.inr hadj
    have hr := inClosedNbhd_rank_bounds hL hnb
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a', b', _, rfl⟩
      exact center_not_adj_center hL hadj
    · intro ho; subst ho; simp [prodRank, p0, JVert.rank] at hr
    · intro hteq; subst hteq; rw [ht_rank] at hr; omega
  -- 4. Define `Kind` assignment `k : PVert L → BipartiteBalance.Kind`
  let k : PVert L → BipartiteBalance.Kind := fun v =>
    if @decide (isActive v) (Classical.propDecidable _) then .active
    else if @decide (isDormant v) (Classical.propDecidable _) then .dormant
    else if @decide (isReceiver v) (Classical.propDecidable _) then .receiver
    else .plain
  have hk_active : ∀ v, k v = .active ↔ isActive v := by
    intro v; simp only [k]
    by_cases ha : isActive v
    · simp [ha]
    · by_cases hd : isDormant v
      · simp [ha, hd]
      · by_cases hr : isReceiver v <;> simp [ha, hd, hr]
  have hk_dormant : ∀ v, k v = .dormant ↔ isDormant v := by
    intro v; simp only [k]
    by_cases ha : isActive v
    · have hnd : ¬ isDormant v := fun hd => by have := ha.2; have := hd.2; omega
      simp [ha, hnd]
    · by_cases hd : isDormant v
      · simp [ha, hd]
      · by_cases hr : isReceiver v <;> simp [ha, hd, hr]
  have hk_receiver : ∀ v, k v = .receiver ↔ isReceiver v := by
    intro v; simp only [k]
    by_cases ha : isActive v
    · have hnr : ¬ isReceiver v := fun hr =>
        (hrec_props v hr).1 (by rcases ha.1 with ⟨a, b, hc, _, rfl⟩; exact ⟨a, b, hc, rfl⟩)
      simp [ha, hnr]
    · by_cases hd : isDormant v
      · have hnr : ¬ isReceiver v := fun hr =>
          (hrec_props v hr).1 (by rcases hd.1 with ⟨a, b, hc, _, rfl⟩; exact ⟨a, b, hc, rfl⟩)
        simp [ha, hd, hnr]
      · by_cases hr : isReceiver v <;> simp [ha, hd, hr]
  -- Every site in `E = {v : k v = .active ∨ k v = .receiver}` belongs to `N[c]` of a UNIQUE unretained center `c`,
  -- and at most ONE site per `N[c]` belongs to `E`!
  have hE_in_unret : ∀ v, (k v ≠ .plain ∧ k v ≠ .dormant) →
      ∃ a b, Comp L a b ∧ ¬ isRetained a b ∧ inClosedNbhd hL (centerVert hL a b) v := by
    intro v ⟨hnp, hnd⟩
    cases hkv : k v with
    | plain => exact absurd hkv hnp
    | dormant => exact absurd hkv hnd
    | active =>
      have ha := (hk_active v).mp hkv
      rcases ha.1 with ⟨a, b, hcomp, hnret, rfl⟩
      exact ⟨a, b, hcomp, hnret, Or.inl rfl⟩
    | receiver =>
      have hr := (hk_receiver v).mp hkv
      rcases hr with ⟨c, ⟨⟨a, b, hcomp, hnret, rfl⟩, _⟩, hy⟩
      exact ⟨a, b, hcomp, hnret, Or.inr (hsupp _ _ hy)⟩
  have hE_unique_in_nbhd : ∀ {a b : Letter L} {u v : PVert L},
      (k u ≠ .plain ∧ k u ≠ .dormant) → (k v ≠ .plain ∧ k v ≠ .dormant) →
      inClosedNbhd hL (centerVert hL a b) u → inClosedNbhd hL (centerVert hL a b) v →
      u = v := by
    intro a b u v ⟨hup, hud⟩ ⟨hvp, hvd⟩ hnu hnv
    cases hku : k u with
    | plain => exact absurd hku hup
    | dormant => exact absurd hku hud
    | active =>
      have hau := (hk_active u).mp hku
      rcases hau.1 with ⟨a₁, b₁, _, _, rfl⟩
      have ⟨ea, eb⟩ := closedNbhd_disjoint hL (Or.inl rfl) hnu
      subst ea; subst eb
      cases hkv : k v with
      | plain => exact absurd hkv hvp
      | dormant => exact absurd hkv hvd
      | active =>
        have hav := (hk_active v).mp hkv
        rcases hav.1 with ⟨a₂, b₂, _, _, rfl⟩
        have ⟨ea2, eb2⟩ := closedNbhd_disjoint hL (Or.inl rfl) hnv
        subst ea2; subst eb2; rfl
      | receiver =>
        have hrv := (hk_receiver v).mp hkv
        rcases hrv with ⟨c, hd_c, hy_c⟩
        rcases hd_c.1 with ⟨a₂, b₂, _, _, rfl⟩
        have ⟨ea2, eb2⟩ := closedNbhd_disjoint hL (Or.inr (hsupp _ _ hy_c)) hnv
        subst ea2; subst eb2
        have := hau.2; have := hd_c.2; omega
    | receiver =>
      have hru := (hk_receiver u).mp hku
      rcases hru with ⟨c₁, hd1, hy1⟩
      rcases hd1.1 with ⟨a₁, b₁, _, _, rfl⟩
      have ⟨ea1, eb1⟩ := closedNbhd_disjoint hL (Or.inr (hsupp _ _ hy1)) hnu
      subst ea1; subst eb1
      cases hkv : k v with
      | plain => exact absurd hkv hvp
      | dormant => exact absurd hkv hvd
      | active =>
        have hav := (hk_active v).mp hkv
        rcases hav.1 with ⟨a₂, b₂, _, _, rfl⟩
        have ⟨ea2, eb2⟩ := closedNbhd_disjoint hL (Or.inl rfl) hnv
        subst ea2; subst eb2
        have := hav.2; have := hd1.2; omega
      | receiver =>
        have hrv := (hk_receiver v).mp hkv
        rcases hrv with ⟨c₂, hd2, hy2⟩
        rcases hd2.1 with ⟨a₂, b₂, _, _, hc2⟩
        subst hc2
        have ⟨ea2, eb2⟩ := closedNbhd_disjoint hL (Or.inr (hsupp _ _ hy2)) hnv
        rcases ea2 with rfl; rcases eb2 with rfl
        -- Both `u` and `v` have positive arcs from the SAME dormant center `centerVert a₂ b₂`!
        apply Classical.byContradiction
        intro huv
        have hsum : y (centerVert hL a₂ b₂) u + y (centerVert hL a₂ b₂) v ≤
            BipartiteBalance.total G.verts (y (centerVert hL a₂ b₂)) := by
          have h1 : BipartiteBalance.total G.verts (fun w => if w = u then y (centerVert hL a₂ b₂) u else 0) +
                    BipartiteBalance.total G.verts (fun w => if w = v then y (centerVert hL a₂ b₂) v else 0) ≤
                    BipartiteBalance.total G.verts (y (centerVert hL a₂ b₂)) := by
            rw [← total_add_fn]
            apply total_le_total; intro w _
            by_cases hwu : w = u
            · subst hwu; simp [huv]
            · by_cases hwv : w = v
              · subst hwv; simp [hwu]
              · simp [hwu, hwv]
          rw [total_ite_eq G.nodup (G.complete u), total_ite_eq G.nodup (G.complete v)] at h1
          exact h1
        have hout := hdorm_out_le _ hd1
        omega
  -- 5. Exact relation between `arrivals` and `usable`:
  --    `arrivals i = usable i + (if isReceiver i then 1 else 0)`!
  have harr_usable : ∀ i,
      BipartiteBalance.arrivals G.verts y i =
      BipartiteBalance.usable G.verts y k i + (if @decide (isReceiver i) (Classical.propDecidable _) then 1 else 0) := by
    intro i
    have hdiff : BipartiteBalance.arrivals G.verts y i =
        BipartiteBalance.usable G.verts y k i +
        BipartiteBalance.total G.verts (fun j => if k j = .dormant then y j i else 0) := by
      unfold BipartiteBalance.arrivals BipartiteBalance.usable
      rw [← total_add_fn]
      apply total_congr; intro j _
      cases hkj : k j <;> simp [BipartiteBalance.incoming]
    rw [hdiff]
    congr 1
    by_cases hri : isReceiver i
    · simp only [hri, decide_true, ite_true]
      rcases hri with ⟨c, hdc, hyci⟩
      have h1 : BipartiteBalance.total G.verts (fun j => if k j = .dormant then y j i else 0) =
                BipartiteBalance.total G.verts (fun j => if j = c then 1 else 0) := by
        apply total_congr; intro j _
        by_cases hjc : j = c
        · subst hjc
          have hkc : k j = .dormant := (hk_dormant j).mpr hdc
          simp [hkc, hdorm_arc_eq_one j i hdc hyci]
        · by_cases hkj : k j = .dormant
          · have hdj := (hk_dormant j).mp hkj
            have hy0 : y j i = 0 := by
              apply Classical.byContradiction; intro hne
              exact hjc (hdorm_unique j c i hdj hdc (by omega) hyci)
            simp [hjc, hkj, hy0]
          · simp [hjc, hkj]
      rw [h1, total_ite_eq G.nodup (G.complete c) 1]
    · simp only [hri, decide_false, Bool.false_eq_true, ite_false]
      apply total_eq_zero_of_all_zero; intro j _
      by_cases hkj : k j = .dormant
      · have hdj := (hk_dormant j).mp hkj
        have hy0 : y j i = 0 := by
          apply Classical.byContradiction; intro hne
          exact hri ⟨j, hdj, by omega⟩
        simp [hkj, hy0]
      · simp [hkj]
  -- 6. Prove `hclass : ∀ i, BipartiteBalance.Local (k i) (X0 i) (g i) (arrivals y i) (usable y k i)`!
  have hclass : ∀ i, BipartiteBalance.Local (k i) (stock P hL i) (g i)
      (BipartiteBalance.arrivals G.verts y i) (BipartiteBalance.usable G.verts y k i) := by
    intro i
    have hau := harr_usable i
    cases hki : k i with
    | plain =>
      have hnr : ¬ isReceiver i := fun hr => by
        have := (hk_receiver i).mpr hr; rw [hki] at this; cases this
      simp only [hnr, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero] at hau
      exact hau
    | active =>
      have hai := (hk_active i).mp hki
      have hnr : ¬ isReceiver i := fun hr => by
        have := (hk_receiver i).mpr hr; rw [hki] at this; cases this
      simp only [hnr, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero] at hau
      rcases hai.1 with ⟨a, b, hcomp, _, hi_eq⟩
      subst hi_eq
      have hne_t : centerVert hL a b ≠ t := by
        intro heq; have hr := congrArg prodRank heq; rw [centerVert_rank, ht_rank] at hr; omega
      exact ⟨stock_at_center P hL hcomp, by simp [g, hne_t], hai.2, hau⟩
    | dormant =>
      have hdi := (hk_dormant i).mp hki
      have hnr : ¬ isReceiver i := fun hr => by
        have := (hk_receiver i).mpr hr; rw [hki] at this; cases this
      simp only [hnr, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero] at hau
      rcases hdi.1 with ⟨a, b, hcomp, _, hi_eq⟩
      subst hi_eq
      have hne_t : centerVert hL a b ≠ t := by
        intro heq; have hr := congrArg prodRank heq; rw [centerVert_rank, ht_rank] at hr; omega
      have ha0 : BipartiteBalance.arrivals G.verts y (centerVert hL a b) = 0 := hdi.2
      have hb0 : BipartiteBalance.usable G.verts y k (centerVert hL a b) = 0 := by rw [← hau, ha0]
      exact ⟨stock_at_center P hL hcomp, by simp [g, hne_t], ha0, hb0⟩
    | receiver =>
      have hri := (hk_receiver i).mp hki
      simp only [hri, decide_true, ite_true] at hau
      have ⟨hnc, hno, hnt⟩ := hrec_props i hri
      exact ⟨stock_zero_of_other P hL hno hnc, by simp [g, hnt], hau⟩
  -- 7. Discounted set `S`: reachable from `E` by nonempty positive non-dormant increasing path
  let S : PVert L → Prop := fun v =>
    ∃ u, k u ≠ .plain ∧ k u ≠ .dormant ∧ IncPosPath G prodRank y k u v
  -- `S ∩ E = ∅`: no increasing path between two sites in `E`!
  have hS_disj_E : ∀ v, k v ≠ .plain → k v ≠ .dormant → ¬ S v := by
    intro v hvp hvd ⟨u, hup, hud, hpath⟩
    rcases hE_in_unret u ⟨hup, hud⟩ with ⟨a₁, b₁, _, _, hnu⟩
    rcases hE_in_unret v ⟨hvp, hvd⟩ with ⟨a₂, b₂, _, _, hnv⟩
    have hlt := hpath.rank_lt
    have ⟨hp1, hp2⟩ := (hpath.toProdUpPath hL hsupp).proj hL
    have ⟨cu1, cu2⟩ := inClosedNbhd_center_coords hL hnu
    have ⟨cv1, cv2⟩ := inClosedNbhd_center_coords hL hnv
    -- By letter persistence in both coordinates (since ranks of v are ≤ 9 < D), a₁ = a₂ and b₁ = b₂!
    have hpers : ∀ {x y : JVert L} {l₁ l₂ : Letter L},
        JUpPath L x y →
        (x = word7 hL l₁ ∨ x = word8 hL l₁ ∨ x = word9 hL l₁) →
        (y = word7 hL l₂ ∨ y = word8 hL l₂ ∨ y = word9 hL l₂) → l₁ = l₂ := by
      intro x y l₁ l₂ hxy hx hy
      have hy_lt : y.rank < DParam L := by
        rcases hy with rfl | rfl | rfl <;> (simp only [word7, word8, word9, JVert.rank]; omega)
      have hsub : ∃ j hj7 hjD w hlen, y = JVert.word j hj7 hjD w hlen ∧ l₁ ∈ w.letters := by
        rcases hx with rfl | rfl | rfl <;>
        · rcases letter_persistence hL hxy rfl hy_lt with ⟨j, hj7, hjD, w, hlen, hyw, hs⟩
          exact ⟨j, hj7, hjD, w, hlen, hyw, hs l₁ (by simp [singleWord])⟩
      rcases hsub with ⟨j, hj7, hjD, w, hlen, hyw, hl1⟩
      rcases hy with rfl | rfl | rfl <;>
      · cases hyw; simp only [singleWord, List.mem_singleton] at hl1; exact hl1
    have ha : a₁ = a₂ := hpers hp1 cu1 cv1
    have hb : b₁ = b₂ := hpers hp2 cu2 cv2
    subst ha; subst hb
    have huv := hE_unique_in_nbhd ⟨hup, hud⟩ ⟨hvp, hvd⟩ hnu hnv
    subst huv
    exact Nat.lt_irrefl _ hlt
  -- Every positive increasing path to t ends in one of the recorded arcs.
  have ht_not_S : ¬ S t := by
    rintro ⟨u,hup,hud,path⟩
    obtain ⟨a,b,_,blocked,nb⟩ := hE_in_unret u ⟨hup,hud⟩
    obtain ⟨s,pos,rank,up⟩ := last_arc hL hsupp path
    have below : prodRank s = 2 * DParam L - 1 := by
      rw [ht_rank] at rank
      unfold d at rank
      omega
    exact blocked ⟨s,entries s pos,final_separation hL nb below up⟩
  -- Define dual weights `z i = BipartiteBalance.scaled (2 ^ prodRank i) (decide (S i))`
  let disc : PVert L → Bool := fun i => @decide (S i) (Classical.propDecidable _)
  let z : PVert L → Nat := fun i => BipartiteBalance.scaled (2 ^ prodRank i) (disc i)
  -- 8. Prove `hedge` by directly instantiating `BipartiteBalance.arc_rate`!
  have hedge : ∀ i j, 0 < y i j → k i ≠ .dormant →
      2 * z j ≤ BipartiteBalance.rate (k i) (z i) := by
    intro i j hypos hki_nd
    have hplain_disc : k i ≠ .plain → disc i = false := by
      intro hnp
      have hns : ¬ S i := hS_disj_E i hnp hki_nd
      simp [disc, hns]
    have hstep : (2 ^ prodRank j = 2 * 2 ^ prodRank i ∧
                  ((disc i = true ∨ k i ≠ .plain) → disc j = true)) ∨
                 2 ^ prodRank i = 2 * 2 ^ prodRank j := by
      rcases prodRank_valid hL i j (hsupp i j hypos) with hup | hdn
      · left
        refine ⟨by rw [hup, Nat.pow_succ, Nat.mul_comm], ?_⟩
        intro hcond
        have hSj : S j := by
          rcases hcond with hdi | hnp
          · have hSi : S i := @of_decide_eq_true (S i) (Classical.propDecidable _) hdi
            rcases hSi with ⟨u, hup', hud', hpu⟩
            exact ⟨u, hup', hud', hpu.append_single hki_nd hypos hup⟩
          · exact ⟨i, hnp, hki_nd, IncPosPath.single hki_nd hypos hup⟩
        simp [disc, hSj]
      · right
        rw [hdn, Nat.pow_succ, Nat.mul_comm]
    exact BipartiteBalance.arc_rate (k i) (2 ^ prodRank i) (2 ^ prodRank j) (disc i) (disc j)
      hki_nd hplain_disc hstep
  -- 9. Invoke `BipartiteBalance.balance_certificate`!
  have hcert : BipartiteBalance.total G.verts (fun i => z i * g i) ≤
               BipartiteBalance.total G.verts (fun i => z i * BipartiteBalance.credit (k i) (stock P hL i)) :=
    BipartiteBalance.balance_certificate G.verts y k (stock P hL) g z hbal hclass hedge
  -- 10. Evaluate LHS = 4 * 2^d
  have hkt_plain : k t = .plain := by
    have h1 : ¬ isActive t := by
      rintro ⟨⟨a, b, _, _, heq⟩, _⟩
      have hr := congrArg prodRank heq; rw [centerVert_rank, ht_rank] at hr; omega
    have h2 : ¬ isDormant t := by
      rintro ⟨⟨a, b, _, _, heq⟩, _⟩
      have hr := congrArg prodRank heq; rw [centerVert_rank, ht_rank] at hr; omega
    have h3 : ¬ isReceiver t := fun hr => (hrec_props t hr).2.2 rfl
    simp [k, h1, h2, h3]
  have hzt : z t = 4 * 2 ^ d := by
    have hd : disc t = false := by simp [disc, ht_not_S]
    simp only [z, hd, BipartiteBalance.scaled, ht_rank, Bool.false_eq_true, ite_false]
  have hlhs : BipartiteBalance.total G.verts (fun i => z i * g i) = 4 * 2 ^ d * K := by
    have hcon : BipartiteBalance.total G.verts (fun i => z i * g i) =
                BipartiteBalance.total G.verts (fun i => if i = t then 4 * 2 ^ d * K else 0) := by
      apply total_congr; intro i _
      by_cases hit : i = t
      · subst hit; simp [g, hzt]
      · simp [g, hit]
    rw [hcon, total_ite_eq G.nodup (G.complete t)]
  -- 11. Bound RHS ≤ 4 * (P0 + 3 * U * (K * B))
  have hrhs : BipartiteBalance.total G.verts (fun i => z i * BipartiteBalance.credit (k i) (stock P hL i)) ≤
              4 * (P + 3 * UParam * (K * BParam L)) := by
    have hz_le4 : ∀ i, z i ≤ 4 * 2 ^ prodRank i := by
      intro i; simp only [z]; cases disc i <;> simp [BipartiteBalance.scaled] <;> omega
    let origTerm : PVert L → Nat := fun i => if i = (p0 L, p0 L) then 4 * P else 0
    let retTerm : PVert L → Nat := fun i =>
      if @decide (∃ a b, Comp L a b ∧ isRetained a b ∧ i = centerVert hL a b) (Classical.propDecidable _)
      then 4 * (3 * UParam) else 0
    have hpoint : ∀ i, z i * BipartiteBalance.credit (k i) (stock P hL i) ≤ origTerm i + retTerm i := by
      intro i
      by_cases ho : i = (p0 L, p0 L)
      · subst ho
        have h1 : z (p0 L, p0 L) ≤ 4 := by
          have := hz_le4 (p0 L, p0 L); simp [prodRank, p0, JVert.rank] at this; exact this
        have h2 : BipartiteBalance.credit (k (p0 L, p0 L)) (stock P hL (p0 L, p0 L)) ≤ P := by
          rw [stock_at_origin]; cases k (p0 L, p0 L) <;> simp [BipartiteBalance.credit]
        have hmul : z (p0 L, p0 L) * BipartiteBalance.credit (k (p0 L, p0 L)) (stock P hL (p0 L, p0 L)) ≤ 4 * P :=
          Nat.mul_le_mul h1 h2
        simp only [origTerm, ite_true]; omega
      · by_cases hc : isCenter hL i
        · rcases hc with ⟨a, b, hcomp, hi_eq⟩
          have hi_cv : i = centerVert hL a b := hi_eq
          subst hi_cv
          by_cases hret : isRetained a b
          · have h1 : z (centerVert hL a b) ≤ 4 * UParam := by
              have hle := hz_le4 (centerVert hL a b)
              have h16 : 2 ^ prodRank (centerVert hL a b) = UParam := by
                rw [centerVert_rank]; rfl
              rw [h16] at hle; exact hle
            have h2 : BipartiteBalance.credit (k (centerVert hL a b)) (stock P hL (centerVert hL a b)) ≤ 3 := by
              rw [stock_at_center P hL hcomp]; cases k (centerVert hL a b) <;> simp [BipartiteBalance.credit]
            have hmul : z (centerVert hL a b) * BipartiteBalance.credit (k (centerVert hL a b)) (stock P hL (centerVert hL a b)) ≤
                4 * (3 * UParam) := by
              calc _ ≤ (4 * UParam) * 3 := Nat.mul_le_mul h1 h2
                _ = 4 * (3 * UParam) := by rw [Nat.mul_assoc, Nat.mul_comm UParam 3]
            have hcond : ∃ a' b', Comp L a' b' ∧ isRetained a' b' ∧ centerVert hL a b = centerVert hL a' b' :=
              ⟨a, b, hcomp, hret, rfl⟩
            have hrt : retTerm (centerVert hL a b) = 4 * (3 * UParam) := by
              simp only [retTerm, hcond, decide_true, ite_true]
            rw [hrt]; omega
          · -- Unretained center: either `.active` or `.dormant`, so `credit = 0`!
            have hunret : isUnretCenter (centerVert hL a b) := ⟨a, b, hcomp, hret, rfl⟩
            have hcred0 : BipartiteBalance.credit (k (centerVert hL a b)) (stock P hL (centerVert hL a b)) = 0 := by
              by_cases ha : 1 ≤ BipartiteBalance.arrivals G.verts y (centerVert hL a b)
              · have hka : k (centerVert hL a b) = .active := (hk_active _).mpr ⟨hunret, ha⟩
                rw [hka]; rfl
              · have hkd : k (centerVert hL a b) = .dormant := (hk_dormant _).mpr ⟨hunret, by omega⟩
                rw [hkd]; rfl
            rw [hcred0, Nat.mul_zero]; exact Nat.zero_le _
        · have hx0 := stock_zero_of_other P hL ho hc
          have hcred0 : BipartiteBalance.credit (k i) (stock P hL i) = 0 := by
            rw [hx0]; cases k i <;> rfl
          rw [hcred0, Nat.mul_zero]; exact Nat.zero_le _
    have hsum_le : BipartiteBalance.total G.verts (fun i => z i * BipartiteBalance.credit (k i) (stock P hL i)) ≤
        BipartiteBalance.total G.verts origTerm + BipartiteBalance.total G.verts retTerm := by
      rw [← total_add_fn]
      exact total_le_total G.verts _ _ (fun i _ => hpoint i)
    have ho_tot : BipartiteBalance.total G.verts origTerm = 4 * P :=
      total_ite_eq G.nodup (G.complete (p0 L, p0 L)) (4 * P)
    have hr_tot : BipartiteBalance.total G.verts retTerm ≤ 4 * (3 * UParam * (K * BParam L)) := by
      rw [total_over_centers hL retTerm (fun p hnc => by
        have hno : ¬ ∃ a b, Comp L a b ∧ isRetained a b ∧ p = centerVert hL a b := by
          rintro ⟨a, b, hcomp, _, rfl⟩; exact hnc ⟨a, b, hcomp, rfl⟩
        simp [retTerm, hno])]
      have hrewrite : BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b => if Comp L a b then retTerm (centerVert hL a b) else 0)) =
          (4 * (3 * UParam)) * BipartiteBalance.total (allLetters L) (fun a =>
            BipartiteBalance.total (allLetters L) (fun b =>
              if Comp L a b ∧ @decide (isRetained a b) (Classical.propDecidable _) then 1 else 0)) := by
        rw [← total_scale_left]
        apply total_congr; intro a _
        rw [← total_scale_left]
        apply total_congr; intro b _
        by_cases hcomp : Comp L a b
        · by_cases hret : isRetained a b
          · have hcond : ∃ a' b', Comp L a' b' ∧ isRetained a' b' ∧ centerVert hL a b = centerVert hL a' b' :=
              ⟨a, b, hcomp, hret, rfl⟩
            simp [retTerm, hcomp, hret, hcond]
          · have hno : ¬ ∃ a' b', Comp L a' b' ∧ isRetained a' b' ∧ centerVert hL a b = centerVert hL a' b' := by
              rintro ⟨a', b', _, hret', heq⟩
              have ⟨ea, eb⟩ := centerVert_inj heq
              subst ea; subst eb; exact hret hret'
            simp [retTerm, hcomp, hret, hno]
        · simp [hcomp]
      rw [hrewrite]
      have hcnt := final_count_le cs
      have hcntK : cs.length * BParam L ≤ K * BParam L := Nat.mul_le_mul_right _ hcs_len
      calc (4 * (3 * UParam)) * _
          ≤ (4 * (3 * UParam)) * (K * BParam L) := Nat.mul_le_mul_left _ (Nat.le_trans hcnt hcntK)
        _ = 4 * (3 * UParam * (K * BParam L)) := Nat.mul_assoc 4 (3 * UParam) (K * BParam L)
    rw [ho_tot] at hsum_le
    rw [Nat.mul_add]
    omega

  rw [hlhs] at hcert
  have hresult := Nat.le_trans hcert hrhs
  rw [Nat.mul_assoc 4 (2 ^ d) K, Nat.mul_comm (2 ^ d) K] at hresult
  have hcancel := Nat.le_of_mul_le_mul_left hresult (by decide : 0 < 4)
  exact hcancel

end
end BipartiteSquare.FinalEntry
