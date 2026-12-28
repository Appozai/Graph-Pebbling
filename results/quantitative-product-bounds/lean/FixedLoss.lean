import FactorPrice
import ProductLoss

/- Fixed-demand extension adapting PlayBalance and ProductLoss. K counts simultaneous target pebbles.
   The three-pebble centers are not multiplied by K. -/
namespace BipartiteSquare.Many
noncomputable section

def Delivers {V : Type} (G : Graph V) (C : Board V) (v : V) (K : Nat) : Prop :=
  ∃ E, Reach G C E ∧ K ≤ E v

variable (K : Nat)
theorem demand_balance {V : Type} [DecidableEq V] {G : Graph V} {X X_end : Board V} {t : V}
    (hr : Reach G X X_end) (ht : K ≤ X_end t) :
    ∃ y : V → V → Nat,
      (∀ u v, 0 < y u v → G.adj u v) ∧
      (∀ i, X_end i + 2 * BipartiteBalance.total G.verts (y i) = X i + BipartiteBalance.arrivals G.verts y i) ∧
      (∀ i, 2 * BipartiteBalance.total G.verts (y i) + (if i = t then K else 0) ≤
            X i + BipartiteBalance.arrivals G.verts y i) := by
  rcases reach_to_arc_counts hr with ⟨y, hsupp, hcons⟩
  refine ⟨y, hsupp, hcons, ?_⟩
  intro i
  have hci := hcons i
  by_cases hit : i = t
  · subst hit; simp only [ite_true]; omega
  · simp only [hit, ite_false]; omega
theorem demand_no_down {V : Type} {G : Graph V} {rank : V → Nat}
    (hrank : ValidRank G rank) {X X_end : Board V} {y : V → V → Nat} {d : Nat}
    (hd : 4 ≤ d)
    (hsupp : ∀ u v, 0 < y u v → G.adj u v)
    (hcons : ∀ i, X_end i + 2 * BipartiteBalance.total G.verts (y i) = X i + BipartiteBalance.arrivals G.verts y i)
    (hX : rankWeight G rank X < K * 2 ^ d + 2 ^ (d - 3))
    (hEnd : K * 2 ^ d ≤ rankWeight G rank X_end) :
    ∀ u v, d - 3 ≤ rank u → rank u = rank v + 1 → y u v = 0 := by
  intro u v hru hdn
  have hdiss := rankWeight_dissipation hrank hsupp hcons
  have hterm : y u v * 2 ^ rank v ≤ downLoss G rank y := by
    have h1 : (if rank u = rank v + 1 then y u v * 2 ^ rank v else 0) ≤
              BipartiteBalance.total G.verts (fun j => if rank u = rank j + 1 then y u j * 2 ^ rank j else 0) :=
      single_le_total (G.complete v) (fun j => if rank u = rank j + 1 then y u j * 2 ^ rank j else 0)
    have h2 : BipartiteBalance.total G.verts (fun j => if rank u = rank j + 1 then y u j * 2 ^ rank j else 0) ≤
              downLoss G rank y :=
      single_le_total (G.complete u) (fun i =>
        BipartiteBalance.total G.verts (fun j => if rank i = rank j + 1 then y i j * 2 ^ rank j else 0))
    have h1' : y u v * 2 ^ rank v ≤
               BipartiteBalance.total G.verts (fun j => if rank u = rank j + 1 then y u j * 2 ^ rank j else 0) := by
      have hite : (if rank u = rank v + 1 then y u v * 2 ^ rank v else 0) = y u v * 2 ^ rank v := by
        simp only [hdn, ite_true]
      rw [← hite]
      exact h1
    exact Nat.le_trans h1' h2
  have hpow : 2 ^ (d - 4) ≤ 2 ^ rank v := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow2 : 2 ^ (d - 3) = 2 * 2 ^ (d - 4) := by
    have heq : d - 3 = (d - 4) + 1 := by omega
    rw [heq, Nat.pow_succ, Nat.mul_comm]
  by_cases hy : y u v = 0
  · exact hy
  · have hge1 : 1 ≤ y u v := by omega
    have hmul : 2 ^ (d - 4) ≤ y u v * 2 ^ rank v := by
      calc 2 ^ (d - 4) = 1 * 2 ^ (d - 4) := (Nat.one_mul _).symm
        _ ≤ y u v * 2 ^ rank v := Nat.mul_le_mul hge1 hpow
    have h3 : 3 * 2 ^ (d - 4) ≤ 3 * downLoss G rank y := Nat.mul_le_mul_left 3 (Nat.le_trans hmul hterm)
    omega

theorem demand_cross {V : Type} {G : Graph V} {rank : V → Nat}
    (hrank : ValidRank G rank) {X X_end : Board V} {y : V → V → Nat} {d : Nat}
    (hd : 4 ≤ d)
    (hsupp : ∀ u v, 0 < y u v → G.adj u v)
    (hcons : ∀ i, X_end i + 2 * BipartiteBalance.total G.verts (y i) = X i + BipartiteBalance.arrivals G.verts y i)
    (hX : rankWeight G rank X < K * 2 ^ d + 2 ^ (d - 3))
    (hEnd : K * 2 ^ d ≤ rankWeight G rank X_end)
    (hXhigh : ∀ v, d - 3 ≤ rank v → X v = 0) :
    crossTotal G rank d y ≤ K * 8 := by
  have hnodn := demand_no_down K hrank hd hsupp hcons hX hEnd
  have hdiss := rankWeight_dissipation hrank hsupp hcons
  -- Restricted weight sum on H = {i : d - 3 ≤ rank i}
  let inH : V → Nat := fun i => if d - 3 ≤ rank i then 2 ^ rank i else 0
  have hrowH : ∀ i,
      X_end i * inH i + BipartiteBalance.total G.verts (fun j => y i j * (2 * inH i)) =
      X i * inH i + BipartiteBalance.total G.verts (fun j => y j i * inH i) := by
    intro i
    have hci := hcons i
    have hmul : (X_end i + 2 * BipartiteBalance.total G.verts (y i)) * inH i =
                (X i + BipartiteBalance.arrivals G.verts y i) * inH i := congrArg (· * inH i) hci
    rw [Nat.add_mul, Nat.add_mul] at hmul
    have hl : 2 * BipartiteBalance.total G.verts (y i) * inH i =
              BipartiteBalance.total G.verts (fun j => y i j * (2 * inH i)) := by
      rw [total_scale_right G.verts (y i) (2 * inH i)]
      rw [Nat.mul_comm 2 (BipartiteBalance.total G.verts (y i)), Nat.mul_assoc]
    have hr' : BipartiteBalance.arrivals G.verts y i * inH i =
               BipartiteBalance.total G.verts (fun j => y j i * inH i) := by
      simp only [BipartiteBalance.arrivals]
      rw [total_scale_right]
    rw [hl, hr'] at hmul
    exact hmul
  have hsumH :
      BipartiteBalance.total G.verts (fun i => X_end i * inH i) +
        BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y i j * (2 * inH i))) =
      BipartiteBalance.total G.verts (fun i => X i * inH i) +
        BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y j i * inH i)) := by
    rw [← total_add_fn, ← total_add_fn]
    exact total_congr G.verts _ _ (fun i _ => hrowH i)
  have hXzero : BipartiteBalance.total G.verts (fun i => X i * inH i) = 0 := by
    apply total_eq_zero_of_all_zero
    intro i _
    simp only [inH]
    by_cases hi : d - 3 ≤ rank i
    · simp only [hi, ite_true, hXhigh i hi, Nat.zero_mul]
    · simp only [hi, ite_false, Nat.mul_zero]
  have hexchH :
      BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y j i * inH i)) =
      BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y i j * inH j)) :=
    (BipartiteBalance.exchange G.verts G.verts (fun i j => y i j * inH j)).symm
  rw [hXzero, Nat.zero_add, hexchH] at hsumH
  -- Compare arc-by-arc: y i j * inH j = y i j * (2 * inH i) + (entering term)
  have harc :
      BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y i j * inH j)) =
      BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y i j * (2 * inH i))) +
        crossTotal G rank d y * 2 ^ (d - 3) := by
    simp only [crossTotal]
    rw [← total_scale_right]
    rw [← total_add_fn]
    apply total_congr
    intro i _
    have hinner :
        (if rank i = d - 4 then BipartiteBalance.total G.verts (fun v => if rank v = d - 3 then y i v else 0) else 0) * 2 ^ (d - 3) =
        BipartiteBalance.total G.verts (fun j => if rank i = d - 4 ∧ rank j = d - 3 then y i j * 2 ^ (d - 3) else 0) := by
      by_cases hi : rank i = d - 4
      · simp only [hi, ite_true, true_and]
        rw [← total_scale_right]
        apply total_congr
        intro j _
        by_cases hj : rank j = d - 3
        · simp only [hj, ite_true]
        · simp only [hj, ite_false, Nat.zero_mul]
      · simp only [hi, ite_false, false_and, Nat.zero_mul]
        exact (total_zero G.verts).symm
    rw [hinner, ← total_add_fn]
    apply total_congr
    intro j _
    by_cases hy : y i j = 0
    · simp [hy]
    · have hadj := hsupp i j (by omega)
      rcases hrank i j hadj with hup | hdn
      · -- Upward move: rank j = rank i + 1
        by_cases hiH : d - 3 ≤ rank i
        · have hjH : d - 3 ≤ rank j := by omega
          have hne : ¬ (rank i = d - 4 ∧ rank j = d - 3) := by omega
          simp only [inH, hiH, hjH, hne, ite_true, ite_false, Nat.add_zero]
          rw [hup, Nat.pow_succ, Nat.mul_comm (2 ^ rank i) 2]
        · by_cases hjH : d - 3 ≤ rank j
          · have hi4 : rank i = d - 4 := by omega
            have hj3 : rank j = d - 3 := by omega
            simp only [inH, hiH, hjH, ite_true, ite_false, Nat.mul_zero, Nat.zero_add]
            rw [hi4, hj3]
            simp only [and_self, ite_true]
          · have hne : ¬ (rank i = d - 4 ∧ rank j = d - 3) := by omega
            simp only [inH, hiH, hjH, hne, ite_false, Nat.mul_zero, Nat.add_zero]
      · -- Downward move: rank i = rank j + 1
        by_cases hiH : d - 3 ≤ rank i
        · exact absurd (hnodn i j hiH hdn) hy
        · have hjH : ¬ (d - 3 ≤ rank j) := by omega
          have hne : ¬ (rank i = d - 4 ∧ rank j = d - 3) := by omega
          simp only [inH, hiH, hjH, hne, ite_false, Nat.mul_zero, Nat.add_zero]
  have hweight_eq :
      BipartiteBalance.total G.verts (fun i => X_end i * inH i) = crossTotal G rank d y * 2 ^ (d - 3) := by
    rw [harc] at hsumH
    omega
  have hle_end : BipartiteBalance.total G.verts (fun i => X_end i * inH i) ≤ rankWeight G rank X_end := by
    apply total_le_total
    intro i _
    simp only [inH]
    by_cases hi : d - 3 ≤ rank i
    · simp only [hi, ite_true, Nat.le_refl]
    · simp only [hi, ite_false, Nat.mul_zero, Nat.zero_le]
  have hlt : crossTotal G rank d y * 2 ^ (d - 3) < K * 2 ^ d + 2 ^ (d - 3) := by omega
  have hord : 2 ^ d = 8 * 2 ^ (d - 3) := by
    have heq : d = (d - 3) + 3 := by omega
    rw [heq, Nat.pow_add, Nat.mul_comm]
    rfl

  rw [hord, ← Nat.mul_assoc] at hlt
  apply Nat.le_of_not_gt
  intro hn
  have hlo := Nat.mul_le_mul_right (2 ^ (d - 3)) (show K * 8 + 1 ≤ crossTotal G rank d y by omega)
  rw [Nat.add_mul, Nat.one_mul] at hlo
  omega

def reserve (L : Nat) := 24 * UParam * (K * BParam L)
def pile (L : Nat) := K * 2 ^ (2 * DParam L) - reserve K L - 1

theorem pile_eq {L : Nat} (hL21 : 2 ^ 21 ≤ L) (hK : 1 ≤ K) :
    pile K L + 24 * UParam * (K * BParam L) + 1 = K * 2 ^ (2 * DParam L) ∧
    3 ≤ pile K L := by
  have h := (L_ge_2pow21_bounds hL21).2.2.2.2
  have hb := Nat.mul_le_mul_left K (show 24 * UParam * BParam L + 4 ≤ 2 ^ (2 * DParam L) by omega)
  rw [Nat.mul_add, Nat.mul_left_comm K (24 * UParam)] at hb
  unfold pile reserve
  omega

def stock {L : Nat} (hL : 4 ≤ L) : Board (PVert L) := fun p =>
  if p = (p0 L, p0 L) then pile K L
  else if @decide (isCenter hL p) (Classical.propDecidable _) then 3
  else 0

theorem stock_at_origin {L : Nat} (hL : 4 ≤ L) : stock K hL (p0 L, p0 L) = pile K L := by
  simp [stock]

theorem stock_at_center {L : Nat} (hL : 4 ≤ L) {a b : Letter L} (hcomp : Comp L a b) :
    stock K hL (centerVert hL a b) = 3 := by
  have hne : centerVert hL a b ≠ (p0 L, p0 L) := by
    intro h; have h1 := (Prod.mk.inj h).1; cases h1
  have hc : isCenter hL (centerVert hL a b) := ⟨a, b, hcomp, rfl⟩
  simp [stock, hne, hc]

theorem stock_zero_of_other {L : Nat} (hL : 4 ≤ L) {p : PVert L}
    (h1 : p ≠ (p0 L, p0 L)) (h2 : ¬ isCenter hL p) : stock K hL p = 0 := by
  simp [stock, h1, h2]

/-- Support property: every occupied vertex of `X0` holds `3` or `P0 > 2` pebbles (no 1 or 2). -/
theorem stock_support_no_one_two {L : Nat} (hL21 : 2 ^ 21 ≤ L) (hK : 1 ≤ K) (p : PVert L) :
    let hL := (L_ge_2pow21_bounds hL21).1
    stock K hL p = 0 ∨ stock K hL p = 3 ∨ 3 ≤ stock K hL p := by
  have hb := L_ge_2pow21_bounds hL21
  have hP0 : 3 ≤ pile K L := (pile_eq K hL21 hK).2
  dsimp only
  unfold stock
  split
  · right; right; exact hP0
  · split
    · right; left; rfl
    · left; rfl
theorem stock_mass {L : Nat} (hL21 : 2 ^ 21 ≤ L) :
    let hL := (L_ge_2pow21_bounds hL21).1
    mass (Cart (JGraph L hL) (JGraph L hL)) (stock K hL) =
      pile K L + 3 * (L * BParam L) := by
  have hb := L_ge_2pow21_bounds hL21
  have hL := hb.1
  let G := Cart (JGraph L hL) (JGraph L hL)
  let origFn : PVert L → Nat := fun p => if p = (p0 L, p0 L) then pile K L else 0
  let centFn : PVert L → Nat := fun p => if @decide (isCenter hL p) (Classical.propDecidable _) then 3 else 0
  have hsplit : ∀ p, stock K hL p = origFn p + centFn p := by
    intro p
    simp only [stock, origFn, centFn]
    by_cases ho : p = (p0 L, p0 L)
    · subst ho
      have hnc := p0_not_center hL
      simp [hnc]
    · simp [ho]
  have hmass1 : mass G (stock K hL) = pile K L + 3 * (L * BParam L) := by
    unfold mass
    rw [total_congr G.verts (stock K hL) (fun p => origFn p + centFn p) (fun p _ => hsplit p)]
    rw [total_add_fn]
    have ho_sum : BipartiteBalance.total G.verts origFn = pile K L :=
      total_ite_eq G.nodup (G.complete (p0 L, p0 L)) (pile K L)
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
theorem stock_rankWeight_lt {L : Nat} (hL21 : 2 ^ 21 ≤ L) (hK : 1 ≤ K) :
    let hL := (L_ge_2pow21_bounds hL21).1
    rankWeight (Cart (JGraph L hL) (JGraph L hL)) prodRank (stock K hL) <
      K * 2 ^ (2 * DParam L) + 2 ^ (2 * DParam L - 3) := by
  have hb := L_ge_2pow21_bounds hL21
  have hL := hb.1
  let G := Cart (JGraph L hL) (JGraph L hL)
  let origW : PVert L → Nat := fun p => if p = (p0 L, p0 L) then pile K L else 0
  let centW : PVert L → Nat := fun p =>
    if @decide (isCenter hL p) (Classical.propDecidable _) then 3 * UParam else 0
  have hsplit : ∀ p, stock K hL p * 2 ^ prodRank p = origW p + centW p := by
    intro p
    simp only [stock, origW, centW]
    by_cases ho : p = (p0 L, p0 L)
    · subst ho
      have hnc := p0_not_center hL
      have hr0 : prodRank (p0 L, p0 L) = 0 := rfl
      simp [hnc, hr0]
    · simp only [ho, ite_false, Nat.zero_add]
      by_cases hc : isCenter hL p
      · rcases hc with ⟨a, b, hcomp, rfl⟩
        have hr16 : 2 ^ prodRank (word8 hL a, word8 hL b) = UParam := by
          have h16 : prodRank (word8 hL a, word8 hL b) = 16 := rfl
          rw [h16]; rfl
        have hisc : isCenter hL (word8 hL a, word8 hL b) := ⟨a, b, hcomp, rfl⟩
        simp [hisc, hr16]
      · simp [hc]
  have hPhi : rankWeight G prodRank (stock K hL) = pile K L + 3 * (L * BParam L) * UParam := by
    unfold rankWeight
    rw [total_congr G.verts _ (fun p => origW p + centW p) (fun p _ => hsplit p), total_add_fn]
    have ho_sum : BipartiteBalance.total G.verts origW = pile K L :=
      total_ite_eq G.nodup (G.complete (p0 L, p0 L)) (pile K L)
    have hc_sum : BipartiteBalance.total G.verts centW = 3 * (L * BParam L) * UParam := by
      rw [total_over_centers hL centW (fun p hnc => by simp [centW, hnc])]
      have h3u : BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b => if Comp L a b then centW (centerVert hL a b) else 0)) =
          BipartiteBalance.total (allLetters L) (fun a =>
            BipartiteBalance.total (allLetters L) (fun b => (3 * UParam) * (if Comp L a b then 1 else 0))) := by
        apply total_congr; intro a _; apply total_congr; intro b _
        by_cases hc : Comp L a b
        · have hisc : isCenter hL (centerVert hL a b) := ⟨a, b, hc, rfl⟩
          simp [centW, hc, hisc]
        · simp [hc]
      rw [h3u]
      have hscale : BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b => (3 * UParam) * (if Comp L a b then 1 else 0))) =
          (3 * UParam) * BipartiteBalance.total (allLetters L) (fun a =>
            BipartiteBalance.total (allLetters L) (fun b => if Comp L a b then 1 else 0)) := by
        rw [← total_scale_left]
        apply total_congr; intro a _
        exact total_scale_left _ (3 * UParam) _
      rw [hscale, total_comp_pairs L]
      calc (3 * UParam) * (L * BParam L)
          = 3 * (UParam * (L * BParam L)) := Nat.mul_assoc _ _ _
        _ = 3 * ((L * BParam L) * UParam) := by rw [Nat.mul_comm UParam _]
        _ = 3 * (L * BParam L) * UParam := (Nat.mul_assoc _ _ _).symm
    rw [ho_sum, hc_sum]
  dsimp only
  rw [hPhi]

  have hbig := (pile_eq K hL21 hK).1
  have h3 := hb.2.2.2.1
  omega

set_option maxHeartbeats 3000000 in
theorem stock_not_solves {L : Nat} (hL21 : 2 ^ 21 ≤ L) (hK : 1 ≤ K) :
    let hL := (L_ge_2pow21_bounds hL21).1
    ¬ Delivers (Cart (JGraph L hL) (JGraph L hL)) (stock K hL) (pD L, pD L) K := by
  have hb := L_ge_2pow21_bounds hL21
  have hL := hb.1
  have hD := DParam_ge hL
  have hh := hParam_ge hL
  let G := Cart (JGraph L hL) (JGraph L hL)
  let t : PVert L := (pD L, pD L)
  let d : Nat := 2 * DParam L
  let g : PVert L → Nat := fun i => if i = t then K else 0
  dsimp only
  rintro ⟨X_end, hreach, ht⟩
  -- 1. Extract exact edge-supported arc counts `y` and `hbalance`
  rcases demand_balance K hreach ht with ⟨y, hsupp, hcons, hbal⟩
  -- 2. Weight bounds and at most 8K crossings
  have hPhiX : rankWeight G prodRank (stock K hL) < K * 2 ^ d + 2 ^ (d - 3) := stock_rankWeight_lt K hL21 hK
  have ht_rank : prodRank t = d := by
    change DParam L + DParam L = 2 * DParam L; omega
  have hEnd : K * 2 ^ d ≤ rankWeight G prodRank X_end := by
    have h1 : X_end t * 2 ^ prodRank t ≤ rankWeight G prodRank X_end :=
      single_le_total (G.complete t) (fun v => X_end v * 2 ^ prodRank v)
    rw [ht_rank] at h1
    have h2 : K * 2 ^ d ≤ X_end t * 2 ^ d := Nat.mul_le_mul_right _ ht
    omega
  have hXhigh : ∀ v, d - 3 ≤ prodRank v → stock K hL v = 0 := by
    intro v hrv
    apply stock_zero_of_other K hL
    · intro ho; subst ho; simp [prodRank, p0, JVert.rank] at hrv; omega
    · rintro ⟨a, b, _, rfl⟩; simp [prodRank, word8, JVert.rank] at hrv; omega
  have hcross8 : crossTotal G prodRank d y ≤ K * 8 :=
    demand_cross K (prodRank_valid hL) (by omega) hsupp hcons hPhiX hEnd hXhigh
  let cs := crossingSources G prodRank d y
  have hcs_len : cs.length ≤ K * 8 :=
    Nat.le_trans (crossingSources_length_le_crossTotal G prodRank d y) hcross8
  -- 3. Retained vs unretained complementary centers
  let isRetained : Letter L → Letter L → Prop := fun a b => ∃ s ∈ cs, matchesCrossing s a b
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
    have hXc : stock K hL (centerVert hL a b) = 3 := stock_at_center K hL hcomp
    have hne_t : centerVert hL a b ≠ (pD L, pD L) := by
      intro heq; have hr := congrArg prodRank heq
      rw [centerVert_rank, ht_rank] at hr; omega
    change 2 * BipartiteBalance.total G.verts (y (centerVert hL a b)) +
           (if centerVert hL a b = (pD L, pD L) then K else 0) ≤
           stock K hL (centerVert hL a b) + BipartiteBalance.arrivals G.verts y (centerVert hL a b) at hb_c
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
  have hclass : ∀ i, BipartiteBalance.Local (k i) (stock K hL i) (g i)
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
      exact ⟨stock_at_center K hL hcomp, by simp [g, hne_t], hai.2, hau⟩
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
      exact ⟨stock_at_center K hL hcomp, by simp [g, hne_t], ha0, hb0⟩
    | receiver =>
      have hri := (hk_receiver i).mp hki
      simp only [hri, decide_true, ite_true] at hau
      have ⟨hnc, hno, hnt⟩ := hrec_props i hri
      exact ⟨stock_zero_of_other K hL hno hnc, by simp [g, hnt], hau⟩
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
  -- `t ∉ S` (by crossing cut + separation!)
  have ht_not_S : ¬ S t := by
    rintro ⟨u, hup, hud, hpath⟩
    rcases hE_in_unret u ⟨hup, hud⟩ with ⟨a, b, _, hnret, hnu⟩
    have hru := inClosedNbhd_rank_bounds hL hnu
    have hru_le : prodRank u ≤ d - 4 := by omega
    have hrt_ge : (d - 4) + 1 ≤ prodRank t := by rw [ht_rank]; omega
    rcases hpath.crossing_cut hL hsupp hru_le hrt_ge with ⟨s, s', hs, hs', hys, hpus⟩
    have hs_mem : s ∈ cs :=
      mem_crossingSources_of_arc G prodRank d y hs (by omega) hys
    have hmatch : matchesCrossing s a b := separation_of_prodUpPath hL hnu hs hpus
    exact hnret ⟨s, hs_mem, hmatch⟩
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
               BipartiteBalance.total G.verts (fun i => z i * BipartiteBalance.credit (k i) (stock K hL i)) :=
    BipartiteBalance.balance_certificate G.verts y k (stock K hL) g z hbal hclass hedge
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
  -- 11. Bound RHS ≤ 4 * (P0 + 3 * U * (K * 8 * B))
  have hrhs : BipartiteBalance.total G.verts (fun i => z i * BipartiteBalance.credit (k i) (stock K hL i)) ≤
              4 * (pile K L + 3 * UParam * (K * 8 * BParam L)) := by
    have hz_le4 : ∀ i, z i ≤ 4 * 2 ^ prodRank i := by
      intro i; simp only [z]; cases disc i <;> simp [BipartiteBalance.scaled] <;> omega
    let origTerm : PVert L → Nat := fun i => if i = (p0 L, p0 L) then 4 * pile K L else 0
    let retTerm : PVert L → Nat := fun i =>
      if @decide (∃ a b, Comp L a b ∧ isRetained a b ∧ i = centerVert hL a b) (Classical.propDecidable _)
      then 4 * (3 * UParam) else 0
    have hpoint : ∀ i, z i * BipartiteBalance.credit (k i) (stock K hL i) ≤ origTerm i + retTerm i := by
      intro i
      by_cases ho : i = (p0 L, p0 L)
      · subst ho
        have h1 : z (p0 L, p0 L) ≤ 4 := by
          have := hz_le4 (p0 L, p0 L); simp [prodRank, p0, JVert.rank] at this; exact this
        have h2 : BipartiteBalance.credit (k (p0 L, p0 L)) (stock K hL (p0 L, p0 L)) ≤ pile K L := by
          rw [stock_at_origin]; cases k (p0 L, p0 L) <;> simp [BipartiteBalance.credit]
        have hmul : z (p0 L, p0 L) * BipartiteBalance.credit (k (p0 L, p0 L)) (stock K hL (p0 L, p0 L)) ≤ 4 * pile K L :=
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
            have h2 : BipartiteBalance.credit (k (centerVert hL a b)) (stock K hL (centerVert hL a b)) ≤ 3 := by
              rw [stock_at_center K hL hcomp]; cases k (centerVert hL a b) <;> simp [BipartiteBalance.credit]
            have hmul : z (centerVert hL a b) * BipartiteBalance.credit (k (centerVert hL a b)) (stock K hL (centerVert hL a b)) ≤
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
            have hcred0 : BipartiteBalance.credit (k (centerVert hL a b)) (stock K hL (centerVert hL a b)) = 0 := by
              by_cases ha : 1 ≤ BipartiteBalance.arrivals G.verts y (centerVert hL a b)
              · have hka : k (centerVert hL a b) = .active := (hk_active _).mpr ⟨hunret, ha⟩
                rw [hka]; rfl
              · have hkd : k (centerVert hL a b) = .dormant := (hk_dormant _).mpr ⟨hunret, by omega⟩
                rw [hkd]; rfl
            rw [hcred0, Nat.mul_zero]; exact Nat.zero_le _
        · have hx0 := stock_zero_of_other K hL ho hc
          have hcred0 : BipartiteBalance.credit (k i) (stock K hL i) = 0 := by
            rw [hx0]; cases k i <;> rfl
          rw [hcred0, Nat.mul_zero]; exact Nat.zero_le _
    have hsum_le : BipartiteBalance.total G.verts (fun i => z i * BipartiteBalance.credit (k i) (stock K hL i)) ≤
        BipartiteBalance.total G.verts origTerm + BipartiteBalance.total G.verts retTerm := by
      rw [← total_add_fn]
      exact total_le_total G.verts _ _ (fun i _ => hpoint i)
    have ho_tot : BipartiteBalance.total G.verts origTerm = 4 * pile K L :=
      total_ite_eq G.nodup (G.complete (p0 L, p0 L)) (4 * pile K L)
    have hr_tot : BipartiteBalance.total G.verts retTerm ≤ 4 * (3 * UParam * (K * 8 * BParam L)) := by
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
      have hcnt := retained_count_le cs
      have hcnt8 : cs.length * BParam L ≤ K * 8 * BParam L := Nat.mul_le_mul_right _ hcs_len
      calc (4 * (3 * UParam)) * _
          ≤ (4 * (3 * UParam)) * (K * 8 * BParam L) := Nat.mul_le_mul_left _ (Nat.le_trans hcnt hcnt8)
        _ = 4 * (3 * UParam * (K * 8 * BParam L)) := Nat.mul_assoc 4 (3 * UParam) (K * 8 * BParam L)
    rw [ho_tot] at hsum_le
    rw [Nat.mul_add]
    omega

  rw [hlhs] at hcert
  have hresult := Nat.le_trans hcert hrhs
  rw [Nat.mul_assoc 4 (2 ^ d) K, Nat.mul_comm (2 ^ d) K] at hresult
  have hcancel := Nat.le_of_mul_le_mul_left hresult (by decide : 0 < 4)
  have hgroup : 3 * UParam * (K * 8 * BParam L) = 24 * UParam * (K * BParam L) := by
    rw [Nat.mul_comm K 8, Nat.mul_assoc 8 K, ← Nat.mul_assoc (3 * UParam) 8]
    rw [Nat.mul_right_comm 3 UParam 8]
  rw [hgroup] at hcancel
  have hstock := (pile_eq K hL21 hK).1
  unfold d at hcancel
  omega

end
end BipartiteSquare.Many
#print axioms BipartiteSquare.Many.stock_not_solves
