import PaperD_LambdaFamily
import ZeroLift
open GraphPebbling.Core GraphPebbling.PaperD
namespace Receiver
set_option maxHeartbeats 6000000
set_option maxRecDepth 3000
private theorem total_le_on {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g :=
  total_le_total h

private theorem total_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    total (l.map g) f = total l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, total_cons, ih]

private theorem total_finRange_add (a b : Nat) (f : Fin (a + b) → Nat) :
    total (List.finRange (a + b)) f =
    total (List.finRange a) (fun x => f ⟨x.val, by omega⟩) +
    total (List.finRange b) (fun x => f ⟨a + x.val, by omega⟩) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hL : total (List.finRange ((a + b) + 1)) f =
        total (List.finRange (a + b)) (fun x => f x.castSucc) + f (Fin.last (a + b)) := by
      rw [List.finRange_succ_last, total_append, total_map, total_cons, total_nil, Nat.add_zero]
    have hR : total (List.finRange (b + 1)) (fun x => f ⟨a + x.val, by omega⟩) =
        total (List.finRange b) (fun x => f ⟨a + x.val, by omega⟩) + f ⟨a + b, by omega⟩ := by
      rw [List.finRange_succ_last, total_append, total_map, total_cons, total_nil]
      simp only [Nat.add_zero]
      congr 1
    change total (List.finRange ((a + b) + 1)) f = _
    rw [hL, ih (fun x => f x.castSucc), hR]
    have h1 : total (List.finRange a) (fun x : Fin a => f (⟨x.val, by omega⟩ : Fin (a + b)).castSucc) =
        total (List.finRange a) (fun x : Fin a => f ⟨x.val, by omega⟩) :=
      total_congr (fun _ _ => rfl)
    have h2 : total (List.finRange b) (fun x : Fin b => f (⟨a + x.val, by omega⟩ : Fin (a + b)).castSucc) =
        total (List.finRange b) (fun x : Fin b => f ⟨a + x.val, by omega⟩) :=
      total_congr (fun _ _ => rfl)
    have h3 : f (Fin.last (a + b)) = f ⟨a + b, by omega⟩ := rfl
    rw [h1, h2, h3]; omega

private theorem total_finRange_split {n : Nat} (a b : Nat) (h : n = a + b) (f : Fin n → Nat) :
    total (List.finRange n) f =
    total (List.finRange a) (fun x => f ⟨x.val, by omega⟩) +
    total (List.finRange b) (fun x => f ⟨a + x.val, by omega⟩) := by
  subst h
  exact total_finRange_add a b f

private theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x y, f x = f y → x = y) (hn : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact .nil
  | cons a t ih =>
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hn.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    exact hn.1 (hinj b a hfb ▸ hb)

private theorem total_const_list {α : Type} (l : List α) (c : Nat) :
    total l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [total]
  | cons a t ih =>
    simp only [total_cons, List.length_cons, ih, Nat.succ_mul]; omega


/-- One receiver estimate for every number l of singleton groups.
There is no complementary mass equation and no upper bound on q. -/
theorem budget (D : Nat) (s : Fin (D - 3) → Nat)
    (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (hstar : StarWidthCond D s)
    (l q : Nat) (hq : 3*2^(D-3)+l ≤ q)
    (A : Board (LambdaVert D s (2^(D-3)) l))
    (hAv0 : A .v0 = 0)
    (budgetA : 2 + sumUp D s + 4*2^(D-3) + l ≤ mass (LambdaTTF D s (2^(D-3)) l) A + q) :
    ZeroLift.Wins (LambdaTTF D s (2^(D-3)) l) .v0 A (lambdaBqS q (fun _ => false)) := by
  let m := 2^(D-3)
  let G := LambdaTTF D s m l
  let Bq := lambdaBqS (D := D) (s := s) (r3 := m) (r1 := l) q (fun _ => false)
  change 2+sumUp D s+4*m+l ≤ mass G A + q at budgetA
  by_cases hAsol : Solves G A .v0
  · exact ⟨Bq, .refl Bq, delivers_mono G (fun v => by unfold addBoard; omega) hAsol⟩
  rcases lemma_2_1_delivery hD hs A hAsol (D - 3) (Nat.le_refl _) with ⟨hN_pos, hN_le, hp_lt, A_top, hAt_supp, hAt_tot, hAt_del⟩
  let N := upperReq A (D - 3) (Nat.le_refl _)
  have htele := lemma_2_1_telescoping hstar A hp_lt
  have hp2_lt : midPairs A < N := by
    by_cases h : midPairs A < N; exact h
    have hfail := lambda_win_of_bottom_activate hD hs A hAsol [] .nil (by omega)
    simp [total] at hfail
  let N' := N - midPairs A
  have hN'_pos : 1 ≤ N' := by omega
  have hN'_le : N' ≤ m := by omega
  let evenBefore : Fin m → Fin 3 → Nat := fun k t =>
    (if 0 < t.val ∧ A (.bot3 k ⟨0, by decide⟩) % 2 = 0 then 1 else 0) +
    (if 1 < t.val ∧ A (.bot3 k ⟨1, by decide⟩) % 2 = 0 then 1 else 0)
  let rOf : Fin (m + l) → Nat := fun i => 2 - A (.mid i) % 2
  let S : LambdaVert D s m l → Bool := fun v =>
    match v with
    | .bot3 k t =>
      if A (.bot3 k t) % 2 = 1 then true
      else decide (k.val < N' ∧ evenBefore k t < rOf ⟨k.val, by omega⟩ - grpOdds A ⟨k.val, by omega⟩)
    | .bot1 i => decide (A (.bot1 i) % 2 = 1)
    | _ => false
  have hS_grp_size : ∀ i : Fin (m + l),
      total (groupVerts i) (fun v => if S v then 1 else 0) =
      grpOdds A i + (if i.val < N' then rOf i - grpOdds A i else 0) := by
    intro i
    by_cases him : i.val < m
    · let k : Fin m := ⟨i.val, him⟩
      have hgrp_eq : groupVerts (D := D) (s := s) (r3 := m) (r1 := l) i =
          [.bot3 k 0, .bot3 k 1, .bot3 k 2] := by
        unfold groupVerts; simp only [him, ↓reduceDIte]
        have h3 : List.finRange 3 = [0, 1, 2] := rfl
        rw [h3]; rfl
      rw [hgrp_eq]; unfold grpOdds; rw [hgrp_eq]
      simp only [total_cons, total_nil, Nat.add_zero]
      have h0 : A (.bot3 k 0) % 2 = 0 ∨ A (.bot3 k 0) % 2 = 1 := by omega
      have h1 : A (.bot3 k 1) % 2 = 0 ∨ A (.bot3 k 1) % 2 = 1 := by omega
      have h2 : A (.bot3 k 2) % 2 = 0 ∨ A (.bot3 k 2) % 2 = 1 := by omega
      have hr : rOf i = 1 ∨ rOf i = 2 := by dsimp only [rOf]; omega
      by_cases hk : i.val < N'
      · have hkeq : (⟨k.val, by omega⟩ : Fin (m + l)) = i := Fin.ext rfl
        have hr_eq : rOf ⟨k.val, by omega⟩ = rOf i := congrArg rOf hkeq
        have hg_eq : grpOdds A ⟨k.val, by omega⟩ = grpOdds A i := congrArg (grpOdds A) hkeq
        have hkk : k.val < N' := hk
        simp only [S, evenBefore, hr_eq, hg_eq, hkk, hk]
        rcases h0 with p0 | p0 <;> rcases h1 with p1 | p1 <;> rcases h2 with p2 | p2 <;> rcases hr with pr | pr <;>
          simp [p0, p1, p2, pr, grpOdds, hgrp_eq, total_cons, total_nil]
      · have hkk : ¬ k.val < N' := hk
        simp only [S, hkk, hk]
        rcases h0 with p0 | p0 <;> rcases h1 with p1 | p1 <;> rcases h2 with p2 | p2 <;>
          simp [p0, p1, p2]
    · have hk : ¬ (i.val < N') := by omega
      simp only [hk, ↓reduceIte, Nat.add_zero]
      dsimp only [m] at *
      unfold grpOdds groupVerts; simp only [him, ↓reduceDIte, total_cons, total_nil, Nat.add_zero]
      dsimp only [S]
      by_cases h : A (.bot1 ⟨i.val - 2 ^ (D - 3), by omega⟩) % 2 = 1 <;> simp [h] <;> omega
  have hS_le_4m : botSetSize S ≤ (3 * m + l) := by
    unfold botSetSize
    have hlen_all : total (List.finRange (m + l)) (fun i => (groupVerts (D := D) (s := s) (r3 := m) (r1 := l) i).length) = (3 * m + l) := by
      have h1 := total_bot_eq_sum_groups (D := D) (s := s) (r3 := m) (r1 := l) (fun _ => 1)
      have h2 : total (List.finRange (m + l)) (fun i => total (groupVerts (D := D) (s := s) (r3 := m) (r1 := l) i) (fun _ => 1)) =
          total (List.finRange (m + l)) (fun i => (groupVerts (D := D) (s := s) (r3 := m) (r1 := l) i).length) :=
        total_congr (fun i _ => by rw [total_const_list]; omega)
      rw [h2] at h1; simp only [total_const_list, List.length_finRange] at h1; omega
    have hle := total_le_on (List.finRange (m + l))
      (fun i => total (groupVerts i) (fun v => if S v then 1 else 0))
      (fun i => (groupVerts i).length) (fun i _ => by
        have h := total_le_on (groupVerts i) (fun v => if S v then 1 else 0) (fun _ => 1) (fun _ _ => by split <;> omega)
        rw [total_const_list] at h; omega)
    omega
  rcases zeroLoss_push_from_vx (D := D) (s := s) (r3 := m) (r1 := l) hD q S (by omega) with ⟨B', hzr, hvx', hbot', hup'⟩
  refine ⟨B', hzr, ?_⟩
  let C : Board (LambdaVert D s m l) := addBoard A (halfFloor B')
  apply Classical.byContradiction; intro hC_avoid
  have hC_eq_A_up : ∀ v, lambdaLayer v ≤ D - 2 → C v = A v := fun v hv => by
    unfold C addBoard halfFloor; rw [hup' v hv]; omega
  have hC_upPairs : ∀ j, upPairs C j = upPairs A j := fun j =>
    total_congr (fun k _ => by rw [hC_eq_A_up (.up j k) (by simp [lambdaLayer]; omega)])
  have hC_upMass : ∀ j, upMass C j = upMass A j := fun j =>
    total_congr (fun k _ => by rw [hC_eq_A_up (.up j k) (by simp [lambdaLayer]; omega)])
  have hC_req : ∀ (t : Nat) (ht : t ≤ D - 3), upperReq C t ht = upperReq A t ht := by
    intro t; induction t with
    | zero => intro _; rfl
    | succ k ih => intro hk; simp only [upperReq, ih (by omega), hC_upPairs, hC_upMass]
  have hC_midPairs : midPairs C = midPairs A :=
    total_congr (fun i _ => by rw [hC_eq_A_up (.mid i) (by simp [lambdaLayer])])
  let I : List (Fin (m + l)) := (List.finRange N').map (fun x : Fin N' => ⟨x.val, by omega⟩)
  have hI_nd : I.Nodup := nodup_map_inj (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; exact this)) (List.nodup_finRange N')
  have hI_len : I.length = N' := by simp [I]
  have hC_fail := lambda_win_of_bottom_activate hD hs C hC_avoid I hI_nd (by rw [hC_req, hC_midPairs, hI_len]; omega)
  have hC_bot_eq : ∀ i : Fin (m + l), ∀ v ∈ groupVerts i, C v = A v + (if S v then 1 else 0) := fun i v hv => by
    unfold C addBoard halfFloor; rw [hbot' i v hv]; split <;> omega
  have hC_grpPairs : ∀ i : Fin (m + l), grpPairs C i = grpPairs A i + grpOdds A i := fun i => by
    unfold grpPairs grpOdds; rw [← total_add]
    apply total_congr; intro v hv
    rw [hC_bot_eq i v hv]
    have hS_odd : A v % 2 = 1 → S v = true := fun hodd => by
      unfold groupVerts at hv; split at hv
      · rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; simp [S, hodd]
      · simp only [List.mem_singleton] at hv; subst hv; simp [S, hodd]
    by_cases hodd : A v % 2 = 1
    · simp only [hS_odd hodd, ↓reduceIte]; omega
    · have hev : A v % 2 = 0 := by omega
      cases hSv : S v
      · simp; omega
      · simp; omega
  have hC_I_zero_def : ∀ i ∈ I,
      (2 - C (.mid i) % 2) + ((2 - C (.mid i) % 2) - grpPairs C i - grpOdds C i) = rOf i := by
    intro i hi
    rcases List.mem_map.mp hi with ⟨x, _, rfl⟩
    have hmid : C (.mid ⟨x.val, by omega⟩) = A (.mid ⟨x.val, by omega⟩) :=
      hC_eq_A_up (.mid ⟨x.val, by omega⟩) (by simp [lambdaLayer])
    rw [hmid]
    have hC_sum : 2 * grpPairs C ⟨x.val, by omega⟩ + grpOdds C ⟨x.val, by omega⟩ =
        2 * grpPairs A ⟨x.val, by omega⟩ + grpOdds A ⟨x.val, by omega⟩ +
        total (groupVerts ⟨x.val, by omega⟩) (fun v => if S v then 1 else 0) := by
      unfold grpPairs grpOdds
      rw [← total_scale_left, ← total_add, ← total_scale_left, ← total_add, ← total_add]
      apply total_congr; intro v hv; rw [hC_bot_eq _ v hv]; omega
    have hSz := hS_grp_size ⟨x.val, by omega⟩
    simp only [x.isLt, ↓reduceIte] at hSz
    have hCp := hC_grpPairs ⟨x.val, by omega⟩
    dsimp only [rOf] at *; omega
  have hC_rhs : total I (fun i => (2 - C (.mid i) % 2) + ((2 - C (.mid i) % 2) - grpPairs C i - grpOdds C i)) =
      total I rOf := total_congr hC_I_zero_def
  rw [hC_rhs] at hC_fail
  have hC_vx : C .vx = A .vx + (q - botSetSize S) := by
    unfold C addBoard halfFloor; rw [hvx']; omega
  have hC_pool : botPool C = (A .vx + (q - botSetSize S)) / 2 +
      total (List.finRange (m + l)) (grpPairs A) + total (List.finRange (m + l)) (grpOdds A) := by
    unfold botPool; rw [hC_vx, total_congr (fun i _ => hC_grpPairs i), total_add]; omega
  let o2 := total (List.finRange (m + l)) (fun i => A (.mid i) % 2)
  let o3 := total (List.finRange (m + l)) (grpOdds A)
  let P3 := total (List.finRange (m + l)) (grpPairs A)
  have hS_total : botSetSize S = o3 + total I (fun i => rOf i - grpOdds A i) := by
    unfold botSetSize o3
    rw [total_congr (fun i _ => hS_grp_size i), total_add]
    congr 1
    rw [total_finRange_split N' (m + l - N') (by omega : m + l = N' + (m + l - N'))]
    have h1 : total (List.finRange N') (fun x : Fin N' =>
        if (⟨x.val, by omega⟩ : Fin (m + l)).val < N' then rOf ⟨x.val, by omega⟩ - grpOdds A ⟨x.val, by omega⟩ else 0) =
        total I (fun i => rOf i - grpOdds A i) := by
      simp only [I, total_map]; exact total_congr (fun x _ => by simp [x.isLt])
    have h2 : total (List.finRange (m + l - N')) (fun x : Fin (m + l - N') =>
        if (⟨N' + x.val, by omega⟩ : Fin (m + l)).val < N' then rOf ⟨N' + x.val, by omega⟩ - grpOdds A ⟨N' + x.val, by omega⟩ else 0) = 0 :=
      total_zero_of_all_zero (fun x _ => by simp [show ¬ (N' + x.val < N') by omega])
    omega
  have hA_mass : mass G A = total (List.finRange (D - 3)) (upMass A) + 2 * midPairs A + o2 + 2 * P3 + o3 + A .vx := by
    change total (LambdaTTF D s m l).verts A = _
    rw [lambda_total_eq, hAv0, Nat.zero_add]
    have hmid_eq : total (List.finRange (m + l)) (fun i => A (.mid i)) = 2 * midPairs A + o2 := by
      unfold midPairs o2; rw [← total_scale_left, ← total_add]; exact total_congr (fun _ _ => by omega)
    have hbot_eq := total_bot_eq_sum_groups A
    have hgrp_eq : total (List.finRange (m + l)) (fun i => total (groupVerts i) A) = 2 * P3 + o3 := by
      unfold P3 o3; rw [← total_scale_left, ← total_add]
      apply total_congr; intro i _; unfold grpPairs grpOdds
      rw [← total_scale_left, ← total_add]; exact total_congr (fun _ _ => by omega)
    unfold upMass; dsimp only [m] at hmid_eq hbot_eq hgrp_eq ⊢; omega
  have hkey_I : o2 + 2 * total I rOf + total I (fun i => rOf i - grpOdds A i) ≤ (m + l) + 5 * N' := by
    have ho2_split : o2 =
        total (List.finRange N') (fun x : Fin N' => A (.mid ⟨x.val, by omega⟩) % 2) +
        total (List.finRange (m + l - N')) (fun x : Fin (m + l - N') => A (.mid ⟨N' + x.val, by omega⟩) % 2) :=
      total_finRange_split N' (m + l - N') (by omega : m + l = N' + (m + l - N')) (fun i : Fin (m + l) => A (.mid i) % 2)
    have hhead : total (List.finRange N') (fun x : Fin N' => A (.mid ⟨x.val, by omega⟩) % 2) +
        2 * total I rOf + total I (fun i => rOf i - grpOdds A i) ≤ 6 * N' := by
      simp only [I, total_map]
      rw [← total_scale_left, ← total_add, ← total_add]
      have hle := total_le_on (List.finRange N') _ (fun _ => 6) (fun x _ => by
        change A (.mid ⟨x.val, by omega⟩) % 2 + 2 * rOf ⟨x.val, by omega⟩ +
          (rOf ⟨x.val, by omega⟩ - grpOdds A ⟨x.val, by omega⟩) ≤ 6
        dsimp only [rOf]; omega)
      rw [total_const_list, List.length_finRange] at hle; omega
    have htail : total (List.finRange (m + l - N')) (fun x : Fin (m + l - N') => A (.mid ⟨N' + x.val, by omega⟩) % 2) ≤ m + l - N' := by
      have hle := total_le_on (List.finRange (m + l - N'))
        (fun x : Fin (m + l - N') => A (.mid ⟨N' + x.val, by omega⟩) % 2) (fun _ => 1) (fun _ _ => by omega)
      rw [total_const_list, List.length_finRange] at hle; omega
    omega
  dsimp only [m, N', N, o2, o3, P3] at *
  omega
end Receiver
