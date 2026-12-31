import PebblingCore
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.IntervalCases

/-!
# StructureAndBounds: Universal Local Inequalities, Twins, Unfolding,
# Geodesic Rectangles, and P4 × P4 Joint Two-Word Bounds

Proves:
1. Universal Neighbor-Gather Bound.
2. Universal Pile-Box Inequality (Theorem 17).
3. Weak-Homomorphism Unfolding (Theorem 18).
4. Exact False-Twin Monotone Hull.
5. Exact False-Twin Labelled Multiplicity.
6. Telescopic Dyadic Mass Identity (`j ≥ 1`).
7. Seed-Free Mass Bound `M > m + 2 deg(r)`.
8. Geodesic Rectangle Two-Word Miss Ceilings `26 / 31 / 31 / 46` & witnesses.
9. `P_4 □ P_4` Joint Two-Word Loss `4 · mass ≤ 161 + 2 · x_33` & mass-62 witness.
10. Sparse Routing Extra-Arc Bound `b - c ≤ 2^(d-2) - 1`.
-/

namespace PaperY

open scoped BigOperators

/-!
## 1. Universal Neighbor-Gather Bound
-/

section NeighborGather

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Universal Neighbor-Gather Bound**:
    For any connected graph `G`, root `r`, nonwinner `C` (`¬Solves G C r`), and any vertex `w`,
    `C w + ∑ u ∈ N(w), C u / 2 < 2 ^ G.dist w r`. -/
theorem universal_neighbor_gather_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (C : Board V) (r w : V) (hfail : ¬Solves G C r) :
    C w + ∑ u ∈ Finset.univ.filter (fun u => G.Adj u w), C u / 2 < 2 ^ G.dist w r := by
  by_contra hge
  push_neg at hge
  apply hfail
  let N := Finset.univ.filter fun u : V => G.Adj u w
  have hw_notN : w ∉ N := by simp [N]
  -- Move `C u / 2` pairs from each neighbor `u ∈ N` to `w` simultaneously via a move table!
  let F : MoveTable V := fun u v => if u ∈ N ∧ v = w then C u / 2 else 0
  let total : ℕ := C w + ∑ u ∈ N, C u / 2
  have hcov_w : Delivers G C w total := by
    refine dirCovers_of_pays (fun v => G.loopless.irrefl v) ⟨F, ?_, ?_⟩
    · intro u v hpos
      simp only [F] at hpos
      split_ifs at hpos with h
      · exact h.2 ▸ (Finset.mem_filter.mp h.1).2
      · omega
    · intro v
      by_cases hvw : v = w
      · subst hvw
        have hout : outDeg F v = 0 := Finset.sum_eq_zero fun y _ => by simp [F, hw_notN]
        have hin : inDeg F v = ∑ u ∈ N, C u / 2 := by
          unfold inDeg
          have : ∑ u : V, F u v = ∑ u ∈ N, F u v := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by simp [F, hu]
          rw [this]
          exact Finset.sum_congr rfl fun u hu => by simp [F, hu]
        rw [hout, hin]; simp [single, total]
      · have hin : inDeg F v = 0 := Finset.sum_eq_zero fun u _ => by simp [F, hvw]
        have hout : outDeg F v = if v ∈ N then C v / 2 else 0 := by
          unfold outDeg
          by_cases hvN : v ∈ N
          · simp only [if_pos hvN]
            rw [Finset.sum_eq_single w (fun y _ hne => by simp [F, hne]) (by simp)]
            simp [F, hvN]
          · simp only [if_neg hvN]
            exact Finset.sum_eq_zero fun y _ => by simp [F, hvN]
        rw [hin, hout]; simp only [single, if_neg hvw]; split_ifs <;> omega
  obtain ⟨E, hCE, hEdom⟩ := hcov_w
  have hE_ge : 2 ^ G.dist w r ≤ E w := le_trans hge (by simpa [single] using hEdom w)
  have hsol_E : Solves G E r :=
    DirCovers.mono (fun v => G.loopless.irrefl v) (single_dist_solves (hconn w r))
      (fun v => by by_cases hv : v = w <;> simp [single, hv]; exact hE_ge) (fun _ => le_rfl)
  obtain ⟨E', hEE', hE'dom⟩ := hsol_E
  exact ⟨E', hCE.trans hEE', hE'dom⟩

end NeighborGather

/-!
## 2. Universal Pile-Box Inequality (Theorem 17)
-/

section PileBox

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Universal Pile-Box Inequality (Theorem 17)**:
    If `C` fails to solve `r`, `a ≠ w`, and `t ≤ C a`, then
    `C w + t / 2 ^ G.dist a w < 2 ^ G.dist w r`. -/
theorem universal_pile_box (G : SimpleGraph V) (hconn : G.Connected)
    (C : Board V) (r a w : V) (t : ℕ)
    (haw : a ≠ w) (ht : t ≤ C a) (hfail : ¬Solves G C r) :
    C w + t / 2 ^ G.dist a w < 2 ^ G.dist w r := by
  by_contra hge
  push_neg at hge
  apply hfail
  have hbase : Dom C (addBoard (single a t) (single w (C w))) := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [addBoard, single, haw, ht]
    · by_cases hvw : v = w
      · subst hvw; simp [addBoard, single, haw.symm]
      · simp [addBoard, single, hva, hvw]
  have hd1 : Delivers G (single a t) w (t / 2 ^ G.dist a w) :=
    single_dist_delivers_div (hconn a w) t
  have hd2 : Delivers G (single w (C w)) w (C w) :=
    ⟨single w (C w), DirReaches.refl _, fun _ => le_rfl⟩
  have hcomb : Covers G (addBoard (single a t) (single w (C w)))
      (addBoard (single w (t / 2 ^ G.dist a w)) (single w (C w))) :=
    DirCovers.add (fun v => G.loopless.irrefl v) hd1 hd2
  have hdom_d : Dom (addBoard (single w (t / 2 ^ G.dist a w)) (single w (C w)))
      (single w (2 ^ G.dist w r)) := by
    intro v
    by_cases hvw : v = w
    · subst hvw; simp [addBoard, single]; omega
    · simp [addBoard, single, hvw]
  obtain ⟨E, hCE, hEdom⟩ := DirCovers.mono (fun v => G.loopless.irrefl v) hcomb hbase hdom_d
  have hsol_E : Solves G E r :=
    DirCovers.mono (fun v => G.loopless.irrefl v) (single_dist_solves (hconn w r)) hEdom (fun _ => le_rfl)
  obtain ⟨E', hEE', hE'dom⟩ := hsol_E
  exact ⟨E', hCE.trans hEE', hE'dom⟩

end PileBox

/-!
## 3. Weak-Homomorphism Unfolding (Theorem 18)
-/

section WeakHom

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Push-forward of a board along a map `φ : V → W`. -/
def pushforward (φ : V → W) (C : Board V) : Board W :=
  fun w => ∑ v ∈ Finset.univ.filter (fun v => φ v = w), C v

/-- A weak graph homomorphism: edges either contract or map to edges. -/
def IsWeakHom (G : SimpleGraph V) (H : SimpleGraph W) (φ : V → W) : Prop :=
  ∀ u v, G.Adj u v → φ u = φ v ∨ H.Adj (φ u) (φ v)

lemma pushforward_le_of_le (φ : V → W) {C₁ C₂ : Board V} (h : Dom C₂ C₁) :
    Dom (pushforward φ C₂) (pushforward φ C₁) :=
  fun w => Finset.sum_le_sum fun v _ => h v

lemma pushforward_step (G : SimpleGraph V) (H : SimpleGraph W) (φ : V → W)
    (hhom : IsWeakHom G H φ) {C C' : Board V} (hstep : Step G C C') :
    ∃ A : Board W, (A = pushforward φ C ∨ Step H (pushforward φ C) A) ∧
      Dom A (pushforward φ C') := by
  cases hstep with
  | @move u v hadj hge =>
    have hne : u ≠ v := G.ne_of_adj hadj
    have hCu_le : C u ≤ pushforward φ C (φ u) :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩)
    rcases hhom u v hadj with heq | hadj'
    · -- Contracted edge: `φ u = φ v`; no move needed on the image side!
      refine ⟨pushforward φ C, Or.inl rfl, fun w => ?_⟩
      unfold pushforward
      by_cases hw : w = φ u
      · subst hw
        have hu_mem : u ∈ Finset.univ.filter (fun x => φ x = φ u) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
        have hv_mem : v ∈ (Finset.univ.filter (fun x => φ x = φ u)).erase u :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ v, heq.symm⟩⟩
        rw [← Finset.add_sum_erase _ _ hu_mem, ← Finset.add_sum_erase _ _ hv_mem]
        conv_rhs => rw [← Finset.add_sum_erase _ _ hu_mem, ← Finset.add_sum_erase _ _ hv_mem]
        have htail : ∑ x ∈ ((Finset.univ.filter (fun x => φ x = φ u)).erase u).erase v,
            (if x = u then C u - 2 else if x = v then C v + 1 else C x) =
            ∑ x ∈ ((Finset.univ.filter (fun x => φ x = φ u)).erase u).erase v, C x :=
          Finset.sum_congr rfl fun x hx => by
            simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1]
        rw [htail]; simp only [ite_true, if_neg hne.symm]; omega
      · refine le_of_eq (Finset.sum_congr rfl fun x hx => ?_).symm
        have hxu : x ≠ u := fun h => hw (by rw [← (Finset.mem_filter.mp hx).2, h])
        have hxv : x ≠ v := fun h => hw (by rw [← (Finset.mem_filter.mp hx).2, h, heq])
        simp [hxu, hxv]
    · -- Non-contracted edge: perform `φ u → φ v` in `H`!
      have hne' : φ u ≠ φ v := H.ne_of_adj hadj'
      let A : Board W := fun w =>
        if w = φ u then pushforward φ C (φ u) - 2
        else if w = φ v then pushforward φ C (φ v) + 1
        else pushforward φ C w
      refine ⟨A, Or.inr (DirStep.move hadj' (le_trans hge hCu_le)), fun w => ?_⟩
      by_cases hwu : w = φ u
      · subst hwu
        simp only [A, ite_true, pushforward]
        have hu_mem : u ∈ Finset.univ.filter (fun x => φ x = φ u) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
        rw [← Finset.add_sum_erase _ _ hu_mem]
        conv_rhs => rw [← Finset.add_sum_erase _ _ hu_mem]
        have htail : ∑ x ∈ (Finset.univ.filter (fun x => φ x = φ u)).erase u,
            (if x = u then C u - 2 else if x = v then C v + 1 else C x) =
            ∑ x ∈ (Finset.univ.filter (fun x => φ x = φ u)).erase u, C x :=
          Finset.sum_congr rfl fun x hx => by
            have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
            have hxv : x ≠ v := fun h => hne' (by rw [← (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2, h])
            simp [hxu, hxv]
        rw [htail]; simp only [ite_true]; omega
      · by_cases hwv : w = φ v
        · subst hwv
          simp only [A, if_neg hne'.symm, ite_true, pushforward]
          have hv_mem : v ∈ Finset.univ.filter (fun x => φ x = φ v) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩
          rw [← Finset.add_sum_erase _ _ hv_mem]
          conv_rhs => rw [← Finset.add_sum_erase _ _ hv_mem]
          have htail : ∑ x ∈ (Finset.univ.filter (fun x => φ x = φ v)).erase v,
              (if x = u then C u - 2 else if x = v then C v + 1 else C x) =
              ∑ x ∈ (Finset.univ.filter (fun x => φ x = φ v)).erase v, C x :=
            Finset.sum_congr rfl fun x hx => by
              have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
              have hxu : x ≠ u := fun h => hne' (by rw [← h, (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2])
              simp [hxu, hxv]
          rw [htail]; simp only [if_neg hne.symm, ite_true]; omega
        · simp only [A, if_neg hwu, if_neg hwv, pushforward]
          refine le_of_eq (Finset.sum_congr rfl fun x hx => ?_).symm
          have hxu : x ≠ u := fun h => hwu (by rw [← (Finset.mem_filter.mp hx).2, h])
          have hxv : x ≠ v := fun h => hwv (by rw [← (Finset.mem_filter.mp hx).2, h])
          simp [hxu, hxv]

/-- **Theorem 18 (Weak-Homomorphism Unfolding)**:
    If `φ : V → W` is a weak homomorphism and `C` solves `r` in `G`, then `φ_* C` solves `φ r` in `H`. -/
theorem weak_hom_pushforward_solves (G : SimpleGraph V) (H : SimpleGraph W) (φ : V → W)
    (hhom : IsWeakHom G H φ) {C : Board V} {r : V} (hsol : Solves G C r) :
    Solves H (pushforward φ C) (φ r) := by
  obtain ⟨E, hCE, hEdom⟩ := hsol
  have hpush : ∀ {X Y : Board V}, Reaches G X Y →
      ∃ A : Board W, Reaches H (pushforward φ X) A ∧ Dom A (pushforward φ Y) := by
    intro X Y hreach
    induction hreach with
    | refl => exact ⟨pushforward φ _, DirReaches.refl _, fun _ => le_rfl⟩
    | tail _ hstep ih =>
      obtain ⟨M, hXM, hMdom⟩ := ih
      obtain ⟨A, hMA, hAdom⟩ := pushforward_step G H φ hhom hstep
      rcases hMA with rfl | hs
      · exact ⟨M, hXM, fun w => le_trans (hAdom w) (hMdom w)⟩
      · obtain ⟨M', hMM', hM'dom⟩ := hs.mono (fun w => H.loopless.irrefl w) hMdom
        exact ⟨M', DirReaches.tail hXM hMM', fun w => le_trans (hAdom w) (hM'dom w)⟩
  obtain ⟨A, hPA, hAdom⟩ := hpush hCE
  refine ⟨A, hPA, fun w => ?_⟩
  by_cases hw : w = φ r
  · subst hw
    have hr_le : E r ≤ pushforward φ E (φ r) :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩)
    have hEr : 1 ≤ E r := by simpa [single] using hEdom r
    simpa [single] using le_trans hEr (le_trans hr_le (hAdom (φ r)))
  · simp [single, hw]

end WeakHom

/-!
## 4. Exact False-Twin Monotone Hull
-/

section FalseTwinHull

/-- Pair sum `Q(C) = ∑ i, C i / 2` on `p` twin sites. -/
def twinQ {p : ℕ} (C : Fin p → ℕ) : ℕ := ∑ i : Fin p, C i / 2

/-- Odd count `o(C) = ∑ i, C i % 2` on `p` twin sites. -/
def twinO {p : ℕ} (C : Fin p → ℕ) : ℕ := ∑ i : Fin p, C i % 2

/-- Ceiling sum `A(C) = Q(C) + o(C) = ∑ i, (C i + 1) / 2` on `p` twin sites. -/
def twinA {p : ℕ} (C : Fin p → ℕ) : ℕ := twinQ C + twinO C

/-- **Exact False-Twin Monotone Hull**:
    There exist representatives `C', T' : Fin p → ℕ` with the same `(Q, o)` quotients as `C, T`
    and `C' ≥ T'` coordinatewise iff `Q(C) ≥ Q(T)` and `A(C) ≥ A(T)`. -/
theorem false_twin_monotone_hull_iff {p : ℕ} (C T : Fin p → ℕ) :
    (∃ C' T' : Fin p → ℕ,
      twinQ C' = twinQ C ∧ twinO C' = twinO C ∧
      twinQ T' = twinQ T ∧ twinO T' = twinO T ∧
      ∀ i : Fin p, T' i ≤ C' i) ↔
    (twinQ T ≤ twinQ C ∧ twinA T ≤ twinA C) := by
  constructor
  · rintro ⟨C', T', hQC, hoC, hQT, hoT, hle⟩
    refine ⟨?_, ?_⟩
    · rw [← hQT, ← hQC]
      exact Finset.sum_le_sum fun i _ => Nat.div_le_div_right (hle i)
    · have hA_eq : ∀ X : Fin p → ℕ, twinA X = ∑ i : Fin p, (X i + 1) / 2 := fun X => by
        unfold twinA twinQ twinO
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by omega
      have hAC : twinA C' = twinA C := by unfold twinA; omega
      have hAT : twinA T' = twinA T := by unfold twinA; omega
      rw [← hAT, ← hAC, hA_eq T', hA_eq C']
      exact Finset.sum_le_sum fun i _ => by have := hle i; omega
  · rintro ⟨hQ, hA⟩
    have hoC_le : twinO C ≤ p := by
      calc twinO C ≤ ∑ _i : Fin p, 1 := Finset.sum_le_sum fun i _ => by omega
        _ = p := by simp
    have hoT_le : twinO T ≤ p := by
      calc twinO T ≤ ∑ _i : Fin p, 1 := Finset.sum_le_sum fun i _ => by omega
        _ = p := by simp
    -- Put odd sites of `T'` on `{i | i.val < oT}` and odd sites of `C'` on `{i | i.val < oC}`.
    -- For every site `i` with `oC ≤ i < oT`, give `C'` one extra pair so `2 ≤ C' i` dominates `T' i = 1`!
    by_cases hp : p = 0
    · subst hp
      refine ⟨C, T, rfl, rfl, rfl, rfl, fun i => Fin.elim0 i⟩
    · let i0 : Fin p := ⟨0, by omega⟩
      let extraC : ℕ := twinQ C - (twinQ T + (twinO T - twinO C))
      have hQ_ge : twinQ T + (twinO T - twinO C) ≤ twinQ C := by
        unfold twinA at hA; omega
      let T' : Fin p → ℕ := fun i =>
        2 * (if i = i0 then twinQ T else 0) + (if i.val < twinO T then 1 else 0)
      let C' : Fin p → ℕ := fun i =>
        2 * ((if i = i0 then twinQ T + extraC else 0) +
             (if twinO C ≤ i.val ∧ i.val < twinO T then 1 else 0)) +
        (if i.val < twinO C then 1 else 0)
      have hsum_lt : ∀ k : ℕ, k ≤ p →
          ∑ i : Fin p, (if i.val < k then 1 else 0) = k := by
        intro k hk
        rw [← Finset.card_filter]
        refine Eq.trans (Finset.card_bij (s := Finset.univ.filter fun i : Fin p => i.val < k)
          (t := Finset.range k) (fun i _ => i.val)
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun i _ j _ h => Fin.ext h)
          (fun n hn => ⟨⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) hk⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩))
          (Finset.card_range k)
      have hsum_band : ∑ i : Fin p, (if twinO C ≤ i.val ∧ i.val < twinO T then 1 else 0) =
          twinO T - twinO C := by
        rw [← Finset.card_filter]
        refine Eq.trans (Finset.card_bij
          (s := Finset.univ.filter fun i : Fin p => twinO C ≤ i.val ∧ i.val < twinO T)
          (t := Finset.range (twinO T - twinO C))
          (fun i _ => i.val - twinO C)
          (fun i hi => by
            have := (Finset.mem_filter.mp hi).2
            exact Finset.mem_range.mpr (by omega))
          (fun i hi j hj h => by
            have hi' := (Finset.mem_filter.mp hi).2
            have hj' := (Finset.mem_filter.mp hj).2
            exact Fin.ext (by omega))
          (fun n hn => by
            have hlt := Finset.mem_range.mp hn
            refine ⟨⟨twinO C + n, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
              by dsimp; omega⟩))
          (Finset.card_range _)
      refine ⟨C', T', ?_, ?_, ?_, ?_, ?_⟩
      · change ∑ i : Fin p, C' i / 2 = twinQ C
        have hpt : ∀ i : Fin p, C' i / 2 =
            (if i = i0 then twinQ T + extraC else 0) +
            (if twinO C ≤ i.val ∧ i.val < twinO T then 1 else 0) := by
          intro i; dsimp only [C']; split_ifs <;> omega
        rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, hsum_band]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        dsimp only [extraC]; omega
      · change ∑ i : Fin p, C' i % 2 = twinO C
        have hpt : ∀ i : Fin p, C' i % 2 = if i.val < twinO C then 1 else 0 := by
          intro i; dsimp only [C']; split_ifs <;> omega
        rw [Finset.sum_congr rfl fun i _ => hpt i, hsum_lt (twinO C) hoC_le]
      · change ∑ i : Fin p, T' i / 2 = twinQ T
        have hpt : ∀ i : Fin p, T' i / 2 = if i = i0 then twinQ T else 0 := by
          intro i; dsimp only [T']; split_ifs <;> omega
        rw [Finset.sum_congr rfl fun i _ => hpt i]
        simp
      · change ∑ i : Fin p, T' i % 2 = twinO T
        have hpt : ∀ i : Fin p, T' i % 2 = if i.val < twinO T then 1 else 0 := by
          intro i; dsimp only [T']; split_ifs <;> omega
        rw [Finset.sum_congr rfl fun i _ => hpt i, hsum_lt (twinO T) hoT_le]
      · intro i; dsimp only [C', T']; split_ifs <;> omega

end FalseTwinHull

/-!
## 5. Exact False-Twin Labelled Multiplicity
-/

section TwinMultiplicity

/-- Stars-and-bars identity: number of weak compositions of `n` into `k ≥ 1` parts
    equals `Nat.choose (n + k - 1) (k - 1)`. -/
theorem weak_comp_count (n k : ℕ) (hk : 0 < k) :
    ((Finset.univ : Finset (Fin k → Fin (n + 1))).filter
      (fun f => ∑ i : Fin k, (f i).val = n)).card = Nat.choose (n + k - 1) (k - 1) := by
  induction k generalizing n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.reduceAdd, Nat.add_sub_cancel, Nat.sub_self, Nat.choose_zero_right]
      refine Finset.card_eq_one.mpr ⟨fun _ => ⟨n, by omega⟩, ?_⟩
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_one,
        Finset.mem_singleton]
      constructor
      · intro h; ext i; have : i = 0 := Subsingleton.elim i 0; subst this; exact congrArg id h
      · intro h; subst h; simp
    | succ m' =>
      have hsum_rec : ∀ n : ℕ,
          Nat.choose (n + (m' + 2) - 1) ((m' + 2) - 1) =
          ∑ a ∈ Finset.range (n + 1), Nat.choose ((n - a) + (m' + 1) - 1) ((m' + 1) - 1) := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [Finset.sum_range_succ']
          have hshift : ∑ a ∈ Finset.range (n + 1),
              Nat.choose ((n + 1 - (a + 1)) + (m' + 1) - 1) ((m' + 1) - 1) =
              ∑ a ∈ Finset.range (n + 1),
              Nat.choose ((n - a) + (m' + 1) - 1) ((m' + 1) - 1) := by
            refine Finset.sum_congr rfl fun a _ => by congr 2; omega
          rw [hshift, ← ihn, Nat.sub_zero]
          have h1 : n + 1 + (m' + 2) - 1 = (n + (m' + 2) - 1) + 1 := by omega
          have h2 : m' + 2 - 1 = m' + 1 := by omega
          have h3 : n + 1 + (m' + 1) - 1 = n + (m' + 2) - 1 := by omega
          rw [h1, h2, h3, Nat.choose_succ_succ]
          simp [Nat.add_comm]
      rw [hsum_rec n]
      let S := (Finset.univ : Finset (Fin (m' + 2) → Fin (n + 1))).filter
        (fun f => ∑ i : Fin (m' + 2), (f i).val = n)
      have hpart : S.card = ∑ a ∈ Finset.range (n + 1), (S.filter fun f => (f 0).val = a).card := by
        symm
        calc ∑ a ∈ Finset.range (n + 1), (S.filter fun f => (f 0).val = a).card
            = ((Finset.range (n + 1)).biUnion fun a => S.filter fun f => (f 0).val = a).card := by
              symm; refine Finset.card_biUnion fun a _ b _ hne =>
                Finset.disjoint_left.mpr fun f h1 h2 => by
                  simp at h1 h2; exact hne (h1.2.symm.trans h2.2)
          _ = S.card := by
              congr 1; ext f
              simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
              constructor
              · rintro ⟨_, _, hf, _⟩; exact hf
              · intro hf; exact ⟨(f 0).val, (f 0).isLt, hf, rfl⟩
      rw [hpart]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha_le : a ≤ n := by have := Finset.mem_range.mp ha; omega
      rw [← ih (n - a) (by omega)]
      refine Finset.card_bij (fun f _ i => ⟨min (f i.succ).val (n - a), by omega⟩) ?_ ?_ ?_
      · intro f hf
        have hfS := (Finset.mem_filter.mp hf).1
        have hf0 := (Finset.mem_filter.mp hf).2
        have hsum := (Finset.mem_filter.mp hfS).2
        rw [Fin.sum_univ_succ, hf0] at hsum
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hpt : ∀ i : Fin (m' + 1), min (f i.succ).val (n - a) = (f i.succ).val := fun i => by
          have hle := Finset.single_le_sum (f := fun j : Fin (m' + 1) => (f j.succ).val)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        rw [Finset.sum_congr rfl fun i _ => hpt i]; omega
      · intro f1 hf1 f2 hf2 heq
        have h1 := (Finset.mem_filter.mp hf1).2
        have h2 := (Finset.mem_filter.mp hf2).2
        have hs1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf1).1).2
        have hs2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf2).1).2
        rw [Fin.sum_univ_succ, h1] at hs1
        rw [Fin.sum_univ_succ, h2] at hs2
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact congrArg id (h1.trans h2.symm)
        · have hle1 := Finset.single_le_sum (f := fun k : Fin (m' + 1) => (f1 k.succ).val)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          have hle2 := Finset.single_le_sum (f := fun k : Fin (m' + 1) => (f2 k.succ).val)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          have hm := congrArg (fun g => (g j).val) heq
          dsimp only at hm
          omega
      · intro g hg
        have hgsum := (Finset.mem_filter.mp hg).2
        let f : Fin (m' + 2) → Fin (n + 1) :=
          Fin.cases ⟨a, by omega⟩ (fun j => ⟨(g j).val, by have := (g j).isLt; omega⟩)
        refine ⟨f, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rw [Fin.sum_univ_succ]
          change a + ∑ j : Fin (m' + 1), (g j).val = n
          omega
        · ext j
          dsimp only [f, Fin.cases_succ]
          have hle := Finset.single_le_sum (f := fun k : Fin (m' + 1) => (g k).val)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          exact Nat.min_eq_left (by omega)

/-- **Fixed-Label Stars-and-Bars Factor of False-Twin Multiplicity**:
    For `e ≤ Q` and `k = o + e > 0`, counts weak compositions of `Q - e` into `k` parts:
    `binom(Q + o - 1, k - 1)`. (Choosing the `o` odd and `e` positive-even sites contributes
    the external label-choice factor `binom(p, o) * binom(p - o, e)`.)
    Note the algebraic identity `Q - e + k - 1 = Q + o - 1`. -/
theorem false_twin_multiplicity_stars_bars (Q o e : ℕ) (he : e ≤ Q) (hk : 0 < o + e) :
    ((Finset.univ : Finset (Fin (o + e) → Fin (Q - e + 1))).filter
      (fun f => ∑ i : Fin (o + e), (f i).val = Q - e)).card =
    Nat.choose (Q + o - 1) (o + e - 1) := by
  have heq : (Q - e) + (o + e) - 1 = Q + o - 1 := by omega
  rw [← heq]
  exact weak_comp_count (Q - e) (o + e) hk

end TwinMultiplicity

/-!
## 6. Telescopic Dyadic Mass Identity
-/

section DyadicMass

/-- **Telescopic Dyadic Mass Identity**:
    For every integer `1 ≤ c ≤ 2^K - 1`,
    `c = 1 + ∑_{j=1}^{K-1} min(c - (2^j - 1), 2^j)` (truncating subtraction at 0).
    For `K = 6` (`c ≤ 63`), the tiers are `t = 2, 4, 8, 16, 32` (`j ≥ 1`, NOT `j ≥ 0`!). -/
theorem dyadic_mass_identity_general (K c : ℕ) (hK : 1 ≤ K) (hc1 : 1 ≤ c) (hc2 : c < 2 ^ K) :
    c = 1 + ∑ j ∈ Finset.Ico 1 K, min (c - (2 ^ j - 1)) (2 ^ j) := by
  induction K with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp at hc2 ⊢; omega
    · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m)]
      by_cases hlt : c < 2 ^ m
      · have hzero : min (c - (2 ^ m - 1)) (2 ^ m) = 0 := by omega
        rw [hzero, add_zero]
        exact ih (by omega) hlt
      · have hfull : ∀ j ∈ Finset.Ico 1 m, min (c - (2 ^ j - 1)) (2 ^ j) = 2 ^ j := by
          intro j hj
          have hjm : j < m := (Finset.mem_Ico.mp hj).2
          have : 2 ^ j + (2 ^ j - 1) ≤ 2 ^ m := by
            have h1 : 2 ^ (j + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hjm
            rw [pow_succ'] at h1; omega
          omega
        have hsum_pow : 1 + ∑ j ∈ Finset.Ico 1 m, 2 ^ j = 2 ^ m - 1 := by
          clear hfull hlt hc2 hc1 ih
          have haux : ∀ k : ℕ, 1 ≤ k → 1 + ∑ j ∈ Finset.Ico 1 k, 2 ^ j = 2 ^ k - 1 := by
            intro k hk
            induction k with
            | zero => omega
            | succ m' ihm =>
              by_cases hm' : m' = 0
              · subst hm'; simp
              · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m'), ← add_assoc, ihm (by omega), pow_succ']
                have hp : 1 ≤ 2 ^ m' := Nat.one_le_pow _ _ (by omega)
                omega
          exact haux m (by omega)
        rw [Finset.sum_congr rfl hfull]
        have htop : min (c - (2 ^ m - 1)) (2 ^ m) = c - (2 ^ m - 1) := by
          have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
          omega
        rw [htop, ← add_assoc, hsum_pow]
        have hp1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
        omega

/-- Specialization to `c ∈ [1, 63]` with `t = 2, 4, 8, 16, 32`. -/
theorem dyadic_mass_identity_63 (c : ℕ) (hc1 : 1 ≤ c) (hc2 : c ≤ 63) :
    c = 1 + min (c - 1) 2 + min (c - 3) 4 + min (c - 7) 8 + min (c - 15) 16 + min (c - 31) 32 := by
  omega

end DyadicMass

/-!
## 7. Seed-Free Mass Bound `M > m + 2 deg(r)`
-/

section SeedFree

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If there is a simple occupied path from `u` to `r` where `C u ≥ 2` and every
    intermediate vertex on the path has `C v ≥ 1`, then `C` solves `r`. -/
lemma path_occupied_solves (G : SimpleGraph V) {u r : V}
    (p : G.Walk u r) (hp : p.IsPath) (C : Board V) (hstart : 2 ≤ C u)
    (hsupp : ∀ v ∈ p.support, v = u ∨ v = r ∨ 1 ≤ C v) :
    Solves G C r := by
  induction p generalizing C with
  | nil => exact solves_of_pos (by omega)
  | @cons a b c hadj rest ih =>
    have hne : a ≠ b := G.ne_of_adj hadj
    have hnodup := hp.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
    have ha_not : a ∉ rest.support := hnodup.1
    have hrest_path : rest.IsPath := SimpleGraph.Walk.IsPath.mk' hnodup.2
    let C' : Board V := fun w => if w = a then C a - 2 else if w = b then C b + 1 else C w
    have hstep : Step G C C' := DirStep.move hadj hstart
    by_cases hbc : b = c
    · subst hbc
      refine ⟨C', DirReaches.tail (DirReaches.refl C) hstep, fun v => ?_⟩
      by_cases hv : v = b
      · subst hv; simp [single, C', hne.symm]
      · simp [single, hv]
    · have hb_supp : 1 ≤ C b := by
        have hb_mem : b ∈ (SimpleGraph.Walk.cons hadj rest).support := by simp
        rcases hsupp b hb_mem with rfl | hbr | h1
        · exact absurd rfl hne
        · exact absurd hbr hbc
        · exact h1
      have hsol' : Solves G C' c := ih hrest_path C' (by simp [C', hne.symm]; omega) fun v hv => by
        have hva : v ≠ a := fun h => ha_not (h ▸ hv)
        by_cases hvb : v = b
        · exact Or.inl hvb
        · have hv_mem : v ∈ (SimpleGraph.Walk.cons hadj rest).support := by simp [hv]
          rcases hsupp v hv_mem with rfl | rfl | h1
          · exact absurd rfl hva
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (by simp [C', hva, hvb]; exact h1))
      obtain ⟨E, hC'E, hEdom⟩ := hsol'
      exact ⟨E, DirReaches.head hstep hC'E, hEdom⟩

/-- **Seed-Free Mass Theorem**:
    Let `C` be a root-empty board (`C r = 0`) on a connected graph `G`.
    Suppose every occupied vertex `u` with `G.dist u r ≥ 3` can reach some root neighbor
    `w ∈ N(r)` via a walk inside `support C`. If `mass C > (support C).card + 2 * G.degree r`,
    then `C` solves `r`. -/
theorem seed_free_mass_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (C : Board V) (r : V) (hroot : C r = 0)
    (hattach : ∀ u : V, 0 < C u → 3 ≤ G.dist u r →
      ∃ w : V, G.Adj w r ∧ ∃ p : G.Walk u w, ∀ v ∈ p.support, 0 < C v)
    (hmass : (support C).card + 2 * G.degree r < mass C) :
    Solves G C r := by
  classical
  by_contra hfail
  -- Every vertex `u` with `C u ≥ 2` and `G.dist u r ≠ 2` gives a win (either directly or via `hattach`).
  have h_no_heavy_near : ∀ u : V, G.Adj u r → C u ≤ 1 := by
    intro u hadj
    by_contra hge
    apply hfail
    exact path_occupied_solves G (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
      (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [G.ne_of_adj hadj]))
      C (by omega) (by intro v hv; simp at hv; rcases hv with rfl | rfl <;> simp)
  have h_no_heavy_deep : ∀ u : V, 3 ≤ G.dist u r → C u ≤ 1 := by
    intro u hdist
    by_contra hge
    apply hfail
    obtain ⟨w, hwr, p, hp_supp⟩ := hattach u (by omega) hdist
    have hnot_r : r ∉ p.support := fun hr => by have := hp_supp r hr; omega
    let p_full : G.Walk u r := p.concat hwr
    let q := p_full.toPath
    exact path_occupied_solves G q.val q.property C (by omega) fun v hv => by
      have hv_full : v ∈ p_full.support :=
        SimpleGraph.Walk.support_toPath_subset_support p_full hv
      have : v ∈ p.support ∨ v = r := by
        simpa [p_full, SimpleGraph.Walk.support_concat] using hv_full
      rcases this with hpv | rfl
      · exact Or.inr (Or.inr (hp_supp v hpv))
      · exact Or.inr (Or.inl rfl)
  -- Heavy ring-2 vertices (`G.dist u r = 2` and `C u ≥ 2`):
  -- (a) each has `C u ≤ 3` (since `4 = 2^2` wins directly);
  -- (b) any two distinct heavy ring-2 vertices have disjoint neighbor sets inside `N(r)`!
  -- An occupied vertex in `N(r)` adjacent to a heavy ring-2 vertex wins immediately,
  -- and two heavy ring-2 vertices sharing a root neighbor `w` each send 1 to `w` and win.
  let H2 : Finset V := (support C).filter fun u => G.dist u r = 2 ∧ 2 ≤ C u
  have hH2_le3 : ∀ u ∈ H2, C u ≤ 3 := by
    intro u hu
    by_contra hge
    apply hfail
    have hd : G.dist u r = 2 := (Finset.mem_filter.mp hu).2.1
    exact DirCovers.mono (fun v => G.loopless.irrefl v) (single_dist_solves (hconn u r))
      (fun v => by by_cases hv : v = u <;> simp [single, hv, hd]; omega) (fun _ => le_rfl)
  have hH2_card : H2.card ≤ G.degree r := by
    -- Pick one root neighbor `f u ∈ N(r)` for each `u ∈ H2` (exists since `dist u r = 2`).
    have hex_mid : ∀ u ∈ H2, ∃ w : V, G.Adj u w ∧ G.Adj w r := by
      intro u hu
      have hd : G.dist u r = 2 := (Finset.mem_filter.mp hu).2.1
      obtain ⟨p, hp⟩ := (hconn u r).exists_walk_length_eq_dist
      rw [hd] at hp
      match p with
      | SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil) =>
        exact ⟨_, h1, h2⟩
    let pick : V → V := fun u =>
      if h : u ∈ H2 then Classical.choose (hex_mid u h) else r
    have hpick_adj : ∀ u ∈ H2, G.Adj u (pick u) ∧ G.Adj (pick u) r := by
      intro u hu; simp only [pick, dif_pos hu]; exact Classical.choose_spec (hex_mid u hu)
    have hpick_inj : Set.InjOn pick (H2 : Set V) := by
      intro u1 hu1 u2 hu2 heq
      by_contra hne
      apply hfail
      set w := pick u1
      have hw1 : G.Adj u1 w := (hpick_adj u1 hu1).1
      have hw2 : G.Adj u2 w := heq ▸ (hpick_adj u2 hu2).1
      have hwr : G.Adj w r := (hpick_adj u1 hu1).2
      have hC1 : 2 ≤ C u1 := (Finset.mem_filter.mp hu1).2.2
      have hC2 : 2 ≤ C u2 := (Finset.mem_filter.mp hu2).2.2
      have hw_ne1 : w ≠ u1 := (G.ne_of_adj hw1).symm
      have hw_ne2 : w ≠ u2 := (G.ne_of_adj hw2).symm
      have hwr_ne : w ≠ r := G.ne_of_adj hwr
      let F : MoveTable V := fun x y =>
        if (x = u1 ∧ y = w) ∨ (x = u2 ∧ y = w) then 1 else 0
      have hcov_w : Delivers G C w 2 := by
        refine dirCovers_of_pays (fun v => G.loopless.irrefl v) ⟨F, ?_, ?_⟩
        · intro x y hpos
          simp only [F] at hpos; split_ifs at hpos with h
          · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hw1
            · exact hw2
          · omega
        · intro v
          by_cases hvw : v = w
          · subst hvw
            have hout : outDeg F w = 0 :=
              Finset.sum_eq_zero fun y _ => by simp [F, hw_ne1, hw_ne2]
            have hin : inDeg F w = 2 := by
              unfold inDeg
              have hsub : ({u1, u2} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
              rw [← Finset.sum_subset hsub (fun x _ hx => by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
                simp [F, hx.1, hx.2])]
              rw [Finset.sum_pair hne]; simp [F]
            rw [hout, hin]; simp [single]
          · have hin : inDeg F v = 0 := Finset.sum_eq_zero fun x _ => by simp [F, hvw]
            have hout : outDeg F v ≤ if v = u1 ∨ v = u2 then 1 else 0 := by
              by_cases hv12 : v = u1 ∨ v = u2
              · simp only [if_pos hv12]
                have hsum_eq : outDeg F v = F v w :=
                  Finset.sum_eq_single w (fun y _ hne_y => by simp [F, hne_y]) (by simp)
                rw [hsum_eq]
                rcases hv12 with rfl | rfl <;> simp [F]
              · simp only [if_neg hv12]
                simp only [not_or] at hv12
                exact le_of_eq (Finset.sum_eq_zero fun y _ => by simp [F, hv12.1, hv12.2])
            rw [hin]; simp only [single, if_neg hvw]
            rcases eq_or_ne v u1 with rfl | h1
            · simp only [true_or, ite_true] at hout; omega
            · rcases eq_or_ne v u2 with rfl | h2
              · simp only [or_true, ite_true] at hout; omega
              · simp only [h1, h2, or_self, ite_false] at hout; omega
      obtain ⟨E, hCE, hEdom⟩ := hcov_w
      have hsol_E : Solves G E r :=
        DirCovers.mono (fun v => G.loopless.irrefl v)
          (single_dist_solves (hconn w r))
          (fun v => by
            by_cases hv : v = w
            · subst hv
              have hd1 : G.dist w r = 1 := by
                apply le_antisymm
                · have hle := SimpleGraph.dist_le (SimpleGraph.Walk.cons hwr SimpleGraph.Walk.nil)
                  simpa using hle
                · by_contra h0; push_neg at h0
                  have := (hconn.dist_eq_zero_iff).mp (by omega : G.dist w r = 0)
                  exact hwr_ne this
              simp [single, hd1]; simpa [single] using hEdom w
            · simp [single, hv])
          (fun _ => le_rfl)
      obtain ⟨E', hEE', hE'dom⟩ := hsol_E
      exact ⟨E', hCE.trans hEE', hE'dom⟩
    have hmap : H2.image pick ⊆ G.neighborFinset r := by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      exact (SimpleGraph.mem_neighborFinset G r (pick u)).mpr (hpick_adj u hu).2.symm
    calc H2.card = (H2.image pick).card := (Finset.card_image_of_injOn hpick_inj).symm
      _ ≤ (G.neighborFinset r).card := Finset.card_le_card hmap
      _ = G.degree r := by rw [← SimpleGraph.card_neighborFinset_eq_degree]
  -- Now bound `mass C = ∑ u ∈ support C, C u ≤ (support C).card + 2 * H2.card`.
  have hmass_le : mass C ≤ (support C).card + 2 * H2.card := by
    unfold mass
    have hsupp_eq : ∑ u : V, C u = ∑ u ∈ support C, C u := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by
        simp [support] at hu; omega
    rw [hsupp_eq]
    have hpt : ∀ u ∈ support C, C u ≤ 1 + if u ∈ H2 then 2 else 0 := by
      intro u hu
      by_cases h2 : u ∈ H2
      · simp only [if_pos h2]; have := hH2_le3 u h2; omega
      · simp only [if_neg h2]
        have hd_cases : G.dist u r = 0 ∨ G.dist u r = 1 ∨ G.dist u r = 2 ∨ 3 ≤ G.dist u r := by omega
        rcases hd_cases with h0 | h1 | hd2 | h3
        · have hur : u = r := (hconn.dist_eq_zero_iff).mp h0
          subst hur; omega
        · have hadj : G.Adj u r := (SimpleGraph.dist_eq_one_iff_adj).mp h1
          have := h_no_heavy_near u hadj; omega
        · simp only [H2, Finset.mem_filter, hu, hd2, true_and, not_le] at h2; omega
        · have hpos : 0 < C u := (Finset.mem_filter.mp hu).2
          have := h_no_heavy_deep u h3; omega
    calc ∑ u ∈ support C, C u
        ≤ ∑ u ∈ support C, (1 + if u ∈ H2 then 2 else 0) := Finset.sum_le_sum hpt
      _ = (support C).card + 2 * (support C ∩ H2).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
              Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              smul_eq_mul, mul_comm]
          have hset : (support C).filter (fun u => u ∈ H2) = support C ∩ H2 := by
            ext u; simp [Finset.mem_inter]
          rw [hset]
      _ ≤ (support C).card + 2 * H2.card := by
          have : (support C ∩ H2).card ≤ H2.card := Finset.card_le_card Finset.inter_subset_right
          omega
  omega

end SeedFree

/-!
## 8. Geodesic Rectangle Two-Word Miss Ceilings `26 / 31 / 31 / 46`
-/

section GeodesicRectangle

/-- Exact two-word miss predicate for positive stocks `(A,D,X,Y,P,B,E,F)` with weights `wa, wb ∈ {2,4}`. -/
def geoRectMiss (wa wb A D X Y P B E F : ℕ) : Prop :=
  0 < A ∧ 0 < D ∧ 0 < X ∧ 0 < Y ∧ 0 < P ∧ 0 < B ∧ 0 < E ∧ 0 < F ∧
  A + wa * D + (P + wb * B) / 8 + wa * ((E + wb * F) / 8) ≤ 7 ∧
  X + wb * Y + (P + wa * E) / 8 + wb * ((B + wa * F) / 8) ≤ 7

theorem geodesic_rect_22_le_46 (A D X Y P B E F : ℕ)
    (h : geoRectMiss 2 2 A D X Y P B E F) :
    A + D + X + Y + P + B + E + F ≤ 46 := by
  rcases h with ⟨hA, hD, hX, hY, hP, hB, hE, hF, h1, h2⟩
  let i := (P + 2 * B) / 8
  let k := (E + 2 * F) / 8
  let j := (P + 2 * E) / 8
  let l := (B + 2 * F) / 8
  have hi_def : P + 2 * B ≤ 8 * i + 7 := by dsimp [i]; omega
  have hk_def : E + 2 * F ≤ 8 * k + 7 := by dsimp [k]; omega
  have hj_def : P + 2 * E ≤ 8 * j + 7 := by dsimp [j]; omega
  have hl_def : B + 2 * F ≤ 8 * l + 7 := by dsimp [l]; omega
  change A + 2 * D + i + 2 * k ≤ 7 at h1
  change X + 2 * Y + j + 2 * l ≤ 7 at h2
  have hmin : min k l ≤ k ∧ min k l ≤ l := ⟨min_le_left _ _, min_le_right _ _⟩
  omega

theorem geodesic_rect_22_witness :
    geoRectMiss 2 2 1 1 1 1 37 1 1 3 ∧ 1 + 1 + 1 + 1 + 37 + 1 + 1 + 3 = 46 := by
  unfold geoRectMiss; omega

theorem geodesic_rect_44_le_26 (A D X Y P B E F : ℕ)
    (h : geoRectMiss 4 4 A D X Y P B E F) :
    A + D + X + Y + P + B + E + F ≤ 26 := by
  rcases h with ⟨hA, hD, hX, hY, hP, hB, hE, hF, h1, h2⟩
  set i := (P + 4 * B) / 8 with hi_eq
  set k := (E + 4 * F) / 8 with hk_eq
  set j := (P + 4 * E) / 8 with hj_eq
  set l := (B + 4 * F) / 8 with hl_eq
  have hi_lo : 8 * i ≤ P + 4 * B := by omega
  have hi_hi : P + 4 * B ≤ 8 * i + 7 := by omega
  have hj_lo : 8 * j ≤ P + 4 * E := by omega
  have hj_hi : P + 4 * E ≤ 8 * j + 7 := by omega
  have hk0 : k = 0 := by omega
  have hl0 : l = 0 := by omega
  have hF1 : F = 1 := by omega
  have hB3 : B ≤ 3 := by omega
  have hE3 : E ≤ 3 := by omega
  have hi2 : i ≤ 2 := by omega
  have hj2 : j ≤ 2 := by omega
  have hAD : A + D ≤ 4 - i := by omega
  have hXY : X + Y ≤ 4 - j := by omega
  -- Finite 9-entry table for `(B, E) ∈ {1,2,3} × {1,2,3}` (each linear in `i, j, P`).
  interval_cases B <;> interval_cases E <;> interval_cases i <;> interval_cases j <;> omega

theorem geodesic_rect_44_witness :
    geoRectMiss 4 4 1 1 1 1 19 1 1 1 ∧ 1 + 1 + 1 + 1 + 19 + 1 + 1 + 1 = 26 := by
  unfold geoRectMiss; omega

theorem geodesic_rect_42_le_31 (A D X Y P B E F : ℕ)
    (h : geoRectMiss 4 2 A D X Y P B E F) :
    A + D + X + Y + P + B + E + F ≤ 31 := by
  rcases h with ⟨hA, hD, hX, hY, hP, hB, hE, hF, h1, h2⟩
  set i := (P + 2 * B) / 8 with hi_eq
  set k := (E + 2 * F) / 8 with hk_eq
  set j := (P + 4 * E) / 8 with hj_eq
  set l := (B + 4 * F) / 8 with hl_eq
  have hi_lo : 8 * i ≤ P + 2 * B := by omega
  have hi_hi : P + 2 * B ≤ 8 * i + 7 := by omega
  have hj_lo : 8 * j ≤ P + 4 * E := by omega
  have hj_hi : P + 4 * E ≤ 8 * j + 7 := by omega
  have hk0 : k = 0 := by omega
  have hF3 : F ≤ 3 := by omega
  have hE5 : E ≤ 5 := by omega
  have hB11 : B ≤ 11 := by omega
  have hi2 : i ≤ 2 := by omega
  have hAD : A + D ≤ 4 - i := by omega
  have hXY : X + Y ≤ 6 - j - 2 * l := by omega
  have hP23 : P + 2 * B ≤ 23 := by omega
  have hl_hi : B + 4 * F ≤ 8 * l + 7 := by omega
  have hl_lo : 8 * l ≤ B + 4 * F := by omega
  have hjl : j + 2 * l ≤ 4 := by omega
  -- Note `M ≤ 10 - i - j - 2*l + P + B + E + F`. Split on `l ∈ {0, 1, 2}` and `F ∈ {1, 2, 3}`:
  have hl2 : l ≤ 2 := by omega
  have hj4 : j ≤ 4 := by omega
  have hbound : 10 - i - j - 2 * l + P + B + E + F ≤ 31 := by
    interval_cases l <;> interval_cases F <;> interval_cases i <;> interval_cases j <;> omega
  omega

theorem geodesic_rect_42_witness :
    geoRectMiss 4 2 1 1 1 1 19 2 5 1 ∧ 1 + 1 + 1 + 1 + 19 + 2 + 5 + 1 = 31 := by
  unfold geoRectMiss; omega

theorem geodesic_rect_24_le_31 (A D X Y P B E F : ℕ)
    (h : geoRectMiss 2 4 A D X Y P B E F) :
    A + D + X + Y + P + B + E + F ≤ 31 := by
  have hswap : geoRectMiss 4 2 X Y A D P E B F := by
    rcases h with ⟨hA, hD, hX, hY, hP, hB, hE, hF, h1, h2⟩
    exact ⟨hX, hY, hA, hD, hP, hE, hB, hF, h2, h1⟩
  have h31 := geodesic_rect_42_le_31 X Y A D P E B F hswap
  omega

theorem geodesic_rect_24_witness :
    geoRectMiss 2 4 1 1 1 1 19 5 2 1 ∧ 1 + 1 + 1 + 1 + 19 + 5 + 2 + 1 = 31 := by
  unfold geoRectMiss; omega

end GeodesicRectangle

/-!
## 9. `P_4 □ P_4` Joint Two-Word Loss `4 · mass ≤ 161 + 2 · x_33`
-/

section P4Grid

/-- Weights `w = (8, 4, 2, 1)` on `Fin 4`. -/
def p4w : Fin 4 → ℕ
  | 0 => 8 | 1 => 4 | 2 => 2 | 3 => 1

/-- Dual weights `8 * alpha = (0, 1, 4, 2)` on `Fin 4`. -/
def p4a : Fin 4 → ℕ
  | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 2

/-- **Theorem 27 (`P_4 □ P_4` Joint Two-Word Loss — Arithmetic Step)**:
    Assuming `x 0 0 = 0` and both numerical floor inequalities, proves
    `4 * mass(x) ≤ 161 + 2 * x 3 3`. (The coordinate-word reduction and
    mass-64 example are written in the manuscript.) -/
theorem p4_grid_two_word_bound (x : Fin 4 → Fin 4 → ℕ)
    (hroot : x 0 0 = 0)
    (hHV : ∑ i : Fin 4, p4w i * ((∑ j : Fin 4, p4w j * x i j) / 8) ≤ 7)
    (hVH : ∑ j : Fin 4, p4w j * ((∑ i : Fin 4, p4w i * x i j) / 8) ≤ 7) :
    4 * (∑ i : Fin 4, ∑ j : Fin 4, x i j) ≤ 161 + 2 * x 3 3 := by
  let r : Fin 4 → ℕ := fun i => (∑ j : Fin 4, p4w j * x i j) / 8
  let s : Fin 4 → ℕ := fun j => (∑ i : Fin 4, p4w i * x i j) / 8
  have hr : ∀ i : Fin 4, ∑ j : Fin 4, p4w j * x i j ≤ 8 * r i + 7 := fun i => by
    dsimp [r]; omega
  have hs : ∀ j : Fin 4, ∑ i : Fin 4, p4w i * x i j ≤ 8 * s j + 7 := fun j => by
    dsimp [s]; omega
  have hr0 := hr 0; have hr1 := hr 1; have hr2 := hr 2; have hr3 := hr 3
  have hs0 := hs 0; have hs1 := hs 1; have hs2 := hs 2; have hs3 := hs 3
  change ∑ i : Fin 4, p4w i * r i ≤ 7 at hHV
  change ∑ j : Fin 4, p4w j * s j ≤ 7 at hVH
  simp only [Fin.sum_univ_four, p4w] at hHV hVH hr0 hr1 hr2 hr3 hs0 hs1 hs2 hs3 ⊢
  linarith

theorem p4_grid_cap45_le_62 (x : Fin 4 → Fin 4 → ℕ)
    (hroot : x 0 0 = 0) (hcap : x 3 3 ≤ 45)
    (hHV : ∑ i : Fin 4, p4w i * ((∑ j : Fin 4, p4w j * x i j) / 8) ≤ 7)
    (hVH : ∑ j : Fin 4, p4w j * ((∑ i : Fin 4, p4w i * x i j) / 8) ≤ 7) :
    ∑ i : Fin 4, ∑ j : Fin 4, x i j ≤ 62 := by
  have hb := p4_grid_two_word_bound x hroot hHV hVH; omega

theorem p4_grid_cap47_le_63 (x : Fin 4 → Fin 4 → ℕ)
    (hroot : x 0 0 = 0) (hcap : x 3 3 ≤ 47)
    (hHV : ∑ i : Fin 4, p4w i * ((∑ j : Fin 4, p4w j * x i j) / 8) ≤ 7)
    (hVH : ∑ j : Fin 4, p4w j * ((∑ i : Fin 4, p4w i * x i j) / 8) ≤ 7) :
    ∑ i : Fin 4, ∑ j : Fin 4, x i j ≤ 63 := by
  have hb := p4_grid_two_word_bound x hroot hHV hVH; omega

/-- Sharp witness at mass 62 (`x_33=45, x_23=x_32=7, x_13=x_31=x_11=1`). -/
def p4Witness62 : Fin 4 → Fin 4 → ℕ
  | 3, 3 => 45 | 2, 3 => 7 | 3, 2 => 7 | 1, 3 => 1 | 3, 1 => 1 | 1, 1 => 1 | _, _ => 0

theorem p4_witness_62_misses_both :
    p4Witness62 0 0 = 0 ∧
    (∑ i : Fin 4, ∑ j : Fin 4, p4Witness62 i j) = 62 ∧
    (∑ i : Fin 4, p4w i * ((∑ j : Fin 4, p4w j * p4Witness62 i j) / 8) ≤ 7) ∧
    (∑ j : Fin 4, p4w j * ((∑ i : Fin 4, p4w i * p4Witness62 i j) / 8) ≤ 7) := by
  simp [Fin.sum_univ_four, p4Witness62, p4w]

end P4Grid

/-!
## 10. Sparse Routing Extra-Arc Bound
-/

section SparseRouting

/-- **Sparse Routing Lemma (numeric layer bound)**:
    If a rooted binary ancestry produces at most `2^(d-2)` receiving sites at depth `d - 1`
    (for `d ≥ 2`), and the bipartite forest layer between depth `d` and `d - 1` is nonempty
    (`c ≥ 1` connected components), then the number of extra outgoing arcs `b - c` satisfies
    `b - c ≤ 2^(d - 2) - 1`. In particular `0` at `d = 2`, `≤ 1` at `d = 3`, `≤ 3` at `d = 4`. -/
theorem sparse_layer_extra_arcs_bound (d b c : ℕ) (hd : 2 ≤ d)
    (hb : b ≤ 2 ^ (d - 2)) (hc : 1 ≤ c) :
    b - c ≤ 2 ^ (d - 2) - 1 := by omega

/-- Binary-tree growth bound: if each layer receives at most twice the previous layer's moves,
    then layer `i ≥ 1` has at most `2^(i - 1)` moves. -/
theorem binary_ancestry_layer_le (m : ℕ → ℕ) (h1 : m 1 ≤ 1)
    (hstep : ∀ i, 1 ≤ i → m (i + 1) ≤ 2 * m i) (i : ℕ) (hi : 1 ≤ i) :
    m i ≤ 2 ^ (i - 1) := by
  induction i with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simpa using h1
    · calc m (n + 1) ≤ 2 * m n := hstep n (by omega)
        _ ≤ 2 * 2 ^ (n - 1) := Nat.mul_le_mul_left 2 (ih (by omega))
        _ = 2 ^ n := by
            have : n = (n - 1) + 1 := by omega
            conv_rhs => rw [this, pow_succ']

end SparseRouting

end PaperY
