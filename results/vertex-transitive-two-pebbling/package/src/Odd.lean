import Far
import OddArith
/- The rounding-aware join. `X` touches `P`, `Y` touches `Q`, and `X`, `Y` touch each other. Pairs may
   cross between `X` and `Y` before they leave, so nothing is lost twice on that edge. The cost is
   4(f + 2g - 2)/3 rounded down, plus |X| + |Y| + 1: exactly the price of the odd cycles. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Spare Linked Chain Root Middle
namespace Odd
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V : Type} [DecidableEq V] {H : Graph V} {P Q X Y : V → Prop} {r q : V} {f g a b F : Nat}

theorem cut2 (B : Board V) (h : On (fun v => P v ∨ Q v) B) : ∃ B1 B2, On P B1 ∧ On Q B2 ∧ B = addBoard B1 B2 ∧
    mass H B = mass H B1 + mass H B2 ∧ supportSize H B = supportSize H B1 + supportSize H B2 := by
  classical
  refine ⟨fun v => if P v then B v else 0, fun v => if P v then 0 else B v, fun v n => ?_, fun v n => ?_, ?_, ?_, ?_⟩
  · by_cases i : P v
    · exact i
    · simp [i] at n
  · by_cases i : P v
    · simp [i] at n
    · simp [i] at n; exact (h v n).resolve_left i
  · funext v; by_cases i : P v <;> simp [addBoard, i]
  · unfold mass; rw [← total_add]; apply total_congr; intro v _; by_cases i : P v <;> simp [i]
  · rw [support_count, support_count, support_count]; unfold mass; rw [← total_add]
    apply total_congr; intro v _; by_cases i : P v <;> simp [i]

theorem pairs_mono {A B : Board V} (h : leBoard A B) : pairSum H A ≤ pairSum H B :=
  total_le_total fun v _ => Nat.div_le_div_right (h v)

theorem pairs_support (A : Board V) : pairSum H A + supportSize H A ≤ mass H A := by
  rw [support_count]; unfold mass pairSum; rw [← total_add]
  apply total_le_total; intro v _; split <;> omega

theorem addBoard_comm (A B : Board V) : addBoard A B = addBoard B A := by
  funext v; exact Nat.add_comm _ _

theorem send {f m e : Nat} (h : f - m ≤ e) : f ≤ m + (e - (e - (f - m))) := by omega
theorem borrow {f m x j p a : Nat} (u : x + j ≤ 2 * p + a) (l : 2 * (f - m) + a ≤ x + j + 1) : f ≤ m + p := by omega

theorem covers_trans {A B C : Board V} (h : CoversDist H A B) (k : CoversDist H B C) : CoversDist H A C := by
  obtain ⟨Z, p, z⟩ := h
  obtain ⟨W, q, w⟩ := coversDist_mono H z k
  exact ⟨W, reach_trans p q, w⟩

/-- `j` pairs of `Y` cross to `X`; then `X` empties into `P` and the rest of `Y` into `Q`. -/
theorem cross (xp : ∀ v, X v → ∃ w, P w ∧ H.adj v w) (yq : ∀ v, Y v → ∃ w, Q w ∧ H.adj v w)
    (yx : ∀ v, Y v → ∃ w, X w ∧ H.adj v w) (few : ∀ B, On X B → supportSize H B ≤ a)
    {A C : Board V} (oA : On X A) (oC : On Y C) (j : Nat) (h : j ≤ pairSum H C) :
    ∃ T U, On P T ∧ On Q U ∧ mass H A + j ≤ 2 * mass H T + a ∧ pairSum H A ≤ mass H T ∧
      mass H U = pairSum H C - j ∧ CoversDist H (addBoard A C) (addBoard T U) := by
  obtain ⟨C1, C2, s, p1, p2⟩ := take (H := H) C j h
  obtain ⟨T1, o1, m1, c1⟩ := sweep_on yx (oC.sub (C := C1) fun v => by rw [← s]; simp [addBoard])
  obtain ⟨U, oU, mU, cU⟩ := sweep_on yq (oC.sub (C := C2) fun v => by rw [← s]; simp [addBoard])
  have o3 := on_add oA o1
  obtain ⟨T, oT, mT, cT⟩ := sweep_on xp o3
  have h1 := mass_pairs (H := H) (addBoard A T1)
  have h2 := few _ o3
  have h3 := pairs_mono (H := H) (A := A) (B := addBoard A T1) fun v => by simp [addBoard]
  rw [mass_add] at h1
  refine ⟨T, U, oT, oU, by omega, by omega, by omega, ?_⟩
  have e : addBoard A C = addBoard (addBoard A C1) C2 := by
    rw [← s]; funext v; simp only [addBoard]; omega
  rw [e]
  exact coversDist_add H (covers_trans (coversDist_add H ⟨_, .refl _, leBoard_refl _⟩ c1) cT) cU

/-- **The rounding-aware join.** -/
theorem join (p : Ready H P r f) (o : Ready H Q q g) (gate : H.adj q r) (fp : 0 < f) (gp : 0 < g)
    (xp : ∀ v, X v → ∃ w, P w ∧ H.adj v w) (yq : ∀ v, Y v → ∃ w, Q w ∧ H.adj v w)
    (xy : ∀ v, X v → ∃ w, Y w ∧ H.adj v w) (yx : ∀ v, Y v → ∃ w, X w ∧ H.adj v w)
    (fx : ∀ B, On X B → supportSize H B ≤ a) (fy : ∀ B, On Y B → supportSize H B ≤ b)
    (hF : 4 * (f + 2 * g - 2) < 3 * (F - a - b)) (ha : a + b < F) :
    Ready H (fun v => (P v ∨ Q v) ∨ (X v ∨ Y v)) r F := by
  have cut : ∀ B, On (fun v => (P v ∨ Q v) ∨ (X v ∨ Y v)) B → ∃ B1 B2 A C, On P B1 ∧ On Q B2 ∧ On X A ∧ On Y C ∧
      B = addBoard (addBoard B1 B2) (addBoard A C) ∧
      mass H B = mass H B1 + mass H B2 + mass H A + mass H C ∧
      supportSize H B = supportSize H B1 + supportSize H B2 + supportSize H A + supportSize H C := by
    intro B h
    obtain ⟨L, R, l, u, e, m, s⟩ := cut2 (H := H) (P := fun v => P v ∨ Q v) (Q := fun v => X v ∨ Y v) B h
    obtain ⟨B1, B2, o1, o2, e1, m1, s1⟩ := cut2 (H := H) L l
    obtain ⟨A, C, o3, o4, e2, m2, s2⟩ := cut2 (H := H) R u
    exact ⟨B1, B2, A, C, o1, o2, o3, o4, by rw [e, e1, e2], by omega, by omega⟩
  -- moving `A + C` onto `T + U` is enough
  have use : ∀ {B1 B2 A C T U : Board V} {t}, CoversDist H (addBoard A C) (addBoard T U) →
      Delivers H (addBoard (addBoard B1 T) (addBoard B2 U)) r t →
      Delivers H (addBoard (addBoard B1 B2) (addBoard A C)) r t := by
    intro B1 B2 A C T U t c d
    refine covers_delivers (coversDist_add H ⟨_, .refl _, leBoard_refl _⟩ c) ?_
    exact delivers_mono H (fun v => by simp only [addBoard]; omega) d
  have left : ∀ {L R : Board V} {t}, Delivers H L r t → Delivers H (addBoard L R) r t := fun d =>
    delivers_mono H (fun v => by simp only [addBoard]; omega) d
  have right : ∀ {L R : Board V} {t}, Delivers H R r t → Delivers H (addBoard L R) r t := fun d =>
    delivers_mono H (fun v => by simp only [addBoard]; omega) d
  have twoQ : ∀ A, On Q A → 2 * g ≤ mass H A → Delivers H A q 2 := fun A oa m => by
    have := support_pos (H := H) A (by omega)
    exact o.two A oa (by unfold score; omega)
  have fourQ : ∀ A, On Q A → 4 * g + 1 ≤ score H A → Delivers H A r 2 := fun A oa m => by
    obtain ⟨W, R, le, w, pr⟩ := spare_on o g A oa (by omega)
    have w' := twoQ R (oa.sub fun v => by have := le v; simp only [addBoard] at this; omega)
      (by have := pairs_mass (H := H) R; omega)
    exact (delivers_split H _ r 1 1).mpr ⟨W, R, le, near_two gate w, near_two gate w'⟩
  -- facts about one part
  have facts : ∀ A : Board V, mass H A ≤ 2 * pairSum H A + supportSize H A ∧
      pairSum H A + supportSize H A ≤ mass H A := fun A => ⟨mass_pairs A, pairs_support A⟩
  refine ⟨fun B h => ?_, fun B h m => ?_, fun B h m => ?_⟩
  · obtain ⟨B1, B2, A, C, o1, o2, o3, o4, _, _, s⟩ := cut B h
    have := p.size B1 o1; have := o.size B2 o2; have := fx A o3; have := fy C o4
    clear use left right twoQ fourQ facts cut
    omega
  · obtain ⟨B1, B2, A, C, o1, o2, o3, o4, e, mm, _⟩ := cut B h
    subst e; rw [mm] at m
    obtain ⟨T, U, oT, oU, t1, _, _, c⟩ := cross xp yq yx fx o3 o4 _ (Nat.le_refl _)
    obtain ⟨U', T', oU', oT', t1', _, _, c'⟩ := cross yq xp xy fy o4 o3 _ (Nat.le_refl _)
    rw [addBoard_comm C A, addBoard_comm U' T'] at c'
    rcases one_arith hF ha (facts A).1 (fx A o3) (facts C).1 (fy C o4) t1 t1' m with w | w
    · exact use c (left (p.one _ (on_add o1 oT) (by rw [mass_add]; exact w)))
    · exact use c' (right (near_two gate (twoQ _ (on_add o2 oU') (by rw [mass_add]; exact w))))
  · obtain ⟨B1, B2, A, C, o1, o2, o3, o4, e, mm, ss⟩ := cut B h
    subst e
    have m' : 2 * F + 1 ≤ (mass H B1 + supportSize H B1) + (mass H B2 + supportSize H B2) +
        (mass H A + supportSize H A) + (mass H C + supportSize H C) := by
      unfold score at m; rw [mm, ss] at m; clear use left right twoQ fourQ facts cut hF ha; omega
    apply Classical.byContradiction; intro no
    have pwin : ∀ T, On P T → ¬ (2 * f + 1 ≤ score H B1 + mass H T ∨ 2 * f ≤ mass H B1 + mass H T) →
        mass H B1 + supportSize H B1 + mass H T ≤ 2 * f ∧ mass H B1 + mass H T < 2 * f := fun T _ n => by
      have s : score H B1 = mass H B1 + supportSize H B1 := rfl
      rw [s] at n
      exact ⟨by apply Nat.le_of_not_lt; intro l; exact n (.inl l), by apply Nat.lt_of_not_le; intro l; exact n (.inr l)⟩
    have big : ∀ (D T : Board V) (c : Nat), 0 < c → 2 * c + 1 ≤ score H D + mass H T ∨ 2 * c ≤ mass H D + mass H T →
        2 * c + 1 ≤ score H (addBoard D T) := by
      intro D T c c0 h
      rcases h with h | h
      · exact Nat.le_trans h (score_add D T)
      · have e := mass_add (G := H) D T
        have := support_pos (H := H) (addBoard D T) (by omega)
        unfold score; omega
    obtain ⟨T, U, oT, oU, t1, t2, _, c⟩ := cross xp yq yx fx o3 o4 _ (Nat.le_refl _)
    obtain ⟨U', T', oU', oT', t1', _, _, c'⟩ := cross yq xp xy fy o4 o3 _ (Nat.le_refl _)
    rw [addBoard_comm C A, addBoard_comm U' T'] at c'
    have P2 := pwin T oT fun w => no (use c (left (p.two _ (on_add o1 oT) (big B1 T f fp w))))
    have Q2 : mass H B2 + supportSize H B2 + mass H U' ≤ 4 * g ∧ mass H B2 + mass H U' < 4 * g := by
      have n : ¬ (2 * (2 * g) + 1 ≤ score H B2 + mass H U' ∨ 2 * (2 * g) ≤ mass H B2 + mass H U') := fun w =>
        no (use c' (right (fourQ _ (on_add o2 oU') (by
          have := big B2 U' (2 * g) (by omega) w; omega))))
      have s : score H B2 = mass H B2 + supportSize H B2 := rfl
      rw [s] at n
      constructor
      · apply Nat.le_of_not_lt; intro l; exact n (.inl (by omega))
      · apply Nat.lt_of_not_le; intro l; exact n (.inr (by omega))
    have both : ∀ T U, On P T → On Q U → CoversDist H (addBoard A C) (addBoard T U) →
        f ≤ mass H B1 + mass H T → mass H B2 + mass H U < 2 * g := fun T U oT oU c w => by
      apply Nat.lt_of_not_le; intro l
      exact no (use c ((delivers_split H _ r 1 1).mpr ⟨_, _, leBoard_refl _,
        p.one _ (on_add o1 oT) (by rw [mass_add]; exact w),
        near_two gate (twoQ _ (on_add o2 oU) (by rw [mass_add]; exact l))⟩))
    refine two_arith gp hF ha (facts A).1 (fx A o3) (facts A).2 (facts C).1 (fy C o4) (facts C).2
      (support_mass B1) (support_mass B2) (p.size B1 o1) t1 t2 t1' m' P2.1 P2.2 Q2.1 Q2.2 (fun h => ?_) (fun j h l => ?_)
    · obtain ⟨U1, T1, oU1, oT1, u1, _, u3, c1⟩ := cross yq xp xy fy o4 o3 (pairSum H A - (f - mass H B1)) (Nat.sub_le _ _)
      rw [addBoard_comm C A, addBoard_comm U1 T1] at c1
      exact ⟨_, u1, both T1 U1 oT1 oU1 c1 (by rw [u3]; exact send h)⟩
    · obtain ⟨T1, U1, oT1, oU1, u1, _, u3, c1⟩ := cross xp yq yx fx o3 o4 j h
      have := both T1 U1 oT1 oU1 c1 (borrow u1 l)
      rwa [u3] at this
end Odd
#print axioms Odd.join
