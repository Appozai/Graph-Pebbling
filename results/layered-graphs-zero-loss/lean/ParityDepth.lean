import ParityPlay
import AttachScore
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks
namespace Parity
set_option maxHeartbeats 1200000
variable {D l t : Nat} {s : Fin (D-3) → Nat}
theorem steps (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s) (hl : l ≤ M D)
    (A B : Board (X s l)) (fail : IsOdd2PPFailure (H s l) .v0 (price s) B)
    (eq : mass (H s l) A + mass (H s l) B = 2*price s) :
    let d := ceilHalfMass (H s l) B - price s
    1 ≤ d ∧ d ≤ l ∧ ∃ n ≤ d, ∃ C, ZeroLossReachN (H s l) n B C ∧
      Solves (H s l) (addBoard A (halfFloor C)) .v0 := by
  intro d
  have a := mass_add_odd_eq_two_ceilHalf (H s l) B
  have b := ceilHalfMass_eq_pairSum_add_odd (H s l) B
  have score := fail.2
  have pos : 1 ≤ d := by unfold d; omega
  have big : ceilHalfMass (H s l) B = price s + d := by unfold d; omega
  obtain ⟨good,pairs,apex⟩ := donors hD hs star hl B d pos fail.1 big
  obtain ⟨n,len,C,path,save⟩ := improve A B d good pairs apex
  refine ⟨pos,Nat.le_trans good (count_bonus hl B),n,len,C,path,receivers hD hs star hl _ d ?_ save⟩
  rw [mass_add]
  change mass (H s l) A + pairSum (H s l) C + d = _
  rw [pairs_invariant (J:=H s l) path]; omega

theorem depth (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s) (hl : l ≤ M D) :
    HasKStepPZL2PP (H s l) .v0 (price s) (8*M D+l-price s) := by
  intro A B fail _ eq
  have hi := Sharp.cap hD hs star hl B fail.1
  obtain ⟨pos,_,n,len,C,path,win⟩ := steps hD hs star hl A B fail eq
  exact ⟨n,by omega,C,path,win⟩

theorem canonical (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s) :
    HasKStepPZL2PP (LambdaCanon D s) .v0 (LambdaCanon D s).order (9*M D-(LambdaCanon D s).order) := by
  have e : (LambdaCanon D s).order = price s := by
    unfold LambdaCanon price M; rw [lambda_order]; omega
  rw [e,show 9*M D=8*M D+M D by omega]
  exact depth hD hs star (Nat.le_refl _)

theorem trunc (D t : Nat) (hD : 4 ≤ D) :
    HasKStepPZL2PP (LambdaTrunc D t) .v0 (2^D) (M D-t) := by
  have z := depth hD Attach.std_wide (stdWidths_starCond D) (Nat.sub_le (M D) t)
  have e : 2^D = 8*M D := by
    rw [show 8*M D = 2^(D-3)*2^3 from Nat.mul_comm _ _,←Nat.pow_add,Nat.sub_add_cancel (by omega : 3 ≤ D)]
  rw [Attach.standard_size hD,show 8*M D+(M D-t)-2^D=M D-t by omega] at z
  exact z

theorem mono {V : Type} {J : Graph V} {r : V} {p k b : Nat}
    (a : k ≤ b) (h : HasKStepPZL2PP J r p k) : HasKStepPZL2PP J r p b := by
  intro A B f e m
  obtain ⟨n,le,C,w,g⟩ := h A B f e m
  exact ⟨_,Nat.le_trans le a,C,w,g⟩

theorem standard (D k : Nat) (hD : 4 ≤ D) :
    HasKStepPZL2PP (LambdaStd D) .v0 (2^D) k ↔ 2^(D-3) ≤ k := by
  constructor
  · intro yes
    exact Nat.le_of_not_gt (fun low =>
      (thm_lambda_pzl_step_lower_bound D hD).2.1 (mono (by omega) yes))
  intro ge
  exact mono ge (trunc D 0 hD)

open Attach
theorem attached_steps {J : Graph (Y s l t)} (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j)
    (star : StarWidthCond D s) (hl : l ≤ M D) (e : Ext J) (A B : Board (Y s l t))
    (fail : IsOdd2PPFailure J (.inl .v0) (price s+t) B)
    (h : 2*(price s+t) ≤ mass J A + mass J B) :
    let d := ceilHalfMass J B - (price s+t)
    1 ≤ d ∧ d ≤ l ∧ ∃ n ≤ d, ∃ C, ZeroLossReachN J n B C ∧
      Solves J (addBoard A (halfFloor C)) (.inl .v0) := by
  intro d
  have a := mass_add_odd_eq_two_ceilHalf J B
  have b := ceilHalfMass_eq_pairSum_add_odd J B
  have score := fail.2
  have pos : 1 ≤ d := by unfold d; omega
  have big : ceilHalfMass J B = price s+t+d := by unfold d; omega
  obtain ⟨good,pool,apex⟩ := excess hD hs star hl e B d pos fail.1 (Nat.le_of_eq big.symm)
  obtain ⟨n,len,C,path,save⟩ := Parity.improve (main A) (main B) d good pool apex
  have play := lift_zero e (side B) path
  rw [blend_id] at play
  refine ⟨pos,Nat.le_trans good (count_bonus hl _),n,len,_,play,accept hD hs star hl e _ d ?_ save⟩
  rw [mass_add]
  change _ ≤ mass J A + pairSum J (blend C (side B)) + d
  rw [pairs_invariant play]; omega

theorem attached {J : Graph (Y s l t)} (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j)
    (star : StarWidthCond D s) (hl : l ≤ M D) (e : Ext J) :
    HasKStepPZL2PP J (.inl .v0) (price s+t) (8*M D+l-price s) := by
  intro A B fail _ eq
  have hi := Sharp.side_cap hD hs star hl e B fail.1
  obtain ⟨pos,_,n,len,C,path,win⟩ := attached_steps hD hs star hl e A B fail (Nat.le_of_eq eq.symm)
  exact ⟨n,by omega,C,path,win⟩
end Parity
