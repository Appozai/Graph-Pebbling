import BlockHeavy
open GraphPebbling.Core GraphPebbling.PaperD BlockCost
namespace Blocks
set_option maxHeartbeats 1600000
variable {D l : Nat} {s : Fin (D-3) → Nat}

theorem pairs_invariant {Y : Type} [DecidableEq Y] {J : Graph Y} {B C : Board Y} {n : Nat}
    (p : ZeroLossReachN J n B C) : pairSum J C = pairSum J B := by
  induction p with
  | zero => rfl
  | @succ n A C F old step ih =>
    obtain ⟨u,v,e,_,odd,hu,hv,rest⟩ := step
    have ne : u ≠ v := fun h => by subst v; exact J.irrefl _ e
    have eq : addBoard (halfFloor F) (single u 1) = addBoard (halfFloor C) (single v 1) := by
      funext x
      by_cases a : x=u
      · subst x; simp [halfFloor,addBoard,single,ne]; omega
      by_cases b : x=v
      · subst x; simp [halfFloor,addBoard,single,Ne.symm ne]; omega
      simp [halfFloor,addBoard,single,a,b,rest x a b]
    have w := congrArg (mass J) eq
    rw [mass_add,mass_add,mass_single,mass_single] at w
    exact (Nat.add_right_cancel w).trans ih

theorem count_bonus (hl : l ≤ M D) (B : Board (X s l)) :
    total (rows B) Row.bonus ≤ l := by
  have q : total (rows B) Row.hasSingle = l := by
    unfold rows
    rw [sum_map]
    have e := Donor.extend_sum hl (fun _ => 1)
    simpa [Row.hasSingle,row,total_const,ids] using e
  exact Nat.le_trans (total_le_total (fun x _ => x.caps.1)) (Nat.le_of_eq q)

theorem steps (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s) (hl : l ≤ M D)
    (A B : Board (X s l)) (fail : IsOdd2PPFailure (H s l) .v0 (price s) B)
    (eq : mass (H s l) A + mass (H s l) B = 2*price s) :
    let d := ceilHalfMass (H s l) B - price s
    1 ≤ d ∧ d ≤ l ∧ ∃ n ≤ 2*d, ∃ C, ZeroLossReachN (H s l) n B C ∧
      Solves (H s l) (addBoard A (halfFloor C)) .v0 := by
  intro d
  have a := mass_add_odd_eq_two_ceilHalf (H s l) B
  have b := ceilHalfMass_eq_pairSum_add_odd (H s l) B
  have score := fail.2
  have pos : 1 ≤ d := by unfold d; omega
  have big : ceilHalfMass (H s l) B = price s + d := by unfold d; omega
  obtain ⟨good,pairs,apex⟩ := donors hD hs star hl B d pos fail.1 big
  obtain ⟨n,len,C,path,save⟩ := improve A B d pos good pairs apex
  refine ⟨pos,Nat.le_trans good (count_bonus hl B),n,len,C,path,receivers hD hs star hl _ d ?_ save⟩
  rw [mass_add]
  change mass (H s l) A + pairSum (H s l) C + d = _
  rw [pairs_invariant (J:=H s l) path]
  omega

theorem all_donors (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s) (hl : l ≤ M D) :
    HasKStepPZL2PP (H s l) .v0 (price s) (2*l) ∧ HasPZL2PP (H s l) .v0 (price s) := by
  have k : HasKStepPZL2PP (H s l) .v0 (price s) (2*l) := by
    intro A B fail _ eq
    obtain ⟨_,cap,n,le,C,p,sol⟩ := steps hD hs star hl A B fail eq
    exact ⟨n,by omega,C,p,sol⟩
  refine ⟨k,?_⟩
  intro A B fail a eq
  obtain ⟨_,_,C,p,sol⟩ := k A B fail a eq
  exact ⟨C,zeroLossReachN_to_zeroLossReach p,sol⟩

/-- All failing donors, arbitrary receiver, no subset hypothesis. -/
theorem canonical (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s) :
    HasKStepPZL2PP (LambdaCanon D s) .v0 (LambdaCanon D s).order (2*2^(D-3)) ∧
    HasPZL2PP (LambdaCanon D s) .v0 (LambdaCanon D s).order := by
  have e : (LambdaCanon D s).order = price s := by
    unfold LambdaCanon price M; rw [lambda_order]; omega
  rw [e]
  exact all_donors hD hs star (Nat.le_refl _)

theorem truncated (D t : Nat) (hD : 4 ≤ D) :
    HasKStepPZL2PP (LambdaTrunc D t) .v0 (2^D) (2*(2^(D-3)-t)) ∧
    HasPZL2PP (LambdaTrunc D t) .v0 (2^D) := by
  have wide (j : Fin (D-3)) : 2 ≤ stdWidths D j :=
    Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ j.val+1 by omega)
  have e : price (stdWidths D) = 2^D := by
    have h := sumUp_stdWidths D hD
    rw [show D-2=D-3+1 by omega,Nat.pow_succ] at h
    have a : 2^D = 8*M D := by
      rw [show 8*M D = 2^(D-3)*2^3 from Nat.mul_comm _ _,←Nat.pow_add,Nat.sub_add_cancel (by omega : 3 ≤ D)]
    unfold price; unfold M at *; omega
  rw [←e]
  exact all_donors hD wide (stdWidths_starCond D) (Nat.sub_le _ _)

theorem standard (D : Nat) (hD : 4 ≤ D) :
    HasPZL2PP (LambdaStd D) .v0 (2^D) ∧
    HasKStepPZL2PP (LambdaStd D) .v0 (2^D) (2*2^(D-3)) ∧
    ¬ HasKStepPZL2PP (LambdaStd D) .v0 (2^D) (2^(D-3)-1) :=
  ⟨(truncated D 0 hD).2,(truncated D 0 hD).1,(thm_lambda_pzl_step_lower_bound D hD).2.1⟩
end Blocks
