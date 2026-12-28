import WideFailure
import ParityExtend
open GraphPebbling.Core GraphPebbling.PaperD WideAll
namespace Parity
set_option maxHeartbeats 1800000

/-- Exact depth grows linearly with the order even among arbitrarily
connected, true-twin-free Class-0 graphs satisfying Strong Target. -/
theorem unbounded (N : Nat) :
    ∃ (X : Type) (_ : DecidableEq X) (H : Graph X) (c : Connected H) (D : Nat),
      N ≤ D ∧ H.order = 2^D ∧ IsTrueTwinFree H ∧ IsKConnected H N ∧
      (∀ r, piRooted H c r 1 = H.order) ∧ (∀ k, piK H c k = k*H.order) ∧
      (∀ B, piDist H c B + supportSize H B ≤ piK H c (mass H B)+1) ∧
      ¬ HasGlobalOdd2PP H c ∧ ¬ HasGlobal2PP H c ∧
      ∃ r, Sharp.MaxFailedScore H r (18*2^(D-3)) ∧
        HasPZL2PP H r H.order ∧
        (∀ k, HasKStepPZL2PP H r H.order k ↔ H.order ≤ 8*k) ∧
        (∀ k, HasExactRootedPrice (Cart H K2Graph) (r,0) k (k*(2*H.order))) := by
  obtain ⟨D,hD,d,p,w,hm,t⟩ := profile_exists N
  have mm := wm hD
  obtain ⟨b,fail,score⟩ := fails hD t
  obtain ⟨pr,rooted⟩ := class_zero (spec:=p) hD
  have e : piK (G p) (conn p hD) 1 = (G p).order := pr
  have f : ¬HasGlobalOdd2PP (G p) (conn p hD) := by
    intro ok
    exact fail (ok .v0 b (by rw [e]; omega))
  have size := tight_order t hD
  have pow : 2^D = 8*m D := pow8 hD
  have a : Blocks.price p.width = 2^D := by
    change 2+sumUp D p.width+6*m D = _
    omega
  refine ⟨V p,inferInstance,G p,conn p hD,D,d,size,
    lambda_true_twin_free D p.width (m D) (m D) hD p.wide (by omega) (by omega),connectivity hD _ w hm,
    rooted,linear hD t,?_,f,?_,.v0,?_,(Blocks.canonical hD p.wide p.star).2,?_,?_⟩
  · intro B
    apply TargetSaving.strong_of_linear
    rw [linear hD t,e]
  · intro ok
    exact fail (ok .v0 b (by rw [e]; have := odd_le_support (G p) b; omega))
  · have z := (Sharp.canonical hD p.wide p.star).1
    change Sharp.MaxFailedScore (G p) .v0 (2*max (G p).order (9*m D)) at z
    rw [show 2*max (G p).order (9*m D) = 18*m D by omega] at z
    exact z
  · intro k
    rw [size]
    have h : HasKStepPZL2PP (G p) .v0 (2^D) k ↔ m D ≤ k :=
      exact_depth hD p.wide p.star a (Nat.le_refl _) k
    rw [h]; omega
  intro k
  have u := (Sharp.prism hD p.wide p.star).1
  change HasRootedUpper (Cart (G p) K2Graph) (.v0,0) 1 (2*(G p).order) at u
  rw [size,Nat.mul_comm 2,←Nat.pow_succ] at u ⊢
  have cc : Connected K2Graph := by
    intro x y; by_cases h : x=y
    · subst y; exact ⟨0,.refl _⟩
    exact ⟨1,.step h (.refl _)⟩
  let height : V p × Fin 2 → Nat := fun x => lambdaLayer x.1 + x.2.val
  have bound (x : V p) : lambdaLayer x ≤ D := by cases x <;> simp [lambdaLayer] <;> omega
  have hi (x) : height x ≤ D+1 := by have := bound x.1; unfold height; omega
  have lip {x y} (a : (Cart (G p) K2Graph).adj x y) : height x ≤ height y+1 := by
    unfold height
    rcases a with ⟨eq,_⟩|⟨eq,adj⟩
    · rw [eq]; omega
    rw [eq]; have := (lambdaLayer_adj_diff hD adj).2; omega
  exact Sharp.linear (Cart_connected (conn p hD) cc) u (.vx,1) height hi lip rfl rfl k
end Parity
