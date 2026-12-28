import WidePrice
open GraphPebbling.Core GraphPebbling.PaperD
namespace WideAll
set_option maxHeartbeats 1300000
variable {D : Nat} {spec : Profile D}

theorem connectivity (hD : 4 ≤ D) (K : Nat)
    (hw : ∀ i, K ≤ spec.width i) (hm : K ≤ m D+m D) : IsKConnected (G spec) K := by
  have wm' := wm hD
  have hg := (lambda_kappa_eq_min D spec.width (m D) (m D) hD spec.wide (by omega) (by omega)).1
  have h : K ≤ lambdaKappa D spec.width (m D) (m D) := by
    suffices ∀ (l : List (Fin (D-3))) (a : Nat), K ≤ a →
        K ≤ l.foldl (fun acc j => min acc (spec.width j)) a from this _ _ hm
    intro l
    induction l with
    | nil => exact fun _ ha => ha
    | cons i t ih => intro a ha; exact ih _ (Nat.le_min.mpr ⟨ha,hw i⟩)
  exact ⟨Nat.le_trans (Nat.succ_le_succ h) hg.1,fun S hs => hg.2 S (Nat.lt_of_lt_of_le hs h)⟩

theorem growth (n : Nat) : 2*n+4 ≤ 2^(n+2) := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ _ (n.succ+1),show n.succ+1=n+2 by omega]; omega

theorem profile_exists (N : Nat) :
    ∃ D : Nat, 4 ≤ D ∧ N ≤ D ∧ ∃ spec : Profile D,
      (∀ i, N ≤ spec.width i) ∧ N ≤ m D+m D ∧ 2+sumUp D spec.width = 2*m D := by
  let d := 2^(N+2)
  let k := 2^(d+1-(N+2))
  let D := d+3
  have bd : 2*N+4 ≤ d := growth N
  have hD : D-3 = d := Nat.add_sub_cancel _ _
  have eq : (D-3)*k = 2^(D-3+1) := by
    rw [hD]
    change 2^(N+2)*2^(d+1-(N+2)) = _
    rw [←Nat.pow_add,show N+2+(d+1-(N+2)) = d+1 by omega]
  have bk : d ≤ k := Nat.pow_le_pow_right (n:=2) (by decide) (show N+2 ≤ d+1-(N+2) by omega)
  have mk : d ≤ m D := Nat.pow_le_pow_right (n:=2) (by decide) (show N+2 ≤ D-3 by omega)
  let i : Fin (D-3) := ⟨0,by omega⟩
  have large (j : Fin (D-3)) : N+2 ≤ trim i k j := by unfold trim; split <;> omega
  let spec : Profile D := ⟨trim i k,fun j => Nat.le_trans (by omega) (large j),trim_star i k eq⟩
  refine ⟨D,by omega,by omega,spec,fun j => Nat.le_trans (by omega) (large j),by omega,?_⟩
  have a := sum_trim i k (by omega)
  rw [eq,Nat.pow_succ] at a
  change 2 + total (List.finRange (D-3)) (trim i k) = 2*2^(D-3)
  omega

/-- The same factor has arbitrarily high connectivity, every rooted price
equal to its order, Strong Target, and an odd-score excess of a quarter
of its order over the threshold 2*pi with no two-delivery. -/
theorem unbounded (N : Nat) :
    ∃ (X : Type) (_ : DecidableEq X) (H : Graph X) (c : Connected H) (D : Nat),
      N ≤ D ∧ H.order = 2^D ∧ IsTrueTwinFree H ∧ IsKConnected H N ∧
      (∀ r, piRooted H c r 1 = H.order) ∧ (∀ k, piK H c k = k*H.order) ∧
      (∀ B, piDist H c B + supportSize H B ≤ piK H c (mass H B)+1) ∧
      ¬ HasGlobalOdd2PP H c ∧ ¬ HasGlobal2PP H c ∧
      ∃ (r : X) (B : Board X), ¬ Delivers H B r 2 ∧
        4*(mass H B + oddCount H B) = 9*piK H c 1 := by
  obtain ⟨D,hD,d,p,w,hm,t⟩ := profile_exists N
  have mm := wm hD
  obtain ⟨b,fail,score⟩ := fails hD t
  obtain ⟨price,rooted⟩ := class_zero (spec:=p) hD
  have e : piK (G p) (conn p hD) 1 = (G p).order := price
  have f : ¬HasGlobalOdd2PP (G p) (conn p hD) := by
    intro ok
    exact fail (ok .v0 b (by rw [e]; omega))
  refine ⟨V p,inferInstance,G p,conn p hD,D,d,tight_order t hD,
    lambda_true_twin_free D p.width (m D) (m D) hD p.wide (by omega) (by omega),connectivity hD _ w hm,
    rooted,linear hD t,?_,f,?_,.v0,b,fail,?_⟩
  · intro B
    apply TargetSaving.strong_of_linear
    rw [linear hD t,e]
  · intro ok
    exact fail (ok .v0 b (by rw [e]; have := odd_le_support (G p) b; omega))
  · rw [e,score,order,t]; omega
end WideAll
