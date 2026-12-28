import OccupiedPrism
import WideFailure
open GraphPebbling.Core GraphPebbling.PaperD WideAll
namespace Spectrum
set_option maxHeartbeats 2000000
variable {D : Nat}

theorem raise_width (p : Profile D) (hD : 4 ≤ D) (q : Nat) :
    ∃ s : Profile D, (∀ j, p.width j ≤ s.width j) ∧
      sumUp D s.width = sumUp D p.width + q := by
  let i : Fin (D-3) := ⟨0,by omega⟩
  let f j := p.width j + (if j=i then q else 0)
  have le (j) : p.width j ≤ f j := Nat.le_add_right _ _
  have st : StarWidthCond D f := by
    intro mask pos
    apply Nat.le_trans (p.star mask pos)
    apply total_le_total
    intro j _
    split
    · exact le j
    exact Nat.le_refl _
  refine ⟨⟨f,fun j => Nat.le_trans (p.wide j) (le j),st⟩,le,?_⟩
  change total (List.finRange (D-3)) f = total (List.finRange (D-3)) p.width + q
  unfold f
  rw [total_add,total_ite_eq (List.nodup_finRange _) (List.mem_finRange i)]

/-- Every even minimum depth can coexist with arbitrary vertex connectivity
and a failed support score at least 36/17 times the global price. -/
theorem realize (K b : Nat) :
    ∃ (X : Type) (_ : DecidableEq X) (J : Graph X) (c : Connected J) (r : X),
      IsTrueTwinFree J ∧ IsKConnected J K ∧ piK J c 1 = J.order ∧
      (∀ x, piRooted J c x 1 = J.order) ∧
      (∀ k, HasKStepPZL2PP J r J.order k ↔ 2*b ≤ k) ∧
      HasExactRootedPrice (Cart J K2Graph) (r,0) 1 (2*J.order) ∧
      ¬ HasGlobalOdd2PP J c ∧ ¬ HasGlobal2PP J c ∧
      ∃ B, ¬ Delivers J B r 2 ∧
        17*(mass J B+oddCount J B) = 36*(J.order+b) ∧
        mass J B + supportSize J B = mass J B + oddCount J B ∧
        ∀ C, ¬ Delivers J C r 2 → mass J C+supportSize J C ≤ mass J B+oddCount J B := by
  obtain ⟨D,hD,_,p,w,h,t⟩ := profile_exists (K+4*b)
  have hm := wm hD
  have even : m D = 2*2^(D-4) := by
    unfold m; rw [show D-3=D-4+1 by omega,Nat.pow_succ,Nat.mul_comm]
  let q := 2^(D-4)-b
  have qq : 2*q+2*b=m D := by unfold q; omega
  obtain ⟨s,v,z⟩ := raise_width p hD q
  have sz : (G s).order = 8*m D+q := by rw [order,z]; omega
  have connK := connectivity (spec:=s) hD K (fun i => Nat.le_trans (by have := w i; omega) (v i)) (by omega)
  obtain ⟨g,roots⟩ := exact_profile hD s.width s.wide s.star (conn s hD)
  have a : piK (G s) (conn s hD) 1 = (G s).order := g
  have sc : Occupied.SharpScores (G s) .v0 (9*m D) := by
    have e : Occupied.score s.width (m D) = 9*m D := by
      change max (G s).order (8*m D+m D) = _
      omega
    rw [←e]
    exact Occupied.exact_scores hD s.wide s.star (Nat.le_refl _)
  obtain ⟨B,f,x,y⟩ := sc.2.2
  refine ⟨V s,inferInstance,G s,conn s hD,.v0,
    lambda_true_twin_free D s.width (m D) (m D) hD s.wide (by omega) (by omega),connK,a,roots,?_,
    Sharp.prism hD s.wide s.star,?_,?_,B,f,by omega,by omega,?_⟩
  · intro k
    have e : HasKStepPZL2PP (G s) .v0 (G s).order k ↔ 17*m D-2*(G s).order ≤ k :=
      Width.canonical hD s.wide s.star k
    rw [e]; omega
  · intro ok; exact f (ok .v0 B (by rw [a]; omega))
  · intro ok; exact f (ok .v0 B (by rw [a]; omega))
  intro C fail; rw [x]; exact sc.2.1 C fail
end Spectrum
