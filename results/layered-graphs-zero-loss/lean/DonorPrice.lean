import DonorPack
open GraphPebbling.Core GraphPebbling.PaperD
namespace Donor
set_option maxHeartbeats 1200000
variable {D l q p : Nat} {s : Fin (D-3) → Nat}
abbrev m (D : Nat) := 2^(D-3)
abbrev G {D : Nat} (s : Fin (D-3) → Nat) (l : Nat) := LambdaTTF D s (m D) l
abbrev X {D : Nat} (s : Fin (D-3) → Nat) (l : Nat) := V s (m D) l
variable {S : X s l → Bool} {A : Board (X s l)}

theorem to_top (hs : ∀ j, 2 ≤ s j) (j : Fin (D-3)) (t : Fin (s j)) :
    WalkLen (G s l) (.up j t) .v0 (j.val+1) := by
  obtain ⟨k,hk⟩ := j
  induction k with
  | zero => exact .step (by simp [G,LambdaTTF,lambdaAdjBool]) (.refl _)
  | succ k ih =>
    let i : Fin (D-3) := ⟨k,by omega⟩
    let a : Fin (s i) := ⟨0,by have := hs i; omega⟩
    exact .step (v:=.up i a) (by simp [G,LambdaTTF,lambdaAdjBool,i]) (ih _ a)

theorem enough (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (hl : l ≤ m D)
    (cost : 5*m D ≤ q+botSetSize S) : Delivers (G s l) (lambdaBqS q S) .v0 2 := by
  let j : Fin (D-3) := ⟨D-4,by omega⟩
  let a : Fin (s j) := ⟨0,by have := hs j; omega⟩
  have e (i) : (G s l).adj (.mid i) (.up j a) := by
    simp only [G,LambdaTTF,lambdaAdjBool,decide_eq_true_eq,j]; omega
  have h := collect (List.finRange (m D)) (part S) (fun i => play S i e)
  rw [List.length_finRange] at h
  apply delivers_mono _ (within hl S q cost)
  obtain ⟨B,g,hb⟩ := delivers_of_walkLen (G s l) (B:=single (.up j a) (2*m D)) (k:=2)
    (to_top hs j a) (by simp [m,j,single,show D-4+1=D-3 by omega])
  exact ⟨B,reach_trans h g,hb⟩

theorem tight (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (hl : l ≤ m D) (lo : 2*m D ≤ q) :
    Delivers (G s l) (lambdaBqS q S) .v0 2 ↔ 5*m D ≤ q+botSetSize S := by
  refine ⟨?_,enough hD hs hl⟩
  intro win
  apply Nat.le_of_not_gt
  intro low
  have f : ∀ l' t, l' = m D - t → t ≤ m D →
      ∀ S' : X s l' → Bool, q+botSetSize S' < 5*m D → ¬ Delivers (G s l') (lambdaBqS q S') .v0 2 := by
    intro l' t eq ht S' k
    subst l'
    exact (thm_lambda_single_delivery_bound D t s hD hs ht q S' lo (by unfold m at *; omega)).2
  exact f l (m D-l) (by omega) (by omega) S low win

theorem subset (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (hl : l ≤ m D) (hp : 8*m D ≤ p) (hp' : 2+sumUp D s+6*m D ≤ p)
    (fail : IsOdd2PPFailure (G s l) .v0 p (lambdaBqS q S)) (zero : A .v0 = 0)
    (eq : mass (G s l) A + mass (G s l) (lambdaBqS q S) = 2*p) :
    ZeroLift.Wins (G s l) .v0 A (lambdaBqS q S) := by
  have cut : q+botSetSize S < 5*m D := Nat.lt_of_not_ge fun h => fail.1 (enough hD hs hl h)
  have score := fail.2
  obtain ⟨ma,od⟩ := lambdaBqS_mass_and_odd q S
  change mass (G s l) (lambdaBqS q S) = 3*m D + l + botSetSize S + (2*q+1) at ma
  change oddCount (G s l) (lambdaBqS q S) + botSetSize S = 3*m D + l + 1 at od
  have lo : 3*m D+l ≤ q := by omega
  have bud : 2+sumUp D s+4*m D+l ≤ mass (G s l) A + q := by omega
  apply ZeroLift.mono _ (Receiver.budget D s hD hs star l q lo A zero bud)
  intro x
  cases x <;> simp [lambdaBqS] <;> split <;> decide

theorem canonical (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (q : Nat) (S : X s (m D) → Bool) (A : Board (X s (m D)))
    (fail : IsOdd2PPFailure (LambdaCanon D s) .v0 (LambdaCanon D s).order (lambdaBqS q S))
    (zero : A .v0 = 0)
    (eq : mass (LambdaCanon D s) A + mass (LambdaCanon D s) (lambdaBqS q S) = 2*(LambdaCanon D s).order) :
    ∃ B, ZeroLossReach (LambdaCanon D s) (lambdaBqS q S) B ∧
      Solves (LambdaCanon D s) (addBoard A (halfFloor B)) .v0 := by
  have size : (LambdaCanon D s).order = 2+sumUp D s+6*m D := by
    unfold LambdaCanon m; rw [lambda_order]; omega
  have pos : 0 < total (List.finRange (D-3)) (fun _ => 1) := by simp [total_const]; omega
  have bound : 2^(D-3+1)-2 ≤ sumUp D s := by
    simpa [total_const,sumUp] using star (fun _ => true) (by simpa using pos)
  rw [Nat.pow_succ] at bound
  apply subset hD hs star (Nat.le_refl _) _ (Nat.le_of_eq size.symm) fail zero eq
  unfold m at *; omega

theorem truncated (D t : Nat) (hD : 4 ≤ D) (q : Nat) (S : X (stdWidths D) (m D-t) → Bool)
    (A : Board (X (stdWidths D) (m D-t)))
    (fail : IsOdd2PPFailure (LambdaTrunc D t) .v0 (2^D) (lambdaBqS q S))
    (zero : A .v0 = 0)
    (eq : mass (LambdaTrunc D t) A + mass (LambdaTrunc D t) (lambdaBqS q S) = 2*2^D) :
    ∃ B, ZeroLossReach (LambdaTrunc D t) (lambdaBqS q S) B ∧
      Solves (LambdaTrunc D t) (addBoard A (halfFloor B)) .v0 := by
  have wide (j : Fin (D-3)) : 2 ≤ stdWidths D j :=
    Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ j.val+1 by omega)
  have e : 2^D = 8*m D := by
    rw [show 8*m D = 2^(D-3)*2^3 from Nat.mul_comm _ _,←Nat.pow_add,Nat.sub_add_cancel (by omega : 3 ≤ D)]
  have sum := sumUp_stdWidths D hD
  rw [show D-2=D-3+1 by omega,Nat.pow_succ] at sum
  apply subset hD wide (stdWidths_starCond D) (Nat.sub_le _ _) (Nat.le_of_eq e.symm) _ fail zero eq
  unfold m at *; omega
end Donor
