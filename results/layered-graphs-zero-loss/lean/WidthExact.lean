import WidthLoad
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks
namespace Width
set_option maxHeartbeats 2100000
variable {D l q : Nat} {s : Fin (D-3) → Nat}

theorem minimum (hD : 4 ≤ D) (star : StarWidthCond D s) : 8*M D ≤ price s := by
  have a := star (fun _ => true) (by simp [total_const]; omega)
  simp only [↓reduceIte,total_const,List.length_finRange,Nat.mul_one,Nat.pow_succ] at a
  change 2^(D-3)*2-2 ≤ sumUp D s at a
  unfold price M; omega

theorem steps (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (hl : l ≤ M D) (wide : price s = 8*M D + q) (A B : Board (X s l))
    (fail : IsOdd2PPFailure (H s l) .v0 (price s) B)
    (eq : mass (H s l) A + mass (H s l) B = 2*price s) :
    let d := ceilHalfMass (H s l) B - price s
    ∃ n ≤ min d (l-2*q), ∃ F, ZeroLossReachN (H s l) n B F ∧
      Solves (H s l) (R A F) .v0 := by
  intro d
  have a := mass_add_odd_eq_two_ceilHalf (H s l) B
  have b := ceilHalfMass_eq_pairSum_add_odd (H s l) B
  have score := fail.2
  have pos : 1 ≤ d := by unfold d; omega
  have big : ceilHalfMass (H s l) B = price s + d := by unfold d; omega
  have top := Sharp.cap hD hs star hl B fail.1
  obtain ⟨good,pairs,apex⟩ := donors hD hs star hl B d pos fail.1 big
  let k := min d (l-2*q)
  have kd : k ≤ d := Nat.min_le_left _ _
  obtain ⟨n,le,F,play,save⟩ := Parity.improve A B k (by omega) (by omega)
    (fun e => apex (by omega))
  refine ⟨n,le,F,play,?_⟩
  have stock : mass (H s l) (R A F)+d=price s := by
    unfold R; rw [mass_add]
    change mass (H s l) A + pairSum (H s l) F + d = _
    rw [pairs_invariant (J:=H s l) play]; omega
  by_cases hit : d ≤ k
  · exact receivers hD hs star hl _ d stock (Nat.le_trans hit save)
  have left : 2*(q+d) > l+d := by unfold k at hit; omega
  have right : d ≤ k+q := by unfold k; omega
  apply Classical.byContradiction
  intro no
  have low := (dichotomy hD hs star hl _ no 0 (fun f h => payC _ hD hs no f (by simpa using h)) d q (by omega) wide).resolve_right (by omega)
  have pay := (donor_clean hD hs star hl B fail.1 0 (fun f h => payB _ hD hs fail.1 f (by simpa using h)) (q+d) (by omega) (by omega) (by omega)).2.2
  have limit := compressed hl A play
  omega

theorem upper (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s) (hl : l ≤ M D)
    (wide : price s = 8*M D+q) : HasKStepPZL2PP (H s l) .v0 (price s) (l-2*q) := by
  intro A B fail _ eq
  obtain ⟨n,le,F,p,w⟩ := steps hD hs star hl wide A B fail eq
  exact ⟨n,Nat.le_trans le (Nat.min_le_right _ _),F,p,w⟩

theorem lower (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (hl : l ≤ M D)
    (wide : price s = 8*M D+q) {k : Nat}
    (yes : HasKStepPZL2PP (H s l) .v0 (price s) k) : l-2*q ≤ k := by
  by_cases pos : 2*q < l
  · obtain ⟨eq,score,ps⟩ := Parity.sizes s l hl
    let amt := Parity.amount D l+2*q
    let A : Board (X s l) := single .vx amt
    have sum : mass (H s l) A + mass (H s l) (Parity.donor s l) = 2*price s := by
      unfold A amt; rw [mass_single]
      unfold Parity.stack at eq; rw [mass_single] at eq; omega
    obtain ⟨n,le,F,play,win⟩ := yes A (Parity.donor s l)
      ⟨Parity.losing hD hs hl,by omega⟩ (by simp [A,single]) sum
    have hi (y : X s l) : lambdaLayer y ≤ D := by cases y <;> simp [lambdaLayer] <;> omega
    have outer (y : X s l) : Parity.donor s l y ≠ 0 → D ≤ lambdaLayer y+1 := by
      cases y <;> simp [Parity.donor,lambdaBqS,lambdaLayer] <;> omega
    have bound := Parity.potential play lambdaLayer hi (fun e => (lambdaLayer_adj_diff hD e).2)
      .vx .v0 rfl rfl outer amt win
    rw [ps,Parity.pow8 hD] at bound
    have apex : Parity.donor s l .vx = 2*(5*M D-1)+1 := rfl
    unfold amt Parity.amount at bound; omega
  omega

/-- Least uniform number of allowed zero-loss steps at price p,
simultaneously for all qualifying upper widths and all singleton counts. -/
theorem exact_depth (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (hl : l ≤ M D) (k : Nat) :
    HasKStepPZL2PP (H s l) .v0 (price s) k ↔ l-2*(price s-8*M D) ≤ k := by
  have wide : price s = 8*M D + (price s-8*M D) := by have := minimum hD star; omega
  exact ⟨lower hD hs hl wide,fun h => Parity.mono h (upper hD hs star hl wide)⟩

/-- The canonical formula, with all natural subtractions truncated at zero. -/
theorem canonical (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (k : Nat) :
    HasKStepPZL2PP (LambdaCanon D s) .v0 (LambdaCanon D s).order k ↔
      17*M D-2*(LambdaCanon D s).order ≤ k := by
  have e : (LambdaCanon D s).order = price s := by
    unfold LambdaCanon price M; rw [lambda_order]; omega
  rw [e]
  have z := exact_depth hD hs star (Nat.le_refl (M D)) k
  have := minimum hD star
  rw [show 17*M D-2*price s = M D-2*(price s-8*M D) by omega]
  exact z
end Width
