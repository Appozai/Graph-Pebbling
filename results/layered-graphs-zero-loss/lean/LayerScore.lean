import AttachPrice
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks
namespace Sharp
set_option maxHeartbeats 1600000
variable {D l t : Nat} {s : Fin (D-3) → Nat}

theorem sparse (B : Board (X s l)) (high : M D < reqTwo B (D-3) (Nat.le_refl _)) :
    (B .v0+1)/2 + total (ids (D-3)) (fun j => upPairs B j + upOdds B j) +
      reqTwo B (D-3) (Nat.le_refl _) ≤ 2*M D := by
  have aux (k : Nat) (hk : k ≤ D-3) :
      let xs := (List.finRange k).map (fun x => (⟨x.val,by omega⟩ : Fin (D-3)))
      reqTwo B k hk ≤ 2*2^k ∧
      (2^k < reqTwo B k hk → (B .v0+1)/2 + total xs (fun j => upPairs B j + upOdds B j) +
        reqTwo B k hk ≤ 2*2^k) := by
    induction k with
    | zero => simp [reqTwo]; omega
    | succ k ih =>
      let j : Fin (D-3) := ⟨k,hk⟩
      obtain ⟨a,b⟩ := ih (by omega)
      have split :
          (List.finRange (k+1)).map (fun x => (⟨x.val,by omega⟩ : Fin (D-3))) =
          (List.finRange k).map (fun x => (⟨x.val,by omega⟩ : Fin (D-3))) ++ [j] := by
        rw [List.finRange_succ_last,List.map_append,List.map_map]; rfl
      have e : reqTwo B (k+1) hk =
          max (reqTwo B k (by omega) - upPairs B j) (2*reqTwo B k (by omega) - upMass B j) := rfl
      dsimp only
      rw [split,total_append,total_cons,total_nil,Nat.pow_succ,e]
      have := upMass_eq B j
      constructor
      · omega
      intro gt; specialize b (by omega); omega
  have a := (aux _ (Nat.le_refl _)).2 high
  have e : (fun x : Fin (D-3) => (⟨x.val,x.isLt⟩ : Fin (D-3))) = id := by funext x; rfl
  rw [e,List.map_id] at a
  exact a

theorem cap (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s) (hl : l ≤ M D)
    (B : Board (X s l)) (fail : ¬ Delivers (H s l) B .v0 2) :
    ceilHalfMass (H s l) B ≤ max (price s) (8*M D+l) := by
  have root : B .v0 < 2 := Nat.lt_of_not_ge fun ge => fail ⟨B,.refl _,ge⟩
  obtain ⟨_,r,hp,_⟩ := delivery_two hD hs B fail _ (Nat.le_refl _)
  have up := upper_ceiling star B hp
  let u := reqTwo B (D-3) (Nat.le_refl _) - midPairs B
  have lt : midPairs B < reqTwo B (D-3) (Nat.le_refl _) := by
    apply Nat.lt_of_not_ge
    intro ge
    have no := payB B hD hs fail (fun _ => 0) (by omega)
    simp [fee,charge,total_const] at no
  have hm : 2 ≤ M D := Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ D-3 by omega)
  have bound : u ≤ 2*M D := Nat.le_trans (Nat.sub_le _ _) r
  have loss : ∀ ks, legal (rows B) ks → total ks id = u → botPool B < expense (rows B) ks := by
    intro ks ok e
    obtain ⟨f,hf,z⟩ := multB B hl ks ok
    rw [←z]
    apply payB B hD hs fail
    unfold u at e; omega
  have cut (d : Nat) (pos : 1 ≤ d)
      (score : 6*M D+u+d ≤ botPool B + total (rows B) Row.odd + B .vx%2) :
      M D+d ≤ u ∧ d ≤ l := by
    obtain ⟨v,k,_,_⟩ := donor (rows B) u (botPool B) (B .vx%2) d
      (by simpa using hm) (by omega) pos (by simpa using bound) (by simpa using score) loss
    rw [length_rows] at k
    have := count_bonus hl B
    exact ⟨k,by omega⟩
  rw [ceil_eq B hl]
  apply Nat.le_of_not_gt
  intro gt
  have h := (cut 1 (by decide) (by unfold price u at *; unfold ids at gt; omega)).1
  have high := sparse B (by unfold u at h; omega)
  have z := (cut (l+1) (by omega) (by unfold u; omega)).2
  omega

theorem witness (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (hl : l ≤ M D) :
    ∃ B, ¬ Delivers (H s l) B .v0 2 ∧ ceilHalfMass (H s l) B = 8*M D+l := by
  have go (u : Nat) (hu : u ≤ M D) : ∃ B, ¬ Delivers (H s (M D-u)) B .v0 2 ∧
      ceilHalfMass (H s (M D-u)) B = 8*M D+(M D-u) := by
    let S : X s (M D-u) → Bool := fun _ => false
    have z : botSetSize S = 0 := total_zero_of_all_zero fun _ _ => total_zero_of_all_zero fun _ _ => rfl
    have hm : 1 ≤ M D := Nat.one_le_pow _ _ (by decide)
    have b := (thm_lambda_single_delivery_bound D u s hD hs hu (5*M D-1) S
      (by change 2*M D ≤ _; omega) (by change _ ≤ 5*M D-1; omega)).2
    refine ⟨_,b,?_⟩
    obtain ⟨h,k⟩ := lambdaBqS_mass_and_odd (5*M D-1) S
    have r := mass_add_odd_eq_two_ceilHalf (H s (M D-u)) (lambdaBqS (5*M D-1) S)
    unfold H G at *; omega
  have h := go (M D-l) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hl] at h
  exact h

theorem flat {V : Type} (G : Graph V) (r : V) :
    ¬ Delivers G (fun _ => 1) r 2 ∧ ceilHalfMass G (fun _ => 1) = G.order := by
  constructor
  · rintro ⟨E,p,ge⟩
    have aux {B C : Board V} (h : Reach G B C) (a : ∀ v, B v = 1) : ∀ v, C v = 1 := by
      induction h with
      | refl => exact a
      | tail _ step ih =>
        obtain ⟨u,_,_,b,_⟩ := step
        have := ih u; omega
    have := aux p (fun _ => rfl) r; omega
  simp [ceilHalfMass,total_const,Graph.order]

def MaxFailedScore {V : Type} (G : Graph V) (r : V) (n : Nat) :=
  (∀ B, ¬ Delivers G B r 2 → mass G B + oddCount G B ≤ n) ∧
  ∃ B, ¬ Delivers G B r 2 ∧ mass G B + oddCount G B = n

theorem canonical (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s) :
    MaxFailedScore (LambdaCanon D s) .v0 (2*max (LambdaCanon D s).order (9*M D)) ∧
    (HasRootedOddTPP (LambdaCanon D s) .v0 (LambdaCanon D s).order 2 ↔
      3*M D ≤ sumUp D s + 2) := by
  have size : (LambdaCanon D s).order = price s := by
    unfold LambdaCanon price M; rw [lambda_order]; omega
  have score : MaxFailedScore (LambdaCanon D s) .v0 (2*max (LambdaCanon D s).order (9*M D)) := by
    constructor
    · intro B fail
      have a := cap hD hs star (Nat.le_refl _) B fail
      have b := mass_add_odd_eq_two_ceilHalf (LambdaCanon D s) B
      change ceilHalfMass (LambdaCanon D s) B ≤ _ at a
      omega
    by_cases z : 9*M D ≤ (LambdaCanon D s).order
    · obtain ⟨g,v⟩ := flat (LambdaCanon D s) .v0
      refine ⟨_,g,?_⟩
      rw [mass_add_odd_eq_two_ceilHalf,v,Nat.max_eq_left z]
    obtain ⟨B,g,v⟩ := witness hD hs (Nat.le_refl _)
    refine ⟨B,g,?_⟩
    change ceilHalfMass (LambdaCanon D s) B = _ at v
    rw [mass_add_odd_eq_two_ceilHalf,v]; omega
  refine ⟨score,?_⟩
  unfold price at size
  constructor
  · intro odd
    obtain ⟨B,f,e⟩ := score.2
    exact Nat.le_of_not_gt (fun g => f (odd B (by omega)))
  intro h B high
  exact Classical.byContradiction (fun f => by have := score.1 B f; omega)
end Sharp
