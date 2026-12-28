import AttachPlay
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks
namespace Attach
set_option maxHeartbeats 1800000
variable {D l t : Nat} {s : Fin (D-3) → Nat} {J : Graph (Y s l t)}

theorem excess (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (hl : l ≤ M D) (e : Ext J)
    (B : Board (Y s l t)) (d : Nat) (pos : 1 ≤ d)
    (fail : ¬ Delivers J B (.inl .v0) 2) (h : price s+t+d ≤ ceilHalfMass J B) :
    d ≤ total (rows (main B)) Row.bonus ∧ 2*d+1 ≤ botPool (main B) ∧
    (total (rows (main B)) Row.bonus = d → main B .vx%2 = 1) := by
  have bad := avoid e fail
  have root : main B .v0 < 2 := Nat.lt_of_not_ge fun ge => bad ⟨_,.refl _,ge⟩
  obtain ⟨_,r,hp,_⟩ := delivery_two hD hs (main B) bad _ (Nat.le_refl _)
  have up := upper_ceiling star (main B) hp
  let u := reqTwo (main B) (D-3) (Nat.le_refl _) - (midPairs (main B)+pairs B)
  have lt : midPairs (main B)+pairs B < reqTwo (main B) (D-3) (Nat.le_refl _) := by
    apply Nat.lt_of_not_ge
    intro ge
    have no := pay hD hs e 2 (.inr rfl) B fail (fun _ => 0)
      (by change reqTwo (main B) _ _ ≤ _; omega)
    simp [fee,charge,total_const] at no
  have hm : 2 ≤ M D := Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ D-3 by omega)
  have cap : u ≤ 2*M D := Nat.le_trans (Nat.sub_le _ _) r
  have score : 6*M D+u+d ≤ botPool (main B) + total (rows (main B)) Row.odd + main B .vx%2 := by
    have a := ceil_cap J B
    rw [ceil_eq (main B) hl] at a
    unfold u price at *
    unfold ids at a; omega
  have loss : ∀ ks, legal (rows (main B)) ks → total ks id = u →
      botPool (main B) < expense (rows (main B)) ks := by
    intro ks ok eq
    obtain ⟨f,hf,z⟩ := multB (main B) hl ks ok
    rw [←z]
    apply pay hD hs e 2 (.inr rfl) B fail
    change reqTwo (main B) (D-3) _ ≤ _
    unfold u at eq; omega
  obtain ⟨v,_,z,g⟩ := donor (rows (main B)) u (botPool (main B)) (main B .vx%2) d
    (by simpa using hm) (by omega) pos (by simpa using cap) (by simpa using score) loss
  exact ⟨by omega,z,g⟩

theorem accept (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (hl : l ≤ M D) (e : Ext J)
    (C : Board (Y s l t)) (d : Nat)
    (h : price s+t ≤ mass J C + d) (gain : d ≤ total (rows (main C)) Row.improved) :
    Solves J C (.inl .v0) := by
  apply Classical.byContradiction
  intro fail
  have bad := avoid e (q:=1) fail
  have root : main C .v0 = 0 := Nat.eq_zero_of_not_pos fun ge => bad ⟨_,.refl _,ge⟩
  obtain ⟨_,r,hp,_⟩ := lemma_2_1_delivery hD hs (main C) bad _ (Nat.le_refl _)
  have up := lemma_2_1_telescoping star (main C) hp
  let u := upperReq (main C) (D-3) (Nat.le_refl _) - (midPairs (main C)+pairs C)
  have lt : midPairs (main C)+pairs C < upperReq (main C) (D-3) (Nat.le_refl _) := by
    apply Nat.lt_of_not_ge
    intro ge
    have no := pay hD hs e 1 (.inl rfl) C fail (fun _ => 0)
      (by change upperReq (main C) _ _ ≤ _; omega)
    simp [fee,charge,total_const] at no
  have cap : u ≤ M D := Nat.le_trans (Nat.sub_le _ _) r
  obtain ⟨f,hf,z⟩ := multC (main C) hl u cap
  have no := pay hD hs e 1 (.inl rfl) C fail f
    (by change upperReq (main C) (D-3) _ ≤ _; unfold u at hf; omega)
  rw [z] at no
  have cost := cheapest (rows (main C)) u (by simpa using cap)
  have a := mass_cap J C
  rw [mass_eq (main C) hl,root,Nat.zero_add] at a
  rw [length_rows] at cost
  unfold price at h; unfold ids at a; unfold u at *
  omega

theorem steps (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (hl : l ≤ M D) (e : Ext J) (A B : Board (Y s l t))
    (fail : IsOdd2PPFailure J (.inl .v0) (price s+t) B)
    (h : 2*(price s+t) ≤ mass J A + mass J B) :
    let d := ceilHalfMass J B - (price s+t)
    1 ≤ d ∧ d ≤ l ∧ ∃ n ≤ 2*d, ∃ C, ZeroLossReachN J n B C ∧
      Solves J (addBoard A (halfFloor C)) (.inl .v0) := by
  intro d
  have a := mass_add_odd_eq_two_ceilHalf J B
  have b := ceilHalfMass_eq_pairSum_add_odd J B
  have score := fail.2
  have pos : 1 ≤ d := by unfold d; omega
  have big : ceilHalfMass J B = price s+t+d := by unfold d; omega
  obtain ⟨good,pool,apex⟩ := excess hD hs star hl e B d pos fail.1 (Nat.le_of_eq big.symm)
  obtain ⟨n,len,C,path,save⟩ := improve (main A) (main B) d pos good pool apex
  have play := lift_zero e (side B) path
  rw [blend_id] at play
  refine ⟨pos,Nat.le_trans good (count_bonus hl _),n,len,_,play,accept hD hs star hl e _ d ?_ save⟩
  rw [mass_add]
  change _ ≤ mass J A + pairSum J (blend C (side B)) + d
  rw [pairs_invariant play]; omega

theorem general (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (hl : l ≤ M D) (e : Ext J) :
    HasRootedUpper J (.inl .v0) 1 (price s+t) ∧
    HasKStepPZL2PP J (.inl .v0) (price s+t) (2*l) ∧
    HasPZL2PP J (.inl .v0) (price s+t) ∧
    ∀ B, ¬ Delivers J B (.inl .v0) 2 → mass J B + oddCount J B ≤ 2*(price s+t)+2*l := by
  have k : HasKStepPZL2PP J (.inl .v0) (price s+t) (2*l) := by
    intro A B fail _ eq
    obtain ⟨_,cap,n,le,C,p,sol⟩ := steps hD hs star hl e A B fail (Nat.le_of_eq eq.symm)
    exact ⟨n,by omega,C,p,sol⟩
  refine ⟨fun C h => accept hD hs star hl e C 0 h (Nat.zero_le _),k,?_,?_⟩
  · intro A B fail a eq
    obtain ⟨_,_,C,p,sol⟩ := k A B fail a eq
    exact ⟨C,zeroLossReachN_to_zeroLossReach p,sol⟩
  intro B fail
  have a := mass_add_odd_eq_two_ceilHalf J B
  apply Nat.le_of_not_gt
  intro gt
  have g := (excess hD hs star hl e B (l+1) (by omega) fail (by omega)).1
  have := count_bonus hl (main B)
  omega
end Attach
