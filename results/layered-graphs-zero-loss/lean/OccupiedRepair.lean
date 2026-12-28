import OccupiedDonor
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks Attach
namespace Occupied
set_option maxHeartbeats 2000000
variable {D l t p q : Nat} {s : Fin (D-3) → Nat} {J : Graph (Y s l t)}

/-- One plan suffices with any external pair credits on the two boards. -/
theorem repair (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s) (hl : l ≤ M D)
    (valid : cost s l ≤ p) (wide : p = 8*M D+q)
    (A B : Board (X s l)) (fail : ¬ Delivers (H s l) B .v0 2)
    (bank : Nat) (bill : ∀ f : Fin (M D+l) → Nat,
      reqTwo B (D-3) (Nat.le_refl _) ≤ midPairs B + total (ids (M D+l)) f + bank →
      botPool B < total (ids (M D+l)) (fun j => fee B j (f j)))
    (d : Nat) (pos : 1 ≤ d) (big : p+d ≤ ceilHalfMass (H s l) B + bank) :
    ∃ n ≤ l-2*q, ∃ F, ZeroLossReachN (H s l) n B F ∧
      let C := R A F
      ∀ credits, p ≤ mass (H s l) C + 2*credits + d → ¬ Solves (H s l) C .v0 →
        (∀ f : Fin (M D+l) → Nat,
          upperReq C (D-3) (Nat.le_refl _) ≤ midPairs C + total (ids (M D+l)) f + credits →
          botPool C < total (ids (M D+l)) (fun j => fee C j (f j))) → False := by
  unfold cost at valid
  obtain ⟨good,lim,pool,apex,reserve⟩ := surplus hD hs star hl B fail bank bill (q+d)
    (by omega) (by omega) (by omega)
  let k := min d (l-2*q)
  have kd : k ≤ d := Nat.min_le_left _ _
  obtain ⟨n,len,F,path,save⟩ := Parity.improve A B k (by omega) (by omega) (fun h => apex (by omega))
  refine ⟨n,Nat.le_trans len (Nat.min_le_right _ _),F,path,?_⟩
  intro C credits stock no loss
  have z := receiver hD hs star hl C no credits loss
  change k ≤ total (rows C) Row.improved at save
  have right : d ≤ k+q := by unfold k; omega
  have low := z.resolve_right (by omega)
  have hit : k < d := by omega
  have left : 2*(q+d) > l+d := by unfold k at hit; omega
  have limit := Width.compressed hl A path
  change botPool B ≤ 2*botPool C + total (rows B) Width.load + 1 + n at limit
  omega

theorem steps (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (hl : l ≤ M D) (valid : cost s l ≤ p) (wide : p = 8*M D+q) :
    HasKStepPZL2PP (H s l) .v0 p (l-2*q) := by
  intro A B fail _ eq
  let d := ceilHalfMass (H s l) B - p
  have a := mass_add_odd_eq_two_ceilHalf (H s l) B
  have b := ceilHalfMass_eq_pairSum_add_odd (H s l) B
  have sc := fail.2
  have pos : 1 ≤ d := by unfold d; omega
  have big : ceilHalfMass (H s l) B = p + d := by unfold d; omega
  obtain ⟨n,len,F,path,win⟩ := repair hD hs star hl valid wide A B fail.1 0
    (fun f h => payB _ hD hs fail.1 f h) d pos (by omega)
  refine ⟨n,len,F,path,?_⟩
  have stock : mass (H s l) (R A F)+d=p := by
    unfold R; rw [mass_add]
    change mass (H s l) A + pairSum (H s l) F + d = _
    rw [pairs_invariant (J:=H s l) path]; omega
  apply Classical.byContradiction
  intro no
  exact win 0 (by omega) no (fun f h => payC _ hD hs no f h)

theorem side_steps (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (hl : l ≤ M D) (valid : cost s l ≤ p) (wide : p = 8*M D+q) (e : Ext J) :
    HasKStepPZL2PP J (.inl .v0) (p+t) (l-2*q) := by
  intro A B fail _ eq
  let d := ceilHalfMass J B - (p+t)
  have a := mass_add_odd_eq_two_ceilHalf J B
  have b := ceilHalfMass_eq_pairSum_add_odd J B
  have sc := fail.2
  have pos : 1 ≤ d := by unfold d; omega
  have big : ceilHalfMass J B = p+t+d := by unfold d; omega
  have mc := ceil_cap J B
  obtain ⟨n,len,F,path,win⟩ := repair hD hs star hl valid wide (main A) (main B)
    (avoid e fail.1) (pairs B) (pay hD hs e 2 (.inr rfl) B fail.1) d pos (by omega)
  have play := lift_zero e (side B) path
  rw [blend_id] at play
  let C := addBoard A (halfFloor (blend F (side B)))
  refine ⟨n,len,_,play,?_⟩
  have stock : mass J C + d = p+t := by
    unfold C; rw [mass_add]
    change _ + pairSum J (blend F (side B)) + d = _
    rw [pairs_invariant play]; omega
  apply Classical.byContradiction
  intro no
  have m := mass_cap J C
  exact win (pairs C) (by change p ≤ mass (H s l) (main C) + _ + _; omega)
    (avoid e (q:=1) no) (pay hD hs e 1 (.inl rfl) C no)
end Occupied
