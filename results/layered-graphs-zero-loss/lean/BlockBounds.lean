import BlockApply
open GraphPebbling.Core GraphPebbling.PaperD BlockCost
namespace Blocks
set_option maxHeartbeats 1300000
variable {D l : Nat} {s : Fin (D-3) → Nat}
abbrev M (D : Nat) := 2^(D-3)
abbrev X {D : Nat} (s : Fin (D-3) → Nat) (l : Nat) := V s (M D) l
abbrev H {D : Nat} (s : Fin (D-3) → Nat) (l : Nat) := G s (M D) l
abbrev price {D : Nat} (s : Fin (D-3) → Nat) := 2+sumUp D s+6*M D

theorem donors (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s) (hl : l ≤ M D)
    (B : Board (X s l)) (d : Nat) (pos : 1 ≤ d)
    (fail : ¬ Delivers (H s l) B .v0 2) (h : ceilHalfMass (H s l) B = price s+d) :
    d ≤ total (rows B) Row.bonus ∧ 2*d+1 ≤ botPool B ∧
    (total (rows B) Row.bonus = d → B .vx%2 = 1) := by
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
  have cap : u ≤ 2*M D := Nat.le_trans (Nat.sub_le _ _) r
  have score : 6*M D+u+d ≤ botPool B + total (rows B) Row.odd + B .vx%2 := by
    rw [ceil_eq B hl] at h
    unfold u price at *
    unfold ids at h; omega
  have loss : ∀ ks, legal (rows B) ks → total ks id = u → botPool B < expense (rows B) ks := by
    intro ks ok e
    obtain ⟨f,hf,t⟩ := multB B hl ks ok
    rw [←t]
    apply payB B hD hs fail
    unfold u at e; omega
  obtain ⟨v,_,z,g⟩ := donor (rows B) u (botPool B) (B .vx%2) d
    (by simpa using hm) (by omega) pos (by simpa using cap) (by simpa using score) loss
  exact ⟨by omega,z,g⟩

theorem receivers (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s) (hl : l ≤ M D)
    (C : Board (X s l)) (d : Nat)
    (h : mass (H s l) C + d = price s) (improve : d ≤ total (rows C) Row.improved) :
    Solves (H s l) C .v0 := by
  apply Classical.byContradiction
  intro fail
  have root : C .v0 = 0 := Nat.eq_zero_of_not_pos fun ge => fail ⟨C,.refl _,ge⟩
  obtain ⟨_,r,hp,_⟩ := lemma_2_1_delivery hD hs C fail _ (Nat.le_refl _)
  have up := lemma_2_1_telescoping star C hp
  let u := upperReq C (D-3) (Nat.le_refl _) - midPairs C
  have lt : midPairs C < upperReq C (D-3) (Nat.le_refl _) := by
    apply Nat.lt_of_not_ge
    intro ge
    have no := payC C hD hs fail (fun _ => 0) (by omega)
    simp [fee,charge,total_const] at no
  have cap : u ≤ M D := Nat.le_trans (Nat.sub_le _ _) r
  obtain ⟨f,hf,t⟩ := multC C hl u cap
  have no := payC C hD hs fail f (by unfold u at hf; omega)
  rw [t] at no
  apply Nat.not_le_of_gt no
  apply receiver_plan _ d (sumUp D s) _ (total (ids (D-3)) (upMass C)) (midPairs C) _ (C .vx%2)
    (by omega) (by simpa using cap) improve
  · unfold u ids; omega
  · rw [mass_eq C hl,root,Nat.zero_add] at h
    rw [length_rows]; unfold price at h; omega
end Blocks
