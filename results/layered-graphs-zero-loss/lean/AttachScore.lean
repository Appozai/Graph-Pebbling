import LayerPrism
import ExternalPairs
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks Attach
namespace Sharp
set_option maxHeartbeats 1800000
variable {D l t : Nat} {s : Fin (D-3) → Nat} {J : Graph (Y s l t)}

theorem side_cap (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (hl : l ≤ M D) (e : Ext J) (B : Board (Y s l t)) (fail : ¬ Delivers J B (.inl .v0) 2) :
    ceilHalfMass J B ≤ max (price s) (8*M D+l)+t := by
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
  have loss : ∀ ks, legal (rows (main B)) ks → total ks id = u →
      botPool (main B) < expense (rows (main B)) ks := by
    intro ks ok eq
    obtain ⟨f,hf,z⟩ := multB (main B) hl ks ok
    rw [←z]
    apply pay hD hs e 2 (.inr rfl) B fail
    change reqTwo (main B) (D-3) _ ≤ _
    unfold u at eq; omega
  have cut (d : Nat) (pos : 1 ≤ d) (score :
      6*M D+u+d ≤ botPool (main B)+total (rows (main B)) Row.odd+main B .vx%2) :
      M D+d ≤ u ∧ d ≤ l := by
    obtain ⟨v,k,_,_⟩ := donor (rows (main B)) u (botPool (main B)) (main B .vx%2) d
      (by simpa using hm) (by omega) pos (by simpa using cap) (by simpa using score) loss
    rw [length_rows] at k
    have := count_bonus hl (main B)
    exact ⟨k,by omega⟩
  have a := ceil_cap J B
  rw [ceil_eq (main B) hl] at a
  apply Nat.le_of_not_gt
  intro gt
  have h := (cut 1 (by decide) (by unfold price at gt; unfold u; unfold ids at a; omega)).1
  have high := sparse (main B) (by unfold u at h; omega)
  have z := (cut (l+1) (by omega) (by unfold u; omega)).2
  omega

theorem retain (hD : 4 ≤ D) (mask : Fin t → Bool)
    (B : Board (X s (M D))) (fail : ¬ Delivers (H s (M D)) B .v0 2) :
    ¬ Delivers (family s mask) (blend B (fun _ => 1)) (.inl .v0) 2 := by
  intro ok
  have near (x : X s (M D)) (w : Fin t) (a : (family s mask).adj (.inl x) (.inr w)) :
      x = .v0 ∨ (H s (M D)).adj x .v0 := by
    cases h : mask w
    · left; simpa [family,h] using a
    right
    have ly : lambdaLayer x = 1 := by simpa [family,h] using a
    cases x <;> simp [H,G,LambdaTTF,lambdaAdjBool,lambdaLayer] at ly ⊢ <;> omega
  have z : External.credit (blend B (fun _ : Fin t => 1)) = 0 :=
    total_zero_of_all_zero fun _ _ => by change 1/2=0; decide
  have core := External.restrict (fun _ _ h => h) near (fun _ _ h => h) _ _ ok
  rw [z] at core
  exact fail core

theorem attached (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (mask : Fin t → Bool) :
    let J := family s mask
    MaxFailedScore J (.inl .v0) (2*(max (price s) (9*M D)+t)) ∧
    (HasRootedOddTPP J (.inl .v0) J.order 2 ↔ 3*M D ≤ sumUp D s+2) := by
  intro J
  have size : J.order = price s+t := (Attach.canonical hD hs star (extended s mask)).2.1
  have score : MaxFailedScore J (.inl .v0) (2*(max (price s) (9*M D)+t)) := by
    constructor
    · intro B fail
      have a := side_cap hD hs star (Nat.le_refl _) (extended s mask) B fail
      rw [mass_add_odd_eq_two_ceilHalf]
      apply Nat.mul_le_mul_left
      exact Nat.le_trans a (by omega)
    by_cases z : 9*M D ≤ price s
    · obtain ⟨g,v⟩ := flat J (.inl .v0)
      refine ⟨_,g,?_⟩
      rw [mass_add_odd_eq_two_ceilHalf,v,Nat.max_eq_left z,size]
    obtain ⟨B,g,v⟩ := witness hD hs (Nat.le_refl _)
    refine ⟨_,retain hD mask B g,?_⟩
    rw [mass_add_odd_eq_two_ceilHalf]
    have h : ceilHalfMass J (blend B (fun _ => 1)) = ceilHalfMass (H s (M D)) B + t := by
      change mass J (fun y => (blend B (fun _ => 1) y+1)/2) = _
      rw [sum_split]
      congr 1
      change total (ids t) (fun _ => (1+1)/2) = t
      simp [total_const,ids]
    rw [h,v]; omega
  refine ⟨score,?_⟩
  unfold price at size score
  constructor
  · intro odd
    obtain ⟨B,f,e⟩ := score.2
    exact Nat.le_of_not_gt (fun g => f (odd B (by omega)))
  intro h B high
  exact Classical.byContradiction (fun f => by have := score.1 B f; omega)

theorem wave_three (D : Nat) (hD : 4 ≤ D) (mask : Fin t → Bool) :
    let J := family (stdWidths D) mask
    MaxFailedScore J (.inl .v0) (2*(9*M D+t)) ∧
    ¬HasRootedOddTPP J (.inl .v0) J.order 2 ∧
    HasPZL2PP J (.inl .v0) J.order ∧
    HasExactRootedPrice (Cart J K2Graph) (.inl .v0,0) 1 (2*J.order) := by
  intro J
  obtain ⟨a,b⟩ := attached hD std_wide (stdWidths_starCond D) mask
  have e := standard_size hD
  have eq : 2^D = 8*M D := by
    rw [show 8*M D = 2^(D-3)*2^3 from Nat.mul_comm _ _,←Nat.pow_add,Nat.sub_add_cancel (by omega : 3 ≤ D)]
  rw [e,eq,Nat.max_eq_right (by omega : 8*M D ≤ 9*M D)] at a
  obtain ⟨_,_,_,_,z,p⟩ := Attach.canonical hD std_wide (stdWidths_starCond D) (extended _ mask)
  refine ⟨a,?_,z,p⟩
  intro odd
  have m : 1 ≤ M D := Nat.one_le_pow _ _ (by decide)
  have := b.mp odd
  unfold price at e; omega
end Sharp
