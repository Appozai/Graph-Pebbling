import OccupiedSelect
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks Attach
namespace Occupied
set_option maxHeartbeats 1900000
variable {D l t : Nat} {s : Fin (D-3) → Nat} {J : Graph (Y s l t)}

theorem split_estimate (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s) (hl : l ≤ M D)
    (B : Board (X s l)) (fail : ¬ Delivers (H s l) B .v0 2)
    (bank : Nat) (cost : ∀ f : Fin (M D+l) → Nat,
      reqTwo B (D-3) (Nat.le_refl _) ≤ midPairs B + total (ids (M D+l)) f + bank →
      botPool B < total (ids (M D+l)) (fun j => fee B j (f j))) :
    mass (H s l) B + supportSize (H s l) B + 2*bank ≤ 2*(if reqTwo B (D-3) (Nat.le_refl _) ≤ M D then (H s l).order else 8*M D+l) := by
  have root : B .v0 < 2 := Nat.lt_of_not_ge fun ge => fail ⟨B,.refl _,ge⟩
  obtain ⟨_,r,hp,_⟩ := delivery_two hD hs B fail _ (Nat.le_refl _)
  let u := reqTwo B (D-3) (Nat.le_refl _) - (midPairs B + bank)
  have lt : midPairs B+bank < reqTwo B (D-3) (Nat.le_refl _) := by
    apply Nat.lt_of_not_ge
    intro ge
    have no := cost (fun _ => 0) (by omega)
    simp [fee,charge,total_const] at no
  have exact_u : reqTwo B (D-3) (Nat.le_refl _) = midPairs B + bank + u := by unfold u; omega
  have cov := coverage B hl
  have apex := site B .vx
  have start := site B .v0
  have parts : mass (H s l) (occ B) = occ B .v0 + total (ids (D-3)) (upMass (occ B)) +
      total (ids (M D+l)) (sites B) + occ B .vx := by
    rw [raw]; unfold sites; rw [total_add]; omega
  rw [size,mass_eq B hl,parts]
  by_cases small : reqTwo B (D-3) (Nat.le_refl _) ≤ M D
  · rw [ite_eq_left small]
    have up := ceiling star B hp
    rw [total_add] at up
    obtain ⟨f,hf,z⟩ := partial_plan B hl u (by omega)
    have loss := cost f (by omega)
    rw [lambda_order]
    unfold ids at *
    omega
  rw [ite_eq_right small]
  have up := sparse B (by omega)
  have below := total_le_total (xs:=ids (D-3)) (fun j _ => (level B j).2)
  by_cases few : u ≤ M D
  · obtain ⟨f,hf,z⟩ := multC B hl u few
    have loss := cost f (by omega)
    rw [z] at loss
    have bound := cheapest (rows B) u (by simpa using few)
    rw [length_rows] at bound
    omega
  obtain ⟨f,hf,z⟩ := plan B hl u (by omega) (by omega)
  have loss := cost f (by omega)
  omega

theorem estimate (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s) (hl : l ≤ M D)
    (B : Board (X s l)) (fail : ¬ Delivers (H s l) B .v0 2)
    (bank : Nat) (cost : ∀ f : Fin (M D+l) → Nat,
      reqTwo B (D-3) (Nat.le_refl _) ≤ midPairs B + total (ids (M D+l)) f + bank →
      botPool B < total (ids (M D+l)) (fun j => fee B j (f j))) :
    mass (H s l) B + supportSize (H s l) B + 2*bank ≤ 2*max (H s l).order (8*M D+l) := by
  have v := split_estimate hD hs star hl B fail bank cost
  split at v <;> omega

theorem cap (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s) (hl : l ≤ M D)
    (B : Board (X s l)) (fail : ¬ Delivers (H s l) B .v0 2) :
    mass (H s l) B + supportSize (H s l) B ≤ 2*max (H s l).order (8*M D+l) :=
  estimate hD hs star hl B fail 0 (fun f h => payB B hD hs fail f h)

theorem side_cap (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (hl : l ≤ M D) (e : Ext J) (B : Board (Y s l t)) (fail : ¬ Delivers J B (.inl .v0) 2) :
    mass J B + supportSize J B ≤ 2*(max (H s l).order (8*M D+l)+t) := by
  have a := estimate hD hs star hl (main B) (avoid e fail) (pairs B) (pay hD hs e 2 (.inr rfl) B fail)
  have b := mass_cap J B
  have c : total (ids t) (side (occ B)) ≤ t := by
    have h := total_le_total (xs:=ids t) (f:=side (occ B)) (g:=fun _ => 1) (fun i _ => (site B _).1)
    rwa [total_const,Nat.mul_one,List.length_finRange] at h
  rw [size] at a
  rw [size,sum_split J (occ B)]
  change mass J B + (mass (H s l) (occ (main B)) + _) ≤ _
  omega
end Occupied
