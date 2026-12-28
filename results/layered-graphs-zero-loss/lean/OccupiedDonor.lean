import OccupiedExtension
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks Attach Width
namespace Occupied
set_option maxHeartbeats 1900000
variable {D l m : Nat} {s : Fin (D-3) → Nat}

theorem trade (x : Row) :
    x.odd + load x + 6*(two x + x.odd) ≤ 52+6*x.hasSingle := by
  cases e : x.paired
  · obtain ⟨v,b⟩ := x.absent e
    have := x.ht
    have := x.hw
    have := x.ho
    simp only [Row.odd,load,two,Row.hasSingle,e,v,b,↓reduceIte,twice,Row.full,Bool.false_eq_true]
    omega
  have h := Width.trade x
  simp only [Row.hasSingle,e,↓reduceIte] at h ⊢
  omega

theorem aggregate (hl : l ≤ m) (B : Board (V s m l)) :
    total (rows B) Row.odd + total (rows B) load +
      6*(total (rows B) two + total (rows B) Row.odd) ≤ 52*m+6*l := by
  have q : total (rows B) Row.hasSingle = l := by unfold rows; rw [sum_map,numS hl]
  have z := total_le_total (xs:=rows B) (fun x _ => trade x)
  simp only [total_add,total_scale_left,total_const,length_rows,q] at z
  omega

/-- A donor whose effective score exceeds both the order and the stack obstruction. -/
theorem surplus (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (hl : l ≤ M D) (B : Board (X s l)) (fail : ¬ Delivers (H s l) B .v0 2)
    (bank : Nat) (bill : ∀ f : Fin (M D+l) → Nat,
      reqTwo B (D-3) (Nat.le_refl _) ≤ midPairs B + total (ids (M D+l)) f + bank →
      botPool B < total (ids (M D+l)) (fun j => fee B j (f j)))
    (E : Nat) (pos : 1 ≤ E) (above : (H s l).order < ceilHalfMass (H s l) B + bank)
    (eq : 8*M D+E ≤ ceilHalfMass (H s l) B + bank) :
    E ≤ total (rows B) Row.bonus ∧ E ≤ l ∧ 2*E+1 ≤ botPool B ∧
    (total (rows B) Row.bonus=E → B .vx%2=1) ∧
    3*M D+8*E+total (rows B) load ≤ botPool B+1+6*l := by
  have high : M D < reqTwo B (D-3) (Nat.le_refl _) := by
    have a := split_estimate hD hs star hl B fail bank bill
    have b := mass_add_odd_eq_two_ceilHalf (H s l) B
    have c := odd_le_support (H s l) B
    split at a <;> omega
  obtain ⟨_,r,_,_⟩ := delivery_two hD hs B fail _ (Nat.le_refl _)
  let u := reqTwo B (D-3) (Nat.le_refl _) - (midPairs B + bank)
  have lt : midPairs B + bank < reqTwo B (D-3) (Nat.le_refl _) := by
    apply Nat.lt_of_not_ge
    intro ge
    have no := bill (fun _ => 0) (by omega)
    simp [fee,charge,total_const] at no
  have hm : 2 ≤ M D := Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ D-3 by omega)
  have bound : u ≤ 2*M D := Nat.le_trans (Nat.sub_le _ _) r
  have loss : ∀ ks, legal (rows B) ks → total ks id = u → botPool B < expense (rows B) ks := by
    intro ks ok e
    obtain ⟨f,hf,z⟩ := multB B hl ks ok
    rw [←z]
    apply bill
    unfold u at e; omega
  rw [ceil_eq B hl] at eq
  have up := Sharp.sparse B high
  have sc : 6*M D+u+E ≤ botPool B+total (rows B) Row.odd+B .vx%2 := by unfold u; omega
  obtain ⟨a,b,c,d⟩ := donor (rows B) u (botPool B) (B .vx%2) E
    (by simpa using hm) (by omega) pos (by simpa using bound) (by simpa using sc) loss
  rw [length_rows] at b
  have cnt := count_bonus hl B
  refine ⟨by omega,by omega,c,d,?_⟩
  obtain ⟨f,hf,k⟩ := donor_cost B hl u (by omega) bound
  have no := bill f (by unfold u at hf; omega)
  have := aggregate hl B
  omega
end Occupied
