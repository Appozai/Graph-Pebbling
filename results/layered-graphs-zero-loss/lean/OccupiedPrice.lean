import OccupiedCap
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks Attach
namespace Occupied
set_option maxHeartbeats 1600000
variable {D m l t : Nat} {s : Fin (D-3) → Nat} {J : Graph (Y s l t)}

abbrev cost (s : Fin (D-3) → Nat) (l : Nat) := max (H s l).order (8*M D)
abbrev score (s : Fin (D-3) → Nat) (l : Nat) := max (H s l).order (8*M D+l)

theorem row_value (x : Row) : x.odd+x.cheap+x.improved ≤ 5+2*x.hasSingle := by
  have v := x.cheap_bound
  cases e : x.paired
  · obtain ⟨a,b⟩ := x.absent e
    have := (triple x.hw x.ho x.ht).1
    have g : good x.o ≤ 1 := by unfold good; split <;> decide
    simp [Row.odd,Row.cheap,Row.first,Row.improved,Row.hasSingle,e,a,b]; omega
  simp only [Row.hasSingle,e,↓reduceIte]; omega

theorem value (hl : l ≤ m) (B : Board (V s m l)) :
    total (rows B) Row.odd+total (rows B) Row.cheap+total (rows B) Row.improved ≤ 5*m+2*l := by
  have v := total_le_total (xs:=rows B) (fun x _ => row_value x)
  have k : total (rows B) Row.hasSingle = l := by unfold rows; rw [sum_map,numS hl]
  rw [total_add,total_add,total_add,total_scale_left,total_const,k,length_rows] at v
  omega

theorem receiver (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (hl : l ≤ M D) (C : Board (X s l)) (fail : ¬ Solves (H s l) C .v0)
    (bank : Nat)
    (bill : ∀ f : Fin (M D+l) → Nat,
      upperReq C (D-3) (Nat.le_refl _) ≤ midPairs C + total (ids (M D+l)) f + bank →
      botPool C < total (ids (M D+l)) (fun j => fee C j (f j))) :
    mass (H s l) C + 2*bank + total (rows C) Row.improved < (H s l).order ∧
      mass (H s l) C + 2*bank + 2*botPool C + 3 ≤ (H s l).order + M D + 2*(M D-l) ∨
    mass (H s l) C + 2*bank + total (rows C) Row.improved < 8*M D := by
  have root : C .v0 = 0 := Nat.eq_zero_of_not_pos fun ge => fail ⟨C,.refl _,ge⟩
  obtain ⟨_,r,hp,_⟩ := lemma_2_1_delivery hD hs C fail _ (Nat.le_refl _)
  have up := lemma_2_1_telescoping star C hp
  let u := upperReq C (D-3) (Nat.le_refl _) - (midPairs C + bank)
  have lt : midPairs C + bank < upperReq C (D-3) (Nat.le_refl _) := by
    apply Nat.lt_of_not_ge
    intro ge
    have no := bill (fun _ => 0) (by omega)
    simp [fee,charge,total_const] at no
  have bound : u ≤ M D := Nat.le_trans (Nat.sub_le _ _) r
  rw [mass_eq C hl,root,Nat.zero_add,lambda_order]
  by_cases small : 2*u ≤ M D
  · left
    have a := Width.twice_test hl C bank bill u small (by unfold u;omega)
    have b := total_le_total (xs:=rows C) (g:=fun _ => 8)
      (f:=fun x => x.odd+2*x.cheap+x.improved) (fun x _ => x.cheap_bound.2)
    rw [total_add,total_add,total_scale_left,total_const,length_rows] at b
    have v := value hl C
    unfold u ids at *; omega
  right
  have a := Width.sparse C (by unfold u at small; omega)
  obtain ⟨f,hf,z⟩ := multC C hl u bound
  have no := bill f (by unfold u at hf; omega)
  rw [z] at no
  have c := cheapest (rows C) u (by simpa using bound)
  rw [length_rows] at c
  unfold u ids at *; omega

theorem upper (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s) (hl : l ≤ M D) :
    HasRootedUpper (H s l) .v0 1 (cost s l) := by
  intro B g
  apply Classical.byContradiction
  intro fail
  have := receiver hD hs star hl B fail 0 (fun f h => payC _ hD hs fail f h)
  unfold cost at g; omega

theorem side_upper (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (hl : l ≤ M D) (e : Ext J) : HasRootedUpper J (.inl .v0) 1 (cost s l+t) := by
  intro B g
  apply Classical.byContradiction
  intro fail
  have := receiver hD hs star hl (main B) (avoid e fail) (pairs B) (pay hD hs e 1 (.inl rfl) B fail)
  have := mass_cap J B
  unfold cost at g; omega

theorem exact_price (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s) (hl : l ≤ M D) :
    HasExactRootedPrice (H s l) .v0 1 (cost s l) := by
  have c : Connected (H s l) := lambda_connected D _ _ _ hD hs (Nat.one_le_pow _ _ (by decide))
  have u := upper hD hs star hl
  by_cases large : 8*M D ≤ (H s l).order
  · unfold cost at *; rw [Nat.max_eq_left large] at u ⊢
    exact exact_order c u
  unfold cost at *
  rw [Nat.max_eq_right (Nat.le_of_not_ge large),←Parity.pow8 hD] at u ⊢
  have v := Sharp.linear c u .vx lambdaLayer (by intro x; cases x <;> simp [lambdaLayer] <;> omega)
    (fun g => (lambdaLayer_adj_diff hD g).2) rfl rfl 1
  rwa [Nat.one_mul] at v
end Occupied
