import OccupiedExact
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks Attach
namespace Occupied
set_option maxHeartbeats 2000000
variable {D l t : Nat} {s : Fin (D-3) → Nat}

/-- These graphs add independent vertices, each either pendant at the
root or adjacent to all of the first layer, as chosen by the mask. -/
def extend (l : Nat) (s : Fin (D-3) → Nat) (mask : Fin t → Bool) : Graph (Y s l t) where
  verts := (H s l).verts.map Sum.inl ++ (ids t).map Sum.inr
  nodup := sum_nd _ _ _
  complete := sum_all _ _ _
  adj := fun x y => match x,y with
    | .inl a, .inl b => (H s l).adj a b
    | .inr _, .inr _ => False
    | .inr w, .inl a | .inl a, .inr w =>
      if mask w then lambdaLayer a = 1 else a = .v0
  irrefl := by
    rintro (x|w)
    · exact (H s l).irrefl x
    exact id
  symm := by
    rintro (x|w) (y|u) h
    · exact (H s l).symm h
    all_goals exact h

theorem extended (l : Nat) (s : Fin (D-3) → Nat) (mask : Fin t → Bool) : Ext (extend l s mask) := by
  refine ⟨fun h => h,?_⟩
  intro w
  cases h : mask w
  · left; simp [extend,h]
  right; intro j a hj; simp [extend,h,lambdaLayer,hj]

abbrev fill (t : Nat) (B : Board (X s l)) := blend B (fun _ : Fin t => 1)

theorem link (hD : 4 ≤ D) (mask : Fin t → Bool) (x : X s l) (w : Fin t)
    (a : (extend l s mask).adj (.inl x) (.inr w)) :
    lambdaLayer x ≤ 1 ∧ (x = .v0 ∨ (H s l).adj x .v0) := by
  cases h : mask w
  · have z : x = .v0 := by simpa [extend,h] using a
    exact ⟨by simp [z,lambdaLayer],.inl z⟩
  have ly : lambdaLayer x = 1 := by simpa [extend,h] using a
  refine ⟨Nat.le_of_eq ly,.inr ?_⟩
  cases x <;> simp [H,G,LambdaTTF,lambdaAdjBool,lambdaLayer] at ly ⊢ <;> omega

theorem retain (hD : 4 ≤ D) (mask : Fin t → Bool) {q : Nat}
    (B : Board (X s l)) (fail : ¬ Delivers (H s l) B .v0 q) :
    ¬ Delivers (extend l s mask) (fill t B) (.inl .v0) q := by
  intro ok
  have z : External.credit (fill t B) = 0 :=
    total_zero_of_all_zero fun _ _ => by change 1/2=0; decide
  have core := External.restrict (G:=H s l) (J:=extend l s mask) (r:=.v0)
    (fun _ _ a => a) (fun x w a => (link hD mask x w a).2) (fun _ _ a => a) _ _ ok
  rw [z,Nat.sub_zero] at core
  exact fail core

theorem filled (mask : Fin t → Bool) (B : Board (X s l)) :
    mass (extend l s mask) (fill t B) = mass (H s l) B+t ∧
    oddCount (extend l s mask) (fill t B) = oddCount (H s l) B+t := by
  let J := extend l s mask
  have mf : mass J (fill t B) = mass (H s l) B+t := by
    rw [sum_split]
    change mass (H s l) B + total (ids t) (fun _ => 1) = _
    simp [ids,total_const]
  have c : ceilHalfMass J (fill t B) = ceilHalfMass (H s l) B+t := by
    change mass J (fun x => (fill t B x + 1)/2) = _
    rw [sum_split]
    congr 1
    change total (ids t) (fun _ => (1+1)/2) = t
    simp [ids,total_const]
  have r := mass_add_odd_eq_two_ceilHalf J (fill t B)
  have p := mass_add_odd_eq_two_ceilHalf (H s l) B
  rw [mf,c] at r
  exact ⟨mf,by change oddCount J _ = _; omega⟩

theorem extended_price (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (hl : l ≤ M D) (mask : Fin t → Bool) :
    HasExactRootedPrice (extend l s mask) (.inl .v0) 1 (cost s l+t) := by
  refine ⟨side_upper hD hs star hl (extended l s mask),?_⟩
  intro _
  have pos : 0 < cost s l := by
    have m : 1 ≤ M D := Nat.one_le_pow _ _ (by decide)
    unfold cost; omega
  obtain ⟨B,v,f⟩ := (exact_price hD hs star hl).2 pos
  exact ⟨_,by rw [(filled mask B).1,v]; omega,retain hD mask B f⟩

theorem extended_scores (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (hl : l ≤ M D) (mask : Fin t → Bool) :
    SharpScores (extend l s mask) (.inl .v0) (score s l+t) := by
  apply squeeze (side_cap hD hs star hl (extended l s mask))
  obtain ⟨B,f,v⟩ := (exact_scores hD hs star hl).1.2
  refine ⟨_,retain hD mask B f,?_⟩
  rw [(filled mask B).1,(filled mask B).2]; unfold score at v; omega

theorem extended_classification (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (hl : l ≤ M D) (mask : Fin t → Bool) (c : Connected (extend l s mask)) :
    (HasRooted2PP (extend l s mask) c (.inl .v0) ↔ l=0 ∨ 8*M D+l ≤ (H s l).order) ∧
    (HasRootedOdd2PP (extend l s mask) c (.inl .v0) ↔ l=0 ∨ 8*M D+l ≤ (H s l).order) := by
  have v := criterion c (extended_price hD hs star hl mask) (extended_scores hD hs star hl mask)
  unfold score cost at v
  rw [v.1,v.2]; omega
end Occupied
