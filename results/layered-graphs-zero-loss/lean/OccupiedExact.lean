import OccupiedPrice
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks Attach
namespace Occupied
set_option maxHeartbeats 1800000
variable {D l t : Nat} {s : Fin (D-3) → Nat}

def SharpScores {V : Type} (J : Graph V) (r : V) (p : Nat) :=
  Sharp.MaxFailedScore J r (2*p) ∧
  (∀ B, ¬ Delivers J B r 2 → mass J B + supportSize J B ≤ 2*p) ∧
  ∃ B, ¬ Delivers J B r 2 ∧ mass J B + oddCount J B = 2*p ∧
    mass J B + supportSize J B = 2*p

theorem squeeze {V : Type} {J : Graph V} {r : V} {p : Nat}
    (upper : ∀ B, ¬ Delivers J B r 2 → mass J B + supportSize J B ≤ 2*p)
    (w : ∃ B, ¬ Delivers J B r 2 ∧ mass J B + oddCount J B = 2*p) :
    SharpScores J r p := by
  refine ⟨⟨fun B f => Nat.le_trans (Nat.add_le_add_left (odd_le_support J B) _) (upper B f),w⟩,upper,?_⟩
  obtain ⟨B,f,e⟩ := w
  exact ⟨B,f,e,by have := upper B f; have := odd_le_support J B; omega⟩

theorem criterion {V : Type} [DecidableEq V] {J : Graph V} {r : V} {p a : Nat}
    (c : Connected J) (h : HasExactRootedPrice J r 1 a) (z : SharpScores J r p) :
    (HasRooted2PP J c r ↔ p ≤ a) ∧ (HasRootedOdd2PP J c r ↔ p ≤ a) := by
  have e := exactRootedPrice_unique (piRooted_spec J c r 1) h
  obtain ⟨B,f,g,k⟩ := z.2.2
  unfold HasRooted2PP HasRootedOdd2PP HasRootedOddTPP
  constructor
  · constructor
    · intro w; exact Nat.le_of_not_gt (fun gt => f (w B (by omega)))
    intro le A enough
    exact Classical.byContradiction fun bad => by have := z.2.1 A bad; omega
  constructor
  · intro w; exact Nat.le_of_not_gt (fun gt => f (w B (by omega)))
  intro le A enough
  exact Classical.byContradiction fun bad => by have := z.1.1 A bad; omega

theorem exact_scores (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s) (hl : l ≤ M D) :
    SharpScores (H s l) .v0 (score s l) := by
  apply squeeze (cap hD hs star hl)
  by_cases h : 8*M D+l ≤ (H s l).order
  · obtain ⟨f,g⟩ := Sharp.flat (H s l) .v0
    refine ⟨_,f,?_⟩
    rw [mass_add_odd_eq_two_ceilHalf,g,Nat.max_eq_left h]
  exact ⟨_,Parity.losing hD hs hl,by rw [Nat.max_eq_right (by omega)]; exact (Parity.sizes s l hl).2.1⟩

theorem classification (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (hl : l ≤ M D) (c : Connected (H s l)) :
    (HasRooted2PP (H s l) c .v0 ↔ l=0 ∨ 8*M D+l ≤ (H s l).order) ∧
    (HasRootedOdd2PP (H s l) c .v0 ↔ l=0 ∨ 8*M D+l ≤ (H s l).order) := by
  have v := criterion c (exact_price hD hs star hl) (exact_scores hD hs star hl)
  unfold score cost at v
  rw [v.1,v.2]; omega

theorem canonical (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (c : Connected (LambdaCanon D s)) :
    HasRooted2PP (LambdaCanon D s) c .v0 ↔ 3*M D ≤ sumUp D s + 2 := by
  have h := (classification hD hs star (Nat.le_refl _) c).1
  have m : 1 ≤ M D := Nat.one_le_pow _ _ (by decide)
  apply h.trans; rw [lambda_order]; omega

theorem truncated (D t : Nat) (hD : 4 ≤ D) (c : Connected (LambdaTrunc D t)) :
    HasRooted2PP (LambdaTrunc D t) c .v0 ↔ M D ≤ t := by
  have h := (classification hD std_wide (stdWidths_starCond D) (Nat.sub_le _ t) c).1
  have eq := standard_size hD
  rw [Parity.pow8 hD] at eq
  unfold price at eq
  apply h.trans; rw [lambda_order]; omega
end Occupied
