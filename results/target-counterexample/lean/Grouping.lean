import Tokens
open GraphPebbling.Core
namespace Five
open V
set_option maxHeartbeats 2000000
def vec (a b c d e : Nat) (i : I) := if i=0 then a else if i=1 then b else
  if i=2 then c else if i=3 then d else e

def enough (x y z w h : Nat) : Prop :=
  4 ≤ x+y+h ∨ 4 ≤ z+w+h ∨ 4 ≤ x+z+w ∨ 4 ≤ y+z+w ∨ 4 ≤ z+x+y ∨ 4 ≤ w+x+y

theorem grouping (x y z w h : Nat) (p : 8 ≤ x+y+z+w+h) (R : Prop)
    (join : ∀ a b c d e u v r s t : Nat, a+u ≤ x → b+v ≤ y → c+r ≤ z → d+s ≤ w →
      e+t ≤ h → enough a b c d e → enough u v r s t → R) : R := by
  by_cases j : 4 ≤ x+y+h
  · by_cases k : 4 ≤ z+w+h
    · exact join x y 0 0 (4-(x+y)) 0 0 z w (h-(4-(x+y))) (by omega) (by omega)
        (by omega) (by omega) (by omega) (.inl (by omega)) (.inr (.inl (by omega)))
    by_cases m : 8 ≤ x+y+h
    · refine join (min x 4) (min y (4-x)) 0 0 (4-(x+y)) (x-min x 4) (y-min y (4-x))
        0 0 (h-(4-(x+y))) ?_ ?_ ?_ ?_ ?_ (.inl ?_) (.inl ?_) <;> omega
    by_cases l : y ≤ x
    · refine join (4-(y+h)) y 0 0 h (x-(4-(y+h))) 0 z w 0 ?_ ?_ ?_ ?_ ?_
        (.inl ?_) (.inr (.inr (.inl ?_))) <;> omega
    refine join x (4-(x+h)) 0 0 h 0 (y-(4-(x+h))) z w 0 ?_ ?_ ?_ ?_ ?_
      (.inl ?_) (.inr (.inr (.inr (.inl ?_)))) <;> omega
  by_cases m : 8 ≤ z+w+h
  · refine join 0 0 (min z 4) (min w (4-z)) (4-(z+w)) 0 0 (z-min z 4) (w-min w (4-z))
      (h-(4-(z+w))) ?_ ?_ ?_ ?_ ?_ (.inr (.inl ?_)) (.inr (.inl ?_)) <;> omega
  by_cases l : w ≤ z
  · refine join 0 0 (4-(w+h)) w h x y (z-(4-(w+h))) 0 0 ?_ ?_ ?_ ?_ ?_
      (.inr (.inl ?_)) (.inr (.inr (.inr (.inr (.inl ?_))))) <;> omega
  refine join 0 0 z (4-(z+h)) h x y 0 (w-(4-(z+h))) 0 ?_ ?_ ?_ ?_ ?_
    (.inr (.inl ?_)) (.inr (.inr (.inr (.inr (.inr ?_))))) <;> omega

theorem buy_false (x y z w h : Nat) (p : enough x y z w h) :
    Delivers G (pile (vec x z w y h)) (dest false) 1 := by
  rcases p with p|p|p|p|p|p
  · apply buy (g:=5) (by decide)
    change 4 ≤ x+0+0+y+h
    omega
  · apply buy (g:=4) (by decide)
    change 4 ≤ 0+z+w+0+h
    omega
  · apply buy (g:=0) (by decide)
    change 4 ≤ x+z+w+0+0
    omega
  · apply buy (g:=3) (by decide)
    change 4 ≤ 0+z+w+y+0
    omega
  · apply buy (g:=1) (by decide)
    change 4 ≤ x+z+0+y+0
    omega
  · apply buy (g:=2) (by decide)
    change 4 ≤ x+0+w+y+0
    omega
theorem two_false (f : I → Nat) (p : 8 ≤ five f) :
    Delivers G (pile f) (dest false) 2 := by
  unfold five at p
  apply grouping (f 0) (f 3) (f 1) (f 2) (f 4) (by omega)
  intro a b c d e u v r s t ha hb hc hd he h1 h2
  apply delivers_mono G _ (play_add (buy_false a b c d e h1) (buy_false u v r s t h2))
  apply pile_le
  intro i
  rcases five_cases i with rfl|rfl|rfl|rfl|rfl <;> simp [vec] <;> omega

theorem buy_true (x y z w h : Nat) (p : enough x y z w h) :
    Delivers G (pile (vec x y z w h)) (dest true) 1 := by
  rcases p with p|p|p|p|p|p
  · apply buy (g:=10) (by decide)
    change 4 ≤ x+y+0+0+h
    omega
  · apply buy (g:=13) (by decide)
    change 4 ≤ 0+0+z+w+h
    omega
  · apply buy (g:=8) (by decide)
    change 4 ≤ x+0+z+w+0
    omega
  · apply buy (g:=9) (by decide)
    change 4 ≤ 0+y+z+w+0
    omega
  · apply buy (g:=6) (by decide)
    change 4 ≤ x+y+z+0+0
    omega
  · apply buy (g:=7) (by decide)
    change 4 ≤ x+y+0+w+0
    omega
theorem two_true (f : I → Nat) (p : 8 ≤ five f) :
    Delivers G (pile f) (dest true) 2 := by
  unfold five at p
  apply grouping (f 0) (f 1) (f 2) (f 3) (f 4) (by omega)
  intro a b c d e u v r s t ha hb hc hd he h1 h2
  apply delivers_mono G _ (play_add (buy_true a b c d e h1) (buy_true u v r s t h2))
  apply pile_le
  intro i
  rcases five_cases i with rfl|rfl|rfl|rfl|rfl <;> simp [vec] <;> omega

end Five
