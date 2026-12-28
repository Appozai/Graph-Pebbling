import PebblingCore
namespace Prepub.TwoFar
set_option maxHeartbeats 3000000

def pay (a k : Nat) := if k=0 then 0 else a
def thru (e : Bool) (x y : Nat) := (x + if e then y/2 else 0)/2
def together (x y : Nat) := x/2 + y/2

def cost (e : Bool) (a b c x y : Nat) :=
  pay a (thru e x y) + pay b (thru e y x) + pay c (together x y)
def legal (e : Bool) (a b c x y : Nat) :=
  (0<a → thru e x y ≤ 1) ∧ (0<b → thru e y x ≤ 1) ∧ (0<c → together x y ≤ 1)
def linked (e : Bool) (a b c : Nat) :=
  (0<a+c ∨ (e=true ∧ 0<b)) ∧ (0<b+c ∨ (e=true ∧ 0<a))

/-- Excess over the order. No sorting of the two vertices is required. -/
def excess (e : Bool) (a b c : Nat) :=
  if e then
    if a+c=0 ∨ b+c=0 then max 1 (5-(a+b))
    else if a+b+c=1 then 1 else 0
  else if c=0 then (2-a)+(2-b) else 2-(min a b+c)

theorem ceiling (e : Bool) (a b c x y : Nat) (h : linked e a b c)
    (l : legal e a b c x y) : x+y ≤ 2+cost e a b c x y+excess e a b c := by
  cases e <;> simp [linked,legal,cost,excess,thru,together,pay] at *
  all_goals split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem witness (e : Bool) (a b c : Nat) (h : linked e a b c) :
    ∃ x y, legal e a b c x y ∧ 2+cost e a b c x y+excess e a b c ≤ x+y := by
  have base (z : excess e a b c=0) : ∃ x y, legal e a b c x y ∧
      2+cost e a b c x y+excess e a b c ≤ x+y := by
    refine ⟨1,1,?_⟩
    cases e <;> simp [legal,cost,thru,pay,together,z]
  by_cases z : excess e a b c=0
  · exact base z
  cases e <;> simp [linked,excess] at h z
  · by_cases both : a=1 ∧ b=1 ∧ c=0
    · exact ⟨3,3,by simp [legal,cost,excess,pay,thru,together,both.1,both.2.1,both.2.2]⟩
    by_cases i : a+c=1
    · refine ⟨3,1,?_⟩
      simp [legal,cost,excess,pay,thru,together]; split <;> (try split at z) <;> omega
    refine ⟨1,3,?_⟩
    simp [legal,cost,excess,pay,thru,together]; split <;> (try split at z) <;> omega
  by_cases i : a+c=0
  · by_cases u : b≤4
    · refine ⟨7,0,?_⟩; simp [legal,cost,excess,pay,thru,together,i]; omega
    refine ⟨3,0,?_⟩; simp [legal,cost,excess,pay,thru,together,i]; omega
  by_cases j : b+c=0
  · by_cases u : a≤4
    · refine ⟨0,7,?_⟩; simp [legal,cost,excess,pay,thru,together,j]; omega
    refine ⟨0,3,?_⟩; simp [legal,cost,excess,pay,thru,together,j]; omega
  have k : a+b+c=1 := by split at z <;> (try split at z) <;> omega
  refine ⟨3,1,?_⟩; simp [legal,cost,excess,pay,thru,together,k]; split <;> omega

end Prepub.TwoFar
