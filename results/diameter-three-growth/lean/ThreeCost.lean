namespace TriGrowth

def score (n w : Nat) := 3*(n/4)+(n%4)/2 - (if n%4 = 0 ∧ 0 < w then 1 else 0)

theorem less {a b v w : Nat} (h : a < b) : score a v ≤ score b w := by
  unfold score; split <;> split <;> omega

theorem inc {a w : Nat} : score (a+1) w ≤ score a w + 2 := by
  unfold score; split <;> split <;> omega

theorem incw {a w : Nat} : score (a+1) (w+1) ≤ score a w + 1 := by
  unfold score; split <;> split <;> omega

theorem two {a w : Nat} : score a w + 1 ≤ score (a+2) w ∧
    score (a+2) w ≤ score a w + 2 := by
  unfold score; split <;> split <;> omega

theorem twow {a w : Nat} : score a w + 1 ≤ score (a+2) (w+2) := by
  unfold score; split <;> split <;> omega

theorem four {a w : Nat} (hw : w ≤ a) : score a w + 3 ≤ score (a+4) w := by
  unfold score; split <;> split <;> omega
end TriGrowth
