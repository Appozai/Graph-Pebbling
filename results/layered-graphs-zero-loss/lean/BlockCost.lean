namespace BlockCost
set_option maxHeartbeats 1600000
def need (w t : Nat) := (2-w) + (2-w-t)
def twice (w t : Nat) := (4-w) + (4-w-t)
def bill (w t o v u b : Nat) :=
  o + w + b + v + 2*min (need w t) (need v u)
def good (o : Nat) := if o=3 then 1 else 0

theorem cost_pos {w t : Nat} (a : w ≤ 1) :
    1 ≤ need w t ∧ need w t + 1 ≤ twice w t := by
  unfold need twice; omega

theorem triple {w t o : Nat} (a : w ≤ 1) (b : o ≤ 3) (c : o ≤ t) :
    need w t + w + o ≤ 4 + good o ∧
    twice w t + w + o ≤ 8 ∧
    2*need w t + w + o ≤ 8 := by
  unfold need twice good; split <;> omega

theorem singleton {w t o : Nat} (a : w ≤ 1) (b : o ≤ 1) (c : o ≤ t) :
    need w t + w + o ≤ 4 ∧ w+o ≤ 2 := by
  unfold need; omega

theorem gamma {w t o v u b : Nat} (hw : w ≤ 1) (hv : v ≤ 1)
    (ho : o ≤ 3) (hb : b ≤ 1) (ht : o ≤ t) (hu : b ≤ u) :
    bill w t o v u b ≤ 8 ∧
    (2 ≤ t → o ≤ 2 → bill w t o v u b ≤ 7) ∧
    (bill w t o v u b = 8 → 2+o ≤ 2*t → o=3) := by
  unfold bill need
  omega

theorem gain (a b c : Nat) :
    ∃ x y z : Nat, x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 ∧ x+y+z=2 ∧
    ((a+x)%2 + (b+y)%2 + (c+z)%2 ≤ 2) ∧
    2 ≤ (a+x+1)/2+(b+y+1)/2+(c+z+1)/2 := by
  by_cases h : a%2=0 ∧ b%2=0 ∧ c%2=1
  · exact ⟨1,0,1,by omega⟩
  exact ⟨1,1,0,by omega⟩

theorem upper_step {R p o n : Nat} (pos : p < R) (ho : o ≤ n) :
    let next := max (R-p) (2*R-2*p-o)
    0 < next ∧
    (o < R-p → next ≤ 2*R ∧ p+o+next ≤ R+R) ∧
    (R-p ≤ o → next ≤ R ∧ p+o+next ≤ R+n) := by
  dsimp; omega

theorem reserve {m l u P o v a b d : Nat}
    (hm : 2 ≤ m) (hl : l ≤ m) (ha : a ≤ 1) (hb : b ≤ l) (hd : 1 ≤ d)
    (hu : u ≤ 2*m) (count : o+v ≤ 6*m)
    (score : 6*m+u+d ≤ P+o+v+a)
    (loss : P+o+v+(2*m-u)+min l (2*m-u) < 8*m+b) :
    d+min l (2*m-u)+(1-a) ≤ b ∧ m+d ≤ u ∧ 2*d+1 ≤ P ∧ (b=d → a=1) := by
  omega

theorem receiver {m d s r upper mid odd pool apex charged : Nat}
    (a : apex ≤ 1) (b : r ≤ m)
    (up : upper + 2*mid + 2*r ≤ s+2)
    (cost : odd + 2*charged + 2*(m-r) + d ≤ 8*m)
    (stock : upper + 2*mid + odd + 2*pool + apex + d = s+2+6*m) :
    charged ≤ pool := by omega
end BlockCost
