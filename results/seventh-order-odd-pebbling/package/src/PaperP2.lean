import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic

/-! Integer packing and tower lift for three donor layers. -/
namespace PaperP2

/-- The load is measured relative to the owner's single-slot fallback. -/
structure Upgrade where
  load : ℕ
  gain : ℕ
  width : load ≤ 4
  valuable : load ≤ 2 * gain

def used (l : List Upgrade) : ℕ := (l.map Upgrade.load).sum
def saving (l : List Upgrade) : ℕ := (l.map Upgrade.gain).sum

theorem valuable_sum (l : List Upgrade) : used l ≤ 2 * saving l := by
  induction l with
  | nil => simp [used, saving]
  | cons a t h =>
    have := a.valuable
    change a.load + used t ≤ 2 * (a.gain + saving t)
    omega

theorem fit_prefix (l : List Upgrade) (k : ℕ) (h : k ≤ used l) :
    ∃ p q, l = p ++ q ∧ used p ≤ k ∧ k ≤ used p + 3 := by
  induction l generalizing k with
  | nil => exact ⟨[], [], rfl, Nat.zero_le _, by simp [used] at *; omega⟩
  | cons a t ih =>
    change k ≤ a.load + used t at h
    by_cases f : k < a.load
    · have := a.width
      exact ⟨[], a::t, rfl, Nat.zero_le _, by omega⟩
    · obtain ⟨p,q,e,b,c⟩ := ih (k-a.load) (by omega)
      refine ⟨a::p,q,by simp [e],?_,?_⟩
      · change a.load + used p ≤ k
        omega
      · change k ≤ a.load + used p + 3
        omega

/-- Removing the caps in order gives one of three simultaneous lower bounds. -/
theorem premium_bound (A F G a b gain : ℕ)
    (first : gain ≥ A ∨ gain ≥ a + F ∨ gain ≥ b + G) :
    min A (min (a+F) (b+G)) ≤ gain := by omega

/-- All costs except the last comparison use apex pairs.  The last one
is doubled to avoid rounding the half-price fallback. -/
theorem five_bounds (l : List Upgrade) (G A F a b c R m limit : ℕ)
    (first : G + saving l ≥ A ∨ G + saving l ≥ a + F ∨ G + saving l ≥ b + G)
    (hA : m+2*R ≤ limit+2*A) (ha : m+2*R ≤ limit+2*(a+F))
    (hb : m+2*R ≤ limit+2*(b+G)) (hc : m+2*R ≤ limit+2*c)
    (hh : m+2*R+3 ≤ limit+c+G) :
    (c ≤ G ∧ m+2*R ≤ limit+2*c) ∨
    (∃ p q, l = p ++ q ∧ G + used p ≤ c ∧
        m+2*R ≤ limit+2*(G+saving p)) := by
  by_cases h : c ≤ G
  · exact Or.inl ⟨h,hc⟩
  right
  by_cases j : G + used l ≤ c
  · exact ⟨l,[], by simp, j, by omega⟩
  obtain ⟨p,q,e,bp,cp⟩ := fit_prefix l (c-G) (by omega)
  have := valuable_sum p
  exact ⟨p,q,e,by omega,by omega⟩

/-- When the highest tier fills, each of those upgrades carries its
owner's middle fallback plus at least one unit of additional saving. -/
theorem assign_high (x a highValue highMiddle idleMiddle idleValue : ℕ)
    (fill : x=a ∨ idleValue=idleMiddle)
    (premium : highValue ≥ highMiddle+x) :
    highValue+idleValue = highValue+idleMiddle ∨
    highValue+idleMiddle ≥ a+highMiddle+idleMiddle := by
  omega

theorem assign_middle (x y b highValue midValue highLow midLow idleLow : ℕ)
    (fill : 2*x+y=b)
    (hi : highValue ≥ 2*x+highLow) (md : midValue ≥ y+midLow) :
    highValue+midValue+idleLow ≥ b+(highLow+midLow+idleLow) := by omega

theorem upper_layer (q n p o u : ℕ) (_pos : 0 < q)
    (h : (n ≤ 2*q ∧ u+2*n ≤ 4*q) ∨ (n ≤ q ∧ u+2*n ≤ 4*q+1))
    (hp : p < n) (ho : o ≤ 4*q) :
    let r := max (n-p) (2*(n-p)-o)
    1 ≤ r ∧ ((r ≤ 4*q ∧ u+2*p+o+2*r ≤ 8*q) ∨
      (r ≤ 2*q ∧ u+2*p+o+2*r ≤ 8*q+1)) := by
  dsimp
  omega

theorem combine_blocks (q n u lower : ℕ) (_pos : 0 < q)
    (h : (n ≤ 2*q ∧ u+2*n ≤ 4*q) ∨ (n ≤ q ∧ u+2*n ≤ 4*q+1))
    (general : lower+1 ≤ 1020*q + 2*n)
    (small : n ≤ q → lower+1 ≤ 1019*q + 2*n) :
    u+lower < 1024*q := by omega

theorem donor (q : ℕ) (h : 0 < q) :
    (6404*q-1+383*q)+(1+383*q) = 7*(1024*q)+2*q ∧
    6404*q-1 < 2*(3202*q) ∧ 14*q-2 ≥ 12*q := by omega

theorem envelope_numbers :
    (max 694 (max 696 (max 727 (max 815 (711+3)))) = 815) ∧
    (max 1024 (max 1001 (max 1015 (max 982 (983+3)))) = 1024) := by decide

end PaperP2
#print axioms PaperP2.valuable_sum
#print axioms PaperP2.fit_prefix
#print axioms PaperP2.premium_bound
#print axioms PaperP2.five_bounds
#print axioms PaperP2.assign_high
#print axioms PaperP2.assign_middle
#print axioms PaperP2.upper_layer
#print axioms PaperP2.combine_blocks
#print axioms PaperP2.donor
#print axioms PaperP2.envelope_numbers
