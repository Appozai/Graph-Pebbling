import GateQuota
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 30000000
set_option maxRecDepth 6000

def middle (x : Pt) : Bool :=
  chart 0 x==4 || chart 1 x==4 || chart 2 x==4 || chart 3 x==4 || chart 4 x==4

def tagged (x : Pt) : Bool := net x==7 || middle x
def voids (C : Board Pt) (x : Pt) := if tagged x then 1-C x%2 else 0
abbrev holesAll (C : Board Pt) := mass graph (voids C)
def pts (v n : Nat) := if v=4 then n/2 else if v=8 ∨ v=16 then n else 0
def direct (x : Pt) := sumFive (fun i => pts (chart i x) 1)
def twice (x : Pt) := sumFive (fun i => pts (chart i x) 2)

theorem coeffs : ∀ x, x=0 ∨
    (net x=7 ∧ tagged x=true ∧ direct x=0 ∧ twice x=0) ∨
    (net x ≠ 7 ∧ tagged x=true ∧ direct x=0 ∧ twice x=2) ∨
    (net x ≠ 7 ∧ tagged x=false ∧ direct x=1 ∧ twice x=2) := by decide
theorem tagged_count : mass graph (fun x => if tagged x then 1 else 0)=100 := by decide
theorem middle_at : ∀ x i, chart i x=4 → tagged x=true := by decide
theorem has_eighty : ∀ x, x=0 ∨ tagged x=true ∨ ∃ i, chart i x=8 ∨ x=hub i := by decide
theorem root_clean : net 0 ≠ 7 ∧ tagged 0=false := by decide

theorem value_split (x : Pt) (n : Nat) :
    sumFive (fun i => pts (chart i x) n) = direct x*(n%2) + twice x*(n/2) := by
  have e (v : Nat) : pts v n = pts v 1*(n%2)+pts v 2*(n/2) := by
    unfold pts; split <;> (try split) <;> simp <;> omega
  unfold direct twice sumFive
  simp only [e,Nat.add_mul]
  omega

variable {C : Board Pt}

theorem site_points (h : Losing C) (x : Pt) :
    sumFive (fun i => pts (chart i x) (C x)) + (if tagged x then 1 else 0) + 2*zPairs C x =
    C x + voids C x := by
  rw [value_split]
  unfold zPairs voids
  rcases coeffs x with a|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩
  · subst x; simp [root_zero h,root_clean.1,root_clean.2]
  all_goals simp [a,b,c,d]; omega

theorem projected_total (i : Idx) (C : Board Pt) :
    mass graph (view i C) = mass graph (fun x => pts (chart i x) (C x)) := by
  unfold view
  rw [mass_collect]
  apply total_congr; intro x _
  unfold packet pts
  split
  · rw [mass_single]
  split
  · rw [mass_single]
  exact total_zero_of_all_zero (fun _ _ => rfl)

theorem book (h : Losing C) :
    sumFive (fun i => mass graph (view i C)) + 100 + 2*mass graph (zPairs C) =
    mass graph C + holesAll C := by
  rw [←tagged_count]
  unfold sumFive holesAll
  simp only [projected_total]
  unfold mass; simp only [←total_scale_left,←total_add]
  exact total_congr (fun x _ => site_points h x)

def slack (C : Board Pt) (i : Idx) := 6-sideScore i C + C (hub i)

theorem conservation (h : Losing C) :
    sumFive (slack C) + holesAll C + mass graph C = 130 + 2*mass graph (zPairs C) := by
  have m := book h
  have a := (side_bound 0 h).1; have b := (side_bound 1 h).1
  have c := (side_bound 2 h).1; have d := (side_bound 3 h).1; have e := (side_bound 4 h).1
  simp only [slack,sumFive,sideScore] at *
  omega
end Prepub.K94.Packing
