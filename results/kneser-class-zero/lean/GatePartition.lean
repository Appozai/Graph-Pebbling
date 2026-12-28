import GateFrames
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
def groups (C : Board Pt) (t : Block) := if size C t > 0 then 1 else 0
def U (C : Board Pt) := total rows (groups C)
def R (C : Board Pt) := rankOf C rows
def F (C : Board Pt) := sumFive fun i => rankOf C (lower i)
def L (C : Board Pt) := sumFive fun i => 196-tally (chart i) C
def cost (i : Idx) (C : Board Pt) := score C (lower i) (higher i)
def margin (C : Board Pt) (i : Idx) := 196-tally (chart i) C-cost i C
def J (C : Board Pt) := sumFive (margin C)
variable {C : Board Pt}

theorem sum_sizes (ts : List Block) (C : Board Pt) :
    total ts (size C)=total (ts.flatMap sites) (busy C) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [List.flatMap_cons,total_cons,total_append,ih]; rfl

theorem H_rows (C : Board Pt) : total rows (size C)=count C := by
  rw [sum_sizes]; exact total_nodup_perm_eq _ _ rows_nd unique_sources
    (fun x => (rows_mem x).symm.trans mem.symm) _

theorem H_sides (C : Board Pt) (i : Idx) :
    total (lower i) (size C) + total (higher i) (size C) = count C := by
  rw [sum_sizes,sum_sizes,←total_append]
  exact total_nodup_perm_eq _ _ (frames i).nodup unique_sources
    (fun x => ((frames i).perm x).symm.trans mem.symm) _

theorem local_rank (C : Board Pt) (t : Block) :
    let s := size C t
    let r := payout C t
    let u := groups C t
    s ≤ 2*r ∧ 2*s+3*u ≤ 5*r ∧ 3*s+5*u ≤ 8*r ∧ u ≤ s ∧ s ≤ 6*u ∧
      (2 ≤ s → 2 ≤ r) ∧ r ≤ s := by
  have q := total_le_total (xs:=sites t) (f:=busy C) (g:=fun _ => 1)
    (by intro x _; unfold busy;split <;> omega)
  rw [total_const,Nat.mul_one] at q
  change size C t ≤ 6 at q
  simp only [payout,groups,rk]
  split <;> split <;> (try split) <;> omega

theorem profile (C : Board Pt) :
    count C ≤ 2*R C ∧ 2*count C+3*U C ≤ 5*R C ∧ 3*count C+5*U C ≤ 8*R C ∧
      U C ≤ count C ∧ count C ≤ 6*U C ∧ R C ≤ count C ∧ (2 ≤ count C → 2 ≤ R C) := by
  rw [←H_rows]; unfold U R rankOf
  generalize rows = ts
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have a := local_rank C t
    simp only [total_cons] at *
    omega

theorem subrows (C : Board Pt) (i : Idx) (t : Block) (a : t ∈ lower i) :
    size C t ≤ U C := by
  let g j := groups C (row j)
  have u : U C=total allRows g := raw_map allRows row _
  obtain ⟨n,b⟩ := columns i t a
  have p := total_le_total (xs:=sites t) (f:=busy C) (g:=fun x => g (rowId x)) (by
    intro x m
    have v := le_total_of_mem (f:=busy C) (b x m)
    change busy C x ≤ size C (row (rowId x)) at v
    unfold g groups
    by_cases z : 2 ≤ C x
    · simp [busy,z] at v; simp [busy,z,show 0 < size C (row (rowId x)) by omega]
    simp [busy,z])
  rw [←raw_map (sites t) rowId g] at p
  rw [u]; apply Nat.le_trans p
  let xs := (sites t).map rowId
  let r j := decide (j ∈ xs)
  have all : ∀ j, j ∈ allRows := by decide
  have eq : total xs g = total (allRows.filter r) g :=
    total_nodup_perm_eq _ _ n ((show allRows.Nodup by decide).filter _)
      (by intro x; simp [r,all,xs]) _
  rw [eq,total_filter_split allRows r g]; omega

theorem off_line (C : Board Pt) (i : Idx) (ts : List Block) (ok : ∀ t ∈ ts, t ∈ lower i) :
    let n := total ts (size C)
    let f := rankOf C ts
    n ≤ 2*f ∧ f ≤ n ∧ (U C ≤ 2 → f=n) ∧ (U C=3 → 2*n ≤ 3*f) := by
  unfold rankOf
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have a := local_rank C t
    have b := subrows C i t (ok _ (by simp))
    have q : (U C ≤ 2 → payout C t=size C t) ∧ (U C=3 → 2*size C t ≤ 3*payout C t) := by
      unfold payout rk; split <;> (try split) <;> omega
    have l := ih (fun x m => ok _ (.tail _ m))
    simp only [total_cons] at *; omega

theorem off_profile (C : Board Pt) :
    3*count C ≤ 2*F C ∧ (U C ≤ 2 → F C=3*count C) ∧ (U C=3 → 2*count C ≤ F C) := by
  have g (i : Idx) := off_line C i (lower i) (fun _ t => t)
  have := g 0; have := g 1; have := g 2; have := g 3; have := g 4
  have := H_sides C 0; have := H_sides C 1; have := H_sides C 2
  have := H_sides C 3; have := H_sides C 4
  have t := rows_twice (size C)
  rw [H_rows] at t
  unfold F; simp only [sumFive] at *; omega

theorem allowance (h : Losing C) :
    8*mass graph C + 4*mass graph (zEven C) + 2*F C + 8*R C + J C ≤
      1040+2*mass graph (zPairs C) := by
  have eq (i : Idx) : margin C i + tally (chart i) C + cost i C = 196 := by
    have := rank_bound (frames i) (ok i) h
    unfold margin cost; omega
  have v := rows_twice (payout C)
  have := eq 0; have := eq 1; have := eq 2; have := eq 3; have := eq 4
  have g := accounting h
  change _ = tally (chart 0) C+tally (chart 1) C+tally (chart 2) C+tally (chart 3) C+tally (chart 4) C+_+_ at g
  simp only [cost,score,F,R,J,sumFive,rankOf] at *
  omega
end Prepub.K94.Packing
