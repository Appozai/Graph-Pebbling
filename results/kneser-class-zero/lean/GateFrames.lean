import GateRow0
import GateRow1
import GateRow2
import GateRow3
import GateRow4
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 65000000
set_option maxRecDepth 7000
theorem frames (i : Idx) : Frame (chart i) (lower i) (higher i) := by
  match i with
  | 0 => exact frame0
  | 1 => exact frame1
  | 2 => exact frame2
  | 3 => exact frame3
  | 4 => exact frame4
theorem columns (i : Idx) : ∀ t ∈ lower i,
    ((sites t).map rowId).Nodup ∧ ∀ x ∈ sites t, x ∈ sites (row (rowId x)) := by
  match i with
  | 0 => exact columns0
  | 1 => exact columns1
  | 2 => exact columns2
  | 3 => exact columns3
  | 4 => exact columns4
theorem rows_nd : (rows.flatMap sites).Nodup := by decide
theorem rows_mem : ∀ x, net x=7 ↔ x ∈ rows.flatMap sites := by decide
theorem rows_twice (g : Block → Nat) :
    sumFive (fun i => total (higher i) g) = 2*total rows g := by
  simp only [sumFive, higher, total_cons, total_nil, Nat.add_zero, rows, allRows, List.map_cons, List.map_nil, row]
  -- (g row6+g row3+g row1+g row0) + (g row7+g row4+g row2+g row0) + (g row8+g row5+g row2+g row1) + (g row9+g row5+g row4+g row3) + (g row9+g row8+g row7+g row6) = 2*(g row0+g row1+g row2+g row3+g row4+g row5+g row6+g row7+g row8+g row9)
  omega
end Prepub.K94.Packing
