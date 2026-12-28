import GateMatrix
namespace Prepub.K94.Packing
set_option maxHeartbeats 65000000
set_option maxRecDepth 7000

theorem frame1 : Frame (chart 1) (lower 1) (higher 1) := by
  constructor <;> decide
theorem columns1 : ∀ t ∈ lower 1,
    ((sites t).map rowId).Nodup ∧ ∀ x ∈ sites t, x ∈ sites (row (rowId x)) := by decide
end Prepub.K94.Packing
