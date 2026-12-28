import GateMatrix
namespace Prepub.K94.Packing
set_option maxHeartbeats 65000000
set_option maxRecDepth 7000

theorem frame2 : Frame (chart 2) (lower 2) (higher 2) := by
  constructor <;> decide
theorem columns2 : ∀ t ∈ lower 2,
    ((sites t).map rowId).Nodup ∧ ∀ x ∈ sites t, x ∈ sites (row (rowId x)) := by decide
end Prepub.K94.Packing
