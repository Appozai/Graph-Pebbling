import GateMatrix
namespace Prepub.K94.Packing
set_option maxHeartbeats 65000000
set_option maxRecDepth 7000

theorem frame0 : Frame (chart 0) (lower 0) (higher 0) := by
  constructor <;> decide
theorem columns0 : ∀ t ∈ lower 0,
    ((sites t).map rowId).Nodup ∧ ∀ x ∈ sites t, x ∈ sites (row (rowId x)) := by decide
end Prepub.K94.Packing
