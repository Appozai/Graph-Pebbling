import GateMatrix
namespace Prepub.K94.Packing
set_option maxHeartbeats 65000000
set_option maxRecDepth 7000

theorem frame4 : Frame (chart 4) (lower 4) (higher 4) := by
  constructor <;> decide
theorem columns4 : ∀ t ∈ lower 4,
    ((sites t).map rowId).Nodup ∧ ∀ x ∈ sites t, x ∈ sites (row (rowId x)) := by decide
end Prepub.K94.Packing
