import GateMatrix
namespace Prepub.K94.Packing
set_option maxHeartbeats 65000000
set_option maxRecDepth 7000

theorem frame3 : Frame (chart 3) (lower 3) (higher 3) := by
  constructor <;> decide
theorem columns3 : ∀ t ∈ lower 3,
    ((sites t).map rowId).Nodup ∧ ∀ x ∈ sites t, x ∈ sites (row (rowId x)) := by decide
end Prepub.K94.Packing
