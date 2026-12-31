import SevenLawShape
import SevenPileEnd
import SevenLane

/-! # Rooted Prism Theorem from two remaining statements

`LeanDense` is about one copy of `G`. `Core5` is about losses with five or six donor pairs. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven

theorem goal_of_leanDense_and_core5 (law : LeanDense) (core : Core5) : Goal :=
  goal_of_lean_and_core law (core_iff_core3.2 (core3_iff_core5.2 core))

/-- Nothing is lost on the second half. -/
theorem core5_of_goal (goal : Goal) : Core5 :=
  core3_iff_core5.1 (core_iff_core3.1 (core_of_goal goal))
end Seven
