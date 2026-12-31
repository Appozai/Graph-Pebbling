import SevenQuintDone

/-! # Audit: the case 6-NF-A

    `sixSpare_holds` is unconditional.
    `goal_of_sixFull`: the case 6-FF (`SixFull`) reduces `Goal` to the 6-FF branch (closed in `SevenSixGoal`). -/
namespace Seven

/-- With 6-NF-A closed, 6-FF alone gives `LeafSix`. -/
theorem leafSix_of_sixFull (full : SixFull) : LeafSix := leafSix_of_six full sixSpare_holds

/-- With 6-NF-A closed, 6-FF alone gives `Goal`. -/
theorem goal_of_sixFull (full : SixFull) : Goal := goal_of_six full sixSpare_holds

end Seven

#check @Seven.sixSpare_holds
#check @Seven.goal_of_sixFull
#print axioms Seven.quint_wins
#print axioms Seven.fiveDoors_holds
#print axioms Seven.sixSpare_holds
#print axioms Seven.leafSix_of_sixFull
#print axioms Seven.goal_of_sixFull
