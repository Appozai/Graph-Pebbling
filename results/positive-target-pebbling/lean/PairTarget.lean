import PairBudget
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Payment
open Prepub.Demand TargetSaving
variable {V : Type} {G : Graph V} [DecidableEq V] {C D : Board V}
    {a : Nat}

omit [DecidableEq V] in
theorem available (C : Board V) : leBoard (scale 2 (pairs C)) C :=
  fun i => Nat.mul_div_le (C i) 2

/-- Either budget is adequate. The second alternative saves two units
    of overhead by retaining a pair for the final demand. -/
def Accounts (p c s a : Nat) : Prop :=
  p+2*a+1 ≤ c+s ∨ (p ≤ c ∧ p+a+1 ≤ c+s ∧ p+2*a ≤ c+s+1)

theorem account_play (h : Connected G) (pos : 0 < mass G D)
    (sel : SelectsFor G D a)
    (acct : Accounts (piK G h (mass G D)) (mass G C) (supportSize G D) a) :
    CoversDist G C D := by
  induction t : mass G D using Nat.strongRecOn generalizing C D with
  | ind t ih =>
    apply Classical.byContradiction
    intro bad
    have cash : piK G h (mass G D) + 1 ≤ mass G C + supportSize G D := by
      unfold Accounts at acct; omega
    have ord := two_vertices G (both_sides h (strong:=true) pos cash bad).1
    by_cases joint : ∃ v, 0 < C v ∧ 0 < D v
    · obtain ⟨v,hv,dv⟩ := joint
      apply bad
      apply coversDist_of_decAt G hv dv
      by_cases z : mass G (decAt D v) = 0
      · exact noDemand G _ z
      have m := mass_decAt G dv
      have g := mass_decAt G hv
      have q := supportSize_decAt_ge G D v
      have b := piK_add_two_gap G h ord (mass G (decAt D v)) (by omega)
      rw [m] at b
      have sub : leBoard (decAt D v) D := by
        intro i; by_cases d : i=v <;> simp [decAt,d]
      apply ih (mass G (decAt D v)) (by omega) (by omega) (restricted sel sub) _ rfl
      unfold Accounts at acct ⊢
      omega
    have empty (v : V) (q : 0 < D v) : C v = 0 :=
      Nat.eq_zero_of_not_pos fun e => joint ⟨v,e,q⟩
    have enough := enough_pairs h ord pos empty cash
    apply bad
    by_cases rich : 2*mass G D + a ≤ mass G (pairs C)
    · exact coversDist_mono G (available C) (select_play sel rich)
    by_cases room : mass G (pairs C) + a + piK G h (mass G D) + 2 ≤
        mass G C + supportSize G D + 2*mass G D
    · exact routing_bound h pos empty sel room enough
    unfold Accounts at acct
    exact ordinary_reserve (k:=0) h sel (available C) (by omega) (by omega) (by simpa using
      (show piK G h (mass G D) ≤ mass G C by omega))

theorem support_allowance (h : Connected G) (pos : 0 < mass G D)
    (sel : SelectsFor G D a) :
    piDist G h D + supportSize G D ≤ piK G h (mass G D) + 1 + 2*a := by
  have l := slope_support h D pos
  have v := piDist_le_of_upper G h D
    (P:=piK G h (mass G D)+1+2*a-supportSize G D)
    (fun _ m => account_play h pos sel (.inl (by omega)))
  omega

theorem target_spread (h : Connected G) (pos : 0 < mass G D)
    (sel : SelectsFor G D a)
    (wide : a+1 ≤ supportSize G D) (many : 2*a ≤ supportSize G D + 1) :
    piDist G h D ≤ piK G h (mass G D) := by
  apply piDist_le_of_upper
  intro C budget
  exact account_play h pos sel (.inr ⟨budget,by omega,by omega⟩)

/-- In any graph, if three pairs always contain a paying two at each
    demanded site, the ordinary Target comparison holds for this demand. -/
theorem target_three_pairs (h : Connected G) (pos : 0 < mass G D)
    (sel : SelectsFor G D 1) :
    piDist G h D ≤ piK G h (mass G D) := by
  by_cases wide : 2 ≤ supportSize G D
  · exact target_spread h pos sel wide (by omega)
  apply piDist_le_of_upper
  intro C budget
  apply Classical.byContradiction
  intro bad
  have s := (both_sides h (strong:=false) pos (C:=C) (by unfold credit; simp; omega) bad).2
  obtain ⟨x,y,ne,u,v⟩ := s
  have sub : leBoard (addBoard (single x 1) (single y 1)) (marks D) := by
    intro z; by_cases e : z=x
    · subst z; simp [addBoard,single,ne,marks,u]
    by_cases g : z=y
    · subst z; simp [addBoard,single,e,marks,v]
    simp [addBoard,single,e,g]
  have := mass_mono G sub
  rw [mass_add,mass_single,mass_single,marks_count] at this
  omega
end Prepub.Payment
