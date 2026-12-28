import PairLastThree
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Payment
open Prepub.Demand TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {D A B C E S : Board V}
  {x y z u v w : V} {f : Nat} {c d : Cut G} {h : Connected G}

variable {a : Nat}

theorem allowance_play (h : Connected G) (pos : 0 < mass G D)
    (two : ∀ i, 0 < D i → ReachTwo G i)
    (sel : SelectsFor G D a) (wide : 2 ≤ a)
    (ordPrice : piK G h (mass G D) ≤ mass G C)
    (sum : piK G h (mass G D) + 2*a ≤ mass G C + supportSize G D + 2) :
    CoversDist G C D := by
  induction t : mass G D using Nat.strongRecOn generalizing C D with
  | ind t ih =>
    apply Classical.byContradiction; intro bad
    have cash : piK G h (mass G D) + 1 ≤ mass G C + supportSize G D := by omega
    have ord := two_vertices G (both_sides h (strong:=true) pos cash bad).1
    apply bad
    by_cases joint : ∃ v, 0 < C v ∧ 0 < D v
    · obtain ⟨v,hv,dv⟩ := joint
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
      exact ih (mass G (decAt D v)) (by omega) (by omega)
        (fun i j => two i (Nat.lt_of_lt_of_le j (sub i))) (restricted sel sub)
        (by omega) (by omega) rfl
    have empty (v : V) (q : 0 < D v) : C v = 0 :=
      Nat.eq_zero_of_not_pos fun e => joint ⟨v,e,q⟩
    have enough := enough_pairs h ord pos empty cash
    by_cases high : 2*mass G D+a ≤ mass G (pairs C)+2
    · exact ordinary_reserve (k:=0) h sel (available C) (by omega) high (by simpa)
    by_cases low : 2*mass G D+a ≥ mass G (pairs C)+4
    · exact routing_bound h pos empty sel (by omega) enough
    have eq : pile (pairs C) (spare C) (fun _ => 0) = C := by
      funext i; simp only [pile,pairs,spare]; omega
    have valid : Valid G (pairs C) (spare C) D (min 2 (mass G D)) :=
      cut_credit h pos empty (by omega) (by omega) (by omega)
    by_cases small : mass G D ≤ 2
    · rw [←eq]; apply with_reserve _ valid
      intro A E _ m _; exact noDemand G _ (by omega)
    rw [Nat.min_eq_left (by omega : 2 ≤ mass G D)] at valid
    rcases tight_or_more valid with ⟨c,orig⟩|more
    · exact retain_two h pos empty (by have := decomp G C; omega)
        orig two sel wide valid (by omega) (by omega)
    rw [←eq]; apply with_reserve _ more
    intro A E s m n
    have zero : mass G (fun _ => 0) = 0 := total_zero_of_all_zero (by simp)
    exact select_play (restricted sel s) (by omega)

theorem allowance_target (h : Connected G) (pos : 0 < mass G D)
    (two : ∀ i, 0 < D i → ReachTwo G i)
    (sel : SelectsFor G D a) (wide : 2 ≤ a) :
    piDist G h D ≤ piK G h (mass G D) + (2*a - (supportSize G D + 2)) := by
  apply piDist_le_of_upper
  intro C budget
  exact allowance_play h pos two sel wide (by omega) (by omega)

theorem target_four_pairs (h : Connected G) (pos : 0 < mass G D)
    (two : ∀ i, 0 < D i → ReachTwo G i)
    (sel : SelectsFor G D 2) :
    piDist G h D ≤ piK G h (mass G D) := by
  by_cases wide : 2 ≤ supportSize G D
  · have := allowance_target h pos two sel (by omega)
    omega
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
