import PairEnd
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Payment
open Prepub.Demand TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {D A B C E S : Board V}
  {x y z u v w : V} {f : Nat} {c d : Cut G} {h : Connected G}

omit [DecidableEq V] in
theorem tight_or_more (val : Valid G B S E f) :
    (∃ c, cap G B S E c = f) ∨ Valid G B S E (f+1) := by
  by_cases k : ∃ c, cap G B S E c = f
  · exact .inl k
  exact .inr fun c => Nat.lt_of_le_of_ne (val c) (fun q => k ⟨c,q.symm⟩)

theorem disjoint_play (h : Connected G) (pos : 0 < mass G D)
    (empty : ∀ i, 0 < D i → C i = 0)
    (cash : piK G h (mass G D)+1 ≤ mass G C + supportSize G D)
    (three : ∀ i, 0 < D i → Three G i) (ord : 2 ≤ G.order) :
    CoversDist G C D := by
  have sel : SelectsFor G D 1 := fun i q => three_select (three i q)
  have enough := enough_pairs h ord pos empty cash
  by_cases rich : 2*mass G D + 1 ≤ mass G (pairs C)
  · exact coversDist_mono G (available C) (select_play sel rich)
  let r := 2*mass G D - mass G (pairs C)
  have balance : mass G (pairs C) + r = 2*mass G D := by unfold r; omega
  have valid : Valid G (pairs C) (spare C) D r := by
    by_cases z : r = 0
    · rw [z]; exact fun _ => Nat.zero_le _
    exact cut_credit h pos empty (by omega) (by omega) (by omega)
  have eq : pile (pairs C) (spare C) (fun _ => 0) = C := by
    funext i; simp only [pile,pairs,spare]; omega
  by_cases big : mass G D ≤ r
  · rw [←eq]; apply with_reserve _ valid
    intro A E _ m _; exact noDemand G _ (by omega)
  rcases tight_or_more valid with ⟨c,orig⟩|more
  · by_cases z : r = 0
    · rw [z] at balance orig
      exact Zone.play (c:=c) (h:=h) ⟨⟨pos,empty,cash,balance,orig⟩,three⟩
    exact Balance.play (h:=h) (c:=c) (f:=r) ⟨pos,empty,cash,balance,orig⟩
      (by omega) sel (fun i hi => (three i hi).two) valid (by omega)
  rw [←eq]; apply with_reserve _ more
  intro A E s m n
  have zero : mass G (fun _ => 0) = 0 := total_zero_of_all_zero (by simp)
  exact select_play (restricted sel s) (by omega)

theorem three_play (h : Connected G) (pos : 0 < mass G D)
    (three : ∀ i, 0 < D i → Three G i)
    (cash : piK G h (mass G D)+1 ≤ mass G C + supportSize G D) :
    CoversDist G C D := by
  induction t : mass G D using Nat.strongRecOn generalizing C D with
  | ind t ih =>
    apply Classical.byContradiction; intro bad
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
        (fun i j => three i (Nat.lt_of_lt_of_le j (sub i))) (by omega) rfl
    exact disjoint_play h pos
      (fun v q => Nat.eq_zero_of_not_pos fun e => joint ⟨v,e,q⟩) cash three ord

/-- Strong Target holds whenever each requested site has no triple of
    far sources with pairwise disjoint sets of common neighbors. -/
theorem strong_three (h : Connected G) (pos : 0 < mass G D)
    (three : ∀ i, 0 < D i → Three G i) :
    piDist G h D + supportSize G D ≤ piK G h (mass G D) + 1 := by
  have := slope_support h D pos
  have v := piDist_le_of_upper G h D
    (P:=piK G h (mass G D)+1-supportSize G D)
    (fun _ m => three_play h pos three (by omega))
  omega

theorem dense_strong (h : Connected G) {δ : Nat} (low : ∀ v, δ ≤ degree G v)
    (density : 3*G.order < 5*δ + 6) (D : Board V) (pos : 0 < mass G D) :
    piDist G h D + supportSize G D ≤ piK G h (mass G D) + 1 :=
  strong_three h pos (fun i _ => degree_three low (by have := low i; omega))

end Prepub.Payment
