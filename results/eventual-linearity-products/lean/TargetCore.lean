import TargetStock
open GraphPebbling.Core GraphPebbling.PaperF TargetSaving
namespace Prepub.Demand
variable {V : Type} {G : Graph V} [DecidableEq V] {C D U A : Board V}
    {m t b : Nat} {y z : V}

theorem redirect_stock (h : Connected G) (diam : HasDiam G m)
    (extra : Extra D A) (zero : A y = 0)
    (room : stockLimit (supportSize G U) b (2^m) ≤ D y) (totalD : t ≤ mass G D)
    (uz : 0 < U z) (subC : leBoard C U)
    (big : t * 2^m < mass G C + b) (win : Delivers G (addBoard C A) y t) :
    ∃ B, leBoard B D ∧ mass G B = t ∧ CoversDist G C B := by
  induction t using Nat.strongRecOn generalizing C with
  | ind t ih =>
    by_cases small : t ≤ D y
    · exact marked_part extra zero small win
    have peel : Peel G (2^m) C A y t := by
      apply Classical.byContradiction
      intro bad
      have := stock_bound uz subC big win bad
      omega
    obtain ⟨k,S,hk,kt,s,sub,r⟩ := peel
    have count := minus_mass G sub
    rw [scale_mass,s,Nat.mul_comm (2^m)] at count
    have size : (t-k)*2^m < mass G (minus C (scale (2^m) S)) + b := by
      have := Nat.mul_le_mul_right (2^m) kt
      rw [Nat.sub_mul]; omega
    obtain ⟨B,bd,mb,b⟩ := ih (t-k) (by omega) (C:=minus C (scale (2^m) S)) (by omega) (fun x => Nat.le_trans (Nat.sub_le ..) (subC x)) size r
    have := minus_mass G bd
    obtain ⟨E,es,me⟩ := trim_board G (minus D B) k (by omega)
    refine ⟨addBoard B E,?_,?_,?_⟩
    · intro x; have := es x; have := bd x
      simp only [addBoard,minus] at *; omega
    · rw [mass_add,mb,me]; omega
    · have c := coversDist_add G b (chunk_play h diam S E (by omega))
      rw [subtract sub] at c
      exact c

/-- The total stock pays for the augmented stack. Only actual source sites
    are needed when estimating how much can be lost to residues. -/
theorem stock_cover (h : Connected G) (diam : HasDiam G m)
    (money : piK G h (mass G D)+1 ≤ mass G C + supportSize G D)
    (big : mass G D * 2^m < mass G C + b)
    (room : stockLimit (supportSize G C) b (2^m) ≤ D y) :
    CoversDist G C D := by
  have hy : 0 < D y := Nat.lt_of_lt_of_le
    (show 0 < stockLimit (supportSize G C) b (2^m) by unfold stockLimit; omega) room
  have mt : 0 < mass G D := Nat.lt_of_lt_of_le hy (le_total_of_mem (G.complete y))
  have sz := slope_support h D mt
  have l := Nat.le_trans (mass_le_bill G (cost_pos h) D y) (bill_le h D y)
  obtain ⟨v,hv⟩ := positive_site (G:=G) (B:=C) (by omega)
  let A := decAt (marks D) y
  have ex : Extra D A := by
    intro x
    by_cases a : x = y
    · subst x; simp [A,decAt,marks,hy]
    simp [A,decAt,marks,a]; split <;> omega
  have zero : A y = 0 := by simp [A,decAt,marks,hy]
  have ma : mass G A + 1 = supportSize G D := by
    rw [← marks_count]
    exact mass_decAt G (by simp [marks,hy])
  have hr := piRooted_le_piK G h y (mass G D)
  have win := (piRooted_spec G h y (mass G D)).1 (addBoard C A) (by rw [mass_add]; omega)
  obtain ⟨B,sub,mb,b⟩ := redirect_stock h diam ex zero room (Nat.le_refl _) hv (leBoard_refl _) big win
  have eq : B = D := by
    have r : mass G (minus D B) = 0 := by have := minus_mass G sub; omega
    funext x
    have e := total_eq_zero_iff.mp r x (G.complete x)
    have := sub x
    unfold minus at e; omega
  exact eq ▸ b

/-- A fixed-graph finite test for either comparison. Each price is tested
    only at exact budget, with disjoint supports of size at least two. -/
def stockTest (h : Connected G) (m : Nat) (strong : Bool) : Prop :=
  ∀ (C D : Board V), 0 < mass G D → spread C → spread D →
    (∀ x, 0 < D x → C x = 0) →
    mass G C + credit G strong D = piK G h (mass G D) + 1 →
    (∀ x, D x < stockLimit (supportSize G C)
      (mass G D * 2^m + 1 - mass G C) (2^m)) →
    CoversDist G C D

theorem exact_test (h : Connected G) (diam : HasDiam G m) (strong : Bool) :
    (∀ D : Board V, 0 < mass G D →
      piDist G h D + credit G strong D ≤ piK G h (mass G D) + 1) ↔ stockTest h m strong := by
  constructor
  · intro w C D pos _ _ _ money _
    exact (piDist_spec G h D).1 C (by have := w D pos; omega)
  intro test D pos
  have a := credit_le strong pos
  have c := slope_support h D pos
  suffices piDist G h D ≤ piK G h (mass G D) + 1 - credit G strong D by omega
  apply piDist_le_of_upper
  intro C large
  apply Classical.byContradiction
  intro bad
  obtain ⟨B,E,_,_,empty,q,money,lose⟩ :=
    cancel_common h (strong:=strong) pos (by omega) bad
  have low := slope_support h E q
  have creditE := credit_le strong q
  obtain ⟨F,sub,mf⟩ := trim_board G B (piK G h (mass G E) + 1 - credit G strong E) (by omega)
  have f : ¬ CoversDist G F E := fun s => lose (coversDist_mono G sub s)
  obtain ⟨uf,se⟩ := both_sides h (strong:=strong) q (C:=F) (by omega) f
  apply f
  refine test F E q uf se (fun x p => Nat.eq_zero_of_le_zero
    (Nat.le_trans (sub x) (Nat.le_of_eq (empty x p)))) (by omega) ?_
  intro x
  apply Nat.lt_of_not_ge
  intro room
  exact f (stock_cover h diam (by omega) (by omega) room)

theorem strong_stock_iff (h : Connected G) (diam : HasDiam G m) :
    (∀ D : Board V, 0 < mass G D →
      piDist G h D + supportSize G D ≤ piK G h (mass G D) + 1) ↔ stockTest h m true :=
  exact_test h diam true

theorem target_stock_iff (h : Connected G) (diam : HasDiam G m) :
    (∀ D : Board V, 0 < mass G D →
      piDist G h D ≤ piK G h (mass G D)) ↔ stockTest h m false := by
  simpa [credit] using exact_test h diam false

end Prepub.Demand
