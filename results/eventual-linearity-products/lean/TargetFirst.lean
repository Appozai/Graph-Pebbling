import TargetSparse
open GraphPebbling.Core GraphPebbling.PaperF TargetSaving
namespace Prepub.Demand
variable {V : Type} {G : Graph V} [DecidableEq V] {C D : Board V} {m : Nat}

def LossAt (h : Connected G) (strong : Bool) (t : Nat) :=
  ∃ C D : Board V, mass G D = t ∧ 0 < t ∧
    piK G h t + 1 ≤ mass G C + credit G strong D ∧ ¬ CoversDist G C D

def Critical (h : Connected G) (m t : Nat) :=
  t ≤ Table.onset G.order ∧
  (t ≤ G.order ∨ piK G h t < piK G h (t-1) + 2^m)

theorem credit_repeat (G : Graph V) (strong : Bool) {y : V} (d : 2 ≤ D y) :
    credit G strong (decAt D y) = credit G strong D := by
  have e : marks (decAt D y) = marks D := by
    funext x
    by_cases b : x=y
    · subst x; simp [marks,decAt,show 0 < D y - 1 by omega,show 0 < D y by omega]
    simp [marks,decAt,b]
  unfold credit; rw [←marks_count,←marks_count,e]

theorem critical_first (h : Connected G) (diam : HasDiam G m) (strong : Bool)
    (p : 0 < mass G D)
    (money : piK G h (mass G D)+1 ≤ mass G C + credit G strong D)
    (loss : ¬ CoversDist G C D)
    (small : ∀ i, i < mass G D → ¬ LossAt h strong i) :
    Critical h m (mass G D) := by
  have n : 0 < G.order := by obtain ⟨x,_,_⟩ := diam.2; exact List.length_pos_of_mem (G.complete x)
  have step : G.order < mass G D → piK G h (mass G D) < piK G h (mass G D-1) + 2^m := by
    intro big
    apply Nat.lt_of_not_ge
    intro gap
    obtain ⟨y,_,dy⟩ := exists_ge_of_total_gt G.verts D 1
      (by rw [Nat.mul_one]; exact big)
    have c := credit_le strong p
    have s := (TargetSaving.size G D p).2.1
    have b := stack_floor h diam (mass G D)
    have q : 0 < 2^m := Nat.one_le_two_pow
    have z : G.order*(2^m-1) < mass G C := by
      have w := Nat.mul_lt_mul_of_pos_right big q
      have := Nat.le_mul_of_pos_right G.order q
      rw [Nat.mul_sub,Nat.mul_one]; omega
    obtain ⟨x,_,g⟩ := exists_ge_of_total_gt G.verts C _ z
    obtain ⟨A,e,_,a⟩ := take_pile G (x:=x) (B:=C) (a:=2^m) (by omega)
    have md := mass_decAt G (show 1 ≤ D y by omega)
    have cr := credit_repeat G strong dy
    apply small (mass G D-1) (by omega)
    refine ⟨A,decAt D y,by omega,by omega,by omega,?_⟩
    intro solve
    have one : Delivers G (single x (2^m)) y 1 :=
      delivers_of_walkLen G (metric h x y).1
        (by simpa [single] using Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) (bounded h diam x y))
    have f := coversDist_add G solve (delivers_iff_coversDist_single.mp one)
    have u : addBoard (decAt D y) (single y 1) = D := by
      funext i; by_cases r : i=y <;> simp [decAt,single,addBoard,r] <;> omega
    rw [←e,u] at f
    exact loss f
  refine ⟨?_,?_⟩
  case refine_2 =>
    by_cases e : mass G D ≤ G.order
    · exact .inl e
    exact .inr (step (by omega))
  apply Nat.le_of_not_gt
  intro long
  have l : Table.onset G.order ≤ mass G D-1 := by omega
  have := Table.many G (Classical.choose (positive_site p)) l
  have u := step (by omega)
  have a := Table.global_tail h diam l 1
  rw [Nat.one_mul,Nat.sub_add_cancel p] at a
  omega

/-- Test exactly the remaining disjoint boards. The earlier stock-specific
    bound and the all-order bound both apply, as does the increment test. -/
def coreTest (h : Connected G) (m : Nat) (strong : Bool) : Prop :=
  ∀ (C D : Board V), 0 < mass G D → Critical h m (mass G D) → spread C → spread D →
    (∀ x, 0 < D x → C x = 0) →
    mass G C + credit G strong D = piK G h (mass G D) + 1 →
    (∀ x, D x < 6*G.order-1) →
    (∀ x, D x < stockLimit (supportSize G C)
      (mass G D * 2^m + 1 - mass G C) (2^m)) →
    CoversDist G C D

theorem reduced_test (h : Connected G) (diam : HasDiam G m) (strong : Bool) :
    (∀ D : Board V, 0 < mass G D →
      piDist G h D + credit G strong D ≤ piK G h (mass G D) + 1) ↔ coreTest h m strong := by
  constructor
  · intro w C D pos _ _ _ _ money _ _
    exact (piDist_spec G h D).1 C (by have := w D pos; omega)
  intro test
  apply (exact_test h diam strong).mpr
  intro C D pos _ _ _ mo _
  apply Classical.byContradiction
  intro bad
  obtain ⟨t,⟨U,V',e,p,k,l⟩,least⟩ := nat_least (LossAt h strong)
    ⟨_,C,D,rfl,pos,Nat.le_of_eq mo.symm,bad⟩
  subst t
  obtain ⟨B,E,r,_,empty,q,money,lose⟩ := cancel_common h p k l
  have low := slope_support h E q
  have creditE := credit_le strong q
  obtain ⟨F,sub,mf⟩ := trim_board G B (piK G h (mass G E) + 1 - credit G strong E) (by omega)
  have f : ¬ CoversDist G F E := fun s => lose (coversDist_mono G sub s)
  have b : mass G F + credit G strong E = piK G h (mass G E)+1 := by omega
  have cr := critical_first h diam strong q (Nat.le_of_eq b.symm) f
    (fun i a => least i (Nat.lt_of_lt_of_le a (mass_mono G r)))
  obtain ⟨uf,se⟩ := both_sides h (strong:=strong) q (C:=F) (by omega) f
  apply f
  refine test F E q cr uf se (fun x p => Nat.eq_zero_of_le_zero
    (Nat.le_trans (sub x) (Nat.le_of_eq (empty x p)))) b ?_ ?_
  · intro x
    apply Nat.lt_of_not_ge; intro room
    have := sparse_heavy_strong h diam room
    exact f ((piDist_spec G h E).1 F (by omega))
  intro x
  apply Nat.lt_of_not_ge
  intro room
  exact f (stock_cover h diam (by omega) (by omega) room)

theorem strong_core_iff (h : Connected G) (diam : HasDiam G m) :
    (∀ D : Board V, 0 < mass G D →
      piDist G h D + supportSize G D ≤ piK G h (mass G D) + 1) ↔ coreTest h m true :=
  reduced_test h diam true

theorem target_core_iff (h : Connected G) (diam : HasDiam G m) :
    (∀ D : Board V, 0 < mass G D →
      piDist G h D ≤ piK G h (mass G D)) ↔ coreTest h m false := by
  simpa [credit] using reduced_test h diam false

end Prepub.Demand
