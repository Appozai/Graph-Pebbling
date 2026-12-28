import ReserveStack
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Reserve
open Prepub.Demand Prepub.Payment TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {C D A B E U : Board V}
    {x y z : V} {k t : Nat} {F : V → Bool}

variable {c d : Cut G}

omit [DecidableEq V] in
theorem part_balance (G : Graph V) (F : V → Bool) (C : Board V) :
    part G F C + part G (other F) C = mass G C := by
  unfold part mass
  rw [←total_add]; apply total_congr
  intro i _
  cases q : F i <;> simp [other,q]

omit [DecidableEq V] in
theorem side_mass (G : Graph V) (c : Cut G) (C : Board V) :
    part G c.a C + part G (outside G c) C = mass G C :=
  part_balance G c.a C

omit [DecidableEq V] in
theorem missed (gap : part G F D < mass G D) :
    ∃ x, 0 < D x ∧ F x = false := by
  apply Classical.byContradiction; intro no
  have p : part G F D = mass G D := by
    apply total_congr; intro i _
    cases q : F i
    · have z := Nat.eq_zero_of_not_pos (show ¬0 < D i from fun p => no ⟨i,p,q⟩)
      simp [z]
    simp
  omega

theorem failure_cut (bad : ¬ CoversDist G (scale 2 A) E) :
    ∃ d : Cut G, part G (outside G d) A + part G d.b E < mass G E := by
  apply Classical.byContradiction; intro no
  have val : Valid G A (fun _ => 0) E (mass G E) := by
    intro c
    have q := Nat.le_of_not_gt (show ¬ part G (outside G c) A + part G c.b E < mass G E
      from fun l => no ⟨c,l⟩)
    unfold cap; omega
  apply bad
  have win := with_reserve (fun _ => 0) val (by
    intro A D _ m _; exact noDemand G _ (by omega))
  rw [show pile A (fun _ => 0) (fun _ => 0) = scale 2 A by
    funext i; simp [scale,pile]] at win
  exact win

/-- A set of sources carrying strictly more pairs than the total demand
    they can reach directly, missing at least two distinct requested sites. -/
def Conflict (G : Graph V) (C D : Board V) : Prop :=
  ∃ (c : Cut G) (y z : V), y ≠ z ∧ 0 < D y ∧ 0 < D z ∧ c.b y = false ∧ c.b z = false ∧
    part G c.b D < part G c.a (pairs C)

open scoped Classical

noncomputable def far (G : Graph V) (y : V) (x : V) : Bool :=
  decide (¬ Near G x y)

omit [DecidableEq V] in
theorem far_false (e : far G y x = false) : Near G x y := by
  simp [far] at e; exact e

def restrictCut (G : Graph V) [DecidableEq V] (d : Cut G) (y : V)
    (F : V → Bool) (away : ∀ x, F x = true → ¬ Near G x y) : Cut G where
  a i := d.a i && F i
  b i := if i=y then false else d.b i
  closed i j p n := by
    simp only [Bool.and_eq_true] at p
    have q : j ≠ y := by rintro rfl; exact away i p.2 n
    simp [q,d.closed i j p.1 n]

theorem hold_conflict (hy : 0 < D y) (bad : ¬ CoversDist G C D)
    (hold : Hold G C (far G y) y (mass G D) (D y)) : Conflict G C D := by
  obtain ⟨B,R,sub,w,count,sites⟩ := hold
  obtain ⟨E,ed,es,m⟩ := take_pile G (B:=D) (x:=y) (a:=D y) (Nat.le_refl _)
  have z : E y = 0 := by
    have := congrFun ed y; simp [addBoard,single] at this; omega
  have stop : ¬ CoversDist G (scale 2 R) E := by
    intro q; apply bad
    have j := coversDist_add G (delivers_iff_coversDist_single.mp w) q
    rw [show addBoard (single y (D y)) E = D by
      have e := ed; exact (show addBoard (single y (D y)) E =
        addBoard E (single y (D y)) by funext i; simp [addBoard,Nat.add_comm]).trans e.symm] at j
    exact coversDist_mono G sub j
  obtain ⟨d,loss⟩ := failure_cut stop
  have side := side_mass G d R
  obtain ⟨u,hu,q⟩ := missed (D:=E) (G:=G) (F:=d.b) (by omega)
  have ne : y ≠ u := by rintro rfl; omega
  let c := restrictCut G d y (far G y) (by intro i; simp [far])
  refine ⟨c,y,u,ne,hy,Nat.lt_of_lt_of_le hu (es u),by simp [c,restrictCut],
    by simp [c,restrictCut,q],?_⟩
  have l : part G c.b D ≤ part G d.b E := by
    apply mass_mono; intro i
    by_cases e : i=y
    · subst i; simp [c,restrictCut]
    have g := congrFun ed i; simp [addBoard,single,e] at g
    simp [c,restrictCut,e,g]
  have r : part G d.a R ≤ part G c.a (pairs C) := by
    apply mass_mono; intro i
    by_cases e : 0 < R i
    · have v : R i ≤ pairs C i := by
        have := sub i; simp only [addBoard,scale,pairs] at *; omega
      simp [c,restrictCut,sites i e]
      split <;> omega
    simp [Nat.eq_zero_of_not_pos e]
  omega

end Prepub.Reserve
