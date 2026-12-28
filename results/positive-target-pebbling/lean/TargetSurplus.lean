import TargetSphere

open GraphPebbling.Core GraphPebbling.PaperF TargetSaving
namespace Prepub.Demand
variable {V : Type} {G : Graph V} [DecidableEq V] {C D : Board V} {m : Nat}

def spread (C : Board V) : Prop := ∃ x y, x ≠ y ∧ 0 < C x ∧ 0 < C y

theorem one_site (x : V) (pos : 0 < C x) (only : ¬ spread C) :
    C = single x (C x) := by
  funext y
  by_cases e : y = x
  · simp [e,single]
  have a : C y = 0 := Nat.eq_zero_of_not_pos fun p => only ⟨y,x,e,p,pos⟩
  simp [single,e,a]

omit [DecidableEq V] in
theorem two_vertices (G : Graph V) (s : spread C) : 2 ≤ G.order := by
  obtain ⟨x,y,e,_,_⟩ := s
  have a := G.complete x
  have b := G.complete y
  unfold Graph.order
  cases z : G.verts with
  | nil => simp [z] at a
  | cons v l =>
    cases l with
    | nil => simp [z] at a b; exact (e (a.trans b.symm)).elim
    | cons => simp

/-- Both comparisons use the same balance. The ordinary one gives no
    discount. For the strong one the discount is the support minus one. -/
def credit (G : Graph V) (strong : Bool) (D : Board V) :=
  if strong then supportSize G D else 1

omit [DecidableEq V] in
theorem credit_le (strong : Bool) (p : 0 < mass G D) :
    credit G strong D ≤ supportSize G D := by
  have := (TargetSaving.size G D p).1
  unfold credit; split <;> omega

theorem both_sides (h : Connected G) {strong : Bool} (p : 0 < mass G D)
    (money : piK G h (mass G D)+1 ≤ mass G C + credit G strong D)
    (bad : ¬ CoversDist G C D) : spread C ∧ spread D := by
  have c := credit_le strong p
  have b := slope_support h D p
  obtain ⟨x,hx⟩ := positive_site p
  have r := Nat.le_trans (mass_le_bill G (cost_pos h) D x) (bill_le h D x)
  obtain ⟨u,hu⟩ := positive_site (G:=G) (B:=C) (by omega)
  constructor
  · apply Classical.byContradiction
    intro singleC
    have z := congrArg (mass G) (one_site u hu singleC)
    rw [mass_single] at z
    have := bill_le h D u
    exact bad (from_pile h D u C (by omega))
  · apply Classical.byContradiction
    intro singleD
    have e := one_site x hx singleD
    have a : marks D = single x 1 := by
      funext y
      by_cases g : y = x
      · simp [marks,g,hx,single]
      have t : D y = 0 := by simpa [single,g] using congrFun e y
      simp [marks,t,single,g]
    have l := marks_count G D
    rw [a,mass_single] at l
    have t := congrArg (mass G) e
    rw [mass_single] at t
    apply bad
    rw [e]
    exact delivers_iff_coversDist_single.mp ((piK_spec G h (D x)).1 x C (by rw [← t]; omega))

/-- Cancel common units, retaining the original comparison's budget. The
    residual sources must be genuine surplus sites of the original board. -/
theorem cancel_common (h : Connected G) {strong : Bool} (p : 0 < mass G D)
    (money : piK G h (mass G D)+1 ≤ mass G C + credit G strong D)
    (bad : ¬ CoversDist G C D) :
    ∃ B E, leBoard E D ∧ (∀ x, 0 < B x → D x < C x) ∧
      (∀ x, 0 < E x → B x = 0) ∧ 0 < mass G E ∧
      piK G h (mass G E)+1 ≤ mass G B + credit G strong E ∧ ¬ CoversDist G B E := by
  induction t : mass G D using Nat.strongRecOn generalizing C D with
  | ind t ih =>
    by_cases joint : ∃ v, 0 < C v ∧ 0 < D v
    · obtain ⟨v,hv,dv⟩ := joint
      have a := mass_decAt G dv
      have b := mass_decAt G hv
      have loss : ¬ CoversDist G (decAt C v) (decAt D v) :=
        fun w => bad (coversDist_of_decAt G hv dv w)
      have positive : 0 < mass G (decAt D v) := by
        apply Nat.pos_of_ne_zero
        intro z
        exact loss ⟨_,.refl _,fun w => by
          have := (total_eq_zero_iff.mp z) w (G.complete w)
          omega⟩
      have gap := piK_add_two_gap G h (two_vertices G (both_sides h p money bad).1)
        _ positive
      rw [a] at gap
      have g : credit G strong D ≤ credit G strong (decAt D v) + 1 := by
        have := supportSize_decAt_ge G D v
        unfold credit; split <;> omega
      obtain ⟨B,E,e,s,r⟩ := ih _ (by omega) positive (by omega) loss rfl
      refine ⟨B,E,?_,?_,r⟩
      · intro x; have := e x
        by_cases z : x = v <;> simp [decAt,z] at * <;> omega
      intro x bx
      have := s x bx
      by_cases z : x = v <;> simp [decAt,z] at * <;> omega
    refine ⟨C,D,leBoard_refl _,?_,?_,p,money,bad⟩
    · intro x cx
      have : ¬ 0 < D x := fun d => joint ⟨x,cx,d⟩
      omega
    exact fun x dx => Nat.eq_zero_of_not_pos fun c => joint ⟨x,c,dx⟩

theorem surplus_pair (h : Connected G) {strong : Bool} (p : 0 < mass G D)
    (money : piK G h (mass G D)+1 ≤ mass G C + credit G strong D)
    (bad : ¬ CoversDist G C D) :
    ∃ x y, x ≠ y ∧ D x < C x ∧ D y < C y := by
  obtain ⟨B,E,_,s,_,q,c,l⟩ := cancel_common h p money bad
  obtain ⟨x,y,e,a,b⟩ := (both_sides h q c l).1
  exact ⟨x,y,e,s x a,s y b⟩

theorem strong_one_surplus (h : Connected G) (p : 0 < mass G D)
    (money : piK G h (mass G D)+1 ≤ mass G C + supportSize G D)
    (only : ∀ x y, D x < C x → D y < C y → x = y) : CoversDist G C D := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,y,e,a,b⟩ := surplus_pair h (strong:=true) p money bad
  exact e (only x y a b)

end Prepub.Demand
