import SevenCorePile

/-! # At most four even donor sites give a star

The root counts as an even site. With at most three even sites there is no loss at all. With four,
all donor pairs sit next to one common empty site and have no other even neighbour. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- One fill, with the board written out. -/
theorem fill_hop {B : Board V} {x y : V} (a : G.adj x y) (pair : 2 ≤ B x) (even : B y % 2 = 0) :
    Reach G B (hop B x y) ∧ pairSum G (hop B x y) + 1 = pairSum G B ∧
      oddCount G (hop B x y) = oddCount G B + 1 := by
  have ne : x ≠ y := fun e => G.irrefl x (by rw [← e] at a; exact a)
  have half : pairSum G (hop B x y) + 1 = pairSum G B := by
    have eq : addBoard (halfFloor (hop B x y)) (single x 1) = halfFloor B := by
      funext v
      by_cases vx : v = x
      · subst vx; simp only [addBoard,halfFloor,single,hop,if_true]; omega
      by_cases vy : v = y
      · subst vy; simp only [addBoard,halfFloor,single,hop,if_neg vx,if_true]; omega
      simp only [addBoard,halfFloor,single,hop,if_neg vx,if_neg vy]; omega
    have m := mass_add G (halfFloor (hop B x y)) (single x 1)
    rw [eq,mass_single] at m
    exact m.symm
  have st := hop_step (A:=B) a pair
  have m := step_mass G st
  have e1 := mass_eq_two_pairSum_add_odd G B
  have e2 := mass_eq_two_pairSum_add_odd G (hop B x y)
  exact ⟨.tail (.refl _) st,half,by omega⟩

/-- A board that fails two and keeps the surplus has three even sites after any fills. -/
theorem even_ge_three (c : Connected G) (d : Within G r) (hk : IsKConnected G 2) {B E : Board V}
    (w : Reach G B E) (fail : ¬ Delivers G B r 2)
    (h : piRooted G c r 1 + 1 ≤ oddCount G E + pairSum G E) : 3 ≤ evenCount G E := by
  obtain ⟨F,k,v,a,b,t⟩ := fill (G:=G) E
  have q := fill_free_evenCount_ge_3 (r:=r) c d hk t (by omega)
    (fails_after (reach_trans w v) fail)
  have e1 := evenCount_add_oddCount G E
  have e2 := evenCount_add_oddCount G F
  omega

/-- After one fill no pair touches an even site. -/
theorem one_fill (c : Connected G) (d : Within G r) (hk : IsKConnected G 2) {B : Board V}
    (fail : ¬ Delivers G B r 2) (h : piRooted G c r 1 + 1 ≤ oddCount G B + pairSum G B)
    (four : evenCount G B ≤ 4) {x y x' y' : V} (a : G.adj x y) (px : 2 ≤ B x)
    (ey : B y % 2 = 0) (a' : G.adj x' y') (px' : 2 ≤ hop B x y x') : hop B x y y' % 2 = 1 := by
  apply Classical.byContradiction
  intro no
  obtain ⟨w1,f1,o1⟩ := fill_hop a px ey
  obtain ⟨w2,f2,o2⟩ := fill_hop a' px' (by omega)
  have q := even_ge_three c d hk (reach_trans w1 w2) fail (by omega)
  have e0 := evenCount_add_oddCount G B
  have e2 := evenCount_add_oddCount G (hop (hop B x y) x' y')
  omega

variable {A B : Board V} {p : Nat}

/-- Two donor pairs next to the root win. -/
theorem two_at_root (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (br : B r = 0) {x x' : V}
    (px : 2 ≤ B x) (px' : 2 ≤ B x') (a : G.adj x r) (a' : G.adj x' r)
    (h : x' ≠ x ∨ 4 ≤ B x) : False := by
  have xr : x ≠ r := fun e => by rw [e,br] at px; omega
  have xr' : x' ≠ r := fun e => by rw [e,br] at px'; omega
  refine bad (solves_of_biFlow (m0:=fun _ _ => 0) (m1:=addArcs (arc x r 1) (arc x' r 1))
    ⟨fun _ _ q => absurd q (by omega),?_,fun _ => rfl,?_,?_,?_,?_⟩)
  · intro u v q
    by_cases k : 0 < arc x r 1 u v
    · obtain ⟨e,e'⟩ := arc_pos k; rw [e,e']; exact a
    · obtain ⟨e,e'⟩ := arc_pos (show 0 < arc x' r 1 u v by unfold addArcs at q; omega)
      rw [e,e']; exact a'
  · intro b; unfold addArcs arc; rw [if_neg (fun e => xr e.1.symm),if_neg (fun e => xr' e.1.symm)]
  · simp only [into_addArcs,into_arc,if_true]; omega
  all_goals
    intro v vr
    have o : outOf G (fun _ _ => 0) v = 0 := no_out (fun _ => rfl)
    have i : into G (fun _ _ => 0) v = 0 := total_zero_of_all_zero (fun _ _ => rfl)
    rw [o,i]
    simp only [outOf_addArcs,into_addArcs,out_arc,into_arc,if_neg vr]
    by_cases e : v = x
    · subst e
      by_cases e' : v = x'
      · subst e'; simp only [if_true]; rcases h with h | h
        · exact absurd rfl h
        · omega
      · simp only [if_true,if_neg e']; omega
    · by_cases e' : v = x'
      · subst e'; simp only [if_true,if_neg e]; omega
      · simp only [if_neg e,if_neg e']; omega

/-- **Star.** -/
theorem star_of_four (c : Connected G) (d : Within G r) (hk : IsKConnected G 2)
    (s : Short G r A B p) (hp : p = piRooted G c r 1)
    (h : p + 1 ≤ oddCount G B + pairSum G B) (four : evenCount G B ≤ 4)
    (pairs : 2 ≤ pairSum G B) : ∃ y, Star G r B y ∧ ∃ x, 2 ≤ B x := by
  subst hp
  have fail : ¬ Delivers G B r 2 := fun q => s.bad (solves1 q)
  -- two pair sites, or one with two pairs
  have some : ∃ x, 2 ≤ B x := by
    apply Classical.byContradiction
    intro no
    have : pairSum G B = 0 := total_zero_of_all_zero (fun v _ => by
      have : ¬ 2 ≤ B v := fun q => no ⟨v,q⟩
      omega)
    omega
  have more : ∀ x, 2 ≤ B x → 4 ≤ B x ∨ ∃ x', x' ≠ x ∧ 2 ≤ B x' := by
    intro x px
    apply Classical.byContradiction
    intro no
    have a1 : ¬ 4 ≤ B x := fun q => no (Or.inl q)
    have le : mass G (halfFloor B) ≤ mass G (single x 1) := total_le_total (fun v _ => by
      unfold halfFloor single
      by_cases e : v = x
      · subst e; rw [if_pos rfl]; omega
      · have : ¬ 2 ≤ B v := fun q => no (Or.inr ⟨v,e,q⟩)
        omega)
    rw [mass_single] at le
    have : mass G (halfFloor B) = pairSum G B := rfl
    omega
  -- any two even neighbours agree when the pairs differ
  have agree : ∀ x y x' y', 2 ≤ B x → 2 ≤ B x' → (x' ≠ x ∨ 4 ≤ B x) → G.adj x y → G.adj x' y' →
      B y % 2 = 0 → B y' % 2 = 0 → y' = y := by
    intro x y x' y' px px' hx a a' ey ey'
    apply Classical.byContradiction
    intro ne
    have nxy : x ≠ y := fun e => G.irrefl x (by rw [← e] at a; exact a)
    have q := one_fill c d hk fail h four a px ey a' (by
      unfold hop
      by_cases e : x' = x
      · subst e; rw [if_pos rfl]; rcases hx with hx | hx
        · exact absurd rfl hx
        · omega
      · rw [if_neg e]; split <;> omega)
    unfold hop at q
    by_cases e : y' = x
    · subst e; rw [if_pos rfl] at q; omega
    · rw [if_neg e,if_neg ne] at q; omega
  have ev : ∀ x, 2 ≤ B x → ∃ y, G.adj x y ∧ B y % 2 = 0 := fun x px =>
    fill_needed s.up s.bad s.size px
  obtain ⟨x0,px0⟩ := some
  obtain ⟨y,ay,ey⟩ := ev x0 px0
  -- every even neighbour of every pair is y
  have all : ∀ x w, 2 ≤ B x → G.adj x w → B w % 2 = 0 → w = y := by
    intro x w px aw ew
    by_cases e : x = x0
    · subst e
      rcases more x px with q | ⟨x1,n1,p1⟩
      · exact agree x y x w px px (Or.inr q) ay aw ey ew
      · obtain ⟨y1,a1,e1⟩ := ev x1 p1
        have i := agree x y x1 y1 px p1 (Or.inl n1) ay a1 ey e1
        have j := agree x w x1 y1 px p1 (Or.inl n1) aw a1 ew e1
        rw [← i,j]
    · exact agree x0 y x w px0 px (Or.inl e) ay aw ey ew
  have near : ∀ x, 2 ≤ B x → G.adj x y := by
    intro x px
    obtain ⟨w,aw,ew⟩ := ev x px
    rw [← all x w px aw ew]; exact aw
  refine ⟨y,⟨?_,?_,near,all⟩,x0,px0⟩
  · intro e
    subst e
    rcases more x0 px0 with q | ⟨x1,n1,p1⟩
    · exact two_at_root s.bad s.br px0 px0 ay ay (Or.inr q)
    · exact two_at_root s.bad s.br px0 p1 ay (near x1 p1) (Or.inl n1)
  · apply Classical.byContradiction
    intro nz
    exact G.irrefl y (near y (by omega))
end Seven
