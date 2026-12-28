import SevenPile

/-! # The core with the one-pile facts -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V} {x : V}

theorem lone_of_left {c : Connected G} (d : Within G r) (hk : IsKConnected G 2)
    (below : GoalBelow G.order) (L : Left G c r A B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (six : pairSum G B = 6)
    (uniq : ∀ v, 2 ≤ B v → v = x) : Lone G r A B (piRooted G c r 1) x := by
  have pn := L.price; have tot := L.total
  have ev := evenCount_add_oddCount G B
  have eB := mass_eq_two_pairSum_add_odd G B
  have big : 2 * piRooted G c r 1 ≤ mass G A + mass G B := by omega
  have j0 : pairSum G A = 0 := by rcases L.split with q | q <;> omega
  have s1 : oddCount G B + pairSum G B = piRooted G c r 1 + 1 := by
    rcases L.split with q | q <;> omega
  refine ⟨short_of_loss c big bad s1,?_,uniq,?_,fun v a => minimal_D1_sum_le_one d hk below big bad a⟩
  · intro v
    have : halfFloor A v ≤ pairSum G A := le_total_of_mem (f := halfFloor A) (G.complete v)
    have e : halfFloor A v = A v / 2 := rfl
    omega
  · have : (fun v => B v / 2) = fun v => if v = x then B x / 2 else 0 := by
      funext v
      by_cases e : v = x
      · rw [if_pos e,e]
      · rw [if_neg e]
        have : ¬ 2 ≤ B v := fun q => e (uniq v q)
        omega
    have bx : pairSum G B = B x / 2 := by
      unfold pairSum
      rw [this]
      exact total_ite_eq G.nodup (G.complete x) _
    omega

/-- Within distance three, a site that is not the root, not next to it and not at distance two has a
    path of three edges. -/
theorem path_three (d : Within G r) (h0 : x ≠ r) (h1 : ¬ G.adj x r)
    (h2 : ∀ t, G.adj x t → ¬ G.adj t r) : ∃ v t, G.adj x v ∧ G.adj v t ∧ G.adj t r := by
  obtain ⟨k,le,w⟩ := d x
  cases w with
  | refl => exact absurd rfl h0
  | step a w =>
    cases w with
    | refl => exact absurd a h1
    | step b w =>
      cases w with
      | refl => exact absurd b (h2 _ a)
      | step e w =>
        cases w with
        | refl => exact ⟨_,_,a,b,e⟩
        | step _ _ => exact absurd le (by omega)

/-- **Two pairs do not finish.** No board that has at most five pebbles on the pile and at most `B`
    elsewhere wins: its win would send only two pebbles from the pile, and the other four pairs
    bring a second pebble along the empty path. -/
theorem Lone.two_pairs {p : Nat} (L : Lone G r A B p x) (d : Within G r) {C : Board V}
    (cx : C x ≤ 5) (le : ∀ v, v ≠ x → C v ≤ B v) : ¬ Solves G C r := by
  intro win
  obtain ⟨v,t,a,b,e⟩ := path_three d L.xr L.far1 (fun _ a => L.far2 a)
  obtain ⟨⟨Av,Bv⟩,At,Bt⟩ := L.path_void a b e
  have big := L.big; have br := L.s.br
  have h1 := L.xr; have h2 := adj_ne a; have h3 := adj_ne b; have h4 := adj_ne e
  have h5 : x ≠ t := fun q => L.far1 (by rw [q]; exact e)
  have h6 : v ≠ r := fun q => L.far1 (by rw [← q]; exact a)
  have g1 := h1.symm; have g2 := h2.symm; have g3 := h3.symm; have g4 := h4.symm
  have g5 := h5.symm; have g6 := h6.symm
  obtain ⟨m,f,src⟩ := sourced_flow win
  have cr := le r g1
  have ix : into G m x = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro q
    obtain ⟨u,path,zero⟩ := source_of_into src q
    have o := path.out_pos (G:=G)
    have ur : u ≠ r := fun e => by rw [e,no_out f.stop] at o; omega
    have ux : u ≠ x := fun e => PathTo.irrefl src (by rw [e] at path; exact path)
    have := f.bal u ur; have := L.low ux; have := le u ux; omega
  have bx := f.bal x h1
  have hit := f.hit
  refine L.s.no (m0:=none2) (m1:=addArcs (addArcs (addArcs m (arc x v 4)) (arc v t 2)) (arc t r 1))
    ⟨none_adj,add_adj (add_adj (add_adj f.adj (arc_adj a)) (arc_adj b)) (arc_adj e),none_stop,
     add_stop (add_stop (add_stop f.stop (arc_stop g1)) (arc_stop g6)) (arc_stop g4),?_,?_,?_⟩
  · fsum; ffin
  all_goals
    intro c cr
    have bal := f.bal c cr
    have lc := le c
    fsum
    rcases Classical.em (c = x) with h | h
    · subst h; ffin
    have lc := lc h
    rcases Classical.em (c = v) with h | h
    · subst h; ffin
    rcases Classical.em (c = t) with h | h
    · subst h; ffin
    simp only [*,if_false]; omega

/-- **The pile is odd.** With `p+7` donor pebbles the pile cannot hold exactly twelve. -/
theorem Lone.odd_pile {p : Nat} (L : Lone G r A B p x) (d : Within G r)
    (h : p + 7 ≤ mass G B) : B x ≠ 12 := by
  intro q
  have split : addBoard (fun c => if c = x then 5 else B c) (single x 7) = B := by
    funext c
    unfold addBoard single
    by_cases e : c = x
    · subst e; simp [q]
    · simp [e]
  have w := L.two_pairs d (C:=fun c => if c = x then 5 else B c) (by simp) (fun v e => by simp [e])
  refine w (L.s.up _ ?_)
  have := mass_add G (fun c => if c = x then 5 else B c) (single x 7)
  rw [split,mass_single] at this
  omega

/-- Everything known about a loss with six donor pairs on one site. -/
structure OnePile (G : Graph V) (r : V) (A B : Board V) (x : V) : Prop where
  recv : A x = 1
  load : B x = 13
  thin : ∀ C : Board V, C x ≤ 5 → (∀ v, v ≠ x → C v ≤ B v) → ¬ Solves G C r
  far1 : ¬ G.adj x r
  far2 : ∀ t, G.adj x t → ¬ G.adj t r
  path : ∀ v t, G.adj x v → G.adj v t → G.adj t r → (A v = 0 ∧ B v = 0) ∧ A t = 0 ∧ B t = 0
  full : ∀ z, x ≠ z → Hit G B x z → A z = 1 ∧ B z = 1 ∧ ¬ G.adj z r
  apart : ∀ v t z, G.adj x v → G.adj v t → G.adj t r → x ≠ z → Hit G B x z →
    ¬ G.adj z v ∧ ¬ G.adj z t
  exit : ∀ z, z ≠ x → B z % 2 = 0 → Way G (Od B) z x → Way G (Od B) r z →
    ¬ G.adj x z ∧ A z = 0 ∧ B z = 0
  shut : ∀ z, z = x ∨ Hit G B x z → ¬ Way G (Od B) r z

/-- **One pile, collected.** -/
theorem Lone.facts {p : Nat} (L : Lone G r A B p x) (d : Within G r) (top : B x ≤ 13)
    (h : p + 7 ≤ mass G B) : OnePile G r A B x := by
  obtain ⟨v,t,a,b,e⟩ := path_three d L.xr L.far1 (fun _ a => L.far2 a)
  have big := L.big
  refine ⟨?_,by have := L.odd_pile d h; omega,fun _ cx le => L.two_pairs d cx le,L.far1,fun _ a => L.far2 a,fun _ _ a b e => L.path_void a b e,?_,
    fun _ _ _ a b e xz h => L.apart a b e xz h.1 h.2,?_,fun _ q w => L.no_way_out w q⟩
  · have := lone_odd L.s L.one L.uniq (by omega); have := L.one x; omega
  · intro z xz h
    have f := lone_full L.s L.one L.uniq (by omega) xz h.1 h.2
    exact ⟨f.1,f.2,fun q => L.no_way_out (Way.edge q) (Or.inr h)⟩
  · intro z zx ez w way
    exact ⟨fun xz => L.no_exit a b e xz ez way,L.exit_void a b e zx ez w way⟩

/-- **The gap of `Core` with the one-pile facts.** -/
def Core4 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → GoalBelow G.order →
    ∀ A B : Board V, Left G c r A B →
      (pairSum G B = 6 → ∀ x, (∀ v, 2 ≤ B v → v = x) → OnePile G r A B x) →
      ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

theorem core3_iff_core4 : Core3 ↔ Core4 := by
  constructor
  · intro h V _ G c r d k below A B L _
    exact h V G c r d k below A B L
  · intro h V _ G c r d k below A B L sat
    exact h V G c r d k below A B L
      (fun six x uniq => by
        have q := lone_of_left d k below L sat.1 six uniq
        refine q.facts d ?_ ?_
        rotate_left
        · have ev := evenCount_add_oddCount G B
          have eB := mass_eq_two_pairSum_add_odd G B
          have pn := L.price
          rcases L.split with q | q <;> omega
        have h1 : halfFloor B x ≤ pairSum G B := le_total_of_mem (f := halfFloor B) (G.complete x)
        have h2 : halfFloor B x = B x / 2 := rfl
        omega) sat

theorem goal_of_dense_and_core4 (law : DenseTwoFold) (h : Core4) : Goal :=
  goal_of_dense_and_core3 law (core3_iff_core4.2 h)
end Seven
#print axioms Seven.Lone.facts
#print axioms Seven.core3_iff_core4
#print axioms Seven.goal_of_dense_and_core4
