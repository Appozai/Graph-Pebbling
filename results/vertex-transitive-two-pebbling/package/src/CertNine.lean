import PeakResult
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenCross
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}
open TenAtoms TenPeak TenBridge

namespace AtGate

/-- An odd feeder and a donor of another row force a spent feeder. -/
theorem through (h : Expensive G r B) (p : Packed G B) (diam : ∀ u, Within G u) (a : Hot F B y)
    (f : Feed F y x) (bx : 3 ≤ B x) (odd : B x % 2 = 1) {j : V} (d : Donor F B y j z) :
    ∃ l, Lost F B y l := by
  apply Classical.byContradiction; intro none
  obtain ⟨_, n, g, bz⟩ := d
  have clear : ∀ u, ¬ Lost F B y u := fun u t => none ⟨u, t⟩
  have b : 3 ≤ rem F B y z := by rw [intact a.1 g n]; exact bz
  have zx : z ≠ x := fun e => n (g.2.symm.trans (by rw [e]; exact f.2))
  have pos : ∀ u, G.adj z u → 1 ≤ rem F B y u := by
    intro u q
    have ny : u ≠ y := fun e => first (wall h p a) (by decide) (by omega : 2 ≤ rem F B y z) (e ▸ q)
    exact still a (p z bz u q) ny (clear u)
  obtain ⟨w, wx, zero, q⟩ := route (by decide : 4 ≤ 4) (diam x) zx (odd_stop h p a f odd) b
    (fun u e l => by have := pos u e; omega)
  have wy : w ≠ y := fun e => no_way (wall h p a) (by decide) b
    (fun t => TokenFrame.not_outer_of_mid a.1 (t ▸ g.1)) (e ▸ q)
  have := still a (p x bx w (G.symm wx)) wy (clear w)
  omega

/-- Common shape of every hot row at the unit-deficit threshold: one pebble at the middle,
two arrivals, and exactly one feeder that becomes empty. -/
theorem shape (h : Expensive G r B) (p : Packed G B) (diam : ∀ u, Within G u)
    (sc : 2*G.order+1 ≤ mass G B + supportSize G B) (a : Hot F B y) :
    B y = 1 ∧ F.got B y = 2 ∧ loadAt F B y = 3 ∧
      ∃ l, Lost F B y l ∧ ∀ l', Lost F B y l' → l' = l := by
  classical
  obtain ⟨j, z, d⟩ := more_donors h p diam sc y F
  have notRed : ¬ Red F B y := fun t => by
    obtain ⟨hj, nj, _⟩ := d
    exact nj (lone_red h p t diam hj)
  obtain ⟨one, sum, ⟨x, f, bx⟩, _⟩ := info h p a
  have low := a.2
  have high : ¬ 6 ≤ B y + (if 0 < B y then 1 else 0) + loadAt F B y := fun t => notRed ⟨a, t⟩
  rw [ite_eq_left (show 0 < B y from one)] at low high
  have b := bound F B y
  have spentOne : loadAt F B y = 3 → F.got B y = 2 → ∃ l, Lost F B y l := by
    intro load got
    apply Classical.byContradiction; intro none
    have : 2 * F.got B y ≤ loadAt F B y := by
      unfold TokenFrame.got loadAt
      rw [← total_scale_left]
      apply total_le_total
      intro v _
      by_cases t : Outer G r v ∧ F.a v = y
      · simp only [ite_eq_left t]
        by_cases e : 0 < B v ∧ B v % 2 = 0
        · exact (none ⟨v, t, e.1, e.2⟩).elim
        · omega
      · simp [t]
    omega
  have two : B y ≠ 2 := by
    intro e
    have clear : ∀ l, ¬ Lost F B y l := fun l t => by have := lost_tax t; omega
    have odd : B x % 2 = 1 := by
      have : ¬ B x % 2 = 0 := fun t => clear x ⟨f, by omega, t⟩
      omega
    obtain ⟨l, t⟩ := through h p diam a f bx odd d
    exact clear l t
  have eq : B y = 1 := by omega
  obtain ⟨l, t⟩ := spentOne (by omega) (by omega)
  exact ⟨eq, by omega, by omega, l, t, fun l' t' => lost_one h p a t' t⟩

/-- No occupied route of length four from a donor to a hot middle. -/
theorem short_path (h : Expensive G r B) (p : Packed G B) (a : Hot F B y) {j m : V}
    (d : Donor F B y j z) (zu : G.adj z u) (um : G.adj u m) (mv : G.adj m v) (vy : G.adj v y)
    (pu : 1 ≤ rem F B y u) (pm : 1 ≤ rem F B y m) (pv : 1 ≤ rem F B y v) : False := by
  obtain ⟨_, n, g, bz⟩ := d
  have b : 3 ≤ rem F B y z := by rw [intact a.1 g n]; exact bz
  have s := wall h p a
  have zy : z ≠ y := fun t => TokenFrame.not_outer_of_mid a.1 (t ▸ g.1)
  have uy : u ≠ y := fun e => first s (by decide) (by omega : 2 ≤ rem F B y z) (e ▸ zu)
  have my : m ≠ y := fun e => no_way s (by decide) b zy (.inr ⟨u, zu, e ▸ um, pu⟩)
  have zv : z ≠ v := fun e => first s (by decide) (by omega : 2 ≤ rem F B y z) (e ▸ vy)
  have uv : u ≠ v := fun e => no_way s (by decide) b zy (.inr ⟨u, zu, e ▸ vy, pu⟩)
  by_cases zm : z = m
  · have := block s (by decide) b zy (.inl (zm ▸ mv)) vy; omega
  have zu' := diff zu
  have um' := diff um
  have mv' := diff mv
  have vy' := diff vy
  apply s (addBoard (addBoard (toll z u) (single m 1)) (single v 1)) _ _ _
    (move_one (k := 1) vy (delivers_plus (i := 1) (j := 1)
      (move_one (k := 1) mv (delivers_plus (i := 1) (j := 1) (relay zu um) (lone m 1))) (lone v 1)))
  · intro t
    by_cases e1 : t = z
    · subst t; simp [toll, addBoard, single, zu', zm, zv]; omega
    by_cases e2 : t = u
    · subst t; simp [toll, addBoard, single, e1, um', uv]; omega
    by_cases e3 : t = m
    · subst t; simp [toll, addBoard, single, e1, e2, mv']; omega
    by_cases e4 : t = v
    · subst t; simp [toll, addBoard, single, e1, e2, e3]; omega
    simp [toll, addBoard, single, e1, e2, e3, e4]
  · simp only [toll, mass_add, mass_single]; decide
  · simp [toll, addBoard, single, Ne.symm zy, Ne.symm uy, Ne.symm my, Ne.symm vy']

/-- Covering law. Take a hot middle `y` with spent feeder `l` and a donor `z` of another row that
is not adjacent to `l`. Then `y` and each of its surviving occupied neighbors is adjacent to
an empty site or to `l`, and that blocking site is two steps from the donor. -/
theorem cover (h : Expensive G r B) (p : Packed G B) (diam : ∀ u, Within G u) (a : Hot F B y)
    {j l : V} (only : ∀ l', Lost F B y l' → l' = l) (d : Donor F B y j z) (far : ¬ G.adj z l)
    (near : v = y ∨ (G.adj v y ∧ 1 ≤ rem F B y v)) :
    ∃ q, G.adj q v ∧ (B q = 0 ∨ q = l) ∧ ∃ u, G.adj z u ∧ G.adj u q ∧ 1 ≤ B u := by
  have d' := d
  obtain ⟨_, n, g, bz⟩ := d
  have b : 3 ≤ rem F B y z := by rw [intact a.1 g n]; exact bz
  have s := wall h p a
  have zy : z ≠ y := fun t => TokenFrame.not_outer_of_mid a.1 (t ▸ g.1)
  have pos : ∀ u, G.adj z u → 1 ≤ rem F B y u := by
    intro u q
    have ny : u ≠ y := fun e => first s (by decide) (by omega : 2 ≤ rem F B y z) (e ▸ q)
    exact still a (p z bz u q) ny (fun t => far (only u t ▸ q))
  obtain ⟨k, lk, path⟩ := diam v z
  cases path with
  | refl =>
    rcases near with e | ⟨e, _⟩
    · exact (zy e).elim
    · exact (first s (by decide) (by omega : 2 ≤ rem F B y z) e).elim
  | @step _ u _ _ f t =>
    have pu := pos u f
    cases t with
    | refl =>
      rcases near with e | ⟨e, _⟩
      · exact (first s (by decide) (by omega : 2 ≤ rem F B y z) (e ▸ f)).elim
      · exact (no_way s (by decide) b zy (.inr ⟨v, f, e, pu⟩)).elim
    | @step _ m _ _ e t =>
      cases t with
      | refl =>
        rcases near with i | ⟨i, pv⟩
        · exact (no_way s (by decide) b zy (.inr ⟨u, f, i ▸ e, pu⟩)).elim
        · have := block s (by decide) b zy (.inr ⟨u, f, e, pu⟩) i; omega
      | @step _ q _ _ i t =>
        cases t with
        | step => omega
        | refl =>
          refine ⟨m, i, ?_, u, f, e, p z bz u f⟩
          apply Classical.byContradiction; intro no
          have full : 0 < B m := by omega
          have ml : m ≠ l := fun t => no (.inr t)
          have my : m ≠ y := fun t => no_way s (by decide) b zy (.inr ⟨u, f, t ▸ e, pu⟩)
          have pm := still a full my (fun t => ml (only m t))
          rcases near with t | ⟨t, pv⟩
          · have := block s (by decide) b zy (.inr ⟨u, f, e, pu⟩) (t ▸ i); omega
          · exact short_path h p a d' f e i t pu pm pv

end AtGate

/-- Degree nine at the unit deficit. Applies to every token frame of a packed loss. -/
theorem nine_rows {k : Nat} (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (conn : IsKConnected G k) (high : 9 ≤ k + (piK G c 1 - G.order))
    (sc : 2*piK G c 1 + 1 ≤ mass G B + supportSize G B)
    (bad : ¬ Delivers G B r 2) (p : Packed G B) (F : TokenFrame G r) :
    3 ≤ sites G (Hot F B) ∧ ∀ y, Hot F B y → B y = 1 ∧ F.got B y = 2 ∧ loadAt F B y = 3 ∧
      ∃ l, Lost F B y l ∧ (∀ l', Lost F B y l' → l' = l) ∧
        ∀ j z, Donor F B y j z → ¬ G.adj z l →
          ∀ v, (v = y ∨ (G.adj v y ∧ 1 ≤ rem F B y v)) →
            ∃ q, G.adj q v ∧ (B q = 0 ∨ q = l) ∧ ∃ u, G.adj z u ∧ G.adj u q ∧ 1 ≤ B u := by
  have diam := all_centers tr d
  obtain ⟨_, _, stock⟩ := at_nine c diam conn high sc bad p
  have h : AtGate.Expensive G r B := fun W l w => by have := cheap_forbidden c bad W l w; omega
  have := piRooted_le_piK G c r 1
  have := piRooted_ge_order G c r
  have low : 2*G.order+1 ≤ mass G B + supportSize G B := by omega
  refine ⟨by have := AtGate.pressure (n := 0) h p diam low F; omega, fun y a => ?_⟩
  obtain ⟨e1, e2, e3, l, t, only⟩ := AtGate.shape h p diam low a
  exact ⟨e1, e2, e3, l, t, only, fun j z q far v near => AtGate.cover h p diam a only q far near⟩

end TenCross
#print axioms TenCross.AtGate.shape
#print axioms TenCross.AtGate.cover
#print axioms TenCross.nine_rows
