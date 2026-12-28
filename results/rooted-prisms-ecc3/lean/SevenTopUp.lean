import SevenWideRest

/-! # Filling the sites a board cannot reach
    `topUp_reach`: put one pebble on every site that a board cannot reach. No new move becomes possible.
    `kept_reach`: hence, under the price hypothesis of `LossCore`, every losing board `K` reaches many
    sites: `mass K` plus the number of unreached sites is at most `odd sites of C + pairs of C - 2`. Any graph, any distance, any number of pairs. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

open Classical in
/-- One more pebble on every site of `Z`. -/
noncomputable def topUp (C : Board V) (Z : V → Prop) : Board V := fun v => if Z v then C v + 1 else C v

/-- **Filling.** If `C` cannot put a pebble on any site of `Z`, a filled pebble never moves. -/
theorem topUp_reach {C : Board V} {Z : V → Prop} (off : ∀ v, Z v → ¬ Delivers G C v 1) {E : Board V}
    (w : Reach G (topUp C Z) E) : ∃ D, Reach G C D ∧ E = topUp D Z := by
  classical
  induction w with
  | refl => exact ⟨C,.refl _,rfl⟩
  | @tail E F _ s ih =>
    obtain ⟨D,w,e⟩ := ih
    subst e
    have zero : ∀ v, Z v → D v = 0 := fun v z => by
      apply Classical.byContradiction
      intro p
      exact off v z ⟨D,w,by omega⟩
    obtain ⟨u,v,a,two,h1,h2,h3⟩ := s
    have zu : ¬ Z u := fun z => by
      have := zero u z
      simp only [topUp,if_pos z] at two; omega
    simp only [topUp,if_neg zu] at two h1
    have ne : u ≠ v := fun e => G.irrefl _ (e ▸ a)
    let D' : Board V := fun x => if x = u then D u - 2 else if x = v then D v + 1 else D x
    have st : Step G D D' := by
      refine ⟨u,v,a,two,?_,?_,?_⟩
      · simp [D']; omega
      · simp [D',ne.symm]
      · intro x xu xv; simp [D',xu,xv]
    have w' : Reach G C D' := .tail w st
    have zv : ¬ Z v := fun z => off v z ⟨D',w',by simp [D',ne.symm]⟩
    simp only [topUp,if_neg zv] at h2
    refine ⟨D',w',?_⟩
    funext x
    by_cases xu : x = u
    · subst xu; simp only [topUp,if_neg zu,D',if_true]; omega
    · by_cases xv : x = v
      · subst xv; simp [topUp,if_neg zv,D',xu,h2]
      · rw [h3 x xu xv]; simp [topUp,D',xu,xv]

theorem topUp_loses {C : Board V} {Z : V → Prop} (off : ∀ v, Z v → ¬ Delivers G C v 1) (root : ¬ Z r)
    (lose : ¬ Solves G C r) : ¬ Solves G (topUp C Z) r := by
  classical
  intro ⟨E,w,l⟩
  obtain ⟨D,w',e⟩ := topUp_reach off w
  subst e
  simp only [topUp,if_neg root] at l
  exact lose ⟨D,w',l⟩

open Classical in
/-- Number of sites with a property. -/
noncomputable def sites (G : Graph V) (Z : V → Prop) : Nat := total G.verts fun v => if Z v then 1 else 0

theorem mass_topUp (C : Board V) (Z : V → Prop) : mass G (topUp C Z) = mass G C + sites G Z := by
  classical
  unfold mass sites
  rw [← total_add]
  refine total_congr fun v _ => ?_
  by_cases z : Z v
  · simp [topUp,z]
  · simp [topUp,z]

/-- **A losing board reaches much.** -/
theorem kept_reach {C K : Board V} (all : Priced G r C) (lose : ¬ Solves G K r) :
    mass G K + sites G (fun v => v ≠ r ∧ ¬ Delivers G K v 1) + 2 ≤ oddCount G C + pairSum G C := by
  apply Classical.byContradiction
  intro big
  refine topUp_loses (Z := fun v => v ≠ r ∧ ¬ Delivers G K v 1) (fun v z => z.2) (fun z => z.1 rfl) lose
    (all _ ?_)
  rw [mass_topUp]; omega
end Seven
#print axioms Seven.topUp_reach
#print axioms Seven.kept_reach
