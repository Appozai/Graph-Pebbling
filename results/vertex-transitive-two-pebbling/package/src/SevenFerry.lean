import SevenZeros
import SevenSixTwo
import SevenGather

/-! # Ferrying a pair, and boards one pebble short
    A donor pair can be carried along sites with an odd number of donor pebbles to any site of its odd
    component (`ferry`). In a loss one pebble short of the price the crossed board stays *stuck* after the
    transport: it loses, and any one more pebble wins (`Short.ferried`).
    `Stuck.tight`: a flow that wins with one more pebble at `u` spends everything at `u`. Hence at a site
    with an even number of pebbles something arrives (`Stuck.entered`): an even site never only sends.
    `Short.shut`: a pair is never ferried to a site that is occupied in the root layer and next to the root,
    nor to one next to an empty site beside the root that the rest of the board can reach.
    `SixLoss.brink`: in a six-pair loss, whatever further site `v` is emptied, every other odd site walks
    through odd sites to an unoccupied gate of the root or to a site beside such a walk. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- Every visited site of a donor walk is the end of a shorter donor walk. -/
theorem Walked.pre {B E : Board V} {x v : V} {S : List V} (h : Walked G B x S v E) :
    ∀ u, u ∈ S → ∃ S' E', Walked G B x S' u E' := by
  induction h with
  | start => intro u hu; have : u = x := by simpa using hu
             subst this; exact ⟨_,_,.start⟩
  | @step S v w E h a odd new ih =>
    intro u hu
    rcases List.mem_cons.mp hu with e | e
    · subst e; exact ⟨_,_,.step h a odd new⟩
    · exact ih u e

/-- **Ferry.** A pair can be brought to every site of its odd component. -/
theorem ferry {B : Board V} {x b : V} (pair : 2 ≤ B x) (odd : B b % 2 = 1)
    (w : Way G (fun c => B c % 2 = 1) b x) : Token G B x b := by
  have go : ∀ {a}, Way G (fun c => B c % 2 = 1) b a → (∃ S E, Walked G B x S a E) →
      ∃ S E, Walked G B x S b E := by
    have one : ∀ {a c}, G.adj a c → B c % 2 = 1 → (∃ S E, Walked G B x S a E) →
        ∃ S E, Walked G B x S c E := by
      rintro a c e o ⟨S,E,h⟩
      by_cases m : c ∈ S
      · exact h.pre c m
      · exact ⟨_,_,.step h e o m⟩
    intro a w
    induction w with
    | edge e => exact one e odd
    | step e o _ ih => exact fun h => ih (one e o h)
  obtain ⟨S,E,h⟩ := go w ⟨_,_,.start⟩
  exact h.token pair b (h.facts pair).2.2.2.1

/-- A losing board one pebble short of the price. -/
structure Stuck (G : Graph V) (r : V) (C : Board V) (p : Nat) : Prop where
  up : HasRootedUpper G r 1 p
  size : p ≤ mass G C + 1
  lose : ¬ Solves G C r

variable {C : Board V} {p : Nat}

/-- One more pebble anywhere wins, by a flow without circulation. -/
theorem Stuck.flow (s : Stuck G r C p) (u : V) :
    ∃ m, Flow G r (addBoard C (single u 1)) m ∧ Sourced G m :=
  sourced_flow (s.up _ (by rw [mass_add,mass_single]; have := s.size; omega))

/-- **The extra pebble is spent.** -/
theorem Stuck.tight (s : Stuck G r C p) {u : V} (ur : u ≠ r) {m : Arcs V}
    (f : Flow G r (addBoard C (single u 1)) m) : 2 * outOf G m u = C u + 1 + into G m u := by
  apply Classical.byContradiction
  intro ne
  refine s.lose (win_of_flow (m:=m) ⟨f.adj,f.stop,?_,fun v vr => ?_⟩)
  · have := f.hit; simp only [addBoard,single,if_neg (Ne.symm ur)] at this; omega
  · have b := f.bal v vr
    simp only [addBoard,single] at b
    by_cases e : v = u
    · subst e; rw [if_pos rfl] at b; omega
    · rw [if_neg e] at b; omega

/-- **An even site is entered.** A flow that wins with one more pebble at a site holding an even number of
    pebbles brings a pebble to that site. -/
theorem Stuck.entered (s : Stuck G r C p) {u : V} (ur : u ≠ r) (even : C u % 2 = 0) {m : Arcs V}
    (f : Flow G r (addBoard C (single u 1)) m) : into G m u % 2 = 1 := by
  have := s.tight ur f; omega

/-- In a loss the crossed board is stuck. -/
theorem Short.stuck {A B : Board V} (s : Short G r A B p) : Stuck G r (addBoard A (halfFloor B)) p := by
  refine ⟨s.up,?_,fun h => s.bad (cross_after (.refl _) h)⟩
  have : mass G (halfFloor B) = pairSum G B := rfl
  rw [mass_add,this]; exact s.size

/-- **Transport keeps it stuck.** The pair of `x` may be placed on any site it can be ferried to. -/
theorem Short.ferried {A B : Board V} (s : Short G r A B p) {x w : V} (px : 2 ≤ B x) (t : Token G B x w) :
    Stuck G r (addBoard A (addBoard (less (halfFloor B) x 1) (single w 1))) p := by
  refine ⟨s.up,?_,fun h => s.bad (t.wins h)⟩
  have whole : addBoard (less (halfFloor B) x 1) (single x 1) = halfFloor B := by
    funext u; unfold addBoard less single halfFloor; split
    · next e => subst e; omega
    · rfl
  have sum := mass_add G (less (halfFloor B) x 1) (single x 1)
  rw [whole,mass_single] at sum
  have : mass G (halfFloor B) = pairSum G B := rfl
  have := s.size
  rw [mass_add,mass_add,mass_single]; omega

/-- **Shut gates.** A pair is not ferried to a site `g`, occupied in the root layer, that is next to the root,
    or next to a site `z` beside the root to which the rest of the board brings one pebble. -/
theorem Short.shut {A B : Board V} (s : Short G r A B p) {x g : V} (t : Token G B x g) (ag : 1 ≤ A g) :
    ¬ G.adj g r ∧ ∀ z R, G.adj g z → G.adj z r → Delivers G R z 1 →
      ¬ leBoard (addBoard R (single g 2)) (addBoard A (addBoard (less (halfFloor B) x 1) (single g 1))) := by
  have two : leBoard (single g 2) (addBoard A (addBoard (less (halfFloor B) x 1) (single g 1))) := by
    intro v; simp only [addBoard,single]; by_cases e : v = g
    · subst e; simp; omega
    · simp [e]
  refine ⟨fun a => s.bad (t.wins (solves_mono _ two (near_two a (lone g 2)))),fun z R a b d le => ?_⟩
  refine s.bad (t.wins (solves_mono _ le (near_two b ?_)))
  exact delivers_plus d (move_one (k:=1) a (lone g 2))

open Classical in
/-- **Six pairs.** Empty the four even sites and one further site `v`. Every other odd site still walks,
    through odd sites other than `v`, to the root or to an emptied site one such walk away from the root. -/
theorem SixLoss.brink {c : Connected G} {A B : Board V} (L : SixLoss G c r A B) {v x : V}
    (xo : B x % 2 = 1) (xv : x ≠ v) :
    let S : V → Prop := fun u => u ≠ r ∧ (B u % 2 = 0 ∨ u = v)
    Way G (fun u => ¬ S u) r x ∨ ∃ z, Brink G r S z ∧ Way G (fun u => ¬ S u) z x := by
  intro S
  have br := L.s.br
  have xr : x ≠ r := fun e => by rw [e,br] at xo; omega
  have up : HasRootedUpper G r 1 G.order := by have := L.s.up; rwa [L.price] at this
  have few : sites G S ≤ 5 := by
    have a : sites G (fun u => B u % 2 = 0) = evenCount G B := by
      unfold sites evenCount
      exact total_congr fun u _ => by by_cases h : B u % 2 = 0 <;> simp [h]
    have b := sites_drop (G := G) (p := fun u => B u % 2 = 0) (a := r) (by show B r % 2 = 0; rw [br])
    have d : sites G S ≤ sites G (fun u => (B u % 2 = 0 ∧ u ≠ r) ∨ u = v) :=
      sites_mono fun u h => h.2.elim (fun q => .inl ⟨q,h.1⟩) .inr
    have e := sites_or (G := G) (fun u => B u % 2 = 0 ∧ u ≠ r) (fun u => u = v)
    have g := sites_eq (G := G) v
    have := L.five
    omega
  exact five_zeros up (fun h => h.1 rfl) few (fun h => h.2.elim (fun q => by omega) xv) xr
end Seven
#print axioms Seven.ferry
#print axioms Seven.Stuck.entered
#print axioms Seven.Short.ferried
#print axioms Seven.Short.shut
#print axioms Seven.SixLoss.brink
