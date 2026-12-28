import SevenCrown
import SevenLift
import SevenSixRest

/-! # One centre with plain pairs does not lose
    `SixLoss.no_crown`: a six-pair loss with one centre `e` and one extra pair site `x0` has another pair site that is not
    plain: a stack of five or more, or a pair with no pebble in the root layer. Nothing is asked of `x0`.
    `SixLeft` is `SixRest` with this added, and `coreSix_iff_left` says that it is still equivalent to `CoreSix`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- Every donor pair off `x0` is one pair on a site with a pebble of `A`. -/
def PlainOff (A B : Board V) (x0 : V) : Prop := ∀ x, x ≠ x0 → 2 ≤ B x → B x = 3 ∧ A x = 1

theorem SixLoss.crown {c : Connected G} {A B : Board V} (L : SixLoss G c r A B) (d : Within G r) {e x0 : V}
    (O : OneCentre G r B e x0) (pl : PlainOff A B x0) : Crown G r A B e (fun x => x ≠ x0 ∧ 2 ≤ B x) 5 := by
  classical
  have br := L.s.br
  have five : 5 ≤ sites G (fun x => x ≠ x0 ∧ 2 ≤ B x) := by
    have le : pairSum G B ≤ sites G (fun x => x ≠ x0 ∧ 2 ≤ B x) + sites G (fun x => x = x0) := by
      unfold sites pairSum
      rw [← total_add]
      refine total_le_total fun v _ => ?_
      by_cases e : v = x0
      · subst e; have := O.pair; simp; omega
      · by_cases h : 2 ≤ B v
        · have := (pl v e h).1; simp [e,this]
        · simp [e,h]; omega
    rw [L.six,sites_eq] at le; omega
  have load : ∀ x, x ≠ x0 ∧ 2 ≤ B x → Pump G r A B e x := fun x h => by
    have p := pl x h.1 h.2
    exact ⟨by omega,by omega,(O.near x h.1 h.2).2,fun q => by rw [q,br] at h; omega⟩
  refine ⟨L.s.bad,L.s.ar,br,O.er,load,fun x h => L.off x h.2,Nat.le_refl _,five,fun x w h a => ?_,O.ee,d,?_,
    fun _ => ⟨?_,by rw [sites_evens,L.five]; exact Nat.le_refl _⟩⟩
  · by_cases o : B w % 2 = 0
    · exact .inl (O.only x w h.1 h.2 a o)
    · exact .inr (by omega)
  · have := sites_empty (G:=G) r L.one
    have := L.massA; omega
  · obtain ⟨x,hx⟩ := sites_some (G:=G) (p:=fun x => x ≠ x0 ∧ 2 ≤ B x) (by omega)
    have p := pl x hx.1 hx.2
    obtain ⟨v,ev,h⟩ := next_even L.s.up L.s.size L.s.bad (x:=x) (e:=e) (by omega) (by omega) (L.off x hx.2)
      (load x hx).xr (fun w a o => O.only x w hx.1 hx.2 a o)
    have nr : v ≠ r := by
      intro q
      rw [q] at ev
      obtain ⟨a,ha,_⟩ := fresh (G:=G) (X:=fun x => x ≠ x0 ∧ 2 ≤ B x) [] (by simp only [List.length_nil]; omega)
      obtain ⟨b,hb,n⟩ := fresh (G:=G) (X:=fun x => x ≠ x0 ∧ 2 ≤ B x) [a]
        (by simp only [List.length_cons,List.length_nil]; omega)
      have ne : b ≠ a := by simpa using n
      obtain ⟨a1,b1,xe,xr⟩ := load a ha
      obtain ⟨a2,b2,ye,yr⟩ := load b hb
      have h1 := adj_ne xe; have h2 := adj_ne ye; have h3 := adj_ne ev
      apply L.s.bad
      refine lanes_any (L0:=[(a,e,fun _ => False),(b,e,fun _ => False),(e,r,fun _ => False)]) (L1:=[])
        (.move xe xr <| .move ye yr <| .move ev h3 .nil) .nil
        (by simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun u ur => ?_
      simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
      grind
    exact ⟨v,nr,ev,h.resolve_left nr⟩

/-- **One centre: some other pair is a stack or has no pebble of `A` under it.** -/
theorem SixLoss.no_crown {c : Connected G} {A B : Board V} (L : SixLoss G c r A B) (d : Within G r) {e x0 : V}
    (O : OneCentre G r B e x0) : ∃ x, x ≠ x0 ∧ B x % 2 = 1 ∧ (5 ≤ B x ∨ (3 ≤ B x ∧ A x = 0)) := by
  apply Classical.byContradiction
  intro no
  refine (L.crown d O fun x n p => ?_).false
  have o := (O.near x n p).1
  have one := L.one x
  have h5 : ¬ 5 ≤ B x := fun q => no ⟨x,n,o,.inl q⟩
  have h0 : ¬ A x = 0 := fun q => no ⟨x,n,o,.inr ⟨by omega,q⟩⟩
  omega

/-- Intermediate branch predicate: the remaining shapes of a six-pair loss. -/
def SixLeft : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → GoalBelow G.order → ∀ A B : Board V, SixLoss G c r A B →
      ((∃ e f, TwoCentres G r B e f ∧ ¬ (Plain A B ∧ Doored G r B e ∧ Doored G r B f)) ∨
        (∃ e x0, OneCentre G r B e x0 ∧ ∃ x, x ≠ x0 ∧ B x % 2 = 1 ∧ (5 ≤ B x ∨ (3 ≤ B x ∧ A x = 0)))) →
      (∀ x g, g ≠ x → B x % 2 = 1 → 2 ≤ B g → B g ≤ 3 → (∀ v, v ≠ x → v ≠ g → B v ≤ 1) →
        ¬ Way (Cart G K2Graph) (fun q => two A B q % 2 = 1) (x,1) (g,1)) →
      ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

theorem sixRest_iff_left : SixRest ↔ SixLeft := by
  constructor
  · intro h V _ G c r d k below A B L shape far
    exact h V G c r d k below A B L (shape.imp id fun ⟨e,x0,O,_⟩ => ⟨e,x0,O⟩) far
  · intro h V _ G c r d k below A B L shape far
    exact h V G c r d k below A B L (shape.imp id fun ⟨e,x0,O⟩ => ⟨e,x0,O,L.no_crown d O⟩) far

/-- **`CoreSix` is exactly the remaining shapes.** -/
theorem coreSix_iff_left : CoreSix ↔ SixLeft := coreSix_iff_rest.trans sixRest_iff_left
end Seven
#print axioms Seven.SixLoss.no_crown
#print axioms Seven.coreSix_iff_left
