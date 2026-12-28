import SevenBiFlow
import SevenBound

/-! # Lifting a one-layer win to the prism
    `D = A + ⌊B/2⌋` is the board on the root layer after every donor pair has crossed. `lift_flow`: take any flow `m` of
    any one-layer board and mark some of its arcs (`m1`) to be played in the donor layer. If the two inequalities below
    hold at every site, the two layers win. A marked arc is a debt: a site with an odd donor pile takes one for free.
    * `lone_pair`: `x` has a donor pair and `m` is a flow of `D` with one more pebble at `x`. If one arc of `m` runs from
      `x` to a site other than the root whose donor pile is odd, then the two layers win.
    * `only_even`: so in a loss every arc out of `x` goes to the root or to a site with an even donor pile. This is about
      every flow. `critical` gives one such neighbour.
    * `through`, `next_even`: if `e` is the only even neighbour of `x`, then `e` is next to the root or to another even site.
    Any graph, any root, any `p`. No distance or connectivity hypothesis. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- `m` with the arcs of `m1` taken out. -/
def unmark (m m1 : Arcs V) : Arcs V := fun a b => m a b - m1 a b

theorem unmark_add {m m1 : Arcs V} (part : ∀ a b, m1 a b ≤ m a b) : addArcs (unmark m m1) m1 = m := by
  funext a b; have := part a b; simp only [addArcs,unmark]; omega

/-- **Lifting.** `m1` is the part of the flow `m` that is played in the donor layer. -/
theorem lift_flow {A B X : Board V} {m m1 : Arcs V} (f : Flow G r X m) (part : ∀ a b, m1 a b ≤ m a b)
    (hit : 2 + into G m1 r ≤ 2 * A r + B r + 2 * into G m r)
    (low : ∀ v, v ≠ r → 4 * outOf G m v + into G m1 v ≤ 2 * A v + B v + 2 * into G m v + 2 * outOf G m1 v)
    (high : ∀ v, v ≠ r → 2 * outOf G m v + 2 * outOf G m1 v ≤ A v + 2 * B v + into G m v + into G m1 v) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  have o : ∀ v, outOf G m v = outOf G (unmark m m1) v + outOf G m1 v := fun v => by
    rw [← outOf_addArcs,unmark_add part]
  have g : ∀ v, into G m v = into G (unmark m m1) v + into G m1 v := fun v => by
    rw [← into_addArcs,unmark_add part]
  refine solves_of_biFlow (m0 := unmark m m1) (m1 := m1) ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro a b h; exact f.adj a b (by simp only [unmark] at h; omega)
  · intro a b h; exact f.adj a b (by have := part a b; omega)
  · intro b; have := f.stop b; simp only [unmark]; omega
  · intro b; have := f.stop b; have := part r b; omega
  · have := g r; omega
  · intro v vr; have := low v vr; have := o v; have := g v; omega
  · intro v vr; have := high v vr; have := o v; have := g v; omega

/-- One arc. -/
def oneArc (x b : V) : Arcs V := fun u w => if u = x ∧ w = b then 1 else 0

theorem oneArc_eq (x b : V) : oneArc x b = put (fun _ _ => 0) x b := by
  funext u w; simp [oneArc,put]

theorem out_oneArc (x b v : V) : outOf G (oneArc x b) v = if v = x then 1 else 0 := by
  rw [oneArc_eq,out_put]
  have : outOf G (fun _ _ => 0) v = 0 := total_zero_of_all_zero (fun _ _ => rfl)
  omega

theorem into_oneArc (x b v : V) : into G (oneArc x b) v = if v = b then 1 else 0 := by
  rw [oneArc_eq,into_put]
  have : into G (fun _ _ => 0) v = 0 := total_zero_of_all_zero (fun _ _ => rfl)
  omega

theorem oneArc_le {m : Arcs V} {x b : V} (h : 0 < m x b) : ∀ u w, oneArc x b u w ≤ m u w := by
  intro u w; unfold oneArc; split
  · next e => rw [e.1,e.2]; exact h
  · omega

/-- **One pebble short.** A donor pair that sends its extra pebble to an odd donor site wins. -/
theorem lone_pair {A B : Board V} {x b : V} {m : Arcs V} (pair : 2 ≤ B x)
    (f : Flow G r (addBoard (addBoard A (halfFloor B)) (single x 1)) m)
    (arc : 0 < m x b) (br : b ≠ r) (odd : B b % 2 = 1) : Solves (Cart G K2Graph) (two A B) (r,0) := by
  have xr : x ≠ r := fun e => by have := f.stop b; rw [e] at arc; omega
  have xb : x ≠ b := fun e => G.irrefl x (by have := f.adj x b arc; rwa [← e] at this)
  have root := f.hit
  have bal := f.bal
  simp only [addBoard,halfFloor,single] at root bal
  refine lift_flow f (oneArc_le arc) ?_ ?_ ?_
  · rw [into_oneArc,if_neg (Ne.symm br)]
    rw [if_neg (Ne.symm xr)] at root; omega
  · intro v vr; rw [into_oneArc,out_oneArc]
    have h := bal v vr
    by_cases e : v = x
    · subst e; rw [if_pos rfl] at h; rw [if_neg xb,if_pos rfl]; omega
    · rw [if_neg e] at h; rw [if_neg e]
      by_cases e' : v = b
      · subst e'; rw [if_pos rfl]; omega
      · rw [if_neg e']; omega
  · intro v vr; rw [into_oneArc,out_oneArc]
    have h := bal v vr
    by_cases e : v = x
    · subst e; rw [if_pos rfl] at h; rw [if_neg xb,if_pos rfl]; omega
    · rw [if_neg e] at h; rw [if_neg e]; split <;> omega

/-- In a loss the extra pebble of a donor pair leaves only to the root or to even donor sites, in every flow. -/
theorem only_even {A B : Board V} (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {x : V} (pair : 2 ≤ B x)
    {m : Arcs V} (f : Flow G r (addBoard (addBoard A (halfFloor B)) (single x 1)) m) {b : V} (arc : 0 < m x b) :
    b = r ∨ B b % 2 = 0 := by
  by_cases br : b = r
  · exact .inl br
  · exact .inr (Classical.byContradiction fun h => bad (lone_pair pair f arc br (by omega)))

/-- The flow needs the extra pebble: without it the board `D` would win, and so would the two layers. -/
theorem flow_tight {A B : Board V} (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {x : V} (xr : x ≠ r)
    {m : Arcs V} (f : Flow G r (addBoard (addBoard A (halfFloor B)) (single x 1)) m) :
    A x + B x / 2 + into G m x < 2 * outOf G m x := by
  apply Classical.byContradiction
  intro no
  have root := f.hit
  have bal := f.bal
  simp only [addBoard,halfFloor,single] at root bal
  have z : ∀ v, outOf G (fun _ _ => 0) v = 0 := fun v => total_zero_of_all_zero (fun _ _ => rfl)
  have z' : ∀ v, into G (fun _ _ => 0) v = 0 := fun v => total_zero_of_all_zero (fun _ _ => rfl)
  refine bad (lift_flow (m1 := fun _ _ => 0) f (fun _ _ => Nat.zero_le _) ?_ ?_ ?_)
  · rw [z']; rw [if_neg (Ne.symm xr)] at root; omega
  · intro v vr; rw [z,z']; have h := bal v vr
    by_cases e : v = x
    · subst e; omega
    · rw [if_neg e] at h; omega
  · intro v vr; rw [z,z']; have h := bal v vr
    by_cases e : v = x
    · subst e; omega
    · rw [if_neg e] at h; omega

/-- **The debt goes through the centre.** Two arcs `x → e` and one arc `e → b` are marked. Any pile at `e` passes one
    debt on when it takes two. If `b` is an odd donor site other than the root, the two layers win. -/
theorem through {A B : Board V} {x e b : V} {m : Arcs V} (pair : 3 ≤ B x)
    (f : Flow G r (addBoard (addBoard A (halfFloor B)) (single x 1)) m)
    (arc : 2 ≤ m x e) (arc' : 0 < m e b) (br : b ≠ r) (odd : B b % 2 = 1) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  have xr : x ≠ r := fun q => by have := f.stop e; rw [q] at arc; omega
  have er : e ≠ r := fun q => by have := f.stop b; rw [q] at arc'; omega
  have xe : x ≠ e := fun q => G.irrefl x (by have := f.adj x e (by omega); rwa [← q] at this)
  have eb : e ≠ b := fun q => G.irrefl e (by have := f.adj e b arc'; rwa [← q] at this)
  have root := f.hit
  have bal := f.bal
  simp only [addBoard,halfFloor,single] at root bal
  refine lift_flow (m1 := addArcs (addArcs (oneArc x e) (oneArc x e)) (oneArc e b)) f ?_ ?_ ?_ ?_
  · intro u w; simp only [addArcs,oneArc]
    have h2 := oneArc_le arc' u w
    simp only [oneArc] at h2
    by_cases q : u = x ∧ w = e
    · have : ¬ (u = e ∧ w = b) := fun z => xe (q.1.symm.trans z.1)
      rw [if_pos q,if_neg this,q.1,q.2]; omega
    · rw [if_neg q]; omega
  · simp only [into_addArcs,into_oneArc]
    rw [if_neg (Ne.symm br),if_neg (Ne.symm er)]
    rw [if_neg (Ne.symm xr)] at root; omega
  · intro v vr
    simp only [into_addArcs,outOf_addArcs,into_oneArc,out_oneArc]
    have h := bal v vr
    clear bal root f arc arc'
    grind
  · intro v vr
    simp only [into_addArcs,outOf_addArcs,into_oneArc,out_oneArc]
    have h := bal v vr
    clear bal root f arc arc'
    grind

/-- **An even site after the centre.** One pebble short, `x` has a donor pair and at least two pebbles of `D`, and `e` is
    the only even neighbour of `x`. Then `e` is next to the root or to another even donor site. -/
theorem next_even {p : Nat} {A B : Board V} (up : HasRootedUpper G r 1 p) (size : p ≤ mass G A + pairSum G B + 1)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {x e : V} (pair : 3 ≤ B x) (rich : 2 ≤ A x + B x / 2)
    (off : ¬ G.adj x r) (xr : x ≠ r) (only : ∀ w, G.adj x w → B w % 2 = 0 → w = e) :
    ∃ v, G.adj e v ∧ (v = r ∨ B v % 2 = 0) := by
  have win : Solves G (addBoard (addBoard A (halfFloor B)) (single x 1)) r := by
    apply up; rw [mass_add,mass_single,mass_add]; exact size
  obtain ⟨m,f⟩ := flow_of_win win
  have tight := flow_tight bad xr f
  have to : ∀ b, 0 < m x b → b = e := by
    intro b h
    rcases only_even bad (by omega) f h with q | q
    · exact absurd (f.adj x b h) (by rw [q]; exact off)
    · exact only b (f.adj x b h) q
  have two_arcs : 2 ≤ m x e := by
    obtain ⟨b,hb⟩ := of_out (G:=G) (m:=m) (a:=x) (by omega)
    have be := to b hb
    rw [be] at hb
    have q := out_put (G:=G) (take m x e) x e x
    rw [put_take hb,if_pos rfl] at q
    obtain ⟨c,hc⟩ := of_out (G:=G) (m:=take m x e) (a:=x) (by omega)
    have le : 0 < m x c := by unfold take at hc; omega
    have ce := to c le
    rw [ce] at hc
    unfold take at hc
    rw [if_pos ⟨rfl,rfl⟩] at hc; omega
  have ae := f.adj x e (by omega)
  have er : e ≠ r := fun q => off (q ▸ ae)
  have xe : x ≠ e := fun q => G.irrefl x (by rwa [← q] at ae)
  by_cases o : 0 < outOf G m e
  · obtain ⟨b,hb⟩ := of_out o
    refine ⟨b,f.adj e b hb,?_⟩
    by_cases br : b = r
    · exact .inl br
    · exact .inr (Classical.byContradiction fun h => bad (through pair f two_arcs hb br (by omega)))
  · exfalso
    apply bad
    have g := le_into (G:=G) m x e
    have root := f.hit
    have bal := f.bal
    simp only [addBoard,halfFloor,single] at root bal
    refine lift_flow (m1 := oneArc x e) f (oneArc_le (by omega)) ?_ ?_ ?_
    · rw [into_oneArc,if_neg (Ne.symm er)]
      rw [if_neg (Ne.symm xr)] at root; omega
    · intro v vr; rw [into_oneArc,out_oneArc]
      have h := bal v vr
      clear bal root f
      grind
    · intro v vr; rw [into_oneArc,out_oneArc]
      have h := bal v vr
      clear bal root f
      grind
end Seven
#print axioms Seven.lift_flow
#print axioms Seven.lone_pair
#print axioms Seven.only_even
#print axioms Seven.through
#print axioms Seven.next_even
