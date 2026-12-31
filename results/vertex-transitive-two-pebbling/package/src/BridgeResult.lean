import BridgeMeeting
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenBridge
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}
open TenAtoms TenCross
variable {m a k n : Nat} {A C : V → Prop}

variable {Z : V → Prop} {W : Board V}

-- An independent set of sites with no prepared routes permits simultaneous
-- additions. If two added pebbles were to meet, their two partner lists
-- would have had to fit on a single board reached from B.
theorem path_padding (bad : ¬ Solves G B r) (sep : Apart G B Z)
    (off : ∀ x, Z x → ¬ ReadyPath G B x r) : ¬ Solves G (topUp B Z) r := by
  rintro ⟨E,play,win⟩
  obtain ⟨T,P,s,eq,q,p⟩ := joint_trace sep play
  subst E
  have no : T r = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    exact bad ⟨_,q,by unfold addBoard; omega⟩
  have m : 1 ≤ marks G Z s r := by unfold addBoard at win; omega
  obtain ⟨x,z,e⟩ := sites_some (G:=G) (p:=fun i => Z i ∧ s i=r) m
  apply off x z
  refine ⟨P x,e ▸ p x z,_,q,?_⟩
  intro v
  exact Nat.le_trans (le_total_of_mem (f:=fun i => P i v) (G.complete x)) (Nat.le_add_left _ _)

-- Any validated sequence of safe additions can be used as credit.
-- A zero-step sequence recovers the ordinary one-pebble price test.
inductive Padding (G : Graph V) (r : V) (R : Board V) : Board V → Prop where
  | base : Padding G r R R
  | even {B : Board V} : Padding G r R B → Padding G r R (topUp B (Blocked G r B))
  | paths {B : Board V} {Z : V → Prop} : Padding G r R B → Apart G B Z →
      (∀ x, Z x → ¬ ReadyPath G B x r) → Padding G r R (topUp B Z)

theorem Padding.sound (p : Padding G r R B) (bad : ¬ Solves G R r) : ¬ Solves G B r := by
  induction p with
  | base => exact bad
  | even _ ih => exact fun w => ih (remove_padding w)
  | paths _ a f ih => exact path_padding ih a f

-- For any cheapest W of deficit a, every sequence gives strictly less
-- than a additional units. In particular, any independent set of a sites
-- contains a vertex with a jointly prepared route.
theorem Test.bound {c : Connected G} (t : Test G c r B a)
    (le : leBoard W B) (win : Solves G W r)
    (eq : piRooted G c r 1 + mass G W = mass G B + a)
    (p : Padding G r (leftOver B W) R) :
    mass G R < mass G (leftOver B W) + a := by
  obtain ⟨bad,size,_,_⟩ := t.every W le win eq
  rw [size]
  exact piRooted_gt_of_fail G c r 1 (p.sound bad)

theorem Test.independent {c : Connected G} (t : Test G c r B a)
    (le : leBoard W B) (win : Solves G W r)
    (eq : piRooted G c r 1 + mass G W = mass G B + a)
    (sep : Apart G (leftOver B W) Z) (size : a ≤ sites G Z) :
    ∃ x, Z x ∧ ReadyPath G (leftOver B W) x r := by
  apply Classical.byContradiction; intro h
  have k := t.bound le win eq (.paths .base sep (fun x z f => h ⟨x,z,f⟩))
  rw [mass_topUp] at k
  omega

theorem certificate (c : Connected G) (le : leBoard W B) (win : Solves G W r)
    (p : Padding G r (leftOver B W) R) (size : piRooted G c r 1 ≤ mass G R) :
    Delivers G B r 2 := by
  apply Classical.byContradiction; intro bad
  exact p.sound (residual_loss bad le win) ((piRooted_spec G c r 1).1 R size)

theorem sufficient (c : Connected G) (tr : TransitiveAt G r)
    (h : ∀ B, Candidate G c r B → ∃ W R, leBoard W B ∧ Solves G W r ∧
      Padding G r (leftOver B W) R ∧ piRooted G c r 1 ≤ mass G R) :
    HasGlobal2PP G c := by
  apply (reduction c tr).mpr
  intro B b
  obtain ⟨_,_,l,d,p,t⟩ := h B b
  exact certificate c l d p t

-- In the unit case every vertex individually has a whole prepared
-- route on every cheapest leftover. No joint play for different x follows.
theorem Test.routes {c : Connected G} (t : Test G c r B 1)
    (le : leBoard W B) (win : Solves G W r)
    (eq : piRooted G c r 1 + mass G W = mass G B + 1) (x : V) :
    ReadyPath G (leftOver B W) x r :=
  ((t.every W le win eq).2.2.2 rfl).routes x

-- A single necessary condition for the unsettled degrees six through nine.
-- The deficit is measured in starting pebbles, not the number of moves.
theorem six_up (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (deg : k + 1 = width G r) (six : 6 ≤ k) (no : ¬ HasGlobal2PP G c) :
    k ≤ 9 ∧ IsKConnected G k ∧ G.order ≤ 658 ∧
    ∃ B a, Packed G B ∧ 2*piK G c 1 + 1 ≤ mass G B + supportSize G B ∧
      ¬ Delivers G B r 2 ∧ Test G c r B a ∧ k ≤ zeroCount G B ∧
      a + zeroCount G B + (piK G c 1 - G.order) ≤ 11 ∧
      (7 ≤ k + (piK G c 1 - G.order) → a + k + (piK G c 1 - G.order) ≤ 10) := by
  have hi : k ≤ 9 := Nat.le_of_not_lt fun f => no (degree_ten c tr d (by omega))
  have thin : ¬ Wide G r := fun w => no (degree_six c tr d w (by omega))
  have conn := connected_nine c tr thin hi (by omega)
  refine ⟨hi,conn,reduced_order c tr d no,?_⟩
  apply Classical.byContradiction; intro none
  apply no
  apply (one_root_iff c r tr).mpr
  intro B sc
  apply Classical.byContradiction; intro bad
  obtain ⟨C,t,f,p⟩ := minimal_failure c sc bad
  obtain ⟨a,u,j,l⟩ := three c (all_centers tr d) conn t f p
  exact none ⟨C,a,p,t,f,u,(ordinary_holes c conn t f).1,j,l⟩

-- One packed witness must work for every cheapest choice of W.
theorem nine_routes (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (deg : 10 ≤ width G r) (no : ¬ HasGlobal2PP G c) :
    width G r = 10 ∧ IsKConnected G 9 ∧ piK G c 1 = G.order ∧
    ∃ B, Packed G B ∧ 2*G.order + 1 ≤ mass G B + supportSize G B ∧
      9 ≤ zeroCount G B ∧ zeroCount G B ≤ 10 ∧
      (mass G B = G.order + 10 ∨ mass G B = G.order + 11) ∧
      (∃ W, leBoard W B ∧ Solves G W r ∧ G.order + mass G W = mass G B + 1) ∧
      (∀ W, leBoard W B → Solves G W r → mass G B + 1 ≤ G.order + mass G W) ∧
      (∀ W, leBoard W B → Solves G W r → G.order + mass G W = mass G B + 1 →
        Critical G c r (leftOver B W) ∧ ∀ x, ReadyPath G (leftOver B W) x r) := by
  obtain ⟨q,k,e,B,p,t,_,u,l,j,m⟩ := degree_nine c tr d deg no
  have pr := piRooted_le_piK G c r 1
  have pn := piRooted_ge_order G c r
  have eq : piRooted G c r 1 = G.order := by omega
  refine ⟨q,k,e,B,p,by omega,l,j,m,by simpa only [eq] using u.cost,
    by simpa only [eq] using u.lower,?_⟩
  intro W le win size
  rw [← eq] at size
  exact ⟨(u.every W le win size).2.2.2 rfl,u.routes le win size⟩

end TenBridge
#print axioms TenBridge.path_padding
#print axioms TenBridge.Padding.sound
#print axioms TenBridge.Test.bound
#print axioms TenBridge.Test.independent
#print axioms TenBridge.certificate
#print axioms TenBridge.sufficient
#print axioms TenBridge.Test.routes
#print axioms TenBridge.six_up
#print axioms TenBridge.nine_routes
