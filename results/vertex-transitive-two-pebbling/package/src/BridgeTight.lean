import BridgeBudget
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenBridge
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}
open TenAtoms TenCross
variable {m a k n : Nat} {A C : V → Prop}

variable {W : Board V}

-- For every cheapest first delivery, its leftover must fail and the same
-- deficit accounts for all blocked sites. This also applies in sparse graphs.
structure Test (G : Graph V) (c : Connected G) (r : V) (B : Board V) (a : Nat) : Prop where
  positive : 1 ≤ a
  cost : ∃ W, leBoard W B ∧ Solves G W r ∧ piRooted G c r 1 + mass G W = mass G B + a
  lower : ∀ W, leBoard W B → Solves G W r → mass G B + a ≤ piRooted G c r 1 + mass G W
  every : ∀ W, leBoard W B → Solves G W r →
    piRooted G c r 1 + mass G W = mass G B + a →
    ¬ Solves G (leftOver B W) r ∧ mass G (leftOver B W) + a = piRooted G c r 1 ∧
    sites G (Blocked G r (leftOver B W)) < a ∧ (a = 1 → Critical G c r (leftOver B W))

theorem deficit (c : Connected G) (bad : ¬ Delivers G B r 2) (sol : Solves G B r) :
    ∃ a, Test G c r B a := by
  obtain ⟨W,⟨l,w⟩,best⟩ := TenAtoms.least (fun W => leBoard W B ∧ Solves G W r)
    (mass G) B ⟨leBoard_refl _,sol⟩
  have lower := cheap_forbidden c bad W l w
  refine ⟨piRooted G c r 1 + mass G W - mass G B,by omega,⟨W,l,w,by omega⟩,?_,?_⟩
  · intro T le d
    have := best T ⟨le,d⟩
    omega
  intro T le d eq
  have cost := mass_add G T (leftOver B T)
  rw [split_eq le] at cost
  have := shortfall c bad le d
  exact ⟨residual_loss bad le d,by omega,by omega,fun _ => unit_gap c bad le d (by omega)⟩

-- Even without a degree constraint, all the diameter-three deficits have
-- one bound. Above connectivity plus excess price six, stability saves one.
theorem three (c : Connected G) (diam : ∀ u, Within G u) (conn : IsKConnected G k)
    (sc : 2*piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2)
    (pack : Packed G B) :
    ∃ a, Test G c r B a ∧ a + zeroCount G B + (piK G c 1 - G.order) ≤ 11 ∧
      (7 ≤ k + (piK G c 1 - G.order) → a + k + (piK G c 1 - G.order) ≤ 10) := by
  have holes := (ordinary_holes c conn sc bad).1
  have root := piRooted_le_piK G c r 1
  have order := piRooted_ge_order G c r
  have sum := support_zero_sum G B
  obtain ⟨a,t⟩ := deficit c bad ((piRooted_spec G c r 1).1 _ (by omega))
  have low : mass G B + a ≤ piRooted G c r 1 + 12 := by
    apply Nat.le_of_not_lt; intro big
    have tough : Hard G r B := fun W le s => by have := t.lower W le s; omega
    have := TenCross.ceiling tough pack diam
    omega
  refine ⟨a,t,by omega,?_⟩
  intro h
  by_cases more : k < zeroCount G B
  · omega
  apply Nat.le_of_not_lt; intro big
  have guardB : Guard G r B := by
    refine ⟨?_,.inr (stable_of_tight c conn bad (by omega) (by omega))⟩
    intro W le s
    have := t.lower W le s
    omega
  have := guard_ceiling guardB pack diam
  omega

-- Entire k+h >= 9 branch. The statement is for general connected graphs.
theorem at_nine (c : Connected G) (diam : ∀ u, Within G u) (conn : IsKConnected G k)
    (high : 9 ≤ k + (piK G c 1 - G.order))
    (sc : 2*piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2)
    (pack : Packed G B) :
    Test G c r B 1 ∧ k + (piK G c 1 - G.order) = 9 ∧
      (mass G B = piRooted G c r 1 + 10 ∨ mass G B = piRooted G c r 1 + 11) := by
  obtain ⟨a,t,b,h⟩ := three c diam conn sc bad pack
  have := h (by omega)
  have := t.positive
  have eq : a = 1 := by omega
  subst a
  have holes := (ordinary_holes c conn sc bad).1
  have root := piRooted_le_piK G c r 1
  have order := piRooted_ge_order G c r
  have sum := support_zero_sum G B
  have up : mass G B ≤ piRooted G c r 1 + 11 := by
    apply Nat.le_of_not_lt; intro big
    have tough : Hard G r B := fun W le s => by have := t.lower W le s; omega
    have := TenCross.ceiling tough pack diam
    omega
  exact ⟨t,by omega,by omega⟩

theorem degree_nine (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (deg : 10 ≤ width G r) (no : ¬ HasGlobal2PP G c) :
    width G r = 10 ∧ IsKConnected G 9 ∧ piK G c 1 = G.order ∧
    ∃ B, Packed G B ∧ 2*piK G c 1 + 1 ≤ mass G B + supportSize G B ∧
      ¬ Delivers G B r 2 ∧ Test G c r B 1 ∧ 9 ≤ zeroCount G B ∧ zeroCount G B ≤ 10 ∧
      (mass G B = G.order + 10 ∨ mass G B = G.order + 11) := by
  obtain ⟨width,conn,eq⟩ := nine_residue c tr d deg no
  refine ⟨width,conn,eq,?_⟩
  apply Classical.byContradiction; intro none
  apply no
  apply (one_root_iff c r tr).mpr
  intro B sc
  apply Classical.byContradiction; intro bad
  obtain ⟨C,t,f,p,l,_⟩ := small_loss c (all_centers tr d) sc bad
  obtain ⟨u,_,m⟩ := at_nine c (all_centers tr d) conn (by omega) t f p
  have := piRooted_le_piK G c r 1
  have := piRooted_ge_order G c r
  exact none ⟨C,p,t,f,u,(ordinary_holes c conn t f).1,by omega,by omega⟩

end TenBridge
#print axioms TenBridge.deficit
#print axioms TenBridge.three
#print axioms TenBridge.at_nine
#print axioms TenBridge.degree_nine
