import PebblingCore
import DemandArithmetic
import PaperC_Tk

/-!
# Paper C Exact-Type Signature and Strict Axiom Verification Gate (`CheckAllC.lean`)
-/

open GraphPebbling.Core GraphPebbling.PaperC

-- 1. DemandArithmetic.lean arithmetic lemmas
example :
    ∀ (D c p q s r : Nat),
      16 * D + 4 * s + 8 * p ≤ 15 + 2 * r + 4 * q + 8 * c →
      5 * D + s + 2 * p ≤ 3 + 2 * r + 2 * q + 4 * c :=
  @Inventory.arm

example :
    ∀ (k A E M U S R : Nat),
      5 * (A + M) + S + 2 * U ≤ 3 * k + 2 * R + 2 * U + 4 * (E + M) →
      2 * R ≤ S → 2 * E ≤ A → 5 * (A - 2 * E) ≤ 3 * k :=
  @Inventory.sumOverArms

example :
    ∀ (k X W U G a z : Nat),
      X + 2 * W ≤ 3 * k + 60 → U ≤ k + 30 → G ≤ k + 30 → a ≤ 15 → z ≤ 15 →
      X + W + U + G + a + z ≤ 5 * k + 150 :=
  @Inventory.mass

example :
    ∀ (pi pi241 : Nat), pi ≤ 5 * 400 + 151 → 15 * 400 + 1 ≤ pi241 →
      ¬ pi241 ≤ pi + 2 ^ 4 * (241 - 1) :=
  @Inventory.conflict

-- 2. Full Paper C graph construction, diameter, upper/lower bounds, k=400, increment ≥ 17, refutations
example : ∀ (k : Nat), (TkGraph k).order = 4 * k + 2 :=
  @TkGraph_order

example : ∀ {k : Nat}, 2 ≤ k → Connected (TkGraph k) :=
  @TkGraph_connected

example : ∀ {k : Nat}, 2 ≤ k → HasDiam (TkGraph k) 4 :=
  @TkGraph_diam_four

example : ∀ {k : Nat}, 2 ≤ k → HasUpperPrice (TkGraph k) (5 * k + 151) :=
  @TkGraph_pi_upper

example : ∀ (k : Nat), ¬ Delivers (TkGraph k) (tkInitBoard k) .a (3 * k / 5 + 1) :=
  @tkInitBoard_not_delivers

example :
    ∀ {k : Nat} (hk : 2 ≤ k),
      let G := TkGraph k
      let hconn := TkGraph_connected hk
      G.order = 4 * k + 2 ∧
      HasDiam G 4 ∧
      piK G hconn 1 ≤ 5 * k + 151 ∧
      15 * k + 1 ≤ piRooted G hconn .a (3 * k / 5 + 1) ∧
      15 * k + 1 ≤ piK G hconn (3 * k / 5 + 1) :=
  @Tk_parametric_theorem

example :
    let G := TkGraph 400
    let hconn := TkGraph_connected (k := 400) (by omega)
    G.order = 1602 ∧
    HasDiam G 4 ∧
    piK G hconn 1 ≤ 2151 ∧
    6001 ≤ piK G hconn 241 ∧
    ¬ (piK G hconn 241 ≤ piK G hconn 1 + 2 ^ 4 * (241 - 1)) :=
  @Tk_k400_theorem

example :
    let G := TkGraph 400
    let hconn := TkGraph_connected (k := 400) (by omega)
    ∃ j : Nat, 1 ≤ j ∧ j ≤ 240 ∧ piK G hconn j + 17 ≤ piK G hconn (j + 1) :=
  @Tk_k400_consecutive_increment_ge_17

example :
    ∀ (m : Nat) (_hm : 76 ≤ m),
      let k := 5 * m
      let G := TkGraph k
      let hconn := TkGraph_connected (k := k) (by omega)
      HasDiam G 4 ∧
      piK G hconn 1 + 2 ^ 4 * (3 * m) + (2 * m - 150) ≤ piK G hconn (3 * m + 1) :=
  @Tk_mult5_excess

example :
    ∀ (R : Nat),
      ∃ (k : Nat) (hk : 2 ≤ k) (t : Nat), 1 ≤ t ∧
        let G := TkGraph k
        let hconn := TkGraph_connected hk
        HasDiam G 4 ∧
        piK G hconn 1 + 2 ^ 4 * (t - 1) + R ≤ piK G hconn t :=
  @Tk_unbounded_additive_violation

example : ¬ HHH_Conj_3_7 := @refutes_HHH_Conj_3_7
example : ¬ HHH_Conj_3_6 := @refutes_HHH_Conj_3_6

example :
    ∀ {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G) (k : Nat),
      (∀ r : V, piRooted G hconn r k ≤ k * piRooted G hconn r 1) ∧
      piK G hconn k ≤ k * piK G hconn 1 :=
  @subadditive_partition_upper_bound

-- 3. Strict axiom prints
#print axioms Inventory.arm
#print axioms Inventory.sumOverArms
#print axioms Inventory.mass
#print axioms Inventory.conflict
#print axioms GraphPebbling.PaperC.TkGraph_order
#print axioms GraphPebbling.PaperC.TkGraph_connected
#print axioms GraphPebbling.PaperC.TkGraph_diam_four
#print axioms GraphPebbling.PaperC.TkGraph_pi_upper
#print axioms GraphPebbling.PaperC.tkInitBoard_mass
#print axioms GraphPebbling.PaperC.tkInitBoard_play_invariant
#print axioms GraphPebbling.PaperC.tkInitBoard_not_delivers
#print axioms GraphPebbling.PaperC.Tk_parametric_theorem
#print axioms GraphPebbling.PaperC.Tk_k400_theorem
#print axioms GraphPebbling.PaperC.Tk_k400_consecutive_increment_ge_17
#print axioms GraphPebbling.PaperC.Tk_mult5_excess
#print axioms GraphPebbling.PaperC.Tk_unbounded_additive_violation
#print axioms GraphPebbling.PaperC.refutes_HHH_Conj_3_7
#print axioms GraphPebbling.PaperC.refutes_HHH_Conj_3_6
#print axioms GraphPebbling.PaperC.subadditive_partition_upper_bound
