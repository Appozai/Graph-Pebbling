import Model
import PlayBalance

/-!
# Paper A, Appendix B — Universal Product Theorem for the Two-Constraint Real Relaxation

Complete, self-contained core Lean 4.34.1 formalization of Appendix B of Paper A:
- Exact rational field `RatQ` (as a quotient of `Int × {d : Nat // 0 < d}`) and abstract
  `OrderedField K` (satisfied by both `RatQ` and `ℝ`), with canonical order-preserving
  field embedding `ofRat : RatQ → K`.
- Constructive Fourier-Motzkin elimination / Farkas' Lemma over `RatQ`, lifting both
  feasibility and infeasibility certificates to every `OrderedField K`.
- Definition `def:rho` (`RealFlow`, `rho_has_exact`, `rho`) over arbitrary `OrderedField K`,
  together with `n ≤ ρ(G, t) ≤ π(G, t)` and invariance of `ρ(G, t)` across all `OrderedField K`.
- Exact finite piecewise-constant dyadic rounding `R_u` over sorted rational breakpoints,
  proving `prop:rho-cut`:
    `ρ(G, t) = max_{s ∈ V, 0 ≤ k ≤ dist(s, t)} (2^k + n - τ(G, s, t, k))`.
- Split-vertex integral min-cost circulation, cycle decomposition, and Bellman-Ford
  integer potentials, proving `lem:packing`:
    `τ(G, s, t, k) = max_{(P_1, ..., P_r)} (|⋃ V(P_i)| - ∑ (len(P_i) - k))`.
- `lem:rect` (Rectangle Lemma) and `thm:rho-product`:
    `ρ(G □ H, (a, b)) ≤ ρ(G, a) * ρ(H, b) ≤ π(G, a) * π(H, b)`.
-/

namespace GraphPebbling.PaperA.AppendixB

open BipartiteSquare

private theorem two_pow_pos (n : Nat) : 1 ≤ 2 ^ n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; have := two_pow_pos k; omega

/-! ## 1. Exact Rationals `RatQ` and Generic `OrderedField K` -/

structure RatRep where
  num : Int
  den : Nat
  hden : 0 < den

private def ratEq (a b : RatRep) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

private theorem ratEq_refl (a : RatRep) : ratEq a a := rfl

private theorem ratEq_symm {a b : RatRep} (h : ratEq a b) : ratEq b a := h.symm

private theorem ratEq_trans {a b c : RatRep} (h1 : ratEq a b) (h2 : ratEq b c) : ratEq a c := by
  unfold ratEq at *
  have hb : (b.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt b.hden)
  have hmul : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right hb hmul

private instance ratSetoid : Setoid RatRep where
  r := ratEq
  iseqv := ⟨ratEq_refl, ratEq_symm, ratEq_trans⟩

/-- Exact rational numbers constructed without Mathlib via `Quotient`. -/
def RatQ : Type := Quotient ratSetoid

namespace RatQ

private theorem qind3 {P : RatQ → RatQ → RatQ → Prop}
    (h : ∀ a b c : RatRep, P (Quotient.mk ratSetoid a) (Quotient.mk ratSetoid b) (Quotient.mk ratSetoid c))
    (x y z : RatQ) : P x y z :=
  Quotient.ind (motive := fun p : RatQ => P p y z)
    (fun a => Quotient.ind₂ (motive := fun q r : RatQ => P (Quotient.mk ratSetoid a) q r)
      (fun b c => h a b c) y z) x

theorem nodup_get_inj {α : Type} {l : List α} (hnd : l.Nodup) {i j : Fin l.length}
    (h : l.get i = l.get j) : i = j := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' =>
        have h' : a = rest.get j' := h
        exact absurd (h' ▸ List.get_mem rest j') hnd.1
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        have h' : rest.get i' = a := h
        exact absurd (h' ▸ List.get_mem rest i') hnd.1
      | succ j' =>
        have h' : rest.get i' = rest.get j' := h
        exact congrArg Fin.succ (ih hnd.2 h')

def mk (n : Int) (d : Nat) (hd : 0 < d) : RatQ := Quotient.mk ratSetoid ⟨n, d, hd⟩
def ofInt (z : Int) : RatQ := mk z 1 (Nat.zero_lt_one)
def ofNat (n : Nat) : RatQ := ofInt (n : Int)

private def addRep (a b : RatRep) : RatRep :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

private def negRep (a : RatRep) : RatRep :=
  ⟨-a.num, a.den, a.hden⟩

private def mulRep (a b : RatRep) : RatRep :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

private def invRep (a : RatRep) : RatRep :=
  if h : 0 < a.num then
    ⟨(a.den : Int), a.num.toNat, by omega⟩
  else if h2 : a.num < 0 then
    ⟨-(a.den : Int), (-a.num).toNat, by omega⟩
  else
    ⟨0, 1, Nat.zero_lt_one⟩

def add : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (addRep a b)) fun a₁ b₁ a₂ b₂ ha hb => by
    apply Quotient.sound
    change (a₁.num * b₁.den + b₁.num * a₁.den) * ((a₂.den * b₂.den : Nat) : Int) =
           (a₂.num * b₂.den + b₂.num * a₂.den) * ((a₁.den * b₁.den : Nat) : Int)
    have ha' : a₁.num * a₂.den = a₂.num * a₁.den := ha
    have hb' : b₁.num * b₂.den = b₂.num * b₁.den := hb
    simp only [Int.natCast_mul, Int.add_mul]
    have t1 : a₁.num * b₁.den * (a₂.den * b₂.den) = a₂.num * b₂.den * (a₁.den * b₁.den) := by
      calc a₁.num * b₁.den * (a₂.den * b₂.den)
          = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by ac_rfl
        _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha']
        _ = a₂.num * b₂.den * (a₁.den * b₁.den) := by ac_rfl
    have t2 : b₁.num * a₁.den * (a₂.den * b₂.den) = b₂.num * a₂.den * (a₁.den * b₁.den) := by
      calc b₁.num * a₁.den * (a₂.den * b₂.den)
          = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by ac_rfl
        _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb']
        _ = b₂.num * a₂.den * (a₁.den * b₁.den) := by ac_rfl
    rw [t1, t2]

def neg : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk ratSetoid (negRep a)) fun a₁ a₂ ha => by
    apply Quotient.sound
    change (-a₁.num) * a₂.den = (-a₂.num) * a₁.den
    have ha' : a₁.num * a₂.den = a₂.num * a₁.den := ha
    simp only [Int.neg_mul, ha']

def mul : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (mulRep a b)) fun a₁ b₁ a₂ b₂ ha hb => by
    apply Quotient.sound
    change (a₁.num * b₁.num) * ((a₂.den * b₂.den : Nat) : Int) =
           (a₂.num * b₂.num) * ((a₁.den * b₁.den : Nat) : Int)
    have ha' : a₁.num * a₂.den = a₂.num * a₁.den := ha
    have hb' : b₁.num * b₂.den = b₂.num * b₁.den := hb
    simp only [Int.natCast_mul]
    calc a₁.num * b₁.num * (a₂.den * b₂.den)
        = (a₁.num * a₂.den) * (b₁.num * b₂.den) := by ac_rfl
      _ = (a₂.num * a₁.den) * (b₂.num * b₁.den) := by rw [ha', hb']
      _ = a₂.num * b₂.num * (a₁.den * b₁.den) := by ac_rfl

def inv : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk ratSetoid (invRep a)) fun a₁ a₂ ha => by
    apply Quotient.sound
    have ha' : a₁.num * a₂.den = a₂.num * a₁.den := ha
    have hd1 : (0 : Int) < a₁.den := (by have := a₁.hden; omega)
    have hd2 : (0 : Int) < a₂.den := (by have := a₂.hden; omega)
    unfold invRep
    by_cases h1 : 0 < a₁.num
    · have h2 : 0 < a₂.num := by
        have hp : 0 < a₁.num * a₂.den := Int.mul_pos h1 hd2
        rw [ha'] at hp
        exact Classical.byContradiction fun hle => by
          have : a₂.num * a₁.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
          omega
      simp only [h1, h2, ↓reduceDIte]
      change (a₁.den : Int) * (a₂.num.toNat : Int) = (a₂.den : Int) * (a₁.num.toNat : Int)
      have e1 : (a₁.num.toNat : Int) = a₁.num := Int.toNat_of_nonneg (by omega)
      have e2 : (a₂.num.toNat : Int) = a₂.num := Int.toNat_of_nonneg (by omega)
      rw [e1, e2, Int.mul_comm (a₁.den : Int), Int.mul_comm (a₂.den : Int), ha']
    · by_cases h1n : a₁.num < 0
      · have h2n : a₂.num < 0 := by
          have hn : a₁.num * a₂.den < 0 := Int.mul_neg_of_neg_of_pos h1n hd2
          rw [ha'] at hn
          exact Classical.byContradiction fun hge => by
            have : 0 ≤ a₂.num * a₁.den := Int.mul_nonneg (by omega) (by omega)
            omega
        have h2p : ¬ 0 < a₂.num := by omega
        simp only [h1, h1n, h2p, h2n, ↓reduceDIte]
        change (-(a₁.den : Int)) * ((-a₂.num).toNat : Int) = (-(a₂.den : Int)) * ((-a₁.num).toNat : Int)
        have e1 : ((-a₁.num).toNat : Int) = -a₁.num := Int.toNat_of_nonneg (by omega)
        have e2 : ((-a₂.num).toNat : Int) = -a₂.num := Int.toNat_of_nonneg (by omega)
        rw [e1, e2, Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm (a₁.den : Int), Int.mul_comm (a₂.den : Int), ha']
      · have hz1 : a₁.num = 0 := by omega
        have hz2 : a₂.num = 0 := by
          rw [hz1, Int.zero_mul] at ha'
          rcases Int.mul_eq_zero.mp ha'.symm with h | h
          · exact h
          · omega
        simp [h1, h1n, hz2]
        rfl

def le : RatQ → RatQ → Prop :=
  Quotient.lift₂ (fun a b => a.num * (b.den : Int) ≤ b.num * (a.den : Int)) fun a₁ b₁ a₂ b₂ ha hb => by
    apply propext
    have ha' : a₁.num * a₂.den = a₂.num * a₁.den := ha
    have hb' : b₁.num * b₂.den = b₂.num * b₁.den := hb
    have hd1 : (0 : Int) < a₁.den * b₁.den := Int.mul_pos ((by have := a₁.hden; omega)) ((by have := b₁.hden; omega))
    have hd2 : (0 : Int) < a₂.den * b₂.den := Int.mul_pos ((by have := a₂.hden; omega)) ((by have := b₂.hden; omega))
    constructor <;> intro h
    · have hm : (a₁.num * b₁.den) * (a₂.den * b₂.den) ≤ (b₁.num * a₁.den) * (a₂.den * b₂.den) :=
        Int.mul_le_mul_of_nonneg_right h (by omega)
      have e1 : (a₁.num * b₁.den) * (a₂.den * b₂.den) = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by
        calc _ = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by ac_rfl
          _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha']
          _ = _ := by ac_rfl
      have e2 : (b₁.num * a₁.den) * (a₂.den * b₂.den) = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by
        calc _ = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by ac_rfl
          _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb']
          _ = _ := by ac_rfl
      rw [e1, e2] at hm
      exact Classical.byContradiction fun hlt => by
        have : (b₂.num * a₂.den) * (a₁.den * b₁.den) < (a₂.num * b₂.den) * (a₁.den * b₁.den) :=
          Int.mul_lt_mul_of_pos_right (by omega) hd1
        omega
    · have hm : (a₂.num * b₂.den) * (a₁.den * b₁.den) ≤ (b₂.num * a₂.den) * (a₁.den * b₁.den) :=
        Int.mul_le_mul_of_nonneg_right h (by omega)
      have e1 : (a₂.num * b₂.den) * (a₁.den * b₁.den) = (a₁.num * b₁.den) * (a₂.den * b₂.den) := by
        calc _ = (a₂.num * a₁.den) * (b₂.den * b₁.den) := by ac_rfl
          _ = (a₁.num * a₂.den) * (b₂.den * b₁.den) := by rw [← ha']
          _ = _ := by ac_rfl
      have e2 : (b₂.num * a₂.den) * (a₁.den * b₁.den) = (b₁.num * a₁.den) * (a₂.den * b₂.den) := by
        calc _ = (b₂.num * b₁.den) * (a₂.den * a₁.den) := by ac_rfl
          _ = (b₁.num * b₂.den) * (a₂.den * a₁.den) := by rw [← hb']
          _ = _ := by ac_rfl
      rw [e1, e2] at hm
      exact Classical.byContradiction fun hlt => by
        have : (b₁.num * a₁.den) * (a₂.den * b₂.den) < (a₁.num * b₁.den) * (a₂.den * b₂.den) :=
          Int.mul_lt_mul_of_pos_right (by omega) hd2
        omega

def lt (a b : RatQ) : Prop := le a b ∧ a ≠ b

instance : Zero RatQ := ⟨ofNat 0⟩
instance : One RatQ := ⟨ofNat 1⟩
instance : Add RatQ := ⟨add⟩
instance : Neg RatQ := ⟨neg⟩
instance : Sub RatQ := ⟨fun a b => add a (neg b)⟩
instance : Mul RatQ := ⟨mul⟩
instance : Div RatQ := ⟨fun a b => mul a (inv b)⟩
instance : LE RatQ := ⟨le⟩
instance : LT RatQ := ⟨lt⟩

instance : DecidableEq RatQ := fun a b =>
  Quotient.recOnSubsingleton₂ a b fun x y =>
    if h : x.num * y.den = y.num * x.den then
      isTrue (Quotient.sound h)
    else
      isFalse (fun heq => h (Quotient.exact heq))

instance : DecidableRel (· ≤ · : RatQ → RatQ → Prop) := fun a b =>
  Quotient.recOnSubsingleton₂ a b fun x y =>
    if h : x.num * y.den ≤ y.num * x.den then isTrue h else isFalse h

instance : DecidableRel (· < · : RatQ → RatQ → Prop) := fun a b =>
  if h1 : a ≤ b then
    if h2 : a = b then isFalse (fun h => h.2 h2) else isTrue ⟨h1, h2⟩
  else isFalse (fun h => h1 h.1)

theorem add_comm (a b : RatQ) : a + b = b + a :=
  Quotient.ind₂ (fun x y => Quotient.sound (by
    change (x.num * y.den + y.num * x.den) * ((y.den * x.den : Nat) : Int) =
           (y.num * x.den + x.num * y.den) * ((x.den * y.den : Nat) : Int)
    rw [Int.add_comm (x.num * y.den), Nat.mul_comm y.den x.den])) a b

theorem add_assoc (a b c : RatQ) : (a + b) + c = a + (b + c) :=
  qind3 (P := fun (p q r : RatQ) => (p + q) + r = p + (q + r)) (fun x y z => Quotient.sound (by
    change ((x.num * y.den + y.num * x.den) * z.den + z.num * ((x.den * y.den : Nat) : Int)) *
           ((x.den * (y.den * z.den) : Nat) : Int) =
           (x.num * ((y.den * z.den : Nat) : Int) + (y.num * z.den + z.num * y.den) * x.den) *
           (((x.den * y.den) * z.den : Nat) : Int)
    rw [Nat.mul_assoc x.den y.den z.den]; congr 1
    simp only [Int.natCast_mul, Int.add_mul]
    have h1 : x.num * y.den * z.den = x.num * (y.den * z.den) := Int.mul_assoc _ _ _
    have h2 : y.num * x.den * z.den = y.num * z.den * x.den := Int.mul_right_comm _ _ _
    have h3 : z.num * (x.den * y.den) = z.num * y.den * x.den := by ac_rfl
    rw [h1, h2, h3, Int.add_assoc])) a b c

theorem zero_add (a : RatQ) : (0 : RatQ) + a = a := by
  refine Quotient.ind (motive := fun (q : RatQ) => (0 : RatQ) + q = q) (fun x => Quotient.sound ?_) a
  change ((0 : Int) * x.den + x.num * (1 : Nat)) * x.den = x.num * ((1 * x.den : Nat) : Int)
  simp

theorem add_zero (a : RatQ) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_left_neg (a : RatQ) : (-a) + a = 0 := by
  refine Quotient.ind (motive := fun (q : RatQ) => (-q) + q = 0) (fun x => Quotient.sound ?_) a
  change ((-x.num) * x.den + x.num * x.den) * (1 : Nat) = (0 : Int) * ((x.den * x.den : Nat) : Int)
  simp [Int.neg_mul]; omega

theorem add_right_neg (a : RatQ) : a + (-a) = 0 := by rw [add_comm, add_left_neg]

theorem neg_zero : -(0 : RatQ) = 0 := by
  calc -(0 : RatQ) = -(0 : RatQ) + 0 := (add_zero _).symm
    _ = 0 := add_left_neg 0

theorem mul_comm (a b : RatQ) : a * b = b * a :=
  Quotient.ind₂ (fun x y => Quotient.sound (by
    change (x.num * y.num) * ((y.den * x.den : Nat) : Int) =
           (y.num * x.num) * ((x.den * y.den : Nat) : Int)
    rw [Int.mul_comm x.num y.num, Nat.mul_comm y.den x.den])) a b

theorem mul_assoc (a b c : RatQ) : (a * b) * c = a * (b * c) :=
  qind3 (P := fun (p q r : RatQ) => (p * q) * r = p * (q * r)) (fun x y z => Quotient.sound (by
    change ((x.num * y.num) * z.num) * ((x.den * (y.den * z.den) : Nat) : Int) =
           (x.num * (y.num * z.num)) * (((x.den * y.den) * z.den : Nat) : Int)
    rw [Int.mul_assoc x.num, Nat.mul_assoc x.den])) a b c

theorem one_mul (a : RatQ) : (1 : RatQ) * a = a := by
  refine Quotient.ind (motive := fun (q : RatQ) => (1 : RatQ) * q = q) (fun x => Quotient.sound ?_) a
  change ((1 : Int) * x.num) * x.den = x.num * ((1 * x.den : Nat) : Int)
  simp

theorem mul_one (a : RatQ) : a * 1 = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : RatQ) : (0 : RatQ) * a = 0 := by
  refine Quotient.ind (motive := fun (q : RatQ) => (0 : RatQ) * q = 0) (fun x => Quotient.sound ?_) a
  change ((0 : Int) * x.num) * (1 : Nat) = (0 : Int) * ((1 * x.den : Nat) : Int)
  simp

theorem mul_zero (a : RatQ) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (a b c : RatQ) : a * (b + c) = a * b + a * c :=
  qind3 (P := fun (p q r : RatQ) => p * (q + r) = p * q + p * r) (fun x y z => Quotient.sound (by
    change (x.num * (y.num * z.den + z.num * y.den)) * (((x.den * y.den) * (x.den * z.den) : Nat) : Int) =
           ((x.num * y.num) * ((x.den * z.den : Nat) : Int) + (x.num * z.num) * ((x.den * y.den : Nat) : Int)) *
           ((x.den * (y.den * z.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
    congr 1 <;> ac_rfl)) a b c

theorem right_distrib (a b c : RatQ) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_inv_cancel {a : RatQ} (ha : a ≠ 0) : a * inv a = 1 := by
  revert ha
  refine Quotient.ind (motive := fun (q : RatQ) => q ≠ 0 → q * inv q = 1) (fun x ha => ?_) a
  have hnz : x.num ≠ 0 := by
    intro h0
    apply ha; apply Quotient.sound
    change x.num * (1 : Nat) = (0 : Int) * x.den; simp [h0]
  apply Quotient.sound
  change (x.num * (invRep x).num) * (1 : Nat) = (1 : Int) * ((x.den * (invRep x).den : Nat) : Int)
  unfold invRep
  by_cases hp : 0 < x.num
  · simp only [hp, ↓reduceDIte, Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul]
    have e : (x.num.toNat : Int) = x.num := Int.toNat_of_nonneg (by omega)
    rw [e, Int.mul_comm]
  · have hn : x.num < 0 := by omega
    simp only [hp, hn, ↓reduceDIte, Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul]
    have e : ((-x.num).toNat : Int) = -x.num := Int.toNat_of_nonneg (by omega)
    rw [e, Int.mul_neg, Int.mul_neg, Int.mul_comm]

theorem inv_mul_cancel {a : RatQ} (ha : a ≠ 0) : inv a * a = 1 := by
  rw [mul_comm]; exact mul_inv_cancel ha

theorem zero_lt_one : (0 : RatQ) < 1 :=
  ⟨by change (0 : Int) * (1 : Nat) ≤ (1 : Int) * (1 : Nat); omega,
   fun h => by have := Quotient.exact h; change (0 : Int) * (1 : Nat) = (1 : Int) * (1 : Nat) at this; omega⟩

theorem le_refl (a : RatQ) : a ≤ a := by
  refine Quotient.ind (motive := fun (q : RatQ) => q ≤ q) (fun _ => Int.le_refl _) a

theorem le_trans {a b c : RatQ} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  revert h1 h2
  refine qind3 (P := fun (p q r : RatQ) => p ≤ q → q ≤ r → p ≤ r) (fun x y z h1 h2 => ?_) a b c
  change x.num * y.den ≤ y.num * x.den at h1
  change y.num * z.den ≤ z.num * y.den at h2
  change x.num * z.den ≤ z.num * x.den
  have hy : (0 : Int) < y.den := (by have := y.hden; omega)
  have hx : (0 : Int) ≤ x.den := Int.natCast_nonneg x.den
  have hz : (0 : Int) ≤ z.den := Int.natCast_nonneg z.den
  have m1 : (x.num * y.den) * z.den ≤ (y.num * x.den) * z.den := Int.mul_le_mul_of_nonneg_right h1 hz
  have m2 : (y.num * z.den) * x.den ≤ (z.num * y.den) * x.den := Int.mul_le_mul_of_nonneg_right h2 hx
  have m3 : (x.num * z.den) * y.den ≤ (z.num * x.den) * y.den := by
    calc (x.num * z.den) * y.den = (x.num * y.den) * z.den := Int.mul_right_comm _ _ _
      _ ≤ (y.num * x.den) * z.den := m1
      _ = (y.num * z.den) * x.den := Int.mul_right_comm _ _ _
      _ ≤ (z.num * y.den) * x.den := m2
      _ = (z.num * x.den) * y.den := Int.mul_right_comm _ _ _
  exact Classical.byContradiction fun hlt => by
    have : (z.num * x.den) * y.den < (x.num * z.den) * y.den := Int.mul_lt_mul_of_pos_right (by omega) hy
    omega

theorem le_antisymm {a b : RatQ} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  revert h1 h2
  refine Quotient.ind₂ (motive := fun (p q : RatQ) => p ≤ q → q ≤ p → p = q) (fun x y h1 h2 => Quotient.sound ?_) a b
  change x.num * y.den ≤ y.num * x.den at h1
  change y.num * x.den ≤ x.num * y.den at h2
  change x.num * y.den = y.num * x.den
  omega

theorem le_total (a b : RatQ) : a ≤ b ∨ b ≤ a :=
  Quotient.ind₂ (fun x y => by
    change x.num * y.den ≤ y.num * x.den ∨ y.num * x.den ≤ x.num * y.den; omega) a b

theorem add_le_add_left {a b : RatQ} (h : a ≤ b) (c : RatQ) : c + a ≤ c + b := by
  revert h
  refine qind3 (P := fun (p q r : RatQ) => p ≤ q → r + p ≤ r + q) (fun x y z h => ?_) a b c
  change x.num * y.den ≤ y.num * x.den at h
  change (z.num * x.den + x.num * z.den) * ((z.den * y.den : Nat) : Int) ≤
         (z.num * y.den + y.num * z.den) * ((z.den * x.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.add_mul]
  have e1 : z.num * x.den * (z.den * y.den) = z.num * y.den * (z.den * x.den) := by ac_rfl
  have hzd : (0 : Int) ≤ (z.den : Int) * z.den := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have h2 : (x.num * y.den) * (z.den * z.den) ≤ (y.num * x.den) * (z.den * z.den) :=
    Int.mul_le_mul_of_nonneg_right h hzd
  have e2 : x.num * z.den * (z.den * y.den) = (x.num * y.den) * (z.den * z.den) := by ac_rfl
  have e3 : y.num * z.den * (z.den * x.den) = (y.num * x.den) * (z.den * z.den) := by ac_rfl
  rw [e1, e2, e3]; exact Int.add_le_add_left h2 _

theorem mul_nonneg {a b : RatQ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  revert ha hb
  refine Quotient.ind₂ (motive := fun (p q : RatQ) => 0 ≤ p → 0 ≤ q → 0 ≤ p * q) (fun x y ha hb => ?_) a b
  change (0 : Int) * x.den ≤ x.num * (1 : Nat) at ha
  change (0 : Int) * y.den ≤ y.num * (1 : Nat) at hb
  change (0 : Int) * ((x.den * y.den : Nat) : Int) ≤ (x.num * y.num) * (1 : Nat)
  simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at ha hb ⊢
  exact Int.mul_nonneg ha hb

theorem neg_le_neg {a b : RatQ} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_left h (-a + -b)
  have e1 : (-a + -b) + a = -b := by rw [add_comm (-a), add_assoc, add_left_neg, add_zero]
  have e2 : (-a + -b) + b = -a := by rw [add_assoc, add_left_neg, add_zero]
  rwa [e1, e2] at h1

theorem sub_nonneg {a b : RatQ} : 0 ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    have h1 := add_le_add_left h a
    rw [add_zero] at h1
    have e : a + (b - a) = b := by
      change a + (b + -a) = b; rw [add_comm b, ← add_assoc, add_right_neg, zero_add]
    rwa [e] at h1
  · intro h
    have h1 := add_le_add_left h (-a)
    rw [add_left_neg] at h1
    have e : -a + b = b - a := add_comm _ _
    rwa [e] at h1

theorem mul_le_mul_of_nonneg_left {a b c : RatQ} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h1 : 0 ≤ c * (b - a) := mul_nonneg hc (sub_nonneg.mpr h)
  have h2 : c * (b - a) = c * b - c * a := by
    change c * (b + -a) = c * b + -(c * a)
    rw [left_distrib]
    have hneg : c * (-a) = -(c * a) := by
      have hz : c * a + c * (-a) = 0 := by rw [← left_distrib, add_right_neg, mul_zero]
      calc c * (-a) = 0 + c * (-a) := (zero_add _).symm
        _ = (-(c * a) + c * a) + c * (-a) := by rw [add_left_neg]
        _ = -(c * a) + (c * a + c * (-a)) := add_assoc _ _ _
        _ = -(c * a) := by rw [hz, add_zero]
    rw [hneg]
  rw [h2] at h1; exact sub_nonneg.mp h1

theorem mul_le_mul_of_nonneg_right {a b c : RatQ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem mul_pos {a b : RatQ} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨mul_nonneg ha.1 hb.1, fun h => ?_⟩
  have h1 : a * b = 0 := h.symm
  have h2 : b = 0 := by
    calc b = 1 * b := (one_mul b).symm
      _ = (inv a * a) * b := by rw [inv_mul_cancel (Ne.symm ha.2)]
      _ = inv a * (a * b) := mul_assoc _ _ _
      _ = 0 := by rw [h1, mul_zero]
  exact hb.2 h2.symm

theorem inv_pos {a : RatQ} (ha : 0 < a) : 0 < inv a := by
  rcases le_total 0 (inv a) with hle | hge
  · refine ⟨hle, fun h => ?_⟩
    have := mul_inv_cancel (Ne.symm ha.2)
    rw [← h, mul_zero] at this
    exact zero_lt_one.2 this
  · have hmul : a * inv a ≤ a * 0 := mul_le_mul_of_nonneg_left hge ha.1
    rw [mul_inv_cancel (Ne.symm ha.2), mul_zero] at hmul
    exact absurd (le_antisymm zero_lt_one.1 hmul) zero_lt_one.2

theorem lt_of_le_of_lt {a b c : RatQ} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨le_trans h1 h2.1, fun heq => h2.2 (le_antisymm h2.1 (heq ▸ h1))⟩

theorem lt_of_lt_of_le {a b c : RatQ} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨le_trans h1.1 h2, fun heq => h1.2 (le_antisymm h1.1 (heq.symm ▸ h2))⟩

theorem add_le_add {a b c d : RatQ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have m1 : a + c ≤ a + d := add_le_add_left h2 a
  have m2 : a + d ≤ b + d := by rw [add_comm a d, add_comm b d]; exact add_le_add_left h1 d
  exact le_trans m1 m2

theorem add_lt_add_of_le_of_lt {a b c d : RatQ} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d := by
  refine ⟨add_le_add h1 h2.1, fun heq => ?_⟩
  have m1 : a + d ≤ b + d := by rw [add_comm a d, add_comm b d]; exact add_le_add_left h1 d
  have m2 : a + d ≤ a + c := heq ▸ m1
  have m3 : d ≤ c := by
    have := add_le_add_left m2 (-a)
    rwa [← add_assoc, add_left_neg, zero_add, ← add_assoc, add_left_neg, zero_add] at this
  exact h2.2 (le_antisymm h2.1 m3)

theorem neg_neg (a : RatQ) : -(-a) = a := by
  calc -(-a) = -(-a) + 0 := (add_zero _).symm
    _ = -(-a) + (-a + a) := by rw [add_left_neg]
    _ = (-(-a) + -a) + a := (add_assoc _ _ _).symm
    _ = 0 + a := by rw [add_left_neg]
    _ = a := zero_add _

theorem mul_neg (a b : RatQ) : a * (-b) = -(a * b) := by
  have hz : a * b + a * (-b) = 0 := by rw [← left_distrib, add_right_neg, mul_zero]
  calc a * (-b) = 0 + a * (-b) := (zero_add _).symm
    _ = (-(a * b) + a * b) + a * (-b) := by rw [add_left_neg]
    _ = -(a * b) + (a * b + a * (-b)) := add_assoc _ _ _
    _ = -(a * b) := by rw [hz, add_zero]

theorem neg_mul (a b : RatQ) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_add (a b : RatQ) : -(a + b) = -a + -b := by
  have hz : (a + b) + (-a + -b) = 0 := by
    calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by rw [add_assoc, ← add_assoc b, add_comm b (-a), add_assoc (-a), ← add_assoc]
      _ = 0 := by rw [add_right_neg, add_right_neg, add_zero]
  calc -(a + b) = -(a + b) + 0 := (add_zero _).symm
    _ = -(a + b) + ((a + b) + (-a + -b)) := by rw [hz]
    _ = (-(a + b) + (a + b)) + (-a + -b) := (add_assoc _ _ _).symm
    _ = -a + -b := by rw [add_left_neg, zero_add]

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n :=
  Quotient.sound (by change ((m + n : Nat) : Int) * (1 * 1 : Nat) = ((m : Int) * 1 + (n : Int) * 1) * 1; omega)

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n :=
  Quotient.sound (by change ((m * n : Nat) : Int) * (1 * 1 : Nat) = ((m : Int) * (n : Int)) * 1; simp)

theorem ofNat_le {m n : Nat} : ofNat m ≤ ofNat n ↔ m ≤ n := by
  change (m : Int) * (1 : Nat) ≤ (n : Int) * (1 : Nat) ↔ m ≤ n; omega

theorem ofNat_eq {m n : Nat} : ofNat m = ofNat n ↔ m = n := by
  constructor
  · intro h; exact Nat.le_antisymm (ofNat_le.mp (h ▸ le_refl _)) (ofNat_le.mp (h ▸ le_refl _))
  · intro h; rw [h]

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : RatQ) < ofNat n :=
  ⟨ofNat_le.mpr (Nat.zero_le n), fun h => by have := ofNat_eq.mp h; omega⟩

theorem ofNat_nonneg (n : Nat) : (0 : RatQ) ≤ ofNat n := ofNat_le.mpr (Nat.zero_le n)

/-- Exact power `2^(-k)` in `RatQ`. -/
def invTwoPow (k : Nat) : RatQ := mk 1 (2 ^ k) (two_pow_pos k)

theorem invTwoPow_zero : invTwoPow 0 = 1 :=
  Quotient.sound (by change (1 : Int) * (1 : Nat) = (1 : Int) * (1 : Nat); rfl)

theorem invTwoPow_pos (k : Nat) : (0 : RatQ) < invTwoPow k :=
  ⟨by change (0 : Int) * (2 ^ k : Nat) ≤ (1 : Int) * (1 : Nat); omega,
   fun h => by have := Quotient.exact h; change (0 : Int) * (2 ^ k : Nat) = (1 : Int) * (1 : Nat) at this; omega⟩

theorem two_mul_invTwoPow_succ (k : Nat) : ofNat 2 * invTwoPow (k + 1) = invTwoPow k :=
  Quotient.sound (by
    change ((2 : Int) * 1) * (2 ^ k : Nat) = (1 : Int) * ((1 * 2 ^ (k + 1) : Nat) : Int)
    rw [Nat.pow_succ]; omega)

theorem ofNat_twoPow_mul_invTwoPow (k : Nat) : ofNat (2 ^ k) * invTwoPow k = 1 :=
  Quotient.sound (by
    change ((2 ^ k : Nat) : Int) * 1 * (1 : Nat) = (1 : Int) * ((1 * 2 ^ k : Nat) : Int)
    simp)

theorem ofNat_twoPow_mul_invTwoPow_of_le {k h : Nat} (hle : h ≤ k) :
    ofNat (2 ^ k) * invTwoPow h = ofNat (2 ^ (k - h)) :=
  Quotient.sound (by
    change ((2 ^ k : Nat) : Int) * 1 * (1 : Nat) = ((2 ^ (k - h) : Nat) : Int) * ((1 * 2 ^ h : Nat) : Int)
    simp only [Int.natCast_one, Int.mul_one, Nat.one_mul]
    have e : 2 ^ k = 2 ^ (k - h) * 2 ^ h := by rw [← Nat.pow_add, Nat.sub_add_cancel hle]
    rw [e, Int.natCast_mul])

theorem invTwoPow_anti {a b : Nat} (h : a ≤ b) : invTwoPow b ≤ invTwoPow a := by
  change (1 : Int) * (2 ^ a : Nat) ≤ (1 : Int) * (2 ^ b : Nat)
  have := Nat.pow_le_pow_right (by omega : 0 < 2) h; omega

def rmax (a b : RatQ) : RatQ := if a ≤ b then b else a
def rmin (a b : RatQ) : RatQ := if a ≤ b then a else b

theorem le_rmax_left (a b : RatQ) : a ≤ rmax a b := by
  unfold rmax; split
  · assumption
  · exact le_refl a

theorem le_rmax_right (a b : RatQ) : b ≤ rmax a b := by
  unfold rmax; split
  · exact le_refl b
  · next h => rcases le_total a b with h1 | h2; exact absurd h1 h; exact h2

theorem rmax_le {a b c : RatQ} (h1 : a ≤ c) (h2 : b ≤ c) : rmax a b ≤ c := by
  unfold rmax; split <;> assumption

theorem rmin_le_left (a b : RatQ) : rmin a b ≤ a := by
  unfold rmin; split
  · exact le_refl a
  · next h => rcases le_total a b with h1 | h2; exact absurd h1 h; exact h2

theorem rmin_le_right (a b : RatQ) : rmin a b ≤ b := by
  unfold rmin; split
  · assumption
  · exact le_refl b

theorem le_rmin {a b c : RatQ} (h1 : c ≤ a) (h2 : c ≤ b) : c ≤ rmin a b := by
  unfold rmin; split <;> assumption

/-- Sum of `RatQ`-valued function over a list. -/
def sumList {α : Type} (l : List α) (f : α → RatQ) : RatQ :=
  match l with
  | [] => 0
  | x :: xs => f x + sumList xs f

theorem sumList_nil {α : Type} (f : α → RatQ) : sumList [] f = 0 := rfl
theorem sumList_cons {α : Type} (a : α) (l : List α) (f : α → RatQ) :
    sumList (a :: l) f = f a + sumList l f := rfl

theorem sumList_congr {α : Type} {l : List α} {f g : α → RatQ} (h : ∀ x ∈ l, f x = g x) :
    sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [sumList_cons, sumList_cons, h a (List.Mem.head t), ih (fun x hx => h x (List.Mem.tail a hx))]

theorem sumList_zero {α : Type} (l : List α) : sumList l (fun _ => (0 : RatQ)) = 0 := by
  induction l with
  | nil => rfl
  | cons _ t ih => rw [sumList_cons, zero_add, ih]

theorem sumList_add {α : Type} (l : List α) (f g : α → RatQ) :
    sumList l (fun x => f x + g x) = sumList l f + sumList l g := by
  induction l with
  | nil => rw [sumList_nil, sumList_nil, sumList_nil, add_zero]
  | cons a t ih =>
    rw [sumList_cons, sumList_cons, sumList_cons, ih]
    rw [add_assoc (f a), ← add_assoc (g a), add_comm (g a), add_assoc (sumList t f), ← add_assoc (f a)]

theorem sumList_mul_left {α : Type} (l : List α) (c : RatQ) (f : α → RatQ) :
    sumList l (fun x => c * f x) = c * sumList l f := by
  induction l with
  | nil => rw [sumList_nil, sumList_nil, mul_zero]
  | cons a t ih => rw [sumList_cons, sumList_cons, left_distrib, ih]

theorem sumList_le {α : Type} {l : List α} {f g : α → RatQ} (h : ∀ x ∈ l, f x ≤ g x) :
    sumList l f ≤ sumList l g := by
  induction l with
  | nil => exact le_refl 0
  | cons a t ih =>
    rw [sumList_cons, sumList_cons]
    exact add_le_add (h a (List.Mem.head t)) (ih (fun x hx => h x (List.Mem.tail a hx)))

theorem sumList_nonneg {α : Type} {l : List α} {f : α → RatQ} (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ sumList l f := by
  rw [← sumList_zero l]; exact sumList_le h

theorem sumList_append {α : Type} (l1 l2 : List α) (f : α → RatQ) :
    sumList (l1 ++ l2) f = sumList l1 f + sumList l2 f := by
  induction l1 with
  | nil => simp [sumList_nil, zero_add]
  | cons a t ih => rw [List.cons_append, sumList_cons, sumList_cons, ih, add_assoc]

theorem sumList_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → RatQ) :
    sumList l1 (fun a => sumList l2 (fun b => f a b)) =
    sumList l2 (fun b => sumList l1 (fun a => f a b)) := by
  induction l1 with
  | nil => rw [sumList_nil]; symm; exact sumList_zero l2
  | cons a t ih =>
    rw [sumList_cons, ih, ← sumList_add]
    exact sumList_congr (fun _ _ => rfl)

theorem sumList_single {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup) {a : α} (ha : a ∈ l) (v : RatQ) :
    sumList l (fun x => if x = a then v else 0) = v := by
  induction l with
  | nil => cases ha
  | cons x t ih =>
    rw [List.nodup_cons] at hnd; rw [sumList_cons]
    rcases List.mem_cons.mp ha with rfl | ht
    · simp only [↓reduceIte]
      have hz : sumList t (fun z => if z = a then v else 0) = 0 := by
        rw [sumList_congr (g := fun _ => 0) (fun z hz => by
          have : z ≠ a := fun h => hnd.1 (h ▸ hz); simp [this]), sumList_zero]
      rw [hz, add_zero]
    · have hne : x ≠ a := fun h => hnd.1 (h ▸ ht)
      simp only [hne, ↓reduceIte, zero_add]
      exact ih hnd.2 ht

theorem sumList_ofNat {α : Type} (l : List α) (f : α → Nat) :
    sumList l (fun x => ofNat (f x)) = ofNat (BipartiteBalance.total l f) := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [sumList_cons, total_cons, ih, ofNat_add]

theorem sumList_filter_split {α : Type} (l : List α) (p : α → Bool) (f : α → RatQ) :
    sumList l f = sumList l (fun x => if p x then f x else 0) + sumList l (fun x => if !p x then f x else 0) := by
  rw [← sumList_add]
  apply sumList_congr; intro x _
  cases p x <;> simp [add_zero, zero_add]

end RatQ

/-- Abstract ordered field typeclass (satisfied by `RatQ`, `ℝ`, and any ordered field). -/
class OrderedField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  le : K → K → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ {a}, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one
  zero_le_one : le zero one
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ {a b}, le a b → ∀ c, le (add c a) (add c b)
  mul_nonneg : ∀ {a b}, le zero a → le zero b → le zero (mul a b)

instance : OrderedField RatQ where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (-·)
  mul := (· * ·)
  inv := RatQ.inv
  le := (· ≤ ·)
  add_comm := RatQ.add_comm
  add_assoc := RatQ.add_assoc
  zero_add := RatQ.zero_add
  add_left_neg := RatQ.add_left_neg
  mul_comm := RatQ.mul_comm
  mul_assoc := RatQ.mul_assoc
  one_mul := RatQ.one_mul
  left_distrib := RatQ.left_distrib
  mul_inv_cancel := RatQ.mul_inv_cancel
  zero_ne_one := RatQ.zero_lt_one.2
  zero_le_one := RatQ.zero_lt_one.1
  le_refl := RatQ.le_refl
  le_trans := RatQ.le_trans
  le_antisymm := RatQ.le_antisymm
  le_total := RatQ.le_total
  add_le_add_left := RatQ.add_le_add_left
  mul_nonneg := RatQ.mul_nonneg

namespace OrderedField

variable {K : Type} [OrderedField K]

def lt (a b : K) : Prop := le a b ∧ a ≠ b
def sub (a b : K) : K := add a (neg b)

theorem add_zero (a : K) : add a zero = a := by rw [add_comm, zero_add]
theorem add_right_neg (a : K) : add a (neg a) = zero := by rw [add_comm, add_left_neg]
theorem mul_one (a : K) : mul a one = a := by rw [mul_comm, one_mul]
theorem right_distrib (a b c : K) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
theorem mul_zero (a : K) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = mul a zero := by
    rw [← left_distrib, zero_add]
  have h2 := congrArg (add (neg (mul a zero))) h
  rw [← add_assoc, add_left_neg, zero_add] at h2
  exact h2
theorem zero_mul (a : K) : mul zero a = zero := by rw [mul_comm]; exact mul_zero a
theorem mul_neg (a b : K) : mul a (neg b) = neg (mul a b) := by
  have hz : add (mul a b) (mul a (neg b)) = zero := by rw [← left_distrib, add_right_neg, mul_zero]
  calc mul a (neg b) = add zero (mul a (neg b)) := (zero_add _).symm
    _ = add (add (neg (mul a b)) (mul a b)) (mul a (neg b)) := by rw [add_left_neg]
    _ = add (neg (mul a b)) (add (mul a b) (mul a (neg b))) := add_assoc _ _ _
    _ = neg (mul a b) := by rw [hz, add_zero]
theorem neg_mul (a b : K) : mul (neg a) b = neg (mul a b) := by rw [mul_comm, mul_neg, mul_comm]
theorem add_le_add {a b c d : K} (h1 : le a b) (h2 : le c d) : le (add a c) (add b d) := by
  have m1 := add_le_add_left h2 a
  have m2 : le (add a d) (add b d) := by rw [add_comm a d, add_comm b d]; exact add_le_add_left h1 d
  exact le_trans m1 m2
theorem sub_nonneg {a b : K} : le zero (sub b a) ↔ le a b := by
  constructor
  · intro h
    have h1 := add_le_add_left h a
    rw [add_zero] at h1
    have e : add a (sub b a) = b := by
      unfold sub; rw [add_comm b, ← add_assoc, add_right_neg, zero_add]
    rwa [e] at h1
  · intro h
    have h1 := add_le_add_left h (neg a)
    rw [add_left_neg] at h1
    have e : add (neg a) b = sub b a := add_comm _ _
    rwa [e] at h1
theorem mul_le_mul_of_nonneg_left {a b c : K} (h : le a b) (hc : le zero c) : le (mul c a) (mul c b) := by
  have h1 := mul_nonneg hc (sub_nonneg.mpr h)
  have h2 : mul c (sub b a) = sub (mul c b) (mul c a) := by
    unfold sub; rw [left_distrib, mul_neg]
  rw [h2] at h1; exact sub_nonneg.mp h1

def ofNatK : Nat → K
  | 0 => zero
  | n + 1 => add (ofNatK n) one

def ofIntK : Int → K
  | Int.ofNat n => ofNatK n
  | Int.negSucc n => neg (ofNatK (n + 1))

theorem ofNatK_add (m n : Nat) : ofNatK (K := K) (m + n) = add (ofNatK m) (ofNatK n) := by
  induction n with
  | zero => rw [Nat.add_zero]; change ofNatK m = add (ofNatK m) zero; exact (add_zero _).symm
  | succ k ih => rw [Nat.add_succ]; change add (ofNatK (m + k)) one = add (ofNatK m) (add (ofNatK k) one); rw [ih, add_assoc]

theorem ofNatK_mul (m n : Nat) : ofNatK (K := K) (m * n) = mul (ofNatK m) (ofNatK n) := by
  induction n with
  | zero => rw [Nat.mul_zero]; change zero = mul (ofNatK m) zero; exact (mul_zero _).symm
  | succ k ih => rw [Nat.mul_succ, ofNatK_add, ih]; change add (mul (ofNatK m) (ofNatK k)) (ofNatK m) = mul (ofNatK m) (add (ofNatK k) one); rw [left_distrib, mul_one]

theorem ofNatK_nonneg (n : Nat) : le (zero : K) (ofNatK n) := by
  induction n with
  | zero => exact le_refl zero
  | succ k ih =>
    unfold ofNatK
    have := add_le_add ih zero_le_one
    rwa [zero_add] at this

theorem ofNatK_pos {n : Nat} (hn : 0 < n) : lt (zero : K) (ofNatK n) := by
  cases n with
  | zero => omega
  | succ k =>
    refine ⟨ofNatK_nonneg (k + 1), fun h => ?_⟩
    have h1 : le (one : K) (ofNatK (k + 1)) := by
      unfold ofNatK
      have := add_le_add (ofNatK_nonneg (K := K) k) (le_refl (one : K))
      rwa [zero_add] at this
    rw [← h] at h1
    exact zero_ne_one (le_antisymm zero_le_one h1)

theorem ofIntK_add (a b : Int) : ofIntK (K := K) (a + b) = add (ofIntK a) (ofIntK b) := by
  have hneg_add : ∀ x y : K, neg (add x y) = add (neg x) (neg y) := fun x y => by
    have hz : add (add x y) (add (neg x) (neg y)) = zero := by
      calc add (add x y) (add (neg x) (neg y))
          = add (add x (neg x)) (add y (neg y)) := by
            rw [add_assoc, ← add_assoc y, add_comm y (neg x), add_assoc (neg x), ← add_assoc]
        _ = zero := by rw [add_right_neg, add_right_neg, add_zero]
    calc neg (add x y) = add (neg (add x y)) zero := (add_zero _).symm
      _ = add (neg (add x y)) (add (add x y) (add (neg x) (neg y))) := by rw [hz]
      _ = add (add (neg (add x y)) (add x y)) (add (neg x) (neg y)) := (add_assoc _ _ _).symm
      _ = add (neg x) (neg y) := by rw [add_left_neg, zero_add]
  have hsub_nat : ∀ m n : Nat, ofIntK (K := K) ((m : Int) - (n : Int)) = add (ofNatK m) (neg (ofNatK n)) := by
    intro m n
    by_cases h : n ≤ m
    · have e : (m : Int) - (n : Int) = ((m - n : Nat) : Int) := by omega
      rw [e]; change ofNatK (m - n) = add (ofNatK m) (neg (ofNatK n))
      have hm : m = (m - n) + n := (Nat.sub_add_cancel h).symm
      calc ofNatK (m - n) = add (ofNatK (m - n)) zero := (add_zero _).symm
        _ = add (ofNatK (m - n)) (add (ofNatK n) (neg (ofNatK n))) := by rw [add_right_neg]
        _ = add (add (ofNatK (m - n)) (ofNatK n)) (neg (ofNatK n)) := (add_assoc _ _ _).symm
        _ = add (ofNatK m) (neg (ofNatK n)) := by rw [← ofNatK_add, ← hm]
    · have e : (m : Int) - (n : Int) = Int.negSucc (n - m - 1) := by omega
      rw [e]; unfold ofIntK
      have hn : n = (n - m - 1 + 1) + m := by omega
      have hne : ofNatK (K := K) n = add (ofNatK (n - m - 1 + 1)) (ofNatK m) := by rw [← ofNatK_add, ← hn]
      rw [hne, hneg_add, add_comm (neg (ofNatK (n - m - 1 + 1))), ← add_assoc, add_right_neg, zero_add]
  have hneg_ofInt : ∀ z : Int, ofIntK (K := K) (-z) = neg (ofIntK z) := by
    intro z; cases z with
    | ofNat n =>
      cases n with
      | zero =>
        change (zero : K) = neg zero
        calc zero = add (neg zero) zero := (add_left_neg zero).symm
          _ = neg zero := add_zero _
      | succ k => rfl
    | negSucc k =>
      change ofNatK (k + 1) = neg (neg (ofNatK (k + 1)))
      calc ofNatK (k + 1) = add (ofNatK (k + 1)) zero := (add_zero _).symm
        _ = add (ofNatK (k + 1)) (add (neg (ofNatK (k + 1))) (neg (neg (ofNatK (k + 1))))) := by rw [add_right_neg]
        _ = add (add (ofNatK (k + 1)) (neg (ofNatK (k + 1)))) (neg (neg (ofNatK (k + 1)))) := (add_assoc _ _ _).symm
        _ = neg (neg (ofNatK (k + 1))) := by rw [add_right_neg, zero_add]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNatK_add m n
    | negSucc n =>
      have e : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        change (m : Int) + Int.negSucc n = _; rw [Int.negSucc_eq]; omega
      rw [e]; exact hsub_nat m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      have e : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        change Int.negSucc m + (n : Int) = _; rw [Int.negSucc_eq]; omega
      rw [e, hsub_nat n (m + 1), add_comm]; rfl
    | negSucc n =>
      have e : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [e]; change neg (ofNatK (m + n + 1 + 1)) = add (neg (ofNatK (m + 1))) (neg (ofNatK (n + 1)))
      have e2 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [e2, ofNatK_add, hneg_add]

theorem ofIntK_mul (a b : Int) : ofIntK (K := K) (a * b) = mul (ofIntK a) (ofIntK b) := by
  have hneg_neg : ∀ x : K, neg (neg x) = x := fun x => by
    calc neg (neg x) = add (neg (neg x)) zero := (add_zero _).symm
      _ = add (neg (neg x)) (add (neg x) x) := by rw [add_left_neg]
      _ = add (add (neg (neg x)) (neg x)) x := (add_assoc _ _ _).symm
      _ = x := by rw [add_left_neg, zero_add]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNatK_mul m n
    | negSucc n =>
      have e : Int.ofNat m * Int.negSucc n = -(((m * (n + 1) : Nat) : Int)) := by rw [Int.negSucc_eq, Int.mul_neg]; simp
      rw [e]
      have h0 : ∀ k : Nat, ofIntK (K := K) (-((k : Nat) : Int)) = neg (ofNatK k) := by
        intro k; cases k with
        | zero =>
          change (zero : K) = neg zero
          calc zero = add (neg zero) zero := (add_left_neg zero).symm
            _ = neg zero := add_zero _
        | succ r => rfl
      rw [h0, ofNatK_mul, ← mul_neg]; rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have e : Int.negSucc m * Int.ofNat n = -((((m + 1) * n : Nat) : Int)) := by rw [Int.negSucc_eq, Int.neg_mul]; simp
      rw [e]
      have h0 : ∀ k : Nat, ofIntK (K := K) (-((k : Nat) : Int)) = neg (ofNatK k) := by
        intro k; cases k with
        | zero =>
          change (zero : K) = neg zero
          calc zero = add (neg zero) zero := (add_left_neg zero).symm
            _ = neg zero := add_zero _
        | succ r => rfl
      rw [h0, ofNatK_mul, ← neg_mul]; rfl
    | negSucc n =>
      have e : Int.negSucc m * Int.negSucc n = (((m + 1) * (n + 1) : Nat) : Int) := by
        change Int.negSucc m * Int.negSucc n = _
        have : Int.negSucc m = -((m + 1 : Nat) : Int) := by omega
        have : Int.negSucc n = -((n + 1 : Nat) : Int) := by omega
        rw [‹Int.negSucc m = _›, ‹Int.negSucc n = _›, Int.neg_mul_neg]; simp
      rw [e]; change ofNatK ((m + 1) * (n + 1)) = mul (neg (ofNatK (m + 1))) (neg (ofNatK (n + 1)))
      rw [ofNatK_mul, neg_mul, mul_neg, hneg_neg]

theorem ofIntK_le {a b : Int} (h : a ≤ b) : le (ofIntK (K := K) a) (ofIntK b) := by
  have hd : ∃ d : Nat, b = a + d := ⟨(b - a).toNat, by omega⟩
  rcases hd with ⟨d, rfl⟩
  rw [ofIntK_add]
  have h0 := add_le_add_left (ofNatK_nonneg (K := K) d) (ofIntK a)
  rwa [add_zero] at h0

/-- Canonical order-preserving field homomorphism `RatQ → K` for any `OrderedField K`. -/
def ofRat : RatQ → K :=
  Quotient.lift (fun a => mul (ofIntK a.num) (inv (ofNatK a.den))) fun a b hab => by
    have hda : ofNatK (K := K) a.den ≠ zero := Ne.symm (ofNatK_pos a.hden).2
    have hdb : ofNatK (K := K) b.den ≠ zero := Ne.symm (ofNatK_pos b.hden).2
    have heq : mul (ofIntK (K := K) a.num) (ofNatK b.den) = mul (ofIntK b.num) (ofNatK a.den) := by
      have := congrArg (ofIntK (K := K)) hab
      rwa [ofIntK_mul, ofIntK_mul] at this
    calc mul (ofIntK a.num) (inv (ofNatK a.den))
        = mul (mul (ofIntK a.num) (inv (ofNatK a.den))) one := (mul_one _).symm
      _ = mul (mul (ofIntK a.num) (inv (ofNatK a.den))) (mul (ofNatK b.den) (inv (ofNatK b.den))) := by
          rw [mul_inv_cancel hdb]
      _ = mul (mul (mul (ofIntK a.num) (ofNatK b.den)) (inv (ofNatK a.den))) (inv (ofNatK b.den)) := by
          rw [mul_assoc, mul_comm (inv (ofNatK a.den)), mul_assoc, mul_comm (inv (ofNatK b.den)), ← mul_assoc, ← mul_assoc]
      _ = mul (mul (mul (ofIntK b.num) (ofNatK a.den)) (inv (ofNatK a.den))) (inv (ofNatK b.den)) := by rw [heq]
      _ = mul (ofIntK b.num) (inv (ofNatK b.den)) := by
          rw [mul_assoc (ofIntK b.num), mul_inv_cancel hda, mul_one]

theorem ofRat_zero : ofRat (K := K) 0 = zero := by
  change mul (ofIntK 0) (inv (ofNatK 1)) = zero; exact zero_mul _

theorem ofRat_one : ofRat (K := K) 1 = one := by
  change mul (ofNatK 1) (inv (ofNatK 1)) = one
  exact mul_inv_cancel (Ne.symm (ofNatK_pos Nat.zero_lt_one).2)

theorem ofRat_ofNat (n : Nat) : ofRat (K := K) (RatQ.ofNat n) = ofNatK n := by
  change mul (ofNatK n) (inv (ofNatK 1)) = ofNatK n
  have h1 : ofNatK (K := K) 1 = one := by unfold ofNatK; exact zero_add one
  rw [h1]
  have hinv : inv (one : K) = one := by
    calc inv (one : K) = mul one (inv one) := (one_mul _).symm
      _ = one := mul_inv_cancel (Ne.symm zero_ne_one)
  rw [hinv, mul_one]

theorem ofRat_add (a b : RatQ) : ofRat (K := K) (a + b) = add (ofRat a) (ofRat b) := by
  refine Quotient.ind₂ (fun x y => ?_) a b
  change mul (ofIntK (x.num * y.den + y.num * x.den)) (inv (ofNatK (x.den * y.den))) =
         add (mul (ofIntK x.num) (inv (ofNatK x.den))) (mul (ofIntK y.num) (inv (ofNatK y.den)))
  have hdx : ofNatK (K := K) x.den ≠ zero := Ne.symm (ofNatK_pos x.hden).2
  have hdy : ofNatK (K := K) y.den ≠ zero := Ne.symm (ofNatK_pos y.hden).2
  have hinv_mul : inv (ofNatK (K := K) (x.den * y.den)) = mul (inv (ofNatK x.den)) (inv (ofNatK y.den)) := by
    have hprod : mul (ofNatK (K := K) (x.den * y.den)) (mul (inv (ofNatK x.den)) (inv (ofNatK y.den))) = one := by
      rw [ofNatK_mul, mul_assoc, ← mul_assoc (ofNatK y.den), mul_comm (ofNatK y.den), mul_assoc (inv (ofNatK x.den)),
          mul_inv_cancel hdy, mul_one, mul_inv_cancel hdx]
    have hnz : ofNatK (K := K) (x.den * y.den) ≠ zero := Ne.symm (ofNatK_pos (Nat.mul_pos x.hden y.hden)).2
    calc inv (ofNatK (x.den * y.den))
        = mul (inv (ofNatK (x.den * y.den))) one := (mul_one _).symm
      _ = mul (inv (ofNatK (x.den * y.den))) (mul (ofNatK (x.den * y.den)) (mul (inv (ofNatK x.den)) (inv (ofNatK y.den)))) := by
          rw [hprod]
      _ = mul (inv (ofNatK x.den)) (inv (ofNatK y.den)) := by
          rw [← mul_assoc, mul_comm (inv _), mul_inv_cancel hnz, one_mul]
  rw [ofIntK_add, ofIntK_mul, ofIntK_mul, hinv_mul, right_distrib]
  congr 1
  · calc mul (mul (ofIntK x.num) (ofNatK y.den)) (mul (inv (ofNatK x.den)) (inv (ofNatK y.den)))
        = mul (mul (ofIntK x.num) (inv (ofNatK x.den))) (mul (ofNatK y.den) (inv (ofNatK y.den))) := by
          rw [mul_assoc, ← mul_assoc (ofNatK y.den), mul_comm (ofNatK y.den), mul_assoc (inv (ofNatK x.den)), ← mul_assoc]
      _ = mul (ofIntK x.num) (inv (ofNatK x.den)) := by rw [mul_inv_cancel hdy, mul_one]
  · calc mul (mul (ofIntK y.num) (ofNatK x.den)) (mul (inv (ofNatK x.den)) (inv (ofNatK y.den)))
        = mul (ofIntK y.num) (mul (mul (ofNatK x.den) (inv (ofNatK x.den))) (inv (ofNatK y.den))) := by
          rw [mul_assoc, ← mul_assoc (ofNatK x.den)]
      _ = mul (ofIntK y.num) (inv (ofNatK y.den)) := by rw [mul_inv_cancel hdx, one_mul]

theorem ofRat_mul (a b : RatQ) : ofRat (K := K) (a * b) = mul (ofRat a) (ofRat b) := by
  refine Quotient.ind₂ (fun x y => ?_) a b
  change mul (ofIntK (x.num * y.num)) (inv (ofNatK (x.den * y.den))) =
         mul (mul (ofIntK x.num) (inv (ofNatK x.den))) (mul (ofIntK y.num) (inv (ofNatK y.den)))
  have hdx : ofNatK (K := K) x.den ≠ zero := Ne.symm (ofNatK_pos x.hden).2
  have hdy : ofNatK (K := K) y.den ≠ zero := Ne.symm (ofNatK_pos y.hden).2
  have hinv_mul : inv (ofNatK (K := K) (x.den * y.den)) = mul (inv (ofNatK x.den)) (inv (ofNatK y.den)) := by
    have hprod : mul (ofNatK (K := K) (x.den * y.den)) (mul (inv (ofNatK x.den)) (inv (ofNatK y.den))) = one := by
      rw [ofNatK_mul, mul_assoc, ← mul_assoc (ofNatK y.den), mul_comm (ofNatK y.den), mul_assoc (inv (ofNatK x.den)),
          mul_inv_cancel hdy, mul_one, mul_inv_cancel hdx]
    have hnz : ofNatK (K := K) (x.den * y.den) ≠ zero := Ne.symm (ofNatK_pos (Nat.mul_pos x.hden y.hden)).2
    calc inv (ofNatK (x.den * y.den))
        = mul (inv (ofNatK (x.den * y.den))) one := (mul_one _).symm
      _ = mul (inv (ofNatK (x.den * y.den))) (mul (ofNatK (x.den * y.den)) (mul (inv (ofNatK x.den)) (inv (ofNatK y.den)))) := by
          rw [hprod]
      _ = mul (inv (ofNatK x.den)) (inv (ofNatK y.den)) := by
          rw [← mul_assoc, mul_comm (inv _), mul_inv_cancel hnz, one_mul]
  rw [ofIntK_mul, hinv_mul, mul_assoc, ← mul_assoc (ofIntK y.num), mul_comm (ofIntK y.num),
      mul_assoc (inv (ofNatK x.den)), ← mul_assoc]

theorem ofRat_le {a b : RatQ} (h : a ≤ b) : le (ofRat (K := K) a) (ofRat b) := by
  revert h
  refine Quotient.ind₂ (motive := fun (p q : RatQ) => p ≤ q → le (ofRat (K := K) p) (ofRat q)) (fun x y h => ?_) a b
  change x.num * y.den ≤ y.num * x.den at h
  have h1 : le (mul (ofIntK (K := K) x.num) (ofNatK y.den)) (mul (ofIntK y.num) (ofNatK x.den)) := by
    have := ofIntK_le (K := K) h
    rwa [ofIntK_mul, ofIntK_mul] at this
  have hinv_nn : ∀ {n : Nat}, 0 < n → le (zero : K) (inv (ofNatK n)) := fun {n} hn => by
    rcases le_total (zero : K) (inv (ofNatK n)) with hp | hle
    · exact hp
    · have hm := mul_le_mul_of_nonneg_left hle (ofNatK_nonneg (K := K) n)
      rw [mul_inv_cancel (Ne.symm (ofNatK_pos hn).2), mul_zero] at hm
      exact absurd (le_antisymm zero_le_one hm) zero_ne_one
  have hc : le (zero : K) (mul (inv (ofNatK x.den)) (inv (ofNatK y.den))) :=
    mul_nonneg (hinv_nn x.hden) (hinv_nn y.hden)
  have h2 := mul_le_mul_of_nonneg_left h1 hc
  have hdx : ofNatK (K := K) x.den ≠ zero := Ne.symm (ofNatK_pos x.hden).2
  have hdy : ofNatK (K := K) y.den ≠ zero := Ne.symm (ofNatK_pos y.hden).2
  have e1 : mul (mul (inv (ofNatK x.den)) (inv (ofNatK y.den))) (mul (ofIntK (K := K) x.num) (ofNatK y.den)) =
      mul (ofIntK x.num) (inv (ofNatK x.den)) := by
    calc _ = mul (mul (ofIntK x.num) (inv (ofNatK x.den))) (mul (ofNatK y.den) (inv (ofNatK y.den))) := by
            rw [mul_comm (mul (inv _) _), mul_assoc, ← mul_assoc (ofNatK y.den),
                mul_comm (ofNatK y.den) (inv (ofNatK x.den)), mul_assoc (inv (ofNatK x.den)), ← mul_assoc]
      _ = _ := by rw [mul_inv_cancel hdy, mul_one]
  have e2 : mul (mul (inv (ofNatK x.den)) (inv (ofNatK y.den))) (mul (ofIntK (K := K) y.num) (ofNatK x.den)) =
      mul (ofIntK y.num) (inv (ofNatK y.den)) := by
    calc _ = mul (ofIntK y.num) (mul (mul (ofNatK x.den) (inv (ofNatK x.den))) (inv (ofNatK y.den))) := by
            rw [mul_comm (mul (inv _) _), mul_assoc, ← mul_assoc (ofNatK x.den)]
      _ = mul (ofIntK y.num) (inv (ofNatK y.den)) := by rw [mul_inv_cancel hdx, one_mul]
  rw [e1, e2] at h2; exact h2

theorem ofRat_lt {a b : RatQ} (h : a < b) : lt (ofRat (K := K) a) (ofRat b) := by
  refine ⟨ofRat_le h.1, fun heq => ?_⟩
  have hpos : (0 : RatQ) < b - a := ⟨RatQ.sub_nonneg.mpr h.1, fun hz => h.2 (by
    have h0 : b + -a = 0 := hz.symm
    calc a = a + 0 := (RatQ.add_zero a).symm
      _ = a + (b + -a) := by rw [h0]
      _ = b := by rw [RatQ.add_comm b, ← RatQ.add_assoc, RatQ.add_right_neg, RatQ.zero_add])⟩
  have h1 := ofRat_mul (K := K) (b - a) (RatQ.inv (b - a))
  rw [RatQ.mul_inv_cancel (Ne.symm hpos.2), ofRat_one] at h1
  have hba0 : ofRat (K := K) (b - a) = zero := by
    have hsum := ofRat_add (K := K) (b - a) a
    have e : (b - a) + a = b := by
      change (b + -a) + a = b; rw [RatQ.add_assoc, RatQ.add_left_neg, RatQ.add_zero]
    rw [e, ← heq] at hsum
    have h2 := congrArg (add (neg (ofRat (K := K) a))) hsum
    rw [add_left_neg, add_comm (ofRat (b - a)), ← add_assoc, add_left_neg, zero_add] at h2
    exact h2.symm
  rw [hba0, zero_mul] at h1
  exact zero_ne_one h1.symm

/-- Sum of `K`-valued function over a list. -/
def sumK {α : Type} (l : List α) (f : α → K) : K :=
  match l with
  | [] => zero
  | x :: xs => add (f x) (sumK xs f)

theorem sumK_congr {α : Type} {l : List α} {f g : α → K} (h : ∀ x ∈ l, f x = g x) :
    sumK l f = sumK l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    unfold sumK; rw [h a (List.Mem.head t), ih (fun x hx => h x (List.Mem.tail a hx))]

theorem sumK_zero {α : Type} (l : List α) : sumK (K := K) l (fun _ => zero) = zero := by
  induction l with
  | nil => rfl
  | cons _ t ih => unfold sumK; rw [zero_add, ih]

theorem sumK_add {α : Type} (l : List α) (f g : α → K) :
    sumK l (fun x => add (f x) (g x)) = add (sumK l f) (sumK l g) := by
  induction l with
  | nil => unfold sumK; rw [add_zero]
  | cons a t ih =>
    unfold sumK; rw [ih, add_assoc (f a), ← add_assoc (g a), add_comm (g a), add_assoc (sumK t f), ← add_assoc (f a)]

theorem sumK_mul_left {α : Type} (l : List α) (c : K) (f : α → K) :
    sumK l (fun x => mul c (f x)) = mul c (sumK l f) := by
  induction l with
  | nil => unfold sumK; rw [mul_zero]
  | cons a t ih => unfold sumK; rw [left_distrib, ih]

theorem sumK_le {α : Type} {l : List α} {f g : α → K} (h : ∀ x ∈ l, le (f x) (g x)) :
    le (sumK l f) (sumK l g) := by
  induction l with
  | nil => exact le_refl zero
  | cons a t ih =>
    unfold sumK
    exact add_le_add (h a (List.Mem.head t)) (ih (fun x hx => h x (List.Mem.tail a hx)))

theorem sumK_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → K) :
    sumK l1 (fun a => sumK l2 (fun b => f a b)) =
    sumK l2 (fun b => sumK l1 (fun a => f a b)) := by
  induction l1 with
  | nil => change zero = sumK l2 (fun _ => zero); exact (sumK_zero l2).symm
  | cons a t ih =>
    change add (sumK l2 (fun b => f a b)) (sumK t (fun a => sumK l2 (fun b => f a b))) =
           sumK l2 (fun b => add (f a b) (sumK t (fun a => f a b)))
    rw [ih, ← sumK_add]

theorem sumK_ofRat {α : Type} (l : List α) (f : α → RatQ) :
    sumK (K := K) l (fun x => ofRat (f x)) = ofRat (RatQ.sumList l f) := by
  induction l with
  | nil => exact ofRat_zero.symm
  | cons a t ih => unfold sumK; rw [RatQ.sumList_cons, ofRat_add, ih]

theorem sumK_ratQ_eq {α : Type} (l : List α) (f : α → RatQ) :
    sumK (K := RatQ) l f = RatQ.sumList l f := by
  induction l with
  | nil => rfl
  | cons a t ih => exact congrArg (f a + ·) ih

theorem ofNatK_ratQ_eq (n : Nat) : ofNatK (K := RatQ) n = RatQ.ofNat n := by
  induction n with
  | zero => rfl
  | succ k ih => exact (congrArg (· + (1 : RatQ)) ih).trans (RatQ.ofNat_add k 1).symm

end OrderedField

/-! ## 2. Constructive Fourier-Motzkin Elimination & Farkas' Lemma over `RatQ` -/

/-- A linear inequality `∑_{j : Fin m} coeffs j * y j ≤ rhs`. -/
structure LinIneq (m : Nat) where
  coeffs : Fin m → RatQ
  rhs : RatQ

def dotQ {m : Nat} (a y : Fin m → RatQ) : RatQ :=
  RatQ.sumList (List.finRange m) (fun j => a j * y j)

def LinSat {m : Nat} (sys : List (LinIneq m)) (y : Fin m → RatQ) : Prop :=
  ∀ c ∈ sys, dotQ c.coeffs y ≤ c.rhs

/-- A Farkas certificate of infeasibility for `sys`: nonnegative weights `w` on each
    inequality of `sys` summing columnwise to `0` and giving strictly negative RHS sum. -/
def HasFarkas {m : Nat} (sys : List (LinIneq m)) : Prop :=
  ∃ w : Fin sys.length → RatQ,
    (∀ i, (0 : RatQ) ≤ w i) ∧
    (∀ j : Fin m, RatQ.sumList (List.finRange sys.length) (fun i => w i * (sys.get i).coeffs j) = 0) ∧
    RatQ.sumList (List.finRange sys.length) (fun i => w i * (sys.get i).rhs) < 0

private def liftWeights {m : Nat} (sys : List (LinIneq m)) :
    (List (LinIneq m × (Fin sys.length → RatQ))) → Prop := fun rows =>
  ∀ r ∈ rows,
    (∀ i, (0 : RatQ) ≤ r.2 i) ∧
    (∀ j : Fin m, RatQ.sumList (List.finRange sys.length) (fun i => r.2 i * (sys.get i).coeffs j) = r.1.coeffs j) ∧
    RatQ.sumList (List.finRange sys.length) (fun i => r.2 i * (sys.get i).rhs) = r.1.rhs

private theorem dotQ_cons {m : Nat} (a y : Fin (m + 1) → RatQ) :
    dotQ a y = a ⟨0, Nat.zero_lt_succ m⟩ * y ⟨0, Nat.zero_lt_succ m⟩ +
               dotQ (fun j : Fin m => a j.succ) (fun j : Fin m => y j.succ) := by
  unfold dotQ
  rw [List.finRange_succ, RatQ.sumList_cons]
  congr 1
  have hmap : ∀ (l : List (Fin m)) (f : Fin (m + 1) → RatQ),
      RatQ.sumList (l.map Fin.succ) f = RatQ.sumList l (fun j => f j.succ) := by
    intro l f; induction l with
    | nil => rfl
    | cons x t ih => rw [List.map_cons, RatQ.sumList_cons, RatQ.sumList_cons, ih]
  exact hmap (List.finRange m) (fun j => a j * y j)

/-- **Constructive Fourier-Motzkin / Farkas' Lemma:** Every finite rational linear inequality
    system `A y ≤ b` is either rationally feasible or admits an exact rational Farkas certificate. -/
private def minListQ {α : Type} (f : α → RatQ) (a : RatQ) : List α → RatQ
  | [] => a
  | x :: xs => minListQ f (RatQ.rmin a (f x)) xs

private def maxListQ {α : Type} (f : α → RatQ) (a : RatQ) : List α → RatQ
  | [] => a
  | x :: xs => maxListQ f (RatQ.rmax a (f x)) xs

private theorem minListQ_le {α : Type} (f : α → RatQ) (a : RatQ) (l : List α) :
    minListQ f a l ≤ a ∧ ∀ x ∈ l, minListQ f a l ≤ f x := by
  induction l generalizing a with
  | nil => exact ⟨RatQ.le_refl a, by simp⟩
  | cons x xs ih =>
    rcases ih (RatQ.rmin a (f x)) with ⟨h1, h2⟩
    refine ⟨RatQ.le_trans h1 (RatQ.rmin_le_left _ _), fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hxs
    · exact RatQ.le_trans h1 (RatQ.rmin_le_right _ _)
    · exact h2 z hxs

private theorem maxListQ_ge {α : Type} (f : α → RatQ) (a : RatQ) (l : List α) :
    a ≤ maxListQ f a l ∧ (∀ x ∈ l, f x ≤ maxListQ f a l) ∧
    (∀ U : RatQ, a ≤ U → (∀ x ∈ l, f x ≤ U) → maxListQ f a l ≤ U) := by
  induction l generalizing a with
  | nil => exact ⟨RatQ.le_refl a, by simp, fun _ h _ => h⟩
  | cons x xs ih =>
    rcases ih (RatQ.rmax a (f x)) with ⟨h1, h2, h3⟩
    refine ⟨RatQ.le_trans (RatQ.le_rmax_left _ _) h1, fun z hz => ?_, fun U hU hxs => ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hmem
      · exact RatQ.le_trans (RatQ.le_rmax_right _ _) h1
      · exact h2 z hmem
    · exact h3 U (RatQ.rmax_le hU (hxs x (List.Mem.head xs))) (fun z hz => hxs z (List.Mem.tail x hz))

theorem farkas_lemma : ∀ (m : Nat) (sys : List (LinIneq m)),
    (∃ y : Fin m → RatQ, LinSat sys y) ∨ HasFarkas sys := by
  intro m
  induction m with
  | zero =>
    intro sys
    -- Check if any constraint has `rhs < 0`!
    have hex : (∀ i : Fin sys.length, (0 : RatQ) ≤ (sys.get i).rhs) ∨
        (∃ i : Fin sys.length, (sys.get i).rhs < 0) := by
      have haux : ∀ l : List (Fin sys.length),
          (∀ i ∈ l, (0 : RatQ) ≤ (sys.get i).rhs) ∨ (∃ i ∈ l, (sys.get i).rhs < 0) := by
        intro l; induction l with
        | nil => exact Or.inl (fun _ h => by cases h)
        | cons a t ih =>
          by_cases ha : (0 : RatQ) ≤ (sys.get a).rhs
          · rcases ih with h1 | ⟨b, hb, hlt⟩
            · exact Or.inl fun i hi => by rcases List.mem_cons.mp hi with rfl | ht; exact ha; exact h1 i ht
            · exact Or.inr ⟨b, List.Mem.tail a hb, hlt⟩
          · refine Or.inr ⟨a, List.Mem.head t, ?_⟩
            rcases RatQ.le_total (sys.get a).rhs 0 with hle | hge
            · exact ⟨hle, fun heq => ha (heq ▸ RatQ.le_refl 0)⟩
            · exact absurd hge ha
      rcases haux (List.finRange sys.length) with h1 | ⟨i, _, hlt⟩
      · exact Or.inl (fun i => h1 i (List.mem_finRange i))
      · exact Or.inr ⟨i, hlt⟩
    rcases hex with hall | ⟨i0, hi0⟩
    · left
      refine ⟨Fin.elim0, fun c hc => ?_⟩
      rcases List.mem_iff_get.mp hc with ⟨i, rfl⟩
      have h0 : dotQ (sys.get i).coeffs Fin.elim0 = 0 := rfl
      rw [h0]; exact hall i
    · right
      refine ⟨fun i => if i = i0 then 1 else 0, ?_, fun j => Fin.elim0 j, ?_⟩
      · intro i; dsimp only; split; exact RatQ.zero_lt_one.1; exact RatQ.le_refl 0
      · have hs : RatQ.sumList (List.finRange sys.length) (fun i => (if i = i0 then (1 : RatQ) else 0) * (sys.get i).rhs) =
            RatQ.sumList (List.finRange sys.length) (fun i => if i = i0 then (sys.get i0).rhs else 0) := by
          apply RatQ.sumList_congr; intro i _
          by_cases h : i = i0
          · subst h; simp [RatQ.one_mul]
          · simp [h, RatQ.zero_mul]
        rw [hs, RatQ.sumList_single (List.nodup_finRange _) (List.mem_finRange i0)]
        exact hi0
  | succ m ih =>
    intro sys
    let c0 : LinIneq (m + 1) → RatQ := fun r => r.coeffs ⟨0, Nat.zero_lt_succ m⟩
    let tailC : LinIneq (m + 1) → (Fin m → RatQ) := fun r j => r.coeffs j.succ
    -- Partition indices into Z (`c0 = 0`), P (`c0 > 0`), N (`c0 < 0`).
    let idxAll := List.finRange sys.length
    let idxZ := idxAll.filter (fun i => decide (c0 (sys.get i) = 0))
    let idxP := idxAll.filter (fun i => decide ((0 : RatQ) < c0 (sys.get i)))
    let idxN := idxAll.filter (fun i => decide (c0 (sys.get i) < 0))
    -- Build reduced system `sys'` with combination weights.
    let mkZ : Fin sys.length → LinIneq m × (Fin sys.length → RatQ) := fun i =>
      (⟨tailC (sys.get i), (sys.get i).rhs⟩, fun k => if k = i then 1 else 0)
    let mkPN : Fin sys.length → Fin sys.length → LinIneq m × (Fin sys.length → RatQ) := fun i j =>
      let ci := c0 (sys.get i)
      let cj := c0 (sys.get j)
      let wi := -cj
      let wj := ci
      (⟨fun t => wi * tailC (sys.get i) t + wj * tailC (sys.get j) t,
        wi * (sys.get i).rhs + wj * (sys.get j).rhs⟩,
       fun k => (if k = i then wi else 0) + (if k = j then wj else 0))
    let rows' : List (LinIneq m × (Fin sys.length → RatQ)) :=
      idxZ.map mkZ ++ idxP.flatMap (fun i => idxN.map (fun j => mkPN i j))
    let sys' : List (LinIneq m) := rows'.map Prod.fst
    rcases ih sys' with ⟨y', hsat'⟩ | ⟨w', hw'_nn, hw'_col, hw'_rhs⟩
    · -- Feasible in `m` variables: lift to `y₀` between all lower bounds `N` and upper bounds `P`!
      let ub : Fin sys.length → RatQ := fun i =>
        ((sys.get i).rhs - dotQ (tailC (sys.get i)) y') * RatQ.inv (c0 (sys.get i))
      -- Every `j ∈ idxN` has `ub j ≤ ub i` for every `i ∈ idxP`!
      have hN_le_P : ∀ i ∈ idxP, ∀ j ∈ idxN, ub j ≤ ub i := by
        intro i hi j hj
        have hci : (0 : RatQ) < c0 (sys.get i) := of_decide_eq_true (List.mem_filter.mp hi).2
        have hcj : c0 (sys.get j) < 0 := of_decide_eq_true (List.mem_filter.mp hj).2
        have hmem_row : mkPN i j ∈ rows' :=
          List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨j, hj, rfl⟩⟩)
        have hmem_sys : (mkPN i j).1 ∈ sys' := List.mem_map.mpr ⟨mkPN i j, hmem_row, rfl⟩
        have hineq := hsat' (mkPN i j).1 hmem_sys
        dsimp only [mkPN] at hineq
        -- Expand `dotQ` of combined row!
        have hdot : dotQ (fun t => (-c0 (sys.get j)) * tailC (sys.get i) t + c0 (sys.get i) * tailC (sys.get j) t) y' =
            (-c0 (sys.get j)) * dotQ (tailC (sys.get i)) y' + c0 (sys.get i) * dotQ (tailC (sys.get j)) y' := by
          unfold dotQ
          have h1 : RatQ.sumList (List.finRange m) (fun t => ((-c0 (sys.get j)) * tailC (sys.get i) t + c0 (sys.get i) * tailC (sys.get j) t) * y' t) =
              RatQ.sumList (List.finRange m) (fun t => (-c0 (sys.get j)) * (tailC (sys.get i) t * y' t) + c0 (sys.get i) * (tailC (sys.get j) t * y' t)) :=
            RatQ.sumList_congr fun t _ => by rw [RatQ.right_distrib, RatQ.mul_assoc, RatQ.mul_assoc]
          rw [h1, RatQ.sumList_add, RatQ.sumList_mul_left, RatQ.sumList_mul_left]
        rw [hdot] at hineq
        -- Rearrange to `(-cj) * (bi - dot_i) + ci * (bj - dot_j) ≥ 0`
        let ci := c0 (sys.get i)
        let cj := c0 (sys.get j)
        let di := (sys.get i).rhs - dotQ (tailC (sys.get i)) y'
        let dj := (sys.get j).rhs - dotQ (tailC (sys.get j)) y'
        have hdiff : (0 : RatQ) ≤ (-cj) * di + ci * dj := by
          have hs := RatQ.sub_nonneg.mpr hineq
          have eq1 : ((-cj) * (sys.get i).rhs + ci * (sys.get j).rhs) - ((-cj) * dotQ (tailC (sys.get i)) y' + ci * dotQ (tailC (sys.get j)) y') =
              (-cj) * di + ci * dj := by
            change ((-cj) * (sys.get i).rhs + ci * (sys.get j).rhs) + -((-cj) * dotQ (tailC (sys.get i)) y' + ci * dotQ (tailC (sys.get j)) y') =
                   (-cj) * ((sys.get i).rhs + -dotQ (tailC (sys.get i)) y') + ci * ((sys.get j).rhs + -dotQ (tailC (sys.get j)) y')
            rw [RatQ.neg_add, RatQ.left_distrib, RatQ.left_distrib, RatQ.mul_neg, RatQ.mul_neg]
            rw [RatQ.add_assoc ((-cj) * _), ← RatQ.add_assoc (ci * _), RatQ.add_comm (ci * (sys.get j).rhs),
                RatQ.add_assoc (-((-cj) * _)), ← RatQ.add_assoc ((-cj) * _)]
          rwa [eq1] at hs
        have hpos_neg_cj : (0 : RatQ) < -cj := by
          have h0 : (0 : RatQ) ≤ -cj := by
            have := RatQ.neg_le_neg hcj.1
            have hz : -(0 : RatQ) = 0 := by
              calc -(0 : RatQ) = -(0 : RatQ) + 0 := (RatQ.add_zero _).symm
                _ = 0 := RatQ.add_left_neg 0
            rwa [hz] at this
          refine ⟨h0, fun heq => hcj.2 ?_⟩
          have := congrArg (-·) heq
          rw [RatQ.neg_neg] at this
          have hz : -(0 : RatQ) = 0 := by
            calc -(0 : RatQ) = -(0 : RatQ) + 0 := (RatQ.add_zero _).symm
              _ = 0 := RatQ.add_left_neg 0
          rw [hz] at this; exact this.symm
        have hinv_prod : (0 : RatQ) ≤ RatQ.inv (-cj) * RatQ.inv ci :=
          RatQ.mul_nonneg (RatQ.inv_pos hpos_neg_cj).1 (RatQ.inv_pos hci).1
        have hmul := RatQ.mul_le_mul_of_nonneg_left hdiff hinv_prod
        rw [RatQ.mul_zero, RatQ.left_distrib] at hmul
        have ht1 : (RatQ.inv (-cj) * RatQ.inv ci) * ((-cj) * di) = di * RatQ.inv ci := by
          calc _ = (RatQ.inv (-cj) * (-cj)) * (di * RatQ.inv ci) := by
                  rw [RatQ.mul_assoc, ← RatQ.mul_assoc (RatQ.inv ci), RatQ.mul_comm (RatQ.inv ci),
                      RatQ.mul_assoc (-cj), RatQ.mul_comm (RatQ.inv ci), ← RatQ.mul_assoc]
            _ = di * RatQ.inv ci := by rw [RatQ.inv_mul_cancel (Ne.symm hpos_neg_cj.2), RatQ.one_mul]
        have hinv_neg : RatQ.inv (-cj) = -(RatQ.inv cj) := by
          have hprod : (-cj) * (-(RatQ.inv cj)) = 1 := by
            rw [RatQ.mul_neg, RatQ.neg_mul, RatQ.neg_neg, RatQ.mul_inv_cancel hcj.2]
          calc RatQ.inv (-cj) = RatQ.inv (-cj) * 1 := (RatQ.mul_one _).symm
            _ = RatQ.inv (-cj) * ((-cj) * (-(RatQ.inv cj))) := by rw [hprod]
            _ = -(RatQ.inv cj) := by rw [← RatQ.mul_assoc, RatQ.inv_mul_cancel (Ne.symm hpos_neg_cj.2), RatQ.one_mul]
        have ht2 : (RatQ.inv (-cj) * RatQ.inv ci) * (ci * dj) = -(dj * RatQ.inv cj) := by
          calc _ = (RatQ.inv ci * ci) * (dj * RatQ.inv (-cj)) := by
                  rw [RatQ.mul_comm (RatQ.inv (-cj)), RatQ.mul_assoc, ← RatQ.mul_assoc (RatQ.inv (-cj)),
                      RatQ.mul_comm (RatQ.inv (-cj)), RatQ.mul_assoc ci, RatQ.mul_comm (RatQ.inv (-cj)), ← RatQ.mul_assoc]
            _ = dj * RatQ.inv (-cj) := by rw [RatQ.inv_mul_cancel (Ne.symm hci.2), RatQ.one_mul]
            _ = -(dj * RatQ.inv cj) := by rw [hinv_neg, RatQ.mul_neg]
        rw [ht1, ht2] at hmul
        exact RatQ.sub_nonneg.mp hmul
      -- Choose `y0` = max of `ub j` for `j ∈ idxN` (if `idxN ≠ []`), else min of `ub i` for `i ∈ idxP` (if `idxP ≠ []`), else `0`!
      have hex_y0 : ∃ y0 : RatQ, (∀ j ∈ idxN, ub j ≤ y0) ∧ (∀ i ∈ idxP, y0 ≤ ub i) := by
        cases hN : idxN with
        | nil =>
          cases hP : idxP with
          | nil => exact ⟨0, by simp, by simp⟩
          | cons p0 ps =>
            rcases minListQ_le ub (ub p0) ps with ⟨hp0, hps⟩
            refine ⟨minListQ ub (ub p0) ps, by simp, fun i hi => ?_⟩
            rcases List.mem_cons.mp hi with rfl | hmem
            · exact hp0
            · exact hps i hmem
        | cons n0 ns =>
          rcases maxListQ_ge ub (ub n0) ns with ⟨hn0, hns, hleU⟩
          refine ⟨maxListQ ub (ub n0) ns, fun j hj => ?_, fun i hi => ?_⟩
          · rcases List.mem_cons.mp hj with rfl | hmem
            · exact hn0
            · exact hns j hmem
          · apply hleU (ub i)
            · exact hN_le_P i hi n0 (by rw [hN]; exact List.Mem.head ns)
            · exact fun x hx => hN_le_P i hi x (by rw [hN]; exact List.Mem.tail n0 hx)
      rcases hex_y0 with ⟨y0, hN0, hP0⟩
      left
      let y : Fin (m + 1) → RatQ := Fin.cases y0 y'
      refine ⟨y, fun c hc => ?_⟩
      rcases List.mem_iff_get.mp hc with ⟨i, rfl⟩
      rw [dotQ_cons]
      have hy0 : y ⟨0, Nat.zero_lt_succ m⟩ = y0 := rfl
      have hyt : (fun j : Fin m => y j.succ) = y' := rfl
      rw [hy0, hyt]
      by_cases hcz : c0 (sys.get i) = 0
      · have hiZ : i ∈ idxZ := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hcz⟩
        have hmem : (mkZ i).1 ∈ sys' := List.mem_map.mpr ⟨mkZ i, List.mem_append_left _ (List.mem_map.mpr ⟨i, hiZ, rfl⟩), rfl⟩
        have hs := hsat' (mkZ i).1 hmem
        change c0 (sys.get i) * y0 + dotQ (tailC (sys.get i)) y' ≤ (sys.get i).rhs
        rw [hcz, RatQ.zero_mul, RatQ.zero_add]; exact hs
      · rcases RatQ.le_total 0 (c0 (sys.get i)) with hpos | hneg
        · have hlt : (0 : RatQ) < c0 (sys.get i) := ⟨hpos, Ne.symm hcz⟩
          have hiP : i ∈ idxP := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hlt⟩
          have hy_le := hP0 i hiP
          have hm := RatQ.mul_le_mul_of_nonneg_left hy_le hlt.1
          have er : c0 (sys.get i) * ub i = (sys.get i).rhs - dotQ (tailC (sys.get i)) y' := by
            unfold ub; rw [RatQ.mul_comm (c0 _), RatQ.mul_assoc, RatQ.inv_mul_cancel hcz, RatQ.mul_one]
          rw [er] at hm
          have ha := RatQ.add_le_add_left hm (dotQ (tailC (sys.get i)) y')
          have el : dotQ (tailC (sys.get i)) y' + ((sys.get i).rhs - dotQ (tailC (sys.get i)) y') = (sys.get i).rhs := by
            show dotQ (tailC (sys.get i)) y' + ((sys.get i).rhs + -dotQ (tailC (sys.get i)) y') = (sys.get i).rhs
            rw [RatQ.add_comm ((sys.get i).rhs), ← RatQ.add_assoc, RatQ.add_right_neg, RatQ.zero_add]
          rw [el, RatQ.add_comm] at ha; exact ha
        · have hlt : c0 (sys.get i) < 0 := ⟨hneg, hcz⟩
          have hiN : i ∈ idxN := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hlt⟩
          have hy_ge := hN0 i hiN
          have hpos_neg : (0 : RatQ) ≤ -c0 (sys.get i) := by
            have := RatQ.neg_le_neg hlt.1
            have hz : -(0 : RatQ) = 0 := RatQ.neg_zero
            rwa [hz] at this
          have hm := RatQ.mul_le_mul_of_nonneg_left hy_ge hpos_neg
          have hneg_l : (-c0 (sys.get i)) * ub i = -( (sys.get i).rhs - dotQ (tailC (sys.get i)) y' ) := by
            unfold ub; rw [RatQ.neg_mul, RatQ.mul_comm (c0 _), RatQ.mul_assoc, RatQ.inv_mul_cancel hcz, RatQ.mul_one]
          rw [hneg_l, RatQ.neg_mul] at hm
          have hm2 := RatQ.neg_le_neg hm
          rw [RatQ.neg_neg, RatQ.neg_neg] at hm2
          have ha := RatQ.add_le_add_left hm2 (dotQ (tailC (sys.get i)) y')
          have el : dotQ (tailC (sys.get i)) y' + ((sys.get i).rhs - dotQ (tailC (sys.get i)) y') = (sys.get i).rhs := by
            show dotQ (tailC (sys.get i)) y' + ((sys.get i).rhs + -dotQ (tailC (sys.get i)) y') = (sys.get i).rhs
            rw [RatQ.add_comm ((sys.get i).rhs), ← RatQ.add_assoc, RatQ.add_right_neg, RatQ.zero_add]
          rw [el, RatQ.add_comm] at ha; exact ha
    · -- Infeasible in `m` variables: pull back Farkas certificate `w'` to `sys`!
      right
      have hlen : sys'.length = rows'.length := List.length_map _
      let getRow : Fin sys'.length → LinIneq m × (Fin sys.length → RatQ) := fun r =>
        rows'.get ⟨r.val, hlen ▸ r.isLt⟩
      have hrow_fst : ∀ r : Fin sys'.length, (getRow r).1 = sys'.get r := by
        intro r; dsimp only [getRow, sys']; simp only [List.get_eq_getElem, List.getElem_map]
      -- Each row in `rows'` is a valid nonnegative combination of `sys` whose 0-th coord cancels!
      have hprov : ∀ r : Fin sys'.length,
          (∀ i, (0 : RatQ) ≤ (getRow r).2 i) ∧
          RatQ.sumList (List.finRange sys.length) (fun i => (getRow r).2 i * c0 (sys.get i)) = 0 ∧
          (∀ j : Fin m, RatQ.sumList (List.finRange sys.length) (fun i => (getRow r).2 i * tailC (sys.get i) j) = (sys'.get r).coeffs j) ∧
          RatQ.sumList (List.finRange sys.length) (fun i => (getRow r).2 i * (sys.get i).rhs) = (sys'.get r).rhs := by
        intro r
        have hmem : getRow r ∈ rows' := List.get_mem rows' ⟨r.val, hlen ▸ r.isLt⟩
        rw [← hrow_fst r]
        rcases List.mem_append.mp hmem with hz | hpn
        · rcases List.mem_map.mp hz with ⟨i0, hi0, heq⟩
          rw [← heq]; dsimp only [mkZ]
          have hcz : c0 (sys.get i0) = 0 := of_decide_eq_true (List.mem_filter.mp hi0).2
          refine ⟨fun k => by split; exact RatQ.zero_lt_one.1; exact RatQ.le_refl 0, ?_, ?_, ?_⟩
          · have hs : RatQ.sumList (List.finRange sys.length) (fun k => (if k = i0 then (1 : RatQ) else 0) * c0 (sys.get k)) =
                RatQ.sumList (List.finRange sys.length) (fun k => if k = i0 then c0 (sys.get i0) else 0) :=
              RatQ.sumList_congr fun k _ => by by_cases h : k = i0; subst h; simp [RatQ.one_mul]; simp [h, RatQ.zero_mul]
            rw [hs, RatQ.sumList_single (List.nodup_finRange _) (List.mem_finRange i0), hcz]
          · intro j
            have hs : RatQ.sumList (List.finRange sys.length) (fun k => (if k = i0 then (1 : RatQ) else 0) * tailC (sys.get k) j) =
                RatQ.sumList (List.finRange sys.length) (fun k => if k = i0 then tailC (sys.get i0) j else 0) :=
              RatQ.sumList_congr fun k _ => by by_cases h : k = i0; subst h; simp [RatQ.one_mul]; simp [h, RatQ.zero_mul]
            rw [hs, RatQ.sumList_single (List.nodup_finRange _) (List.mem_finRange i0)]
          · have hs : RatQ.sumList (List.finRange sys.length) (fun k => (if k = i0 then (1 : RatQ) else 0) * (sys.get k).rhs) =
                RatQ.sumList (List.finRange sys.length) (fun k => if k = i0 then (sys.get i0).rhs else 0) :=
              RatQ.sumList_congr fun k _ => by by_cases h : k = i0; subst h; simp [RatQ.one_mul]; simp [h, RatQ.zero_mul]
            rw [hs, RatQ.sumList_single (List.nodup_finRange _) (List.mem_finRange i0)]
        · rcases List.mem_flatMap.mp hpn with ⟨i0, hi0, hmemj⟩
          rcases List.mem_map.mp hmemj with ⟨j0, hj0, heq⟩
          rw [← heq]; dsimp only [mkPN]
          have hci : (0 : RatQ) < c0 (sys.get i0) := of_decide_eq_true (List.mem_filter.mp hi0).2
          have hcj : c0 (sys.get j0) < 0 := of_decide_eq_true (List.mem_filter.mp hj0).2
          have hncj : (0 : RatQ) ≤ -c0 (sys.get j0) := by
            have := RatQ.neg_le_neg hcj.1
            have hz : -(0 : RatQ) = 0 := RatQ.neg_zero
            rwa [hz] at this
          have hsum2 : ∀ f : Fin sys.length → RatQ,
              RatQ.sumList (List.finRange sys.length) (fun k => ((if k = i0 then -c0 (sys.get j0) else 0) + (if k = j0 then c0 (sys.get i0) else 0)) * f k) =
              (-c0 (sys.get j0)) * f i0 + c0 (sys.get i0) * f j0 := by
            intro f
            have h1 : RatQ.sumList (List.finRange sys.length) (fun k => ((if k = i0 then -c0 (sys.get j0) else 0) + (if k = j0 then c0 (sys.get i0) else 0)) * f k) =
                RatQ.sumList (List.finRange sys.length) (fun k => (if k = i0 then (-c0 (sys.get j0)) * f i0 else 0) + (if k = j0 then c0 (sys.get i0) * f j0 else 0)) :=
              RatQ.sumList_congr fun k _ => by
                rw [RatQ.right_distrib]; congr 1
                · by_cases h : k = i0; subst h; simp; simp [h, RatQ.zero_mul]
                · by_cases h : k = j0; subst h; simp; simp [h, RatQ.zero_mul]
            rw [h1, RatQ.sumList_add, RatQ.sumList_single (List.nodup_finRange _) (List.mem_finRange i0),
                RatQ.sumList_single (List.nodup_finRange _) (List.mem_finRange j0)]
          refine ⟨fun k => ?_, ?_, fun j => hsum2 (fun k => tailC (sys.get k) j), hsum2 (fun k => (sys.get k).rhs)⟩
          · have a1 : (0 : RatQ) ≤ if k = i0 then -c0 (sys.get j0) else 0 := by split; exact hncj; exact RatQ.le_refl 0
            have a2 : (0 : RatQ) ≤ if k = j0 then c0 (sys.get i0) else 0 := by split; exact hci.1; exact RatQ.le_refl 0
            have := RatQ.add_le_add a1 a2; rwa [RatQ.add_zero] at this
          · rw [hsum2 (fun k => c0 (sys.get k)), RatQ.neg_mul, RatQ.mul_comm (c0 (sys.get j0)), RatQ.add_left_neg]
      let w : Fin sys.length → RatQ := fun i =>
        RatQ.sumList (List.finRange sys'.length) (fun r => w' r * (getRow r).2 i)
      refine ⟨w, ?_, ?_, ?_⟩
      · intro i
        exact RatQ.sumList_nonneg fun r _ => RatQ.mul_nonneg (hw'_nn r) ((hprov r).1 i)
      · intro j
        have hswap : RatQ.sumList (List.finRange sys.length) (fun i => w i * (sys.get i).coeffs j) =
            RatQ.sumList (List.finRange sys'.length) (fun r => w' r * RatQ.sumList (List.finRange sys.length) (fun i => (getRow r).2 i * (sys.get i).coeffs j)) := by
          have h1 : RatQ.sumList (List.finRange sys.length) (fun i => w i * (sys.get i).coeffs j) =
              RatQ.sumList (List.finRange sys.length) (fun i => RatQ.sumList (List.finRange sys'.length) (fun r => w' r * ((getRow r).2 i * (sys.get i).coeffs j))) :=
            RatQ.sumList_congr fun i _ => by
              dsimp only [w]; rw [RatQ.mul_comm, ← RatQ.sumList_mul_left]
              exact RatQ.sumList_congr fun r _ => by rw [RatQ.mul_comm ((sys.get i).coeffs j), RatQ.mul_assoc]
          rw [h1, RatQ.sumList_swap]
          exact RatQ.sumList_congr fun r _ => RatQ.sumList_mul_left _ _ _
        rw [hswap]
        refine Fin.cases ?_ ?_ j
        · rw [RatQ.sumList_congr (g := fun _ => 0) fun r _ => by
            change w' r * RatQ.sumList (List.finRange sys.length) (fun i => (getRow r).2 i * c0 (sys.get i)) = 0
            rw [(hprov r).2.1, RatQ.mul_zero], RatQ.sumList_zero]
        · intro j'
          rw [RatQ.sumList_congr (g := fun r => w' r * (sys'.get r).coeffs j') fun r _ => by rw [(hprov r).2.2.1 j']]
          exact hw'_col j'
      · have hswap : RatQ.sumList (List.finRange sys.length) (fun i => w i * (sys.get i).rhs) =
            RatQ.sumList (List.finRange sys'.length) (fun r => w' r * RatQ.sumList (List.finRange sys.length) (fun i => (getRow r).2 i * (sys.get i).rhs)) := by
          have h1 : RatQ.sumList (List.finRange sys.length) (fun i => w i * (sys.get i).rhs) =
              RatQ.sumList (List.finRange sys.length) (fun i => RatQ.sumList (List.finRange sys'.length) (fun r => w' r * ((getRow r).2 i * (sys.get i).rhs))) :=
            RatQ.sumList_congr fun i _ => by
              dsimp only [w]; rw [RatQ.mul_comm, ← RatQ.sumList_mul_left]
              exact RatQ.sumList_congr fun r _ => by rw [RatQ.mul_comm ((sys.get i).rhs), RatQ.mul_assoc]
          rw [h1, RatQ.sumList_swap]
          exact RatQ.sumList_congr fun r _ => RatQ.sumList_mul_left _ _ _
        rw [hswap, RatQ.sumList_congr (g := fun r => w' r * (sys'.get r).rhs) fun r _ => by rw [(hprov r).2.2.2]]
        exact hw'_rhs

/-! ## 3. Two-Constraint Real-Move Relaxation `ρ(G, t)` (`def:rho`) -/

section RealFlowDef

attribute [local instance] Classical.propDecidable

variable {V : Type} [DecidableEq V] (G : Graph V)

private def outCount (y : V → V → Nat) (i : V) : Nat := BipartiteBalance.total G.verts (fun j => y i j)
private def inCount (y : V → V → Nat) (i : V) : Nat := BipartiteBalance.total G.verts (fun j => y j i)

/-- Departures `m_i = ∑_{j ~ i} y(i, j)` in any ordered field `K`. -/
noncomputable def depK {K : Type} [OrderedField K] (y : V → V → K) (i : V) : K :=
  OrderedField.sumK G.verts (fun j => if G.adj i j then y i j else OrderedField.zero)

/-- Arrivals `a_i = ∑_{j ~ i} y(j, i)` in any ordered field `K`. -/
noncomputable def arrK {K : Type} [OrderedField K] (y : V → V → K) (i : V) : K :=
  OrderedField.sumK G.verts (fun j => if G.adj j i then y j i else OrderedField.zero)

/-- Feasibility of a real-move flow `y` in an ordered field `K` (`def:rho`, eq. `eq:two-const`).
    Nonnegative on ordered adjacent pairs with `u ≠ t`, zero elsewhere, and satisfying both
    `m_i - a_i ≤ ⌊X(i)/2⌋` and `2m_i - a_i ≤ X(i)` at every `i ≠ t`. -/
structure IsRealFlow {K : Type} [OrderedField K] (X : Board V) (t : V) (y : V → V → K) : Prop where
  nonneg : ∀ u v, OrderedField.le OrderedField.zero (y u v)
  zero_nonadj : ∀ u v, ¬ G.adj u v → y u v = OrderedField.zero
  zero_from_t : ∀ v, y t v = OrderedField.zero
  cap_parity : ∀ i, i ≠ t →
    OrderedField.le (OrderedField.sub (depK G y i) (arrK G y i)) (OrderedField.ofNatK (X i / 2))
  cap_mass : ∀ i, i ≠ t →
    OrderedField.le (OrderedField.sub (OrderedField.add (depK G y i) (depK G y i)) (arrK G y i))
      (OrderedField.ofNatK (X i))

/-- A board `X` is `K`-flow solvable for target `t` if `X(t) ≥ 1` or some feasible `K`-flow achieves `a_t ≥ 1`. -/
def FlowSolvesK (K : Type) [OrderedField K] (X : Board V) (t : V) : Prop :=
  1 ≤ X t ∨ ∃ y : V → V → K, IsRealFlow G X t y ∧ OrderedField.le OrderedField.one (arrK G y t)

/-- `ρ_K(G, t) ≤ M`: every board of mass `≥ M` is `K`-flow solvable for `t`. -/
def HasUpperRhoK (K : Type) [OrderedField K] (t : V) (M : Nat) : Prop :=
  ∀ X : Board V, M ≤ mass G X → FlowSolvesK G K X t

/-- Exact relaxation number `ρ_K(G, t) = M` (`def:rho`). -/
def HasExactRhoK (K : Type) [OrderedField K] (t : V) (M : Nat) : Prop :=
  HasUpperRhoK G K t M ∧ (1 ≤ M → ∃ X : Board V, mass G X + 1 = M ∧ ¬ FlowSolvesK G K X t)

/-- Dual witness certificate `(z, c)` over `RatQ` proving `¬ FlowSolvesK G K X t` for EVERY `OrderedField K`! -/
structure DualCert (X : Board V) (t : V) where
  z : V → RatQ
  c : V → RatQ
  zt : z t = 1
  z_nn : ∀ v, (0 : RatQ) ≤ z v
  c_nn : ∀ v, (0 : RatQ) ≤ c v
  c_le_z : ∀ v, c v ≤ z v
  edge_ok : ∀ u v, u ≠ t → G.adj u v → z v ≤ z u + c u
  cost_lt_one : RatQ.sumList G.verts (fun i =>
    if i = t then 0 else z i * RatQ.ofNat (X i / 2) + c i * RatQ.ofNat ((X i + 1) / 2)) < 1

/-- Weak duality over ANY `OrderedField K`: a rational `DualCert` refutes `FlowSolvesK G K X t`! -/
theorem dualCert_refutes_flow {K : Type} [OrderedField K] {X : Board V} {t : V}
    (hXt : X t = 0) (D : DualCert G X t) : ¬ FlowSolvesK G K X t := by
  rintro (h1 | ⟨y, hy, hat⟩)
  · omega
  · -- Sum `z_i * (m_i - a_i) + c_i * m_i` over `i ≠ t` in `K`!
    -- Wait: `(z_i - c_i) * (m_i - a_i) + c_i * (2m_i - a_i) = (z_i + c_i) * m_i - z_i * a_i`!
    let fK := OrderedField.ofRat (K := K)
    let lhs_i : V → K := fun i =>
      if i = t then OrderedField.zero
      else OrderedField.sub (OrderedField.mul (fK (D.z i + D.c i)) (depK G y i))
                            (OrderedField.mul (fK (D.z i)) (arrK G y i))
    let rhs_i : V → K := fun i =>
      if i = t then OrderedField.zero
      else fK (D.z i * RatQ.ofNat (X i / 2) + D.c i * RatQ.ofNat ((X i + 1) / 2))
    have hpt : ∀ i ∈ G.verts, OrderedField.le (lhs_i i) (rhs_i i) := by
      intro i _
      dsimp only [lhs_i, rhs_i]
      by_cases hit : i = t
      · simp [hit]; exact OrderedField.le_refl _
      · simp only [hit, ↓reduceIte]
        have hzc : OrderedField.le OrderedField.zero (fK (D.z i - D.c i)) := by
          rw [← OrderedField.ofRat_zero (K := K)]
          exact OrderedField.ofRat_le (RatQ.sub_nonneg.mpr (D.c_le_z i))
        have hc : OrderedField.le OrderedField.zero (fK (D.c i)) := by
          rw [← OrderedField.ofRat_zero (K := K)]; exact OrderedField.ofRat_le (D.c_nn i)
        have m1 := OrderedField.mul_le_mul_of_nonneg_left (hy.cap_parity i hit) hzc
        have m2 := OrderedField.mul_le_mul_of_nonneg_left (hy.cap_mass i hit) hc
        have hsum := OrderedField.add_le_add m1 m2
        have hLHS : OrderedField.add
            (OrderedField.mul (fK (D.z i - D.c i)) (OrderedField.sub (depK G y i) (arrK G y i)))
            (OrderedField.mul (fK (D.c i)) (OrderedField.sub (OrderedField.add (depK G y i) (depK G y i)) (arrK G y i))) =
            OrderedField.sub (OrderedField.mul (fK (D.z i + D.c i)) (depK G y i))
                             (OrderedField.mul (fK (D.z i)) (arrK G y i)) := by
          -- Algebra in `K`: `(z - c)(m - a) + c(2m - a) = (z + c)m - za`!
          unfold OrderedField.sub
          have e1 : OrderedField.add (fK (D.z i - D.c i)) (fK (D.c i)) = fK (D.z i) := by
            rw [← OrderedField.ofRat_add]
            congr 1; change (D.z i + -D.c i) + D.c i = D.z i
            rw [RatQ.add_assoc, RatQ.add_left_neg, RatQ.add_zero]
          have e2 : OrderedField.add (fK (D.z i - D.c i)) (OrderedField.add (fK (D.c i)) (fK (D.c i))) = fK (D.z i + D.c i) := by
            rw [← OrderedField.add_assoc, e1, ← OrderedField.ofRat_add]
          rw [OrderedField.left_distrib, OrderedField.left_distrib, OrderedField.left_distrib,
              OrderedField.mul_neg, OrderedField.mul_neg]
          have hdm : OrderedField.add (OrderedField.mul (fK (D.z i - D.c i)) (depK G y i))
              (OrderedField.add (OrderedField.mul (fK (D.c i)) (depK G y i)) (OrderedField.mul (fK (D.c i)) (depK G y i))) =
              OrderedField.mul (fK (D.z i + D.c i)) (depK G y i) := by
            rw [← OrderedField.right_distrib, ← OrderedField.right_distrib, e2]
          have hda : OrderedField.add (OrderedField.neg (OrderedField.mul (fK (D.z i - D.c i)) (arrK G y i)))
              (OrderedField.neg (OrderedField.mul (fK (D.c i)) (arrK G y i))) =
              OrderedField.neg (OrderedField.mul (fK (D.z i)) (arrK G y i)) := by
            have hneg_add : ∀ a b : K, OrderedField.add (OrderedField.neg a) (OrderedField.neg b) = OrderedField.neg (OrderedField.add a b) := by
              intro a b
              have hz : OrderedField.add (OrderedField.add a b) (OrderedField.add (OrderedField.neg a) (OrderedField.neg b)) = OrderedField.zero := by
                rw [OrderedField.add_assoc, ← OrderedField.add_assoc b, OrderedField.add_comm b, OrderedField.add_assoc (OrderedField.neg a),
                    ← OrderedField.add_assoc, OrderedField.add_right_neg, OrderedField.add_right_neg, OrderedField.add_zero]
              calc OrderedField.add (OrderedField.neg a) (OrderedField.neg b)
                  = OrderedField.add OrderedField.zero _ := (OrderedField.zero_add _).symm
                _ = OrderedField.add (OrderedField.add (OrderedField.neg (OrderedField.add a b)) (OrderedField.add a b)) _ := by rw [OrderedField.add_left_neg]
                _ = OrderedField.add (OrderedField.neg (OrderedField.add a b)) _ := OrderedField.add_assoc _ _ _
                _ = OrderedField.neg (OrderedField.add a b) := by rw [hz, OrderedField.add_zero]
            rw [hneg_add, ← OrderedField.right_distrib, e1]
          calc OrderedField.add
                (OrderedField.add (OrderedField.mul (fK (D.z i - D.c i)) (depK G y i))
                  (OrderedField.neg (OrderedField.mul (fK (D.z i - D.c i)) (arrK G y i))))
                (OrderedField.add
                  (OrderedField.add (OrderedField.mul (fK (D.c i)) (depK G y i)) (OrderedField.mul (fK (D.c i)) (depK G y i)))
                  (OrderedField.neg (OrderedField.mul (fK (D.c i)) (arrK G y i))))
              = OrderedField.add
                (OrderedField.add (OrderedField.mul (fK (D.z i - D.c i)) (depK G y i))
                  (OrderedField.add (OrderedField.mul (fK (D.c i)) (depK G y i)) (OrderedField.mul (fK (D.c i)) (depK G y i))))
                (OrderedField.add (OrderedField.neg (OrderedField.mul (fK (D.z i - D.c i)) (arrK G y i)))
                  (OrderedField.neg (OrderedField.mul (fK (D.c i)) (arrK G y i)))) := by
                rw [OrderedField.add_assoc (OrderedField.mul (fK (D.z i - D.c i)) (depK G y i)),
                    ← OrderedField.add_assoc (OrderedField.neg _),
                    OrderedField.add_comm (OrderedField.neg (OrderedField.mul (fK (D.z i - D.c i)) (arrK G y i))),
                    OrderedField.add_assoc (OrderedField.add (OrderedField.mul (fK (D.c i)) _) _),
                    ← OrderedField.add_assoc (OrderedField.mul (fK (D.z i - D.c i)) (depK G y i))]
            _ = _ := by rw [hdm, hda]
        have hRHS : OrderedField.add
            (OrderedField.mul (fK (D.z i - D.c i)) (OrderedField.ofNatK (X i / 2)))
            (OrderedField.mul (fK (D.c i)) (OrderedField.ofNatK (X i))) =
            fK (D.z i * RatQ.ofNat (X i / 2) + D.c i * RatQ.ofNat ((X i + 1) / 2)) := by
          rw [← OrderedField.ofRat_ofNat (K := K), ← OrderedField.ofRat_ofNat (K := K),
              ← OrderedField.ofRat_mul, ← OrderedField.ofRat_mul, ← OrderedField.ofRat_add]
          congr 1
          have hxsplit : RatQ.ofNat (X i) = RatQ.ofNat (X i / 2) + RatQ.ofNat ((X i + 1) / 2) := by
            rw [← RatQ.ofNat_add]; congr 1; omega
          show (D.z i + -D.c i) * RatQ.ofNat (X i / 2) + D.c i * RatQ.ofNat (X i) = _
          rw [hxsplit, RatQ.left_distrib, RatQ.right_distrib, RatQ.neg_mul]
          rw [← RatQ.add_assoc, RatQ.add_assoc (D.z i * _), RatQ.add_left_neg, RatQ.add_zero]
        rw [hLHS, hRHS] at hsum; exact hsum
    -- Now show `arrK G y t ≤ sumK G.verts lhs_i`!
    have hsum_le : OrderedField.le (OrderedField.sumK G.verts lhs_i) (OrderedField.sumK G.verts rhs_i) :=
      OrderedField.sumK_le hpt
    have hlow : OrderedField.le (arrK G y t) (OrderedField.sumK G.verts lhs_i) := by
      -- Notice `lhs_i i + (if i = t then z_t * a_t else 0) = (if i = t then 0 else (z_i+c_i) m_i) - z_i a_i`!
      -- Better: prove `sumK G.verts (fun i => (if i = t then 0 else (z_i+c_i) * m_i)) ≥ sumK G.verts (fun i => z_i * a_i)`!
      have hdom : OrderedField.le
          (OrderedField.sumK G.verts (fun i => OrderedField.mul (fK (D.z i)) (arrK G y i)))
          (OrderedField.sumK G.verts (fun i => if i = t then OrderedField.zero else OrderedField.mul (fK (D.z i + D.c i)) (depK G y i))) := by
        -- Expand both `arrK` and `depK` as double sums over `u, v ∈ G.verts`!
        have hl : OrderedField.sumK G.verts (fun v => OrderedField.mul (fK (D.z v)) (arrK G y v)) =
            OrderedField.sumK G.verts (fun u => OrderedField.sumK G.verts (fun v =>
              if G.adj u v then OrderedField.mul (fK (D.z v)) (y u v) else OrderedField.zero)) := by
          rw [OrderedField.sumK_swap]
          apply OrderedField.sumK_congr; intro v _
          unfold arrK; rw [← OrderedField.sumK_mul_left]
          apply OrderedField.sumK_congr; intro u _
          split <;> simp [OrderedField.mul_zero]
        have hr : OrderedField.sumK G.verts (fun u => if u = t then OrderedField.zero else OrderedField.mul (fK (D.z u + D.c u)) (depK G y u)) =
            OrderedField.sumK G.verts (fun u => OrderedField.sumK G.verts (fun v =>
              if u = t then OrderedField.zero else if G.adj u v then OrderedField.mul (fK (D.z u + D.c u)) (y u v) else OrderedField.zero)) := by
          apply OrderedField.sumK_congr; intro u _
          by_cases hut : u = t
          · simp [hut, OrderedField.sumK_zero]
          · simp only [hut, ↓reduceIte]; unfold depK; rw [← OrderedField.sumK_mul_left]
            apply OrderedField.sumK_congr; intro v _
            split <;> simp [OrderedField.mul_zero]
        rw [hl, hr]
        refine OrderedField.sumK_le fun u _ => OrderedField.sumK_le fun v _ => ?_
        by_cases hut : u = t
        · subst hut; simp only [↓reduceIte, hy.zero_from_t, OrderedField.mul_zero]
          split <;> exact OrderedField.le_refl _
        · simp only [hut, ↓reduceIte]
          by_cases hadj : G.adj u v
          · simp only [hadj, ↓reduceIte]
            rw [OrderedField.mul_comm (fK (D.z v)), OrderedField.mul_comm (fK (D.z u + D.c u))]
            exact OrderedField.mul_le_mul_of_nonneg_left (OrderedField.ofRat_le (D.edge_ok u v hut hadj)) (hy.nonneg u v)
          · simp only [hadj, ↓reduceIte]; exact OrderedField.le_refl _
      -- Subtract `∑_{i ≠ t} z_i a_i` from both sides: `z_t * a_t ≤ ∑ lhs_i`!
      have hdiff_eq : OrderedField.add (OrderedField.sumK G.verts lhs_i)
          (OrderedField.sumK G.verts (fun i => if i = t then OrderedField.zero else OrderedField.mul (fK (D.z i)) (arrK G y i))) =
          OrderedField.sumK G.verts (fun i => if i = t then OrderedField.zero else OrderedField.mul (fK (D.z i + D.c i)) (depK G y i)) := by
        rw [← OrderedField.sumK_add]
        apply OrderedField.sumK_congr; intro i _
        dsimp only [lhs_i]
        by_cases hit : i = t
        · simp [hit, OrderedField.add_zero]
        · simp only [hit, ↓reduceIte]; unfold OrderedField.sub
          rw [OrderedField.add_assoc, OrderedField.add_left_neg, OrderedField.add_zero]
      have hsplit_t : OrderedField.sumK G.verts (fun i => OrderedField.mul (fK (D.z i)) (arrK G y i)) =
          OrderedField.add (arrK G y t)
            (OrderedField.sumK G.verts (fun i => if i = t then OrderedField.zero else OrderedField.mul (fK (D.z i)) (arrK G y i))) := by
        have h1 : OrderedField.sumK G.verts (fun i => OrderedField.mul (fK (D.z i)) (arrK G y i)) =
            OrderedField.add
              (OrderedField.sumK G.verts (fun i => if i = t then OrderedField.mul (fK (D.z i)) (arrK G y i) else OrderedField.zero))
              (OrderedField.sumK G.verts (fun i => if i = t then OrderedField.zero else OrderedField.mul (fK (D.z i)) (arrK G y i))) := by
          rw [← OrderedField.sumK_add]
          apply OrderedField.sumK_congr; intro i _
          by_cases hit : i = t <;> simp [hit, OrderedField.add_zero, OrderedField.zero_add]
        rw [h1]; congr 1
        have hsingle : ∀ l : List V, l.Nodup → t ∈ l →
            OrderedField.sumK l (fun i => if i = t then OrderedField.mul (fK (D.z i)) (arrK G y i) else OrderedField.zero) =
            arrK G y t := by
          intro l hnd hmem; induction l with
          | nil => cases hmem
          | cons a rest ih =>
            rw [List.nodup_cons] at hnd
            change OrderedField.add (if a = t then OrderedField.mul (fK (D.z a)) (arrK G y a) else OrderedField.zero)
              (OrderedField.sumK rest (fun i => if i = t then OrderedField.mul (fK (D.z i)) (arrK G y i) else OrderedField.zero)) = arrK G y t
            rcases List.mem_cons.mp hmem with rfl | ht
            · simp only [↓reduceIte, D.zt]
              have hz : OrderedField.sumK rest (fun i => if i = t then OrderedField.mul (fK (D.z i)) (arrK G y i) else OrderedField.zero) =
                  OrderedField.zero := by
                rw [OrderedField.sumK_congr (g := fun _ => OrderedField.zero) fun x hx => by
                  have : x ≠ t := fun h => hnd.1 (h ▸ hx); simp [this], OrderedField.sumK_zero]
              rw [hz, OrderedField.add_zero]; dsimp only [fK]; rw [OrderedField.ofRat_one, OrderedField.one_mul]
            · have hne : a ≠ t := fun h => hnd.1 (h ▸ ht)
              simp only [hne, ↓reduceIte, OrderedField.zero_add]; exact ih hnd.2 ht
        exact hsingle G.verts G.nodup (G.complete t)
      rw [hsplit_t, ← hdiff_eq] at hdom
      let S := OrderedField.sumK G.verts (fun i => if i = t then OrderedField.zero else OrderedField.mul (fK (D.z i)) (arrK G y i))
      have hcancel := OrderedField.add_le_add_left hdom (OrderedField.neg S)
      have e1 : OrderedField.add (OrderedField.neg S) (OrderedField.add (arrK G y t) S) = arrK G y t := by
        rw [OrderedField.add_comm (arrK G y t), ← OrderedField.add_assoc, OrderedField.add_left_neg, OrderedField.zero_add]
      have e2 : OrderedField.add (OrderedField.neg S) (OrderedField.add (OrderedField.sumK G.verts lhs_i) S) = OrderedField.sumK G.verts lhs_i := by
        rw [OrderedField.add_comm (OrderedField.sumK G.verts lhs_i), ← OrderedField.add_assoc, OrderedField.add_left_neg, OrderedField.zero_add]
      rwa [e1, e2] at hcancel
    -- Finally, `1 ≤ arrK G y t ≤ sumK rhs_i = ofRat (cost) < 1`: contradiction!
    have h1_le_rhs := OrderedField.le_trans hat (OrderedField.le_trans hlow hsum_le)
    have hrhs_eq : OrderedField.sumK G.verts rhs_i =
        fK (RatQ.sumList G.verts (fun i => if i = t then 0 else D.z i * RatQ.ofNat (X i / 2) + D.c i * RatQ.ofNat ((X i + 1) / 2))) := by
      dsimp only [fK]; rw [← OrderedField.sumK_ofRat]
      apply OrderedField.sumK_congr; intro i _
      dsimp only [rhs_i, fK]; by_cases hit : i = t <;> simp [hit, OrderedField.ofRat_zero]
    rw [hrhs_eq] at h1_le_rhs
    have hlt := OrderedField.ofRat_lt (K := K) D.cost_lt_one
    rw [OrderedField.ofRat_one] at hlt
    exact hlt.2 (OrderedField.le_antisymm hlt.1 h1_le_rhs)

/-- **Strong LP Duality for the Two-Constraint Relaxation:**
    For any board `X` with `X(t) = 0`, EITHER there is a feasible rational flow achieving `a_t ≥ 1`
    (hence feasible in EVERY `OrderedField K`), OR there exists a rational `DualCert G X t`
    (refuting feasibility in EVERY `OrderedField K`)! -/
theorem realFlow_duality (X : Board V) (t : V) (hXt : X t = 0) :
    (∃ y : V → V → RatQ, IsRealFlow G X t y ∧ (1 : RatQ) ≤ arrK G y t) ∨
    Nonempty (DualCert G X t) := by
  -- Enumerate all valid directed arcs `e = (u, v)` with `u ≠ t` and `G.adj u v`.
  let allPairs : List (V × V) := G.verts.flatMap (fun u => G.verts.map (fun v => (u, v)))
  let arcs : List (V × V) := allPairs.filter (fun p => decide (p.1 ≠ t ∧ G.adj p.1 p.2))
  have harcs_nd : arcs.Nodup := by
    have hfil : ∀ (l : List (V × V)) (p : V × V → Bool), l.Nodup → (l.filter p).Nodup := by
      intro l p hl; induction l with
      | nil => simp
      | cons a rest ih =>
        rw [List.nodup_cons] at hl; rw [List.filter_cons]; cases p a
        · exact ih hl.2
        · simp only [↓reduceIte, List.nodup_cons]
          exact ⟨fun hm => hl.1 (List.mem_filter.mp hm).1, ih hl.2⟩
    apply hfil
    exact (Cart G G).nodup
  have hmem_arcs : ∀ u v, (u, v) ∈ arcs ↔ u ≠ t ∧ G.adj u v := by
    intro u v; simp only [arcs, allPairs, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨List.mem_flatMap.mpr ⟨u, G.complete u, List.mem_map.mpr ⟨v, G.complete v, rfl⟩⟩, h⟩
  let m := arcs.length
  let nonT : List V := G.verts.filter (fun i => decide (i ≠ t))
  have hnonT_nd : nonT.Nodup := by
    have hfil : ∀ (l : List V) (p : V → Bool), l.Nodup → (l.filter p).Nodup := by
      intro l p hl; induction l with
      | nil => simp
      | cons a rest ih =>
        rw [List.nodup_cons] at hl; rw [List.filter_cons]; cases p a
        · exact ih hl.2
        · simp only [↓reduceIte, List.nodup_cons]
          exact ⟨fun hm => hl.1 (List.mem_filter.mp hm).1, ih hl.2⟩
    exact hfil _ _ G.nodup
  have hmem_nonT : ∀ i, i ∈ nonT ↔ i ≠ t := fun i => by
    simp [nonT, G.complete i]
  -- Build the exact `LinIneq m` system:
  -- Block 1 (len `nonT.length`): `m_i - a_i ≤ ⌊X i / 2⌋` for `i ∈ nonT`
  -- Block 2 (len `nonT.length`): `2m_i - a_i ≤ X i` for `i ∈ nonT`
  -- Block 3 (len `m`): `-y_e ≤ 0` for `e : Fin m`
  -- Block 4 (len `1`): `-a_t ≤ -1`
  let ineqPar : V → LinIneq m := fun i =>
    ⟨fun e => (if (arcs.get e).1 = i then (1 : RatQ) else 0) + (if (arcs.get e).2 = i then (-1 : RatQ) else 0),
     RatQ.ofNat (X i / 2)⟩
  let ineqMass : V → LinIneq m := fun i =>
    ⟨fun e => (if (arcs.get e).1 = i then RatQ.ofNat 2 else 0) + (if (arcs.get e).2 = i then (-1 : RatQ) else 0),
     RatQ.ofNat (X i)⟩
  let ineqNN : Fin m → LinIneq m := fun e0 =>
    ⟨fun e => if e = e0 then (-1 : RatQ) else 0, 0⟩
  let ineqTarget : LinIneq m :=
    ⟨fun e => if (arcs.get e).2 = t then (-1 : RatQ) else 0, -1⟩
  let sys : List (LinIneq m) :=
    nonT.map ineqPar ++ nonT.map ineqMass ++ (List.finRange m).map ineqNN ++ [ineqTarget]
  -- Helper: evaluate `depK` and `arrK` from an arc-vector `v : Fin m → RatQ`!
  let toFlow (v : Fin m → RatQ) : V → V → RatQ := fun a b =>
    RatQ.sumList (List.finRange m) (fun e => if arcs.get e = (a, b) then v e else 0)
  have htoFlow_arc : ∀ (v : Fin m → RatQ) (e0 : Fin m), toFlow v (arcs.get e0).1 (arcs.get e0).2 = v e0 := by
    intro v e0; unfold toFlow
    have hcongr : RatQ.sumList (List.finRange m) (fun e => if arcs.get e = ((arcs.get e0).1, (arcs.get e0).2) then v e else 0) =
        RatQ.sumList (List.finRange m) (fun e => if e = e0 then v e0 else 0) := by
      apply RatQ.sumList_congr; intro e _
      by_cases h : e = e0
      · subst h; simp
      · have hne : arcs.get e ≠ ((arcs.get e0).1, (arcs.get e0).2) := fun heq => h (RatQ.nodup_get_inj harcs_nd (by simpa using heq))
        rw [ite_eq_right_iff.mpr (fun he => absurd he hne), ite_eq_right_iff.mpr (fun he => absurd he h)]
    rw [hcongr, RatQ.sumList_single (List.nodup_finRange m) (List.mem_finRange e0)]
  have htoFlow_non : ∀ (v : Fin m → RatQ) (a b : V), (a, b) ∉ arcs → toFlow v a b = 0 := by
    intro v a b hnm; unfold toFlow
    rw [RatQ.sumList_congr (g := fun _ => 0) fun e _ => by
      have : arcs.get e ≠ (a, b) := fun h => hnm (h ▸ List.get_mem arcs e)
      simp only [this, ↓reduceIte], RatQ.sumList_zero]
  have hdep_eq : ∀ (v : Fin m → RatQ) (i : V),
      depK G (toFlow v) i = RatQ.sumList (List.finRange m) (fun e => if (arcs.get e).1 = i then v e else 0) := by
    intro v i
    unfold depK; rw [OrderedField.sumK_ratQ_eq]
    change RatQ.sumList G.verts (fun j => if G.adj i j then toFlow v i j else 0) = _
    have h1 : RatQ.sumList G.verts (fun j => if G.adj i j then toFlow v i j else 0) =
        RatQ.sumList G.verts (fun j => RatQ.sumList (List.finRange m) (fun e =>
          if G.adj i j ∧ arcs.get e = (i, j) then v e else 0)) := by
      apply RatQ.sumList_congr; intro j _
      by_cases hadj : G.adj i j
      · simp only [hadj, true_and, ↓reduceIte]; rfl
      · simp only [hadj, false_and, ↓reduceIte, RatQ.sumList_zero]
    rw [h1, RatQ.sumList_swap]
    apply RatQ.sumList_congr; intro e _
    have he := (hmem_arcs (arcs.get e).1 (arcs.get e).2).mp (List.get_mem arcs e)
    by_cases h1i : (arcs.get e).1 = i
    · simp only [h1i, ↓reduceIte]
      have hc : RatQ.sumList G.verts (fun j => if G.adj i j ∧ arcs.get e = (i, j) then v e else 0) =
          RatQ.sumList G.verts (fun j => if j = (arcs.get e).2 then v e else 0) := by
        apply RatQ.sumList_congr; intro j _
        by_cases hj : j = (arcs.get e).2
        · subst hj
          have hadj' : G.adj i (arcs.get e).2 := h1i ▸ he.2
          have hp : arcs.get e = (i, (arcs.get e).2) := Prod.ext h1i rfl
          rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨hadj', hp⟩ hn), ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
        · have hp : arcs.get e ≠ (i, j) := fun h => hj (congrArg Prod.snd h).symm
          rw [ite_eq_right_iff.mpr (fun h => absurd h.2 hp), ite_eq_right_iff.mpr (fun h => absurd h hj)]
      rw [hc, RatQ.sumList_single G.nodup (G.complete _)]
    · simp only [h1i, ↓reduceIte]
      rw [RatQ.sumList_congr (g := fun _ => 0) fun j _ => by
        have hp : arcs.get e ≠ (i, j) := fun h => h1i (congrArg Prod.fst h)
        simp only [hp, and_false, ↓reduceIte], RatQ.sumList_zero]
  have harr_eq : ∀ (v : Fin m → RatQ) (i : V),
      arrK G (toFlow v) i = RatQ.sumList (List.finRange m) (fun e => if (arcs.get e).2 = i then v e else 0) := by
    intro v i
    unfold arrK; rw [OrderedField.sumK_ratQ_eq]
    change RatQ.sumList G.verts (fun j => if G.adj j i then toFlow v j i else 0) = _
    have h1 : RatQ.sumList G.verts (fun j => if G.adj j i then toFlow v j i else 0) =
        RatQ.sumList G.verts (fun j => RatQ.sumList (List.finRange m) (fun e =>
          if G.adj j i ∧ arcs.get e = (j, i) then v e else 0)) := by
      apply RatQ.sumList_congr; intro j _
      by_cases hadj : G.adj j i
      · simp only [hadj, true_and, ↓reduceIte]; rfl
      · simp only [hadj, false_and, ↓reduceIte, RatQ.sumList_zero]
    rw [h1, RatQ.sumList_swap]
    apply RatQ.sumList_congr; intro e _
    have he := (hmem_arcs (arcs.get e).1 (arcs.get e).2).mp (List.get_mem arcs e)
    by_cases h2i : (arcs.get e).2 = i
    · simp only [h2i, ↓reduceIte]
      have hc : RatQ.sumList G.verts (fun j => if G.adj j i ∧ arcs.get e = (j, i) then v e else 0) =
          RatQ.sumList G.verts (fun j => if j = (arcs.get e).1 then v e else 0) := by
        apply RatQ.sumList_congr; intro j _
        by_cases hj : j = (arcs.get e).1
        · subst hj
          have hadj' : G.adj (arcs.get e).1 i := h2i ▸ he.2
          have hp : arcs.get e = ((arcs.get e).1, i) := Prod.ext rfl h2i
          rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨hadj', hp⟩ hn), ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
        · have hp : arcs.get e ≠ (j, i) := fun h => hj (congrArg Prod.fst h).symm
          rw [ite_eq_right_iff.mpr (fun h => absurd h.2 hp), ite_eq_right_iff.mpr (fun h => absurd h hj)]
      rw [hc, RatQ.sumList_single G.nodup (G.complete _)]
    · simp only [h2i, ↓reduceIte]
      rw [RatQ.sumList_congr (g := fun _ => 0) fun j _ => by
        have hp : arcs.get e ≠ (j, i) := fun h => h2i (congrArg Prod.snd h)
        simp only [hp, and_false, ↓reduceIte], RatQ.sumList_zero]
  -- Apply constructive Farkas' Lemma!
  rcases farkas_lemma m sys with ⟨v, hsat⟩ | ⟨w, hw_nn, hw_col, hw_rhs⟩
  · -- Feasible rational flow!
    left
    refine ⟨toFlow v, ?_, ?_⟩
    · have hv_nn : ∀ e : Fin m, (0 : RatQ) ≤ v e := by
        intro e
        have hm_nn : ineqNN e ∈ sys := by
          apply List.mem_append_left; apply List.mem_append_right
          exact List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩
        have hs := hsat (ineqNN e) hm_nn
        have hs' : RatQ.sumList (List.finRange m) (fun e' => (if e' = e then (-1 : RatQ) else 0) * v e') ≤ 0 := hs
        have hc : RatQ.sumList (List.finRange m) (fun e' => (if e' = e then (-1 : RatQ) else 0) * v e') = -v e := by
          have h1 : RatQ.sumList (List.finRange m) (fun e' => (if e' = e then (-1 : RatQ) else 0) * v e') =
              RatQ.sumList (List.finRange m) (fun e' => if e' = e then -v e else 0) :=
            RatQ.sumList_congr fun e' _ => by
              by_cases h : e' = e
              · subst h; simp [RatQ.neg_mul, RatQ.one_mul]
              · simp [h, RatQ.zero_mul]
          rw [h1, RatQ.sumList_single (List.nodup_finRange m) (List.mem_finRange e)]
        rw [hc] at hs'
        have h2 := RatQ.neg_le_neg hs'; rw [RatQ.neg_neg] at h2
        have hz : -(0 : RatQ) = 0 := RatQ.neg_zero
        rwa [hz] at h2
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro a b; exact RatQ.sumList_nonneg fun e _ => by split; exact hv_nn e; exact RatQ.le_refl 0
      · intro a b hna; exact htoFlow_non v a b (fun h => hna ((hmem_arcs a b).mp h).2)
      · intro b; exact htoFlow_non v t b (fun h => ((hmem_arcs t b).mp h).1 rfl)
      · intro i hit
        have hm_p : ineqPar i ∈ sys := by
          apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
          exact List.mem_map.mpr ⟨i, (hmem_nonT i).mpr hit, rfl⟩
        have hs := hsat (ineqPar i) hm_p
        rw [OrderedField.ofNatK_ratQ_eq]; show depK G (toFlow v) i - arrK G (toFlow v) i ≤ RatQ.ofNat (X i / 2)
        rw [hdep_eq, harr_eq]
        have heq : dotQ (ineqPar i).coeffs v =
            RatQ.sumList (List.finRange m) (fun e => if (arcs.get e).1 = i then v e else 0) -
            RatQ.sumList (List.finRange m) (fun e => if (arcs.get e).2 = i then v e else 0) := by
          unfold dotQ; dsimp only [ineqPar]
          have h1 : RatQ.sumList (List.finRange m) (fun e => ((if (arcs.get e).1 = i then (1 : RatQ) else 0) + (if (arcs.get e).2 = i then (-1 : RatQ) else 0)) * v e) =
              RatQ.sumList (List.finRange m) (fun e => (if (arcs.get e).1 = i then v e else 0) + (-1 : RatQ) * (if (arcs.get e).2 = i then v e else 0)) :=
            RatQ.sumList_congr fun e _ => by
              rw [RatQ.right_distrib]; congr 1
              · split <;> simp [RatQ.one_mul, RatQ.zero_mul]
              · split <;> simp [RatQ.mul_zero, RatQ.zero_mul]
          rw [h1, RatQ.sumList_add, RatQ.sumList_mul_left, RatQ.neg_mul, RatQ.one_mul]; rfl
        rwa [heq] at hs
      · intro i hit
        have hm_m : ineqMass i ∈ sys := by
          apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
          exact List.mem_map.mpr ⟨i, (hmem_nonT i).mpr hit, rfl⟩
        have hs := hsat (ineqMass i) hm_m
        rw [OrderedField.ofNatK_ratQ_eq]; show (depK G (toFlow v) i + depK G (toFlow v) i) - arrK G (toFlow v) i ≤ RatQ.ofNat (X i)
        rw [hdep_eq, harr_eq]
        have heq : dotQ (ineqMass i).coeffs v =
            (RatQ.sumList (List.finRange m) (fun e => if (arcs.get e).1 = i then v e else 0) +
             RatQ.sumList (List.finRange m) (fun e => if (arcs.get e).1 = i then v e else 0)) -
            RatQ.sumList (List.finRange m) (fun e => if (arcs.get e).2 = i then v e else 0) := by
          unfold dotQ; dsimp only [ineqMass]
          have h2 : RatQ.ofNat 2 = (1 : RatQ) + 1 := RatQ.ofNat_add 1 1
          have h1 : RatQ.sumList (List.finRange m) (fun e => ((if (arcs.get e).1 = i then RatQ.ofNat 2 else 0) + (if (arcs.get e).2 = i then (-1 : RatQ) else 0)) * v e) =
              RatQ.sumList (List.finRange m) (fun e => ((if (arcs.get e).1 = i then v e else 0) + (if (arcs.get e).1 = i then v e else 0)) + (-1 : RatQ) * (if (arcs.get e).2 = i then v e else 0)) :=
            RatQ.sumList_congr fun e _ => by
              rw [RatQ.right_distrib]; congr 1
              · split
                · rw [h2, RatQ.right_distrib, RatQ.one_mul]
                · simp [RatQ.zero_mul, RatQ.add_zero]
              · split <;> simp [RatQ.mul_zero, RatQ.zero_mul]
          rw [h1, RatQ.sumList_add, RatQ.sumList_add, RatQ.sumList_mul_left, RatQ.neg_mul, RatQ.one_mul]; rfl
        rwa [heq] at hs
    · -- Target arrival `1 ≤ arrK G (toFlow v) t`!
      have hm_t : ineqTarget ∈ sys := List.mem_append_right _ (List.Mem.head [])
      have hs : RatQ.sumList (List.finRange m) (fun e => (if (arcs.get e).2 = t then (-1 : RatQ) else 0) * v e) ≤ -1 :=
        hsat ineqTarget hm_t
      have h1 : RatQ.sumList (List.finRange m) (fun e => (if (arcs.get e).2 = t then (-1 : RatQ) else 0) * v e) =
          -arrK G (toFlow v) t := by
        rw [harr_eq]
        have h2 : RatQ.sumList (List.finRange m) (fun e => (if (arcs.get e).2 = t then (-1 : RatQ) else 0) * v e) =
            RatQ.sumList (List.finRange m) (fun e => (-1 : RatQ) * (if (arcs.get e).2 = t then v e else 0)) :=
          RatQ.sumList_congr fun e _ => by split <;> simp [RatQ.mul_zero, RatQ.zero_mul]
        rw [h2, RatQ.sumList_mul_left, RatQ.neg_mul, RatQ.one_mul]
      rw [h1] at hs
      have h2 := RatQ.neg_le_neg hs; rwa [RatQ.neg_neg, RatQ.neg_neg] at h2
  · -- Infeasible: extract `DualCert G X t` from Farkas vector `w`!
    right
    let K1 := nonT.length
    have hsys_len : sys.length = K1 + K1 + m + 1 := by
      simp [sys, K1]; omega
    let wPar : Fin K1 → RatQ := fun i => w ⟨i.val, by omega⟩
    let wMass : Fin K1 → RatQ := fun i => w ⟨K1 + i.val, by omega⟩
    let wNN : Fin m → RatQ := fun e => w ⟨K1 + K1 + e.val, by omega⟩
    let gamma : RatQ := w ⟨K1 + K1 + m, by omega⟩
    -- Helper: split `sumList (List.finRange sys.length)` into the 4 blocks!
    have hblock_split : ∀ (f : Fin sys.length → RatQ),
        RatQ.sumList (List.finRange sys.length) f =
        RatQ.sumList (List.finRange K1) (fun i => f ⟨i.val, by omega⟩) +
        RatQ.sumList (List.finRange K1) (fun i => f ⟨K1 + i.val, by omega⟩) +
        RatQ.sumList (List.finRange m) (fun e => f ⟨K1 + K1 + e.val, by omega⟩) +
        f ⟨K1 + K1 + m, by omega⟩ := by
      intro f
      have hfin_snoc : ∀ (n : Nat) (h : Fin (n + 1) → RatQ),
          RatQ.sumList (List.finRange (n + 1)) h =
          RatQ.sumList (List.finRange n) (fun i => h ⟨i.val, by omega⟩) + h ⟨n, Nat.lt_succ_self n⟩ := by
        intro n; induction n with
        | zero => intro h; simp [List.finRange_succ, RatQ.sumList_cons, RatQ.sumList_nil, RatQ.add_zero, RatQ.zero_add]
        | succ r ihr =>
          intro h
          have hm1 : ∀ (l : List (Fin (r + 1))) (q : Fin (r + 2) → RatQ),
              RatQ.sumList (l.map Fin.succ) q = RatQ.sumList l (fun x => q x.succ) := by
            intro l q; induction l with
            | nil => rfl
            | cons x t ihl => rw [List.map_cons, RatQ.sumList_cons, RatQ.sumList_cons, ihl]
          have hm2 : ∀ (l : List (Fin r)) (q : Fin (r + 1) → RatQ),
              RatQ.sumList (l.map Fin.succ) q = RatQ.sumList l (fun x => q x.succ) := by
            intro l q; induction l with
            | nil => rfl
            | cons x t ihl => rw [List.map_cons, RatQ.sumList_cons, RatQ.sumList_cons, ihl]
          have hL : List.finRange (r + 2) = 0 :: (List.finRange (r + 1)).map Fin.succ := List.finRange_succ
          have hR : List.finRange (r + 1) = 0 :: (List.finRange r).map Fin.succ := List.finRange_succ
          rw [hL, RatQ.sumList_cons, hm1, ihr (fun x => h x.succ), hR, RatQ.sumList_cons, hm2, RatQ.add_assoc]; rfl
      have hsplit2 : ∀ (a b : Nat) (g : Fin (a + b) → RatQ),
          RatQ.sumList (List.finRange (a + b)) g =
          RatQ.sumList (List.finRange a) (fun i => g ⟨i.val, by omega⟩) +
          RatQ.sumList (List.finRange b) (fun j => g ⟨a + j.val, by omega⟩) := by
        intro a b; induction b with
        | zero => intro g; simp [RatQ.sumList_nil, RatQ.add_zero]
        | succ k ih =>
          intro g
          have h1 := hfin_snoc (a + k) (fun x => g ⟨x.val, by omega⟩)
          have h2 := hfin_snoc k (fun j => g ⟨a + j.val, by omega⟩)
          have h3 := ih (fun x => g ⟨x.val, by omega⟩)
          change RatQ.sumList (List.finRange ((a + k) + 1)) (fun x => g ⟨x.val, by omega⟩) = _
          rw [h1, h2, h3, RatQ.add_assoc]
      have hcast : ∀ (n1 n2 : Nat) (he : n1 = n2) (g : Fin n1 → RatQ),
          RatQ.sumList (List.finRange n1) g = RatQ.sumList (List.finRange n2) (fun i => g ⟨i.val, he ▸ i.isLt⟩) := by
        intro n1 n2 he g; subst he; rfl
      rw [hcast sys.length (K1 + K1 + m + 1) hsys_len f]
      rw [hsplit2 (K1 + K1 + m) 1, hsplit2 (K1 + K1) m, hsplit2 K1 K1]
      simp [List.finRange_succ, RatQ.sumList_cons, RatQ.sumList_nil, RatQ.add_zero]
    -- Identify `sys.get` on each of the 4 blocks!
    have hget1 : ∀ i : Fin K1, sys.get ⟨i.val, by omega⟩ = ineqPar (nonT.get i) := by
      intro i
      have hi : i.val < (nonT.map ineqPar).length := by simp [K1]
      have h1 : (nonT.map ineqPar ++ nonT.map ineqMass ++ (List.finRange m).map ineqNN ++ [ineqTarget])[i.val]'(by simp [K1]; omega) =
          (nonT.map ineqPar)[i.val]'hi := by
        rw [List.getElem_append_left (by simp [K1]; omega), List.getElem_append_left (by simp [K1]; omega),
            List.getElem_append_left hi]
      change sys[i.val]'(by omega) = _
      dsimp only [sys]; rw [h1, List.getElem_map]; rfl
    have hget2 : ∀ i : Fin K1, sys.get ⟨K1 + i.val, by omega⟩ = ineqMass (nonT.get i) := by
      intro i
      have h1 : (nonT.map ineqPar ++ nonT.map ineqMass ++ (List.finRange m).map ineqNN ++ [ineqTarget])[K1 + i.val]'(by simp [K1]; omega) =
          (nonT.map ineqMass)[i.val]'(by simp [K1]) := by
        rw [List.getElem_append_left (by simp [K1]; omega), List.getElem_append_left (by simp [K1]),
            List.getElem_append_right (by simp [K1])]
        congr 1; simp [K1]
      change sys[K1 + i.val]'(by omega) = _
      dsimp only [sys]; rw [h1, List.getElem_map]; rfl
    have hget3 : ∀ e : Fin m, sys.get ⟨K1 + K1 + e.val, by omega⟩ = ineqNN e := by
      intro e
      have h1 : (nonT.map ineqPar ++ nonT.map ineqMass ++ (List.finRange m).map ineqNN ++ [ineqTarget])[K1 + K1 + e.val]'(by simp [K1]; omega) =
          ((List.finRange m).map ineqNN)[e.val]'(by simp) := by
        rw [List.getElem_append_left (by simp [K1]; omega), List.getElem_append_right (by simp [K1])]
        congr 1; simp [K1]
      change sys[K1 + K1 + e.val]'(by omega) = _
      dsimp only [sys]; rw [h1, List.getElem_map, List.getElem_finRange]; rfl
    have hget4 : sys.get ⟨K1 + K1 + m, by omega⟩ = ineqTarget := by
      have h1 : (nonT.map ineqPar ++ nonT.map ineqMass ++ (List.finRange m).map ineqNN ++ [ineqTarget])[K1 + K1 + m]'(by simp [K1]; omega) =
          ([ineqTarget])[0]'(by simp) := by
        rw [List.getElem_append_right (by simp [K1]; omega)]
        congr 1; simp [K1]; omega
      change sys[K1 + K1 + m]'(by omega) = _
      dsimp only [sys]; rw [h1]; rfl
    -- Map `wPar, wMass` to vertex functions `α, β : V → RatQ` (0 at `t`).
    let alpha : V → RatQ := fun v => RatQ.sumList (List.finRange K1) (fun i => if nonT.get i = v then wPar i else 0)
    let beta : V → RatQ := fun v => RatQ.sumList (List.finRange K1) (fun i => if nonT.get i = v then wMass i else 0)
    have halpha_nn : ∀ v, (0 : RatQ) ≤ alpha v := fun v =>
      RatQ.sumList_nonneg fun i _ => by split; exact hw_nn _; exact RatQ.le_refl 0
    have hbeta_nn : ∀ v, (0 : RatQ) ≤ beta v := fun v =>
      RatQ.sumList_nonneg fun i _ => by split; exact hw_nn _; exact RatQ.le_refl 0
    have halpha_get : ∀ i : Fin K1, alpha (nonT.get i) = wPar i := by
      intro i; dsimp only [alpha]
      have hc : RatQ.sumList (List.finRange K1) (fun k => if nonT.get k = nonT.get i then wPar k else 0) =
          RatQ.sumList (List.finRange K1) (fun k => if k = i then wPar i else 0) :=
        RatQ.sumList_congr fun k _ => by
          by_cases h : k = i
          · subst h; simp
          · have hne : nonT.get k ≠ nonT.get i := fun heq => h (RatQ.nodup_get_inj hnonT_nd heq)
            rw [ite_eq_right_iff.mpr (fun he => absurd he hne), ite_eq_right_iff.mpr (fun he => absurd he h)]
      rw [hc, RatQ.sumList_single (List.nodup_finRange K1) (List.mem_finRange i)]
    have hbeta_get : ∀ i : Fin K1, beta (nonT.get i) = wMass i := by
      intro i; dsimp only [beta]
      have hc : RatQ.sumList (List.finRange K1) (fun k => if nonT.get k = nonT.get i then wMass k else 0) =
          RatQ.sumList (List.finRange K1) (fun k => if k = i then wMass i else 0) :=
        RatQ.sumList_congr fun k _ => by
          by_cases h : k = i
          · subst h; simp
          · have hne : nonT.get k ≠ nonT.get i := fun heq => h (RatQ.nodup_get_inj hnonT_nd heq)
            rw [ite_eq_right_iff.mpr (fun he => absurd he hne), ite_eq_right_iff.mpr (fun he => absurd he h)]
      rw [hc, RatQ.sumList_single (List.nodup_finRange K1) (List.mem_finRange i)]
    have halpha_t : alpha t = 0 := by
      dsimp only [alpha]
      rw [RatQ.sumList_congr (g := fun _ => 0) fun i _ => by
        have hne : nonT.get i ≠ t := (hmem_nonT _).mp (List.get_mem nonT i); rw [ite_eq_right_iff.mpr (fun he => absurd he hne)], RatQ.sumList_zero]
    have hbeta_t : beta t = 0 := by
      dsimp only [beta]
      rw [RatQ.sumList_congr (g := fun _ => 0) fun i _ => by
        have hne : nonT.get i ≠ t := (hmem_nonT _).mp (List.get_mem nonT i); rw [ite_eq_right_iff.mpr (fun he => absurd he hne)], RatQ.sumList_zero]
    -- Evaluate the RHS inequality from `hw_rhs`!
    have hrhs_eval : RatQ.sumList (List.finRange K1) (fun i => wPar i * RatQ.ofNat (X (nonT.get i) / 2)) +
        RatQ.sumList (List.finRange K1) (fun i => wMass i * RatQ.ofNat (X (nonT.get i))) < gamma := by
      rw [hblock_split] at hw_rhs
      have hb1 : RatQ.sumList (List.finRange K1) (fun i => w ⟨i.val, by omega⟩ * (sys.get ⟨i.val, by omega⟩).rhs) =
          RatQ.sumList (List.finRange K1) (fun i => wPar i * RatQ.ofNat (X (nonT.get i) / 2)) :=
        RatQ.sumList_congr fun i _ => by rw [hget1 i]
      have hb2 : RatQ.sumList (List.finRange K1) (fun i => w ⟨K1 + i.val, by omega⟩ * (sys.get ⟨K1 + i.val, by omega⟩).rhs) =
          RatQ.sumList (List.finRange K1) (fun i => wMass i * RatQ.ofNat (X (nonT.get i))) :=
        RatQ.sumList_congr fun i _ => by rw [hget2 i]
      have hb3 : RatQ.sumList (List.finRange m) (fun e => w ⟨K1 + K1 + e.val, by omega⟩ * (sys.get ⟨K1 + K1 + e.val, by omega⟩).rhs) = 0 := by
        rw [RatQ.sumList_congr (g := fun _ => 0) fun e _ => by rw [hget3 e]; exact RatQ.mul_zero _, RatQ.sumList_zero]
      have hb4 : w ⟨K1 + K1 + m, by omega⟩ * (sys.get ⟨K1 + K1 + m, by omega⟩).rhs = -gamma := by
        rw [hget4]; change gamma * (-1 : RatQ) = -gamma; rw [RatQ.mul_neg, RatQ.mul_one]
      rw [hb1, hb2, hb3, hb4, RatQ.add_zero] at hw_rhs
      have hadd := RatQ.add_lt_add_of_le_of_lt (RatQ.le_refl gamma) hw_rhs
      rw [RatQ.add_zero] at hadd
      have el : gamma + (RatQ.sumList (List.finRange K1) (fun i => wPar i * RatQ.ofNat (X (nonT.get i) / 2)) +
          RatQ.sumList (List.finRange K1) (fun i => wMass i * RatQ.ofNat (X (nonT.get i))) + -gamma) =
          RatQ.sumList (List.finRange K1) (fun i => wPar i * RatQ.ofNat (X (nonT.get i) / 2)) +
          RatQ.sumList (List.finRange K1) (fun i => wMass i * RatQ.ofNat (X (nonT.get i))) := by
        rw [RatQ.add_comm _ (-gamma), ← RatQ.add_assoc, RatQ.add_right_neg, RatQ.zero_add]
      rwa [el] at hadd
    have hgamma_pos : (0 : RatQ) < gamma := by
      have hnn1 : (0 : RatQ) ≤ RatQ.sumList (List.finRange K1) (fun i => wPar i * RatQ.ofNat (X (nonT.get i) / 2)) :=
        RatQ.sumList_nonneg fun i _ => RatQ.mul_nonneg (hw_nn _) (RatQ.ofNat_nonneg _)
      have hnn2 : (0 : RatQ) ≤ RatQ.sumList (List.finRange K1) (fun i => wMass i * RatQ.ofNat (X (nonT.get i))) :=
        RatQ.sumList_nonneg fun i _ => RatQ.mul_nonneg (hw_nn _) (RatQ.ofNat_nonneg _)
      have hnn := RatQ.add_le_add hnn1 hnn2; rw [RatQ.add_zero] at hnn
      exact RatQ.lt_of_le_of_lt hnn hrhs_eval
    -- Evaluate each column equation `hw_col e` for arc `e = (u, v)` (`u ≠ t`, `G.adj u v`)!
    have hedge_dual : ∀ u v, u ≠ t → G.adj u v →
        (if v = t then gamma else alpha v + beta v) ≤ alpha u + (beta u + beta u) := by
      intro u v hut hadj
      rcases List.mem_iff_get.mp ((hmem_arcs u v).mpr ⟨hut, hadj⟩) with ⟨e, he⟩
      have hcol := hw_col e
      rw [hblock_split] at hcol
      have hb1 : RatQ.sumList (List.finRange K1) (fun i => w ⟨i.val, by omega⟩ * (sys.get ⟨i.val, by omega⟩).coeffs e) =
          alpha u - alpha v := by
        have hc : RatQ.sumList (List.finRange K1) (fun i => w ⟨i.val, by omega⟩ * (sys.get ⟨i.val, by omega⟩).coeffs e) =
            RatQ.sumList (List.finRange K1) (fun i => (if nonT.get i = u then wPar i else 0) +
              (-1 : RatQ) * (if nonT.get i = v then wPar i else 0)) :=
          RatQ.sumList_congr fun i _ => by
            rw [hget1 i]; dsimp only [ineqPar]; rw [he, RatQ.left_distrib]; congr 1
            · by_cases h : u = nonT.get i
              · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), ite_eq_left_iff.mpr (fun hn => absurd h.symm hn), RatQ.mul_one]
              · rw [ite_eq_right_iff.mpr (fun he => absurd he h), ite_eq_right_iff.mpr (fun he => absurd he (Ne.symm h)), RatQ.mul_zero]
            · by_cases h : v = nonT.get i
              · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), ite_eq_left_iff.mpr (fun hn => absurd h.symm hn), RatQ.mul_neg, RatQ.neg_mul, RatQ.mul_one, RatQ.one_mul]
              · rw [ite_eq_right_iff.mpr (fun he => absurd he h), ite_eq_right_iff.mpr (fun he => absurd he (Ne.symm h)), RatQ.mul_zero, RatQ.mul_zero]
        rw [hc, RatQ.sumList_add, RatQ.sumList_mul_left, RatQ.neg_mul, RatQ.one_mul]; rfl
      have hb2 : RatQ.sumList (List.finRange K1) (fun i => w ⟨K1 + i.val, by omega⟩ * (sys.get ⟨K1 + i.val, by omega⟩).coeffs e) =
          (beta u + beta u) - beta v := by
        have h2 : RatQ.ofNat 2 = (1 : RatQ) + 1 := RatQ.ofNat_add 1 1
        have hc : RatQ.sumList (List.finRange K1) (fun i => w ⟨K1 + i.val, by omega⟩ * (sys.get ⟨K1 + i.val, by omega⟩).coeffs e) =
            RatQ.sumList (List.finRange K1) (fun i => ((if nonT.get i = u then wMass i else 0) + (if nonT.get i = u then wMass i else 0)) +
              (-1 : RatQ) * (if nonT.get i = v then wMass i else 0)) :=
          RatQ.sumList_congr fun i _ => by
            rw [hget2 i]; dsimp only [ineqMass]; rw [he, RatQ.left_distrib]; congr 1
            · by_cases h : u = nonT.get i
              · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), ite_eq_left_iff.mpr (fun hn => absurd h.symm hn), h2, RatQ.left_distrib, RatQ.mul_one]
              · rw [ite_eq_right_iff.mpr (fun he => absurd he h), ite_eq_right_iff.mpr (fun he => absurd he (Ne.symm h)), RatQ.mul_zero, RatQ.add_zero]
            · by_cases h : v = nonT.get i
              · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), ite_eq_left_iff.mpr (fun hn => absurd h.symm hn), RatQ.mul_neg, RatQ.neg_mul, RatQ.mul_one, RatQ.one_mul]
              · rw [ite_eq_right_iff.mpr (fun he => absurd he h), ite_eq_right_iff.mpr (fun he => absurd he (Ne.symm h)), RatQ.mul_zero, RatQ.mul_zero]
        rw [hc, RatQ.sumList_add, RatQ.sumList_add, RatQ.sumList_mul_left, RatQ.neg_mul, RatQ.one_mul]; rfl
      have hb3 : RatQ.sumList (List.finRange m) (fun e' => w ⟨K1 + K1 + e'.val, by omega⟩ * (sys.get ⟨K1 + K1 + e'.val, by omega⟩).coeffs e) =
          -wNN e := by
        have hc : RatQ.sumList (List.finRange m) (fun e' => w ⟨K1 + K1 + e'.val, by omega⟩ * (sys.get ⟨K1 + K1 + e'.val, by omega⟩).coeffs e) =
            RatQ.sumList (List.finRange m) (fun e' => if e' = e then -wNN e else 0) :=
          RatQ.sumList_congr fun e' _ => by
            rw [hget3 e']; dsimp only [ineqNN]
            by_cases h : e = e'
            · subst h; simp [wNN, RatQ.mul_neg, RatQ.mul_one]
            · simp [h, Ne.symm h, RatQ.mul_zero]
        rw [hc, RatQ.sumList_single (List.nodup_finRange m) (List.mem_finRange e)]
      have hb4 : w ⟨K1 + K1 + m, by omega⟩ * (sys.get ⟨K1 + K1 + m, by omega⟩).coeffs e =
          if v = t then -gamma else 0 := by
        rw [hget4]; dsimp only [ineqTarget]; rw [he]
        by_cases hvt : v = t
        · simp [hvt, gamma, RatQ.mul_neg, RatQ.mul_one]
        · simp [hvt, RatQ.mul_zero]
      rw [hb1, hb2, hb3, hb4] at hcol
      have hwnn : (0 : RatQ) ≤ wNN e := hw_nn _
      -- Rearrange `hcol` (`(αu - αv) + (2βu - βv) - wNN e - [v=t]γ = 0`)!
      by_cases hvt : v = t
      · subst hvt; simp only [↓reduceIte, halpha_t, hbeta_t] at hcol ⊢
        have hzero : -(0 : RatQ) = 0 := RatQ.neg_zero
        have heq : (alpha u + (beta u + beta u)) - gamma = wNN e := by
          change (alpha u + -0) + ((beta u + beta u) + -0) + -wNN e + -gamma = 0 at hcol
          rw [hzero, RatQ.add_zero, RatQ.add_zero] at hcol
          have h1 := congrArg (· + wNN e) hcol
          have h2 : alpha u + (beta u + beta u) + -wNN e + -gamma + wNN e = (alpha u + (beta u + beta u)) + -gamma := by
            calc ((alpha u + (beta u + beta u)) + -wNN e + -gamma) + wNN e
                = (alpha u + (beta u + beta u)) + ((-wNN e + -gamma) + wNN e) := by
                  rw [RatQ.add_assoc (alpha u + (beta u + beta u)), RatQ.add_assoc (alpha u + (beta u + beta u))]
              _ = (alpha u + (beta u + beta u)) + (-gamma + (-wNN e + wNN e)) := by
                  congr 1; rw [RatQ.add_comm (-wNN e) (-gamma), RatQ.add_assoc]
              _ = (alpha u + (beta u + beta u)) + -gamma := by rw [RatQ.add_left_neg, RatQ.add_zero]
          rw [h2, RatQ.zero_add] at h1
          exact h1
        exact RatQ.sub_nonneg.mp (heq ▸ hwnn)
      · simp only [hvt, ↓reduceIte, RatQ.add_zero] at hcol ⊢
        have heq : (alpha u + (beta u + beta u)) - (alpha v + beta v) = wNN e := by
          change (alpha u + -alpha v) + ((beta u + beta u) + -beta v) + -wNN e = 0 at hcol
          have h1 := congrArg (· + wNN e) hcol
          rw [RatQ.zero_add, RatQ.add_assoc, RatQ.add_left_neg, RatQ.add_zero] at h1
          rw [← h1]; show (alpha u + (beta u + beta u)) + -(alpha v + beta v) = (alpha u + -alpha v) + ((beta u + beta u) + -beta v)
          rw [RatQ.neg_add, RatQ.add_assoc (alpha u), ← RatQ.add_assoc (beta u + beta u),
              RatQ.add_comm (beta u + beta u) (-alpha v), RatQ.add_assoc (-alpha v), ← RatQ.add_assoc (alpha u)]
        exact RatQ.sub_nonneg.mp (heq ▸ hwnn)
    -- Normalize by `inv gamma` to build `DualCert G X t`!
    let ig := RatQ.inv gamma
    have hig : (0 : RatQ) < ig := RatQ.inv_pos hgamma_pos
    refine ⟨{
      z := fun v => if v = t then 1 else (alpha v + beta v) * ig
      c := fun v => if v = t then 0 else beta v * ig
      zt := by simp
      z_nn := fun v => by
        by_cases h : v = t
        · simp only [h, ↓reduceIte]; exact RatQ.zero_lt_one.1
        · simp only [h, ↓reduceIte]
          have hs := RatQ.add_le_add (halpha_nn v) (hbeta_nn v); rw [RatQ.add_zero] at hs
          exact RatQ.mul_nonneg hs hig.1
      c_nn := fun v => by
        by_cases h : v = t
        · simp only [h, ↓reduceIte]; exact RatQ.le_refl 0
        · simp only [h, ↓reduceIte]; exact RatQ.mul_nonneg (hbeta_nn v) hig.1
      c_le_z := fun v => by
        by_cases h : v = t
        · simp only [h, ↓reduceIte]; exact RatQ.zero_lt_one.1
        · simp only [h, ↓reduceIte]
          have hle : beta v ≤ alpha v + beta v := by
            have := RatQ.add_le_add (halpha_nn v) (RatQ.le_refl (beta v)); rwa [RatQ.zero_add] at this
          exact RatQ.mul_le_mul_of_nonneg_right hle hig.1
      edge_ok := fun u v hut hadj => by
        have hd := hedge_dual u v hut hadj
        have hm := RatQ.mul_le_mul_of_nonneg_right hd hig.1
        have er : (alpha u + (beta u + beta u)) * ig = (alpha u + beta u) * ig + beta u * ig := by
          rw [← RatQ.right_distrib, RatQ.add_assoc]
        rw [er] at hm
        by_cases hvt : v = t
        · simp only [hut, hvt, ↓reduceIte] at hm ⊢
          rwa [RatQ.mul_inv_cancel (Ne.symm hgamma_pos.2)] at hm
        · simp only [hut, hvt, ↓reduceIte] at hm ⊢; exact hm
      cost_lt_one := by
        -- Convert `sumList G.verts` to `sumList (List.finRange K1)`!
        have hverts_eq : RatQ.sumList G.verts (fun i =>
            if i = t then (0 : RatQ)
            else ((if i = t then 1 else (alpha i + beta i) * ig) * RatQ.ofNat (X i / 2) +
                  (if i = t then 0 else beta i * ig) * RatQ.ofNat ((X i + 1) / 2))) =
            (RatQ.sumList (List.finRange K1) (fun i => wPar i * RatQ.ofNat (X (nonT.get i) / 2)) +
             RatQ.sumList (List.finRange K1) (fun i => wMass i * RatQ.ofNat (X (nonT.get i)))) * ig := by
          have hfilt : ∀ (l : List V) (f : V → RatQ),
              RatQ.sumList l (fun i => if i = t then 0 else f i) =
              RatQ.sumList (l.filter (fun i => decide (i ≠ t))) f := by
            intro l f; induction l with
            | nil => rfl
            | cons a rest ih =>
              rw [RatQ.sumList_cons, List.filter_cons]
              by_cases ha : a = t
              · subst ha; simp [RatQ.zero_add, ih]
              · simp [ha, RatQ.sumList_cons, ih]
          have h1 : RatQ.sumList G.verts (fun i =>
              if i = t then (0 : RatQ)
              else ((if i = t then 1 else (alpha i + beta i) * ig) * RatQ.ofNat (X i / 2) +
                    (if i = t then 0 else beta i * ig) * RatQ.ofNat ((X i + 1) / 2))) =
              RatQ.sumList nonT (fun i => (alpha i * RatQ.ofNat (X i / 2) + beta i * RatQ.ofNat (X i)) * ig) := by
            rw [← hfilt G.verts]
            apply RatQ.sumList_congr; intro i _
            by_cases hit : i = t
            · simp [hit]
            · simp only [hit, ↓reduceIte]
              have hx : RatQ.ofNat (X i) = RatQ.ofNat (X i / 2) + RatQ.ofNat ((X i + 1) / 2) := by
                rw [← RatQ.ofNat_add]; congr 1; omega
              rw [hx, RatQ.right_distrib (alpha i), RatQ.right_distrib (alpha i * ig),
                  RatQ.left_distrib (beta i), RatQ.right_distrib (alpha i * _), RatQ.right_distrib (beta i * _)]
              have t1 : alpha i * ig * RatQ.ofNat (X i / 2) = alpha i * RatQ.ofNat (X i / 2) * ig := by
                rw [RatQ.mul_assoc, RatQ.mul_comm ig, ← RatQ.mul_assoc]
              have t2 : beta i * ig * RatQ.ofNat (X i / 2) = beta i * RatQ.ofNat (X i / 2) * ig := by
                rw [RatQ.mul_assoc, RatQ.mul_comm ig, ← RatQ.mul_assoc]
              have t3 : beta i * ig * RatQ.ofNat ((X i + 1) / 2) = beta i * RatQ.ofNat ((X i + 1) / 2) * ig := by
                rw [RatQ.mul_assoc, RatQ.mul_comm ig, ← RatQ.mul_assoc]
              rw [t1, t2, t3, RatQ.add_assoc]
          have h2 : ∀ (l : List V) (f : V → RatQ),
              RatQ.sumList l f = RatQ.sumList (List.finRange l.length) (fun i => f (l.get i)) := by
            intro l f; induction l with
            | nil => rfl
            | cons a rest ih =>
              have hL : List.finRange (rest.length + 1) = 0 :: (List.finRange rest.length).map Fin.succ := List.finRange_succ
              change RatQ.sumList (a :: rest) f = RatQ.sumList (List.finRange (rest.length + 1)) (fun i => f ((a :: rest).get i))
              rw [RatQ.sumList_cons, hL, RatQ.sumList_cons]
              congr 1
              have hm : ∀ (ls : List (Fin rest.length)) (q : Fin (rest.length + 1) → RatQ),
                  RatQ.sumList (ls.map Fin.succ) q = RatQ.sumList ls (fun x => q x.succ) := by
                intro ls q; induction ls with
                | nil => rfl
                | cons x t ihl => rw [List.map_cons, RatQ.sumList_cons, RatQ.sumList_cons, ihl]
              rw [hm, ih]; rfl
          rw [h1, h2 nonT]
          calc RatQ.sumList (List.finRange K1) (fun i => (alpha (nonT.get i) * RatQ.ofNat (X (nonT.get i) / 2) + beta (nonT.get i) * RatQ.ofNat (X (nonT.get i))) * ig)
              = RatQ.sumList (List.finRange K1) (fun i => ig * (wPar i * RatQ.ofNat (X (nonT.get i) / 2) + wMass i * RatQ.ofNat (X (nonT.get i)))) :=
                RatQ.sumList_congr fun i _ => by rw [halpha_get i, hbeta_get i, RatQ.mul_comm]
            _ = ig * RatQ.sumList (List.finRange K1) (fun i => wPar i * RatQ.ofNat (X (nonT.get i) / 2) + wMass i * RatQ.ofNat (X (nonT.get i))) :=
                RatQ.sumList_mul_left _ _ _
            _ = (RatQ.sumList (List.finRange K1) (fun i => wPar i * RatQ.ofNat (X (nonT.get i) / 2)) +
                 RatQ.sumList (List.finRange K1) (fun i => wMass i * RatQ.ofNat (X (nonT.get i)))) * ig := by
                rw [RatQ.sumList_add, RatQ.mul_comm]
        rw [hverts_eq]
        have hdiff : (0 : RatQ) < (gamma - (RatQ.sumList (List.finRange K1) (fun i => wPar i * RatQ.ofNat (X (nonT.get i) / 2)) +
            RatQ.sumList (List.finRange K1) (fun i => wMass i * RatQ.ofNat (X (nonT.get i))))) * ig := by
          apply RatQ.mul_pos _ hig
          refine ⟨RatQ.sub_nonneg.mpr hrhs_eval.1, fun hz => hrhs_eval.2 ?_⟩
          have h0 : gamma + -(RatQ.sumList (List.finRange K1) (fun i => wPar i * RatQ.ofNat (X (nonT.get i) / 2)) +
              RatQ.sumList (List.finRange K1) (fun i => wMass i * RatQ.ofNat (X (nonT.get i)))) = 0 := hz.symm
          calc _ = _ + 0 := (RatQ.add_zero _).symm
            _ = _ + (gamma + -_) := by rw [h0]
            _ = gamma := by rw [RatQ.add_comm gamma, ← RatQ.add_assoc, RatQ.add_right_neg, RatQ.zero_add]
        have hsub : (gamma - (RatQ.sumList (List.finRange K1) (fun i => wPar i * RatQ.ofNat (X (nonT.get i) / 2)) +
            RatQ.sumList (List.finRange K1) (fun i => wMass i * RatQ.ofNat (X (nonT.get i))))) * ig =
            1 - (RatQ.sumList (List.finRange K1) (fun i => wPar i * RatQ.ofNat (X (nonT.get i) / 2)) +
            RatQ.sumList (List.finRange K1) (fun i => wMass i * RatQ.ofNat (X (nonT.get i)))) * ig := by
          change (gamma + -_) * ig = 1 + -(_ * ig)
          rw [RatQ.right_distrib, RatQ.neg_mul, RatQ.mul_inv_cancel (Ne.symm hgamma_pos.2)]
        rw [hsub] at hdiff
        refine ⟨RatQ.sub_nonneg.mp hdiff.1, fun heq => hdiff.2 ?_⟩
        rw [heq]; change (0 : RatQ) = 1 + -1; exact (RatQ.add_right_neg 1).symm
    }⟩

/-- **Invariance across all ordered fields:** `FlowSolvesK G K X t ↔ FlowSolvesK G RatQ X t`
    for EVERY `OrderedField K` (including `ℝ`)! -/
theorem flowSolves_iff_ratQ (K : Type) [OrderedField K] (X : Board V) (t : V) :
    FlowSolvesK G K X t ↔ FlowSolvesK G RatQ X t := by
  by_cases hXt : 1 ≤ X t
  · exact ⟨fun _ => Or.inl hXt, fun _ => Or.inl hXt⟩
  · have hX0 : X t = 0 := by omega
    rcases realFlow_duality G X t hX0 with ⟨y, hy, hat⟩ | hD
    · constructor
      · intro _; exact Or.inr ⟨y, hy, hat⟩
      · intro _; right
        let fK := OrderedField.ofRat (K := K)
        refine ⟨fun u v => fK (y u v), ?_, ?_⟩
        · have hdep : ∀ i, depK G (fun u v => fK (y u v)) i = fK (depK G y i) := fun i => by
            unfold depK; rw [OrderedField.sumK_ratQ_eq]; dsimp only [fK]; rw [← OrderedField.sumK_ofRat]
            apply OrderedField.sumK_congr; intro j _
            by_cases h : G.adj i j
            · simp [h]
            · simp only [h, ↓reduceIte]; exact (OrderedField.ofRat_zero (K := K)).symm
          have harr : ∀ i, arrK G (fun u v => fK (y u v)) i = fK (arrK G y i) := fun i => by
            unfold arrK; rw [OrderedField.sumK_ratQ_eq]; dsimp only [fK]; rw [← OrderedField.sumK_ofRat]
            apply OrderedField.sumK_congr; intro j _
            by_cases h : G.adj j i
            · simp [h]
            · simp only [h, ↓reduceIte]; exact (OrderedField.ofRat_zero (K := K)).symm
          have hsub : ∀ a b : RatQ, OrderedField.sub (fK a) (fK b) = fK (a - b) := fun a b => by
            have hneg : OrderedField.neg (fK b) = fK (-b) := by
              have hz : OrderedField.add (fK b) (fK (-b)) = OrderedField.zero := by
                dsimp only [fK]; rw [← OrderedField.ofRat_add, RatQ.add_right_neg, OrderedField.ofRat_zero]
              calc OrderedField.neg (fK b) = OrderedField.add (OrderedField.neg (fK b)) OrderedField.zero := (OrderedField.add_zero _).symm
                _ = OrderedField.add (OrderedField.neg (fK b)) (OrderedField.add (fK b) (fK (-b))) := by rw [hz]
                _ = fK (-b) := by rw [← OrderedField.add_assoc, OrderedField.add_left_neg, OrderedField.zero_add]
            unfold OrderedField.sub; rw [hneg]; dsimp only [fK]; rw [← OrderedField.ofRat_add]; rfl
          refine ⟨fun u v => ?_, fun u v h => ?_, fun v => ?_, fun i hi => ?_, fun i hi => ?_⟩
          · dsimp only [fK]; rw [← OrderedField.ofRat_zero (K := K)]; exact OrderedField.ofRat_le (hy.nonneg u v)
          · dsimp only [fK]; rw [hy.zero_nonadj u v h]; exact OrderedField.ofRat_zero
          · dsimp only [fK]; rw [hy.zero_from_t v]; exact OrderedField.ofRat_zero
          · rw [hdep i, harr i, hsub, ← OrderedField.ofRat_ofNat (K := K)]
            have hcap := hy.cap_parity i hi; rw [OrderedField.ofNatK_ratQ_eq] at hcap
            exact OrderedField.ofRat_le hcap
          · rw [hdep i, harr i]; dsimp only [fK]; rw [← OrderedField.ofRat_add]
            change OrderedField.le (OrderedField.sub (fK _) (fK _)) _
            rw [hsub, ← OrderedField.ofRat_ofNat (K := K)]
            have hcap := hy.cap_mass i hi; rw [OrderedField.ofNatK_ratQ_eq] at hcap
            exact OrderedField.ofRat_le hcap
        · have harr : arrK G (fun u v => fK (y u v)) t = fK (arrK G y t) := by
            unfold arrK; rw [OrderedField.sumK_ratQ_eq]; dsimp only [fK]; rw [← OrderedField.sumK_ofRat]
            apply OrderedField.sumK_congr; intro j _
            by_cases h : G.adj j t
            · simp [h]
            · simp only [h, ↓reduceIte]; exact (OrderedField.ofRat_zero (K := K)).symm
          rw [harr]; dsimp only [fK]; rw [← OrderedField.ofRat_one (K := K)]
          exact OrderedField.ofRat_le hat
    · rcases hD with ⟨D⟩; constructor
      · intro hK; exact absurd hK (dualCert_refutes_flow G hX0 D)
      · intro hQ; exact absurd hQ (dualCert_refutes_flow G hX0 D)

/-- Every legal integer pebbling play solving `t` induces a feasible real-move flow (`ρ(G, t) ≤ π(G, t)`). -/
theorem solves_implies_flowSolves (K : Type) [OrderedField K] {X : Board V} {t : V}
    (hsol : Solves G X t) : FlowSolvesK G K X t := by
  rw [flowSolves_iff_ratQ]
  by_cases hXt : 1 ≤ X t
  · exact Or.inl hXt
  · -- Truncate the pebbling play at the FIRST board reaching `E t ≥ 1`, so no move departs from `t`!
    rcases hsol with ⟨E, hr, hEt⟩
    have htrunc : ∀ {A B : Board V}, Reach G A B → A t = 0 → 1 ≤ B t →
        ∃ E' : Board V, ∃ y : V → V → Nat,
          (∀ u v, ¬ G.adj u v → y u v = 0) ∧
          (∀ v, y t v = 0) ∧
          (∀ v, E' v + 2 * outCount G y v = A v + inCount G y v) ∧
          1 ≤ E' t := by
      intro A B hr'
      induction hr' with
      | refl C => intro h0 h1; omega
      | @step A B C hs _ ih =>
        intro hA0 hC1
        cases hs with
        | move u v hadj hge hu hv hoth =>
          have hut : u ≠ t := fun h => by subst h; omega
          by_cases hB1 : 1 ≤ B t
          · -- First step already landed on `t`!
            let y : V → V → Nat := fun a b => if a = u ∧ b = v then 1 else 0
            refine ⟨B, y, ?_, ?_, ?_, hB1⟩
            · intro a b hna; dsimp only [y]; by_cases h : a = u ∧ b = v; exact absurd (h.1 ▸ h.2 ▸ hadj) hna; simp [h]
            · intro b; dsimp only [y]; by_cases h : t = u ∧ b = v; exact absurd h.1.symm hut; simp [h]
            · intro z
              have hout : outCount G y z = if z = u then 1 else 0 := by
                unfold outCount; dsimp only [y]
                have h1 : BipartiteBalance.total G.verts (fun w => if z = u ∧ w = v then 1 else 0) =
                    if z = u then BipartiteBalance.total G.verts (fun w => if w = v then 1 else 0) else 0 := by
                  by_cases hz : z = u
                  · simp [hz]
                  · simp [hz]
                    have h0 : ∀ l : List V, BipartiteBalance.total l (fun _ => 0) = 0 := by
                      intro l; induction l with | nil => rfl | cons _ s ihs => rw [total_cons, ihs]
                    exact h0 G.verts
                rw [h1]; by_cases hz : z = u
                · simp only [hz, ↓reduceIte]
                  have hsing : ∀ l : List V, l.Nodup → v ∈ l → BipartiteBalance.total l (fun w => if w = v then 1 else 0) = 1 := by
                    intro l hnd hm; induction l with
                    | nil => cases hm
                    | cons a s ihs =>
                      rw [List.nodup_cons] at hnd; rw [total_cons]
                      rcases List.mem_cons.mp hm with rfl | hs'
                      · simp only [↓reduceIte]
                        have : ∀ l' : List V, v ∉ l' → BipartiteBalance.total l' (fun w => if w = v then 1 else 0) = 0 := by
                          intro l' hna; induction l' with
                          | nil => rfl
                          | cons b r ihr =>
                            rw [total_cons]
                            have hba : b ≠ v := fun h => hna (h ▸ List.Mem.head r)
                            simp [hba, ihr (fun hm' => hna (List.Mem.tail b hm'))]
                        rw [this s hnd.1]
                      · have hav : a ≠ v := fun h => hnd.1 (h ▸ hs')
                        simp [hav, ihs hnd.2 hs']
                  exact hsing G.verts G.nodup (G.complete v)
                · simp [hz]
              have hin : inCount G y z = if z = v then 1 else 0 := by
                unfold inCount; dsimp only [y]
                have h1 : BipartiteBalance.total G.verts (fun w => if w = u ∧ z = v then 1 else 0) =
                    if z = v then BipartiteBalance.total G.verts (fun w => if w = u then 1 else 0) else 0 := by
                  by_cases hz : z = v
                  · simp [hz]
                  · simp [hz]
                    have h0 : ∀ l : List V, BipartiteBalance.total l (fun _ => 0) = 0 := by
                      intro l; induction l with | nil => rfl | cons _ s ihs => rw [total_cons, ihs]
                    exact h0 G.verts
                rw [h1]; by_cases hz : z = v
                · simp only [hz, ↓reduceIte]
                  have hsing : ∀ l : List V, l.Nodup → u ∈ l → BipartiteBalance.total l (fun w => if w = u then 1 else 0) = 1 := by
                    intro l hnd hm; induction l with
                    | nil => cases hm
                    | cons a s ihs =>
                      rw [List.nodup_cons] at hnd; rw [total_cons]
                      rcases List.mem_cons.mp hm with rfl | hs'
                      · simp only [↓reduceIte]
                        have : ∀ l' : List V, u ∉ l' → BipartiteBalance.total l' (fun w => if w = u then 1 else 0) = 0 := by
                          intro l' hna; induction l' with
                          | nil => rfl
                          | cons b r ihr =>
                            rw [total_cons]
                            have hba : b ≠ u := fun h => hna (h ▸ List.Mem.head r)
                            simp [hba, ihr (fun hm' => hna (List.Mem.tail b hm'))]
                        rw [this s hnd.1]
                      · have hau : a ≠ u := fun h => hnd.1 (h ▸ hs')
                        simp [hau, ihs hnd.2 hs']
                  exact hsing G.verts G.nodup (G.complete u)
                · simp [hz]
              have huv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
              rw [hout, hin]
              by_cases hzu : z = u
              · subst hzu; simp [huv, hu]; omega
              · by_cases hzv : z = v
                · subst hzv; simp [hzu, hv]
                · simp [hzu, hzv, hoth z hzu hzv]
          · -- `B t = 0`, continue recursively and add the step `(u, v)`!
            rcases ih (by omega) hC1 with ⟨E', y', hna', ht', hbal', hE't⟩
            let y : V → V → Nat := fun a b => y' a b + (if a = u ∧ b = v then 1 else 0)
            refine ⟨E', y, ?_, ?_, ?_, hE't⟩
            · intro a b hna; dsimp only [y]; rw [hna' a b hna]; by_cases h : a = u ∧ b = v; exact absurd (h.1 ▸ h.2 ▸ hadj) hna; simp [h]
            · intro b; dsimp only [y]; rw [ht' b]; by_cases h : t = u ∧ b = v; exact absurd h.1.symm hut; simp [h]
            · intro z
              have hout : outCount G y z = outCount G y' z + if z = u then 1 else 0 := by
                unfold outCount; dsimp only [y]; rw [total_add_fn]; congr 1
                by_cases hz : z = u
                · subst hz; simp only [true_and, ↓reduceIte]
                  have hsing : ∀ l : List V, l.Nodup → v ∈ l → BipartiteBalance.total l (fun w => if w = v then 1 else 0) = 1 := by
                    intro l hnd hm; induction l with
                    | nil => cases hm
                    | cons a s ihs =>
                      rw [List.nodup_cons] at hnd; rw [total_cons]
                      rcases List.mem_cons.mp hm with rfl | hs'
                      · simp only [↓reduceIte]
                        have : ∀ l' : List V, v ∉ l' → BipartiteBalance.total l' (fun w => if w = v then 1 else 0) = 0 := by
                          intro l' hna; induction l' with
                          | nil => rfl
                          | cons b r ihr =>
                            rw [total_cons]
                            have hba : b ≠ v := fun h => hna (h ▸ List.Mem.head r)
                            simp [hba, ihr (fun hm' => hna (List.Mem.tail b hm'))]
                        rw [this s hnd.1]
                      · have hav : a ≠ v := fun h => hnd.1 (h ▸ hs')
                        simp [hav, ihs hnd.2 hs']
                  exact hsing G.verts G.nodup (G.complete v)
                · simp only [hz, false_and, ↓reduceIte]
                  have : ∀ l : List V, BipartiteBalance.total l (fun _ => 0) = 0 := by
                    intro l; induction l with | nil => rfl | cons _ s ihs => rw [total_cons, ihs]
                  exact this G.verts
              have hin : inCount G y z = inCount G y' z + if z = v then 1 else 0 := by
                unfold inCount; dsimp only [y]; rw [total_add_fn]; congr 1
                by_cases hz : z = v
                · subst hz; simp only [and_true, ↓reduceIte]
                  have hsing : ∀ l : List V, l.Nodup → u ∈ l → BipartiteBalance.total l (fun w => if w = u then 1 else 0) = 1 := by
                    intro l hnd hm; induction l with
                    | nil => cases hm
                    | cons a s ihs =>
                      rw [List.nodup_cons] at hnd; rw [total_cons]
                      rcases List.mem_cons.mp hm with rfl | hs'
                      · simp only [↓reduceIte]
                        have : ∀ l' : List V, u ∉ l' → BipartiteBalance.total l' (fun w => if w = u then 1 else 0) = 0 := by
                          intro l' hna; induction l' with
                          | nil => rfl
                          | cons b r ihr =>
                            rw [total_cons]
                            have hba : b ≠ u := fun h => hna (h ▸ List.Mem.head r)
                            simp [hba, ihr (fun hm' => hna (List.Mem.tail b hm'))]
                        rw [this s hnd.1]
                      · have hau : a ≠ u := fun h => hnd.1 (h ▸ hs')
                        simp [hau, ihs hnd.2 hs']
                  exact hsing G.verts G.nodup (G.complete u)
                · simp only [hz, and_false, ↓reduceIte]
                  have : ∀ l : List V, BipartiteBalance.total l (fun _ => 0) = 0 := by
                    intro l; induction l with | nil => rfl | cons _ s ihs => rw [total_cons, ihs]
                  exact this G.verts
              have huv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
              have hbz := hbal' z
              rw [hout, hin]
              by_cases hzu : z = u
              · subst hzu; simp [huv] at hbz ⊢; omega
              · by_cases hzv : z = v
                · subst hzv; simp [hzu] at hbz ⊢; omega
                · simp [hzu, hzv, hoth z hzu hzv] at hbz ⊢; omega
    rcases htrunc hr (by omega) hEt with ⟨E', y, hna, ht0, hbal, hE't⟩
    right
    let yQ : V → V → RatQ := fun u v => RatQ.ofNat (y u v)
    have hdepQ : ∀ i, depK G yQ i = RatQ.ofNat (outCount G y i) := fun i => by
      unfold depK outCount; rw [OrderedField.sumK_ratQ_eq]
      rw [← RatQ.sumList_ofNat]
      apply RatQ.sumList_congr; intro j _
      by_cases h : G.adj i j
      · simp [h, yQ]
      · simp [h, yQ, hna i j h]; rfl
    have harrQ : ∀ i, arrK G yQ i = RatQ.ofNat (inCount G y i) := fun i => by
      unfold arrK inCount; rw [OrderedField.sumK_ratQ_eq]
      rw [← RatQ.sumList_ofNat]
      apply RatQ.sumList_congr; intro j _
      by_cases h : G.adj j i
      · simp [h, yQ]
      · simp [h, yQ, hna j i h]; rfl
    refine ⟨yQ, ?_, ?_⟩
    · refine ⟨fun u v => RatQ.ofNat_nonneg _, fun u v h => by simp [yQ, hna u v h]; rfl,
              fun v => by simp [yQ, ht0 v]; rfl, ?_, ?_⟩
      · intro i _
        rw [OrderedField.ofNatK_ratQ_eq]
        show depK G yQ i - arrK G yQ i ≤ RatQ.ofNat (X i / 2)
        rw [hdepQ, harrQ]
        have hbi := hbal i
        have hle : outCount G y i ≤ inCount G y i + X i / 2 := by omega
        have hr := RatQ.ofNat_le.mpr hle
        rw [RatQ.ofNat_add] at hr
        have ha := RatQ.add_le_add_left hr (-RatQ.ofNat (inCount G y i))
        have el : -RatQ.ofNat (inCount G y i) + RatQ.ofNat (outCount G y i) =
            RatQ.ofNat (outCount G y i) - RatQ.ofNat (inCount G y i) := RatQ.add_comm _ _
        have er : -RatQ.ofNat (inCount G y i) + (RatQ.ofNat (inCount G y i) + RatQ.ofNat (X i / 2)) =
            RatQ.ofNat (X i / 2) := by rw [← RatQ.add_assoc, RatQ.add_left_neg, RatQ.zero_add]
        rwa [el, er] at ha
      · intro i _
        rw [OrderedField.ofNatK_ratQ_eq]
        show (depK G yQ i + depK G yQ i) - arrK G yQ i ≤ RatQ.ofNat (X i)
        rw [hdepQ, harrQ, ← RatQ.ofNat_add]
        have hbi := hbal i
        have hle : outCount G y i + outCount G y i ≤ inCount G y i + X i := by omega
        have hr := RatQ.ofNat_le.mpr hle
        have hadd : RatQ.ofNat (inCount G y i + X i) = RatQ.ofNat (inCount G y i) + RatQ.ofNat (X i) := RatQ.ofNat_add _ _
        rw [hadd] at hr
        have ha := RatQ.add_le_add_left hr (-RatQ.ofNat (inCount G y i))
        have el : -RatQ.ofNat (inCount G y i) + RatQ.ofNat (outCount G y i + outCount G y i) =
            RatQ.ofNat (outCount G y i + outCount G y i) - RatQ.ofNat (inCount G y i) := RatQ.add_comm _ _
        have er : -RatQ.ofNat (inCount G y i) + (RatQ.ofNat (inCount G y i) + RatQ.ofNat (X i)) =
            RatQ.ofNat (X i) := by rw [← RatQ.add_assoc, RatQ.add_left_neg, RatQ.zero_add]
        rwa [el, er] at ha
    · show RatQ.ofNat 1 ≤ arrK G yQ t; rw [harrQ]
      have hbt := hbal t
      have hout_t : outCount G y t = 0 := by
        unfold outCount
        have h0 : ∀ l : List V, BipartiteBalance.total l (fun j => y t j) = 0 := by
          intro l; induction l with | nil => rfl | cons a s ihs => rw [total_cons, ht0 a, ihs]
        exact h0 G.verts
      have hin1 : 1 ≤ inCount G y t := by omega
      exact RatQ.ofNat_le.mpr hin1

/-- Lower bound `ρ(G, t) ≥ |V(G)|`: placing 1 pebble at every vertex `i ≠ t` fails `FlowSolvesK`! -/
theorem one_off_target_not_flowSolves (K : Type) [OrderedField K] (t : V) :
    let X : Board V := fun v => if v = t then 0 else 1
    mass G X + 1 = G.verts.length ∧ ¬ FlowSolvesK G K X t := by
  let X : Board V := fun v => if v = t then 0 else 1
  constructor
  · have haux : ∀ l : List V, l.Nodup → t ∈ l → BipartiteBalance.total l X + 1 = l.length := by
      intro l hnd hm; induction l with
      | nil => cases hm
      | cons a rest ih =>
        rw [List.nodup_cons] at hnd; rw [total_cons, List.length_cons]
        rcases List.mem_cons.mp hm with rfl | ht
        · simp only [X, ↓reduceIte]
          have hall1 : ∀ l' : List V, t ∉ l' → BipartiteBalance.total l' X = l'.length := by
            intro l' hna; induction l' with
            | nil => rfl
            | cons b r ihr =>
              rw [total_cons, List.length_cons]
              have hba : b ≠ t := fun h => hna (h ▸ List.Mem.head r)
              have hne : b ≠ t := hba
              have hXb : X b = 1 := by dsimp only [X]; simp [hne]
              rw [hXb, ihr (fun h' => hna (List.Mem.tail b h'))]; omega
          rw [hall1 rest hnd.1]; omega
        · have hat : a ≠ t := fun h => hnd.1 (h ▸ ht)
          have hXa : X a = 1 := by simp [X, hat]
          rw [hXa]; have := ih hnd.2 ht; omega
    exact haux G.verts G.nodup (G.complete t)
  · -- Constant dual certificate `z ≡ 1`, `c ≡ 0` has cost `0 < 1`!
    apply dualCert_refutes_flow G (by simp)
    refine {
      z := fun _ => 1
      c := fun _ => 0
      zt := rfl
      z_nn := fun _ => RatQ.zero_lt_one.1
      c_nn := fun _ => RatQ.le_refl 0
      c_le_z := fun _ => RatQ.zero_lt_one.1
      edge_ok := fun _ _ _ _ => by rw [RatQ.add_zero]; exact RatQ.le_refl 1
      cost_lt_one := by
        have h0 : RatQ.sumList G.verts (fun i => if i = t then (0 : RatQ) else 1 * RatQ.ofNat (X i / 2) + 0 * RatQ.ofNat ((X i + 1) / 2)) = 0 := by
          rw [RatQ.sumList_congr (g := fun _ => 0) fun i _ => by
            by_cases hit : i = t
            · simp [hit]
            · simp only [hit, X, ↓reduceIte]; change (1 : RatQ) * 0 + 0 * _ = 0
              rw [RatQ.mul_zero, RatQ.zero_mul, RatQ.add_zero], RatQ.sumList_zero]
        rw [h0]; exact RatQ.zero_lt_one
    }

end RealFlowDef

/-! ## 4. Exact Finite Dyadic Rounding & Cut Formula (`prop:rho-cut`) -/

section CutFormula

attribute [local instance] Classical.propDecidable

variable {V : Type} [DecidableEq V]

private inductive MarkWalk (G : Graph V) (t : V) (isInt : V → Bool) : Nat → V → Nat → Prop where
  | zero : MarkWalk G t isInt 0 t 0
  | step {len : Nat} {u v : V} {m' : Nat} :
      G.adj u v → MarkWalk G t isInt len u m' →
      MarkWalk G t isInt (len + 1) v (m' + if isInt v then 1 else 0)

private def maxOverQ (f : V → RatQ) (a : RatQ) : List V → RatQ
  | [] => a
  | x :: xs => maxOverQ f (RatQ.rmax a (f x)) xs

private def insSortQ (x : RatQ) : List RatQ → List RatQ
  | [] => [x]
  | a :: rest => if x = a then a :: rest else if x ≤ a then x :: a :: rest else a :: insSortQ x rest

private def sortUniqQ : List RatQ → List RatQ
  | [] => []
  | x :: xs => insSortQ x (sortUniqQ xs)

private def StrictlyIncQ : List RatQ → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ StrictlyIncQ (b :: rest)

private theorem nodup_rev {α : Type} {l : List α} (h : l.Nodup) : l.reverse.Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at h; rw [List.reverse_cons]
    refine List.nodup_append.mpr ⟨ih h.2, by simp, fun x hx y hy heq => ?_⟩
    rw [List.mem_singleton.mp hy] at heq; subst heq
    exact h.1 (List.mem_reverse.mp hx)

private def intervalsQ : List RatQ → List (RatQ × RatQ)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: intervalsQ (b :: rest)

/-- Simple path in `G` from `s` to `t` (`P.Nodup`, adjacent steps, `P.head? = some s`, `P.getLast? = some t`). -/
structure SimplePath (G : Graph V) (s t : V) where
  verts : List V
  ne_nil : verts ≠ []
  nodup : verts.Nodup
  head_eq : verts.head ne_nil = s
  last_eq : verts.getLast ne_nil = t
  adj_chain : ∀ i : Nat, (h : i + 1 < verts.length) → G.adj (verts[i]'(by omega)) (verts[i + 1]'h)

def SimplePath.len {G : Graph V} {s t : V} (P : SimplePath G s t) : Nat := P.verts.length - 1

omit [DecidableEq V] in
theorem SimplePath.mem_head {G : Graph V} {s t : V} (P : SimplePath G s t) : s ∈ P.verts := by
  have hm := List.head_mem P.ne_nil
  generalize heq : P.verts.head P.ne_nil = x at hm
  rw [P.head_eq] at heq; exact heq ▸ hm

omit [DecidableEq V] in
theorem SimplePath.mem_last {G : Graph V} {s t : V} (P : SimplePath G s t) : t ∈ P.verts := by
  have hm := List.getLast_mem P.ne_nil
  generalize heq : P.verts.getLast P.ne_nil = x at hm
  rw [P.last_eq] at heq; exact heq ▸ hm

/-- Every walk in `G` contains a simple path of length at most the walk length (loop erasure). -/
def WalkLen (G : Graph V) : V → V → Nat → Prop
  | u, v, 0 => u = v
  | u, v, k + 1 => ∃ w, G.adj u w ∧ WalkLen G w v k

omit [DecidableEq V] in
theorem walk_to_walkLen {G : Graph V} {u v : V} (hw : Walk G u v) : ∃ k, WalkLen G u v k := by
  induction hw with
  | refl _ => exact ⟨0, rfl⟩
  | step hadj _ ih => rcases ih with ⟨k, hk⟩; exact ⟨k + 1, _, hadj, hk⟩

omit [DecidableEq V] in
theorem simplePath_to_walkLen {G : Graph V} {s t : V} (P : SimplePath G s t) :
    WalkLen G s t P.len := by
  have haux : ∀ (l : List V) (hne : l ≠ [])
      (hchain : ∀ i : Nat, (h : i + 1 < l.length) → G.adj (l[i]'(by omega)) (l[i + 1]'h)),
      WalkLen G (l.head hne) (l.getLast hne) (l.length - 1) := by
    intro l; induction l with
    | nil => intro h; exact absurd rfl h
    | cons a rest ih =>
      intro hne hchain
      cases rest with
      | nil => exact rfl
      | cons b bs =>
        have hlen : (a :: b :: bs).length - 1 = (b :: bs).length - 1 + 1 := by simp
        rw [hlen]
        refine ⟨b, hchain 0 (by simp), ?_⟩
        have hsub : ∀ i : Nat, (h : i + 1 < (b :: bs).length) → G.adj ((b :: bs)[i]'(by omega)) ((b :: bs)[i + 1]'h) := by
          intro i hi; exact hchain (i + 1) (by simp at hi ⊢; omega)
        have hres := ih (by simp) hsub
        simpa using hres
  have h := haux P.verts P.ne_nil P.adj_chain
  rwa [P.head_eq, P.last_eq] at h

/-- Loop erasure: every `WalkLen G s t k` yields a `SimplePath G s t` with `P.len ≤ k`! -/
theorem walkLen_to_simplePath {G : Graph V} : ∀ (k : Nat) {s t : V}, WalkLen G s t k →
    ∃ P : SimplePath G s t, P.len ≤ k := by
  intro k; induction k with
  | zero =>
    intro s t h; subst h
    refine ⟨{
      verts := [s], ne_nil := by simp, nodup := (by simp),
      head_eq := rfl, last_eq := rfl, adj_chain := fun i hi => by simp at hi
    }, Nat.le_refl 0⟩
  | succ k ih =>
    intro s t ⟨w, hadj, hwk⟩
    rcases ih hwk with ⟨Q, hQlen⟩
    by_cases hs : s ∈ Q.verts
    · -- Suffix of `Q.verts` starting at `s` is already a shorter simple `s`--`t` path!
      have hsplit : ∀ (l : List V) (hne : l ≠ []), s ∈ l → l.Nodup →
          (∀ i, (h : i + 1 < l.length) → G.adj (l[i]'(by omega)) (l[i + 1]'h)) →
          ∃ suf : List V, ∃ hsuf : suf ≠ [], suf.Nodup ∧ suf.length ≤ l.length ∧
            suf.head hsuf = s ∧ suf.getLast hsuf = l.getLast hne ∧
            (∀ i, (h : i + 1 < suf.length) → G.adj (suf[i]'(by omega)) (suf[i + 1]'h)) := by
        intro l; induction l with
        | nil => intro h; exact absurd rfl h
        | cons a rest ihr =>
          intro hne hm hnd hch
          rcases List.mem_cons.mp hm with rfl | hrest
          · exact ⟨s :: rest, hne, hnd, Nat.le_refl _, rfl, rfl, hch⟩
          · have hrest_ne : rest ≠ [] := fun h => by subst h; cases hrest
            rw [List.nodup_cons] at hnd
            have hch' : ∀ i, (h : i + 1 < rest.length) → G.adj (rest[i]'(by omega)) (rest[i + 1]'h) :=
              fun i hi => hch (i + 1) (by simp at hi ⊢; omega)
            rcases ihr hrest_ne hrest hnd.2 hch' with ⟨suf, hsuf, hnd', hlen', hhd, hlt, hch2⟩
            refine ⟨suf, hsuf, hnd', by simp; omega, hhd, ?_, hch2⟩
            rw [hlt]; cases rest with | nil => exact absurd rfl hrest_ne | cons _ _ => rfl
      rcases hsplit Q.verts Q.ne_nil hs Q.nodup Q.adj_chain with ⟨suf, hsuf, hnd', hlen', hhd, hlt, hch'⟩
      refine ⟨{ verts := suf, ne_nil := hsuf, nodup := hnd', head_eq := hhd,
                last_eq := by rw [hlt, Q.last_eq], adj_chain := hch' }, ?_⟩
      have h1 : 1 ≤ suf.length := by cases suf with | nil => exact absurd rfl hsuf | cons _ _ => simp
      dsimp only [SimplePath.len] at hQlen ⊢; omega
    · -- Prepend `s` to `Q.verts`!
      refine ⟨{
        verts := s :: Q.verts
        ne_nil := by simp
        nodup := List.nodup_cons.mpr ⟨hs, Q.nodup⟩
        head_eq := rfl
        last_eq := by
          cases hQ : Q.verts with
          | nil => exact absurd hQ Q.ne_nil
          | cons a bs =>
            have hl := Q.last_eq; simp only [hQ] at hl ⊢; exact hl
        adj_chain := fun i hi => by
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            have h0 : Q.verts[0]'(by cases hQ : Q.verts with | nil => exact absurd hQ Q.ne_nil | cons _ _ => simp) = Q.verts.head Q.ne_nil := by
              rcases Q with ⟨qv, hqne, _, _, _, _⟩; cases qv with | nil => exact absurd rfl hqne | cons _ _ => rfl
            rw [h0, Q.head_eq]; exact hadj
          | succ j =>
            simp only [List.getElem_cons_succ]
            exact Q.adj_chain j (by simp at hi; omega)
      }, ?_⟩
      unfold SimplePath.len at hQlen ⊢
      have hQpos : 1 ≤ Q.verts.length := by
        cases hQ : Q.verts with | nil => exact absurd hQ Q.ne_nil | cons _ _ => simp
      simp; omega

/-- Shortest-path distance `dist G s t = d` (for connected `G`). -/
def HasDist (G : Graph V) (s t : V) (d : Nat) : Prop :=
  WalkLen G s t d ∧ ∀ k, WalkLen G s t k → d ≤ k

omit [DecidableEq V] in
theorem exists_hasDist {G : Graph V} (hconn : Connected G) (s t : V) :
    ∃ d, HasDist G s t d := by
  have h1 : ∃ k, WalkLen G s t k := walk_to_walkLen (hconn s t)
  have hwf : ∀ n, (∃ k ≤ n, WalkLen G s t k) → ∃ d, HasDist G s t d := by
    intro n; induction n with
    | zero =>
      rintro ⟨k, hk, hwk⟩
      have : k = 0 := by omega
      subst this; exact ⟨0, hwk, fun _ _ => Nat.zero_le _⟩
    | succ m ih =>
      rintro ⟨k, hk, hwk⟩
      by_cases hex : ∃ j ≤ m, WalkLen G s t j
      · exact ih hex
      · refine ⟨m + 1, ?_, fun j hj => ?_⟩
        · have : k = m + 1 := by
            by_cases hkm : k ≤ m
            · exact absurd ⟨k, hkm, hwk⟩ hex
            · omega
          rwa [← this]
        · exact Classical.byContradiction fun hlt => hex ⟨j, by omega, hj⟩
  rcases h1 with ⟨k, hwk⟩
  exact hwf k ⟨k, Nat.le_refl k, hwk⟩

/-- A valid marked set `T` for `(G, s, t, k)`: `T` is a `Nodup` list of vertices containing `s` and `t`,
    such that every simple `s`--`t` path meets `T` in at least `k + 1` vertices. -/
def ValidMarkedSet (G : Graph V) (s t : V) (k : Nat) (T : List V) : Prop :=
  T.Nodup ∧ s ∈ T ∧ t ∈ T ∧
  ∀ P : SimplePath G s t, k + 1 ≤ (P.verts.filter (fun v => decide (v ∈ T))).length

/-- Exact minimum marked-set cardinality `τ(G, s, t, k) = τ`. -/
def HasTau (G : Graph V) (s t : V) (k τ : Nat) : Prop :=
  (∃ T : List V, ValidMarkedSet G s t k T ∧ T.length = τ) ∧
  (∀ T : List V, ValidMarkedSet G s t k T → τ ≤ T.length)

theorem exists_hasTau {G : Graph V} {s t : V} {k d : Nat}
    (hd : HasDist G s t d) (hk : k ≤ d) : ∃ τ, HasTau G s t k τ := by
  -- `G.verts` itself is a valid marked set!
  have hall : ValidMarkedSet G s t k G.verts := by
    refine ⟨G.nodup, G.complete s, G.complete t, fun P => ?_⟩
    have hfilt : P.verts.filter (fun v => decide (v ∈ G.verts)) = P.verts :=
      List.filter_eq_self.mpr fun v _ => decide_eq_true (G.complete v)
    rw [hfilt]
    have hlen := hd.2 P.len (simplePath_to_walkLen P)
    have hpos : 1 ≤ P.verts.length := by
      cases hP : P.verts with | nil => exact absurd hP P.ne_nil | cons _ _ => simp
    unfold SimplePath.len at hlen; omega
  have hwf : ∀ n, (∃ T : List V, ValidMarkedSet G s t k T ∧ T.length ≤ n) → ∃ τ, HasTau G s t k τ := by
    intro n; induction n with
    | zero =>
      rintro ⟨T, hT, hlen⟩
      have h0 : T.length = 0 := by omega
      exact ⟨0, ⟨T, hT, h0⟩, fun _ _ => Nat.zero_le _⟩
    | succ m ih =>
      rintro ⟨T, hT, hlen⟩
      by_cases hex : ∃ T' : List V, ValidMarkedSet G s t k T' ∧ T'.length ≤ m
      · exact ih hex
      · refine ⟨m + 1, ⟨T, hT, ?_⟩, fun T' hT' => ?_⟩
        · by_cases hle : T.length ≤ m
          · exact absurd ⟨T, hT, hle⟩ hex
          · omega
        · exact Classical.byContradiction fun hlt => hex ⟨T', hT', by omega⟩
  exact hwf G.verts.length ⟨G.verts, hall, Nat.le_refl _⟩

/-- Helper: list cardinality bound `|T| ≤ |G.verts|` for any `Nodup` list `T : List V`. -/
theorem nodup_length_le_verts (G : Graph V) {T : List V} (hnd : T.Nodup) :
    T.length ≤ G.verts.length := by
  have haux : ∀ (l₁ l₂ : List V), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
    intro l₁; induction l₁ with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a rest ih =>
      intro l₂ hnd hsub
      rw [List.nodup_cons] at hnd
      let l₂' := l₂.filter (fun x => decide (x ≠ a))
      have hsub' : ∀ x ∈ rest, x ∈ l₂' := fun x hx =>
        List.mem_filter.mpr ⟨hsub x (List.Mem.tail a hx), decide_eq_true (fun h => hnd.1 (h ▸ hx))⟩
      have hlen1 := ih l₂' hnd.2 hsub'
      have hdrop : l₂'.length + 1 ≤ l₂.length := by
        have ha : a ∈ l₂ := hsub a (List.Mem.head rest)
        have haux2 : ∀ l : List V, a ∈ l → (l.filter (fun x => decide (x ≠ a))).length + 1 ≤ l.length := by
          intro l hm; induction l with
          | nil => cases hm
          | cons b s ihs =>
            rw [List.filter_cons, List.length_cons]
            rcases List.mem_cons.mp hm with rfl | hs
            · simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hfl := List.length_filter_le (fun x => decide (x ≠ a)) s
              have heq : (s.filter (fun x => decide ¬x = a)).length = (s.filter (fun x => decide (x ≠ a))).length := rfl
              omega
            · by_cases hba : b = a
              · subst hba; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
                have hfl := List.length_filter_le (fun x => decide (x ≠ b)) s
                have heq : (s.filter (fun x => decide ¬x = b)).length = (s.filter (fun x => decide (x ≠ b))).length := rfl
                omega
              · simp only [decide_eq_true hba, ↓reduceIte, List.length_cons]
                have := ihs hs; omega
        exact haux2 l₂ ha
      rw [List.length_cons]; omega
  exact haux T G.verts hnd (fun x _ => G.complete x)

/-- **Lower bound half of `prop:rho-cut`:**
    For any `s, t ∈ V`, `0 ≤ k ≤ dist(s, t)`, and any valid marked set `T`,
    `ρ_K(G, t) ≥ 2^k + n - |T|` (witnessed by an explicit board of mass `2^k - 1 + n - |T|`
    failing `FlowSolvesK G K _ t` for every `OrderedField K`). -/
theorem rho_cut_lower_witness (K : Type) [OrderedField K] (G : Graph V) (hconn : Connected G)
    (s t : V) (k : Nat) (T : List V) (hT : ValidMarkedSet G s t k T) :
    ∃ X : Board V,
      mass G X + 1 = 2 ^ k + G.verts.length - T.length ∧
      ¬ FlowSolvesK G K X t := by
  have hTle : T.length ≤ G.verts.length := nodup_length_le_verts G hT.1
  by_cases hk0 : k = 0
  · subst hk0
    -- For `k = 0`, `2^0 + n - |T| ≤ n`, and `one_off_target` already has mass `n - 1`!
    -- Even better: place `1` pebble on `n - |T|` vertices outside `T`! (Wait: if `|T| = 1`, `n - 1` = `one_off_target`.)
    let X : Board V := fun v => if v ∈ T then 0 else 1
    have hmass : mass G X + T.length = G.verts.length := by
      have haux : ∀ (l : List V), l.Nodup →
          BipartiteBalance.total l X + (l.filter (fun v => decide (v ∈ T))).length = l.length := by
        intro l hnd; induction l with
        | nil => simp [BipartiteBalance.total]
        | cons a rest ih =>
          rw [List.nodup_cons] at hnd; rw [total_cons, List.filter_cons, List.length_cons]
          have ih' := ih hnd.2
          by_cases ha : a ∈ T
          · have hXa : X a = 0 := by dsimp only [X]; simp [ha]
            rw [hXa]; simp only [ha, decide_true, ↓reduceIte, List.length_cons]; omega
          · have hXa : X a = 1 := by dsimp only [X]; simp [ha]
            rw [hXa]; simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
      have hf := haux G.verts G.nodup
      -- `G.verts.filter (· ∈ T)` has the same length as `T` (both `Nodup` with the same elements)!
      have hTfilt : (G.verts.filter (fun v => decide (v ∈ T))).length = T.length := by
        have hle1 : (G.verts.filter (fun v => decide (v ∈ T))).length ≤ T.length := by
          have hndf : (G.verts.filter (fun v => decide (v ∈ T))).Nodup := by
            have hfil : ∀ (l : List V) (p : V → Bool), l.Nodup → (l.filter p).Nodup := by
              intro l p hl; induction l with
              | nil => simp
              | cons a r ihr =>
                rw [List.nodup_cons] at hl; rw [List.filter_cons]; cases p a
                · exact ihr hl.2
                · simp only [↓reduceIte, List.nodup_cons]; exact ⟨fun hm => hl.1 (List.mem_filter.mp hm).1, ihr hl.2⟩
            exact hfil _ _ G.nodup
          have hsub : ∀ x ∈ G.verts.filter (fun v => decide (v ∈ T)), x ∈ T := fun x hx =>
            of_decide_eq_true (List.mem_filter.mp hx).2
          have haux2 : ∀ (l₁ l₂ : List V), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
            intro l₁; induction l₁ with
            | nil => intro _ _ _; exact Nat.zero_le _
            | cons a r ihr =>
              intro l₂ hnd hsub
              rw [List.nodup_cons] at hnd
              let l₂' := l₂.filter (fun x => decide (x ≠ a))
              have h1 := ihr l₂' hnd.2 (fun x hx => List.mem_filter.mpr ⟨hsub x (List.Mem.tail a hx), decide_eq_true (fun h => hnd.1 (h ▸ hx))⟩)
              have hdrop : l₂'.length + 1 ≤ l₂.length := by
                have ha : a ∈ l₂ := hsub a (List.Mem.head r)
                have haux3 : ∀ l : List V, a ∈ l → (l.filter (fun x => decide (x ≠ a))).length + 1 ≤ l.length := by
                  intro l hm; induction l with
                  | nil => cases hm
                  | cons b s ihs =>
                    rw [List.filter_cons, List.length_cons]
                    rcases List.mem_cons.mp hm with rfl | hs
                    · simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
                      have := List.length_filter_le (fun x => decide (x ≠ a)) s
                      have heq : (s.filter (fun x => decide ¬x = a)).length = (s.filter (fun x => decide (x ≠ a))).length := rfl
                      omega
                    · by_cases hba : b = a
                      · subst hba; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
                        have := List.length_filter_le (fun x => decide (x ≠ b)) s
                        have heq : (s.filter (fun x => decide ¬x = b)).length = (s.filter (fun x => decide (x ≠ b))).length := rfl
                        omega
                      · simp only [decide_eq_true hba, ↓reduceIte, List.length_cons]; have := ihs hs; omega
                exact haux3 l₂ ha
              rw [List.length_cons]; omega
          exact haux2 _ _ hndf hsub
        have hle2 : T.length ≤ (G.verts.filter (fun v => decide (v ∈ T))).length := by
          have hsub : ∀ x ∈ T, x ∈ G.verts.filter (fun v => decide (v ∈ T)) := fun x hx =>
            List.mem_filter.mpr ⟨G.complete x, decide_eq_true hx⟩
          have haux2 : ∀ (l₁ l₂ : List V), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
            intro l₁; induction l₁ with
            | nil => intro _ _ _; exact Nat.zero_le _
            | cons a r ihr =>
              intro l₂ hnd hsub
              rw [List.nodup_cons] at hnd
              let l₂' := l₂.filter (fun x => decide (x ≠ a))
              have h1 := ihr l₂' hnd.2 (fun x hx => List.mem_filter.mpr ⟨hsub x (List.Mem.tail a hx), decide_eq_true (fun h => hnd.1 (h ▸ hx))⟩)
              have hdrop : l₂'.length + 1 ≤ l₂.length := by
                have ha : a ∈ l₂ := hsub a (List.Mem.head r)
                have haux3 : ∀ l : List V, a ∈ l → (l.filter (fun x => decide (x ≠ a))).length + 1 ≤ l.length := by
                  intro l hm; induction l with
                  | nil => cases hm
                  | cons b s ihs =>
                    rw [List.filter_cons, List.length_cons]
                    rcases List.mem_cons.mp hm with rfl | hs
                    · simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
                      have := List.length_filter_le (fun x => decide (x ≠ a)) s
                      have heq : (s.filter (fun x => decide ¬x = a)).length = (s.filter (fun x => decide (x ≠ a))).length := rfl
                      omega
                    · by_cases hba : b = a
                      · subst hba; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
                        have := List.length_filter_le (fun x => decide (x ≠ b)) s
                        have heq : (s.filter (fun x => decide ¬x = b)).length = (s.filter (fun x => decide (x ≠ b))).length := rfl
                        omega
                      · simp only [decide_eq_true hba, ↓reduceIte, List.length_cons]; have := ihs hs; omega
                exact haux3 l₂ ha
              rw [List.length_cons]; omega
          exact haux2 _ _ hT.1 hsub
        omega
      rw [hTfilt] at hf; exact hf
    refine ⟨X, by simp; omega, ?_⟩
    apply dualCert_refutes_flow G (by simp [X, hT.2.2.1])
    exact {
      z := fun _ => 1, c := fun _ => 0, zt := rfl,
      z_nn := fun _ => RatQ.zero_lt_one.1, c_nn := fun _ => RatQ.le_refl 0,
      c_le_z := fun _ => RatQ.zero_lt_one.1,
      edge_ok := fun _ _ _ _ => by rw [RatQ.add_zero]; exact RatQ.le_refl 1,
      cost_lt_one := by
        have h0 : RatQ.sumList G.verts (fun i => if i = t then (0 : RatQ) else 1 * RatQ.ofNat (X i / 2) + 0 * RatQ.ofNat ((X i + 1) / 2)) = 0 := by
          rw [RatQ.sumList_congr (g := fun _ => 0) fun i _ => by
            by_cases hit : i = t
            · simp [hit]
            · simp only [hit, ↓reduceIte]
              have hx : X i / 2 = 0 := by unfold X; split <;> decide
              rw [hx]; change (1 : RatQ) * 0 + 0 * _ = 0
              rw [RatQ.mul_zero, RatQ.zero_mul, RatQ.add_zero], RatQ.sumList_zero]
        rw [h0]; exact RatQ.zero_lt_one
    }
  · -- Case `k ≥ 1`: then `s ≠ t` (since if `s = t`, the 1-vertex path `[t]` meets `T` in `1 < k + 1` vertices!).
    have hst : s ≠ t := by
      intro heq; subst heq
      let P0 : SimplePath G s s := {
        verts := [s], ne_nil := by simp, nodup := (by simp),
        head_eq := rfl, last_eq := rfl, adj_chain := fun i hi => by simp at hi
      }
      have hc := hT.2.2.2 P0
      simp [P0, hT.2.1] at hc; omega
    -- Define `isIntMark v := v ∈ T ∧ v ≠ s ∧ v ≠ t`, and `h(v) = min` number of internal marks on a walk from `t` to `v`!
    let isInt : V → Bool := fun v => decide (v ∈ T ∧ v ≠ s ∧ v ≠ t)
    have hmark_ex : ∀ v : V, ∃ m, ∃ len, MarkWalk G t isInt len v m := by
      intro v
      rcases walk_to_walkLen (hconn t v) with ⟨len, hw⟩
      have haux : ∀ (l : Nat) {a b : V}, WalkLen G a b l →
          (∀ m0, (∃ len0, MarkWalk G t isInt len0 a m0) → ∃ m1, ∃ len1, MarkWalk G t isInt len1 b m1) := by
        intro l; induction l with
        | zero => intro a b hab m0 hm; subst hab; exact ⟨m0, hm⟩
        | succ r ih =>
          intro a b ⟨w, hadj, hwr⟩ m0 ⟨len0, hmw⟩
          exact ih hwr (m0 + if isInt w then 1 else 0) ⟨len0 + 1, MarkWalk.step hadj hmw⟩
      exact haux len hw 0 ⟨0, MarkWalk.zero⟩
    have hmin_ex : ∀ v : V, ∃ hv : Nat, (∃ len, MarkWalk G t isInt len v hv) ∧ (∀ m, (∃ len, MarkWalk G t isInt len v m) → hv ≤ m) := by
      intro v
      have hwf : ∀ n, (∃ m ≤ n, ∃ len, MarkWalk G t isInt len v m) →
          ∃ hv, (∃ len, MarkWalk G t isInt len v hv) ∧ (∀ m, (∃ len, MarkWalk G t isInt len v m) → hv ≤ m) := by
        intro n; induction n with
        | zero =>
          rintro ⟨m, hm, hex⟩; have hm0 : m = 0 := by omega
          exact ⟨0, hm0 ▸ hex, fun _ _ => Nat.zero_le _⟩
        | succ r ih =>
          rintro ⟨m, hm, hex⟩
          by_cases hprev : ∃ m' ≤ r, ∃ len, MarkWalk G t isInt len v m'
          · exact ih hprev
          · refine ⟨r + 1, ?_, fun m' hm' => Classical.byContradiction fun hlt => hprev ⟨m', by omega, hm'⟩⟩
            have hm1 : m = r + 1 := by
              by_cases hmr : m ≤ r; exact absurd ⟨m, hmr, hex⟩ hprev; omega
            exact hm1 ▸ hex
      rcases hmark_ex v with ⟨m, len, hmw⟩
      exact hwf m ⟨m, Nat.le_refl m, len, hmw⟩
    let hfun : V → Nat := fun v => Classical.choose (hmin_ex v)
    have hfun_spec : ∀ v, (∃ len, MarkWalk G t isInt len v (hfun v)) ∧ (∀ m, (∃ len, MarkWalk G t isInt len v m) → hfun v ≤ m) :=
      fun v => Classical.choose_spec (hmin_ex v)
    have hfun_t : hfun t = 0 := Nat.le_zero.mp ((hfun_spec t).2 0 ⟨0, MarkWalk.zero⟩)
    have hfun_edge : ∀ u v, G.adj u v → hfun v ≤ hfun u + (if isInt v then 1 else 0) := by
      intro u v hadj
      rcases (hfun_spec u).1 with ⟨len, hmw⟩
      exact (hfun_spec v).2 _ ⟨len + 1, MarkWalk.step hadj hmw⟩
    have hfun_s : k - 1 ≤ hfun s := by
      rcases (hfun_spec s).1 with ⟨len, hmw⟩
      have hex_list : ∀ {len : Nat} {v : V} {m : Nat}, MarkWalk G t isInt len v m →
          ∃ l : List V, ∃ hne : l ≠ [], l.head hne = t ∧ l.getLast hne = v ∧
            (∀ i, (h : i + 1 < l.length) → G.adj (l[i]'(by omega)) (l[i + 1]'h)) ∧
            (l.filter isInt).length = m := by
        intro len v m hmw'; induction hmw' with
        | zero =>
          refine ⟨[t], by simp, rfl, rfl, fun i hi => by simp at hi, ?_⟩
          have htnot : isInt t = false := by simp [isInt]
          simp [htnot]
        | @step len' u v m' hadj _ ih =>
          have hm : m' + (if isInt v then 1 else 0) = m' + (if isInt v then 1 else 0) := rfl
          rcases ih with ⟨l, hne, hhd, hlt, hch, hcnt⟩
          refine ⟨l ++ [v], by simp, ?_, ?_, ?_, ?_⟩
          · cases hL : l with | nil => exact absurd hL hne | cons a bs => simp only [hL] at hhd ⊢; exact hhd
          · simp
          · intro i hi
            by_cases h1 : i + 1 < l.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]; exact hch i h1
            · have hlpos : 1 ≤ l.length := by cases l with | nil => exact absurd rfl hne | cons _ _ => simp
              have hi_eq : i = l.length - 1 := by simp at hi; omega
              rw [List.getElem_append_left (by omega)]
              rw [List.getElem_append_right (by omega)]
              have hidx : i + 1 - l.length = 0 := by omega
              simp only [hidx, List.getElem_cons_zero]
              have hlast : l[i]'(by omega) = l.getLast hne := by
                rw [List.getLast_eq_getElem]; congr 1
              rw [hlast, hlt]; exact hadj
          · rw [List.filter_append, List.length_append, hcnt, hm]; cases hv : isInt v <;> simp [hv]
      rcases hex_list hmw with ⟨l, hne, hhd, hlt, hch, hcnt⟩
      -- Loop-erase `l` into a `Nodup` sublist of `l` (whose `isInt`-filter length is `≤ (l.filter isInt).length`)!
      have herase : ∀ (n : Nat) (l : List V) (hne : l ≠ []), l.length ≤ n →
          (∀ i, (h : i + 1 < l.length) → G.adj (l[i]'(by omega)) (l[i + 1]'h)) →
          ∃ p : List V, ∃ hp : p ≠ [], p.Nodup ∧ p.head hp = l.head hne ∧ p.getLast hp = l.getLast hne ∧
            (∀ i, (h : i + 1 < p.length) → G.adj (p[i]'(by omega)) (p[i + 1]'h)) ∧
            (p.filter isInt).length ≤ (l.filter isInt).length := by
        intro n; induction n with
        | zero => intro l hne hlen; cases l with | nil => exact absurd rfl hne | cons _ _ => simp at hlen
        | succ r ih =>
          intro l hne hlen hch
          cases l with
          | nil => exact absurd rfl hne
          | cons a rest =>
            cases rest with
            | nil => exact ⟨[a], by simp, (by simp), rfl, rfl, fun i hi => by simp at hi, Nat.le_refl _⟩
            | cons b bs =>
              have hch' : ∀ i, (h : i + 1 < (b :: bs).length) → G.adj ((b :: bs)[i]'(by omega)) ((b :: bs)[i + 1]'h) :=
                fun i hi => hch (i + 1) (by simp at hi ⊢; omega)
              rcases ih (b :: bs) (by simp) (by simp at hlen; omega) hch' with ⟨q, hq, hndq, hhdq, hltq, hchq, hcntq⟩
              by_cases haq : a ∈ q
              · -- Take suffix of `q` from `a`!
                have hsuf : ∀ (xs : List V) (hxs : xs ≠ []), a ∈ xs → xs.Nodup →
                    (∀ i, (h : i + 1 < xs.length) → G.adj (xs[i]'(by omega)) (xs[i + 1]'h)) →
                    ∃ sf : List V, ∃ hsf : sf ≠ [], sf.Nodup ∧ sf.head hsf = a ∧ sf.getLast hsf = xs.getLast hxs ∧
                      (∀ i, (h : i + 1 < sf.length) → G.adj (sf[i]'(by omega)) (sf[i + 1]'h)) ∧
                      (sf.filter isInt).length ≤ (xs.filter isInt).length := by
                  intro xs; induction xs with
                  | nil => intro h; exact absurd rfl h
                  | cons x rs ihr =>
                    intro hxs hm hnd hcx
                    rcases List.mem_cons.mp hm with rfl | hrs
                    · exact ⟨a :: rs, hxs, hnd, rfl, rfl, hcx, Nat.le_refl _⟩
                    · have hrs_ne : rs ≠ [] := fun h => by subst h; cases hrs
                      rw [List.nodup_cons] at hnd
                      rcases ihr hrs_ne hrs hnd.2 (fun i hi => hcx (i + 1) (by simp; omega)) with ⟨sf, hsf, hnd', hhd', hlt', hch', hcn'⟩
                      refine ⟨sf, hsf, hnd', hhd', ?_, hch', ?_⟩
                      · rw [hlt']; cases rs with | nil => exact absurd rfl hrs_ne | cons _ _ => rfl
                      · rw [List.filter_cons]; cases isInt x <;> simp <;> omega
                rcases hsuf q hq haq hndq hchq with ⟨sf, hsf, hnd', hhd', hlt', hch', hcn'⟩
                refine ⟨sf, hsf, hnd', hhd', by rw [hlt', hltq]; rfl, hch', ?_⟩
                rw [List.filter_cons]; cases isInt a <;> simp <;> omega
              · -- Prepend `a` to `q`!
                refine ⟨a :: q, by simp, List.nodup_cons.mpr ⟨haq, hndq⟩, rfl, ?_, ?_, ?_⟩
                · cases hQ : q with | nil => exact absurd hQ hq | cons c cs => simp only [hQ] at hltq ⊢; exact hltq
                · intro i hi; cases i with
                  | zero =>
                    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
                    have h0 : q[0]'(by cases q with | nil => exact absurd rfl hq | cons _ _ => simp) = q.head hq := by
                      cases q with | nil => exact absurd rfl hq | cons _ _ => rfl
                    rw [h0, hhdq]; exact hch 0 (by simp)
                  | succ j => simp only [List.getElem_cons_succ]; exact hchq j (by simp at hi; omega)
                · rw [List.filter_cons, List.filter_cons]; cases isInt a <;> simp <;> omega
      rcases herase l.length l hne (Nat.le_refl _) hch with ⟨p, hp, hndp, hhdp, hltp, hchp, hcntp⟩
      -- Reverse `p` to get a `SimplePath G s t`!
      have hrev_ne : p.reverse ≠ [] := by simp [hp]
      let P : SimplePath G s t := {
        verts := p.reverse
        ne_nil := hrev_ne
        nodup := nodup_rev hndp
        head_eq := by rw [List.head_reverse, hltp, hlt]
        last_eq := by rw [List.getLast_reverse, hhdp, hhd]
        adj_chain := fun i hi => by
          rw [List.length_reverse] at hi
          rw [List.getElem_reverse, List.getElem_reverse]
          have h1 : p.length - 1 - (i + 1) + 1 = p.length - 1 - i := by omega
          have hadj := hchp (p.length - 1 - (i + 1)) (by omega)
          have heq : p[p.length - 1 - (i + 1) + 1]'(by omega) = p[p.length - 1 - i]'(by omega) := by congr 1
          rw [heq] at hadj; exact G.symm hadj
      }
      have hP_T := hT.2.2.2 P
      -- Count: `(P.verts.filter (· ∈ T)).length ≤ (P.verts.filter isInt).length + 2` (since `P.verts` is `Nodup`, `s` and `t` appear once each)!
      have hsplit_T : (P.verts.filter (fun v => decide (v ∈ T))).length ≤ (P.verts.filter isInt).length + 2 := by
        have haux : ∀ (xs : List V), xs.Nodup →
            (xs.filter (fun v => decide (v ∈ T))).length ≤
            (xs.filter isInt).length + (if s ∈ xs then 1 else 0) + (if t ∈ xs then 1 else 0) := by
          intro xs; induction xs with
          | nil => intro _; simp
          | cons a rs ihr =>
            intro hnd; rw [List.nodup_cons] at hnd
            have ih' := ihr hnd.2
            rw [List.filter_cons, List.filter_cons]
            by_cases haT : a ∈ T
            · by_cases has : a = s
              · subst has
                have hint : isInt a = false := decide_eq_false (fun h => h.2.1 rfl)
                simp only [haT, decide_true, hint, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.mem_cons, true_or]
                have hns : a ∉ rs := hnd.1
                simp only [hns, ↓reduceIte] at ih'
                by_cases hat : t ∈ rs
                · simp only [hat, or_true, ↓reduceIte] at ih' ⊢; omega
                · have hne : t ≠ a := Ne.symm hst
                  simp only [hat, hne, or_self, ↓reduceIte] at ih' ⊢; omega
              · by_cases hat : a = t
                · subst hat
                  have hint : isInt a = false := decide_eq_false (fun h => h.2.2 rfl)
                  simp only [haT, decide_true, hint, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.mem_cons, true_or]
                  have hnt : a ∉ rs := hnd.1
                  simp only [hnt, ↓reduceIte] at ih'
                  by_cases hsr : s ∈ rs
                  · simp only [hsr, or_true, ↓reduceIte] at ih' ⊢; omega
                  · simp only [hsr, hst, or_self, ↓reduceIte] at ih' ⊢; omega
                · have hint : isInt a = true := decide_eq_true ⟨haT, has, hat⟩
                  simp only [haT, decide_true, hint, ↓reduceIte, List.length_cons, List.mem_cons, Ne.symm has, Ne.symm hat, false_or]
                  omega
            · have hint : isInt a = false := decide_eq_false (fun h => haT h.1)
              have hnas : s ≠ a := fun h => haT (h ▸ hT.2.1)
              have hnat : t ≠ a := fun h => haT (h ▸ hT.2.2.1)
              simp only [haT, decide_false, hint, Bool.false_eq_true, ↓reduceIte, List.mem_cons, hnas, hnat, false_or]
              omega
        have := haux P.verts P.nodup
        by_cases h1 : s ∈ P.verts <;> by_cases h2 : t ∈ P.verts <;> simp [h1, h2] at this <;> omega
      have hrev_cnt : (P.verts.filter isInt).length = (p.filter isInt).length := by
        change (p.reverse.filter isInt).length = (p.filter isInt).length
        rw [List.filter_reverse, List.length_reverse]
      omega
    -- Build board `X`: `2^k - 1` at `s`, `1` at `v ∉ T`, `0` elsewhere!
    let X : Board V := fun v => if v = s then 2 ^ k - 1 else if v ∈ T then 0 else 1
    have hmass : mass G X + 1 = 2 ^ k + G.verts.length - T.length := by
      have h1 : BipartiteBalance.total G.verts X = (2 ^ k - 1) + BipartiteBalance.total G.verts (fun v => if v ∈ T then 0 else 1) := by
        have haux : ∀ l : List V, l.Nodup → s ∈ l →
            BipartiteBalance.total l X = (2 ^ k - 1) + BipartiteBalance.total l (fun v => if v ∈ T then 0 else 1) := by
          intro l hnd hm; induction l with
          | nil => cases hm
          | cons a rest ih =>
            rw [List.nodup_cons] at hnd; rw [total_cons, total_cons]
            rcases List.mem_cons.mp hm with rfl | ht
            · simp only [X, ↓reduceIte, hT.2.1]
              have hrest : BipartiteBalance.total rest X = BipartiteBalance.total rest (fun v => if v ∈ T then 0 else 1) := by
                apply total_congr rest; intro x hx
                have hne : x ≠ s := fun h => hnd.1 (h ▸ hx)
                simp [X, hne]
              rw [hrest]; omega
            · have hne : a ≠ s := fun h => hnd.1 (h ▸ ht)
              have hXa : X a = if a ∈ T then 0 else 1 := by dsimp only [X]; simp [hne]
              rw [hXa]; have := ih hnd.2 ht; omega
        exact haux G.verts G.nodup (G.complete s)
      have h2 : BipartiteBalance.total G.verts (fun v => if v ∈ T then 0 else 1) + T.length = G.verts.length := by
        have haux : ∀ l : List V,
            BipartiteBalance.total l (fun v => if v ∈ T then 0 else 1) + (l.filter (fun v => decide (v ∈ T))).length = l.length := by
          intro l; induction l with
          | nil => simp [BipartiteBalance.total]
          | cons a rest ih =>
            rw [total_cons, List.filter_cons, List.length_cons]
            by_cases ha : a ∈ T <;> simp [ha] <;> omega
        have hf := haux G.verts
        have hTfilt : (G.verts.filter (fun v => decide (v ∈ T))).length = T.length := by
          have hsub1 : ∀ x ∈ G.verts.filter (fun v => decide (v ∈ T)), x ∈ T := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
          have hsub2 : ∀ x ∈ T, x ∈ G.verts.filter (fun v => decide (v ∈ T)) := fun x hx => List.mem_filter.mpr ⟨G.complete x, decide_eq_true hx⟩
          have hndf : (G.verts.filter (fun v => decide (v ∈ T))).Nodup := by
            have hfil : ∀ (l : List V) (p : V → Bool), l.Nodup → (l.filter p).Nodup := by
              intro l p hl; induction l with
              | nil => simp
              | cons a r ihr =>
                rw [List.nodup_cons] at hl; rw [List.filter_cons]; cases p a
                · exact ihr hl.2
                · simp only [↓reduceIte, List.nodup_cons]; exact ⟨fun hm => hl.1 (List.mem_filter.mp hm).1, ihr hl.2⟩
            exact hfil _ _ G.nodup
          have hcard : ∀ (l₁ l₂ : List V), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
            intro l₁; induction l₁ with
            | nil => intro _ _ _; exact Nat.zero_le _
            | cons a r ihr =>
              intro l₂ hnd hsub; rw [List.nodup_cons] at hnd
              let l₂' := l₂.filter (fun x => decide (x ≠ a))
              have h1 := ihr l₂' hnd.2 (fun x hx => List.mem_filter.mpr ⟨hsub x (List.Mem.tail a hx), decide_eq_true (fun h => hnd.1 (h ▸ hx))⟩)
              have hdrop : l₂'.length + 1 ≤ l₂.length := by
                have ha : a ∈ l₂ := hsub a (List.Mem.head r)
                have haux3 : ∀ l : List V, a ∈ l → (l.filter (fun x => decide (x ≠ a))).length + 1 ≤ l.length := by
                  intro l hm; induction l with
                  | nil => cases hm
                  | cons b s ihs =>
                    rw [List.filter_cons, List.length_cons]
                    rcases List.mem_cons.mp hm with rfl | hs
                    · simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
                      have := List.length_filter_le (fun x => decide (x ≠ a)) s
                      have heq : (s.filter (fun x => decide ¬x = a)).length = (s.filter (fun x => decide (x ≠ a))).length := rfl
                      omega
                    · by_cases hba : b = a
                      · subst hba; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
                        have := List.length_filter_le (fun x => decide (x ≠ b)) s
                        have heq : (s.filter (fun x => decide ¬x = b)).length = (s.filter (fun x => decide (x ≠ b))).length := rfl
                        omega
                      · simp only [decide_eq_true hba, ↓reduceIte, List.length_cons]; have := ihs hs; omega
                exact haux3 l₂ ha
              rw [List.length_cons]; omega
          exact Nat.le_antisymm (hcard _ _ hndf hsub1) (hcard _ _ hT.1 hsub2)
        rw [hTfilt] at hf; exact hf
      have hp1 : 1 ≤ 2 ^ k := two_pow_pos k
      unfold mass; omega
    refine ⟨X, hmass, ?_⟩
    -- Build `DualCert G X t` with `z v = 2^(-hfun v)` and `c v = if isInt v then z v else 0`!
    apply dualCert_refutes_flow G (by simp [X, Ne.symm hst, hT.2.2.1])
    refine {
      z := fun v => RatQ.invTwoPow (hfun v)
      c := fun v => if isInt v then RatQ.invTwoPow (hfun v) else 0
      zt := by rw [hfun_t, RatQ.invTwoPow_zero]
      z_nn := fun v => (RatQ.invTwoPow_pos (hfun v)).1
      c_nn := fun v => by split; exact (RatQ.invTwoPow_pos _).1; exact RatQ.le_refl 0
      c_le_z := fun v => by split; exact RatQ.le_refl _; exact (RatQ.invTwoPow_pos _).1
      edge_ok := fun u v _ hadj => by
        have hed := hfun_edge v u (G.symm hadj)
        by_cases hu : isInt u = true
        · simp only [hu, ↓reduceIte]
          have h2 : RatQ.invTwoPow (hfun u) + RatQ.invTwoPow (hfun u) = RatQ.ofNat 2 * RatQ.invTwoPow (hfun u) := by
            have : RatQ.ofNat 2 = (1 : RatQ) + 1 := RatQ.ofNat_add 1 1
            rw [this, RatQ.right_distrib, RatQ.one_mul]
          rw [h2]
          by_cases hu0 : hfun u = 0
          · rw [hu0, RatQ.invTwoPow_zero, RatQ.mul_one]
            exact RatQ.le_trans (RatQ.invTwoPow_anti (Nat.zero_le _)) (by rw [RatQ.invTwoPow_zero]; exact RatQ.ofNat_le.mpr (by omega))
          · have hpred : hfun u = (hfun u - 1) + 1 := by omega
            rw [hpred, RatQ.two_mul_invTwoPow_succ]
            have hle : hfun u - 1 ≤ hfun v := by simp [hu] at hed; omega
            exact RatQ.invTwoPow_anti hle
        · have huf : isInt u = false := Bool.eq_false_iff.mpr hu
          simp only [huf, Bool.false_eq_true, ↓reduceIte, RatQ.add_zero]
          have hle : hfun u ≤ hfun v := by simp [huf] at hed; omega
          exact RatQ.invTwoPow_anti hle
      cost_lt_one := by
        -- Only vertex `s` has nonzero term: `z(s) * ⌊(2^k - 1)/2⌋ = 2^(-hfun s) * (2^(k-1) - 1) < 1`!
        have honly_s : RatQ.sumList G.verts (fun i =>
            if i = t then (0 : RatQ)
            else RatQ.invTwoPow (hfun i) * RatQ.ofNat (X i / 2) +
                 (if isInt i then RatQ.invTwoPow (hfun i) else 0) * RatQ.ofNat ((X i + 1) / 2)) =
            RatQ.invTwoPow (hfun s) * RatQ.ofNat ((2 ^ k - 1) / 2) := by
          have hc : RatQ.sumList G.verts (fun i =>
              if i = t then (0 : RatQ)
              else RatQ.invTwoPow (hfun i) * RatQ.ofNat (X i / 2) +
                   (if isInt i then RatQ.invTwoPow (hfun i) else 0) * RatQ.ofNat ((X i + 1) / 2)) =
              RatQ.sumList G.verts (fun i => if i = s then RatQ.invTwoPow (hfun s) * RatQ.ofNat ((2 ^ k - 1) / 2) else 0) := by
            apply RatQ.sumList_congr; intro i _
            by_cases hit : i = t
            · subst hit; simp [Ne.symm hst]
            · by_cases his : i = s
              · subst his; simp only [hit, ↓reduceIte, X]
                have hns : isInt i = false := by simp [isInt]
                simp [hns, RatQ.zero_mul, RatQ.add_zero]
              · simp only [hit, his, ↓reduceIte, X]
                by_cases hiT : i ∈ T
                · simp only [hiT, ↓reduceIte]; change _ * (0 : RatQ) + _ * 0 = 0
                  rw [RatQ.mul_zero, RatQ.mul_zero, RatQ.add_zero]
                · have hni : isInt i = false := decide_eq_false (fun h => hiT h.1)
                  simp only [hiT, hni, Bool.false_eq_true, ↓reduceIte]
                  change _ * (0 : RatQ) + 0 * _ = 0
                  rw [RatQ.mul_zero, RatQ.zero_mul, RatQ.add_zero]
          rw [hc, RatQ.sumList_single G.nodup (G.complete s)]
        rw [honly_s]
        have hhalf : (2 ^ k - 1) / 2 = 2 ^ (k - 1) - 1 := by
          have hpow2 : 2 ^ k = 2 ^ (k - 1) * 2 := by
            calc 2 ^ k = 2 ^ ((k - 1) + 1) := by congr 1; omega
              _ = 2 ^ (k - 1) * 2 := Nat.pow_succ _ _
          have := two_pow_pos (k - 1); omega
        rw [hhalf]
        have hlt_pow : 2 ^ (k - 1) - 1 < 2 ^ (k - 1) := by have := two_pow_pos (k - 1); omega
        have h1 : RatQ.invTwoPow (hfun s) * RatQ.ofNat (2 ^ (k - 1) - 1) ≤
            RatQ.invTwoPow (k - 1) * RatQ.ofNat (2 ^ (k - 1) - 1) :=
          RatQ.mul_le_mul_of_nonneg_right (RatQ.invTwoPow_anti hfun_s) (RatQ.ofNat_nonneg _)
        have h2 : RatQ.invTwoPow (k - 1) * RatQ.ofNat (2 ^ (k - 1) - 1) < 1 := by
          have hltq : RatQ.ofNat (2 ^ (k - 1) - 1) < RatQ.ofNat (2 ^ (k - 1)) :=
            ⟨RatQ.ofNat_le.mpr (Nat.le_of_lt hlt_pow), fun h => Nat.ne_of_lt hlt_pow (RatQ.ofNat_eq.mp h)⟩
          have hd : (0 : RatQ) < RatQ.invTwoPow (k - 1) * (RatQ.ofNat (2 ^ (k - 1)) - RatQ.ofNat (2 ^ (k - 1) - 1)) := by
            apply RatQ.mul_pos (RatQ.invTwoPow_pos _)
            refine ⟨RatQ.sub_nonneg.mpr hltq.1, fun hz => hltq.2 ?_⟩
            have h0 : RatQ.ofNat (2 ^ (k - 1)) + -RatQ.ofNat (2 ^ (k - 1) - 1) = 0 := hz.symm
            calc RatQ.ofNat (2 ^ (k - 1) - 1) = RatQ.ofNat (2 ^ (k - 1) - 1) + 0 := (RatQ.add_zero _).symm
              _ = RatQ.ofNat (2 ^ (k - 1) - 1) + (RatQ.ofNat (2 ^ (k - 1)) + -RatQ.ofNat (2 ^ (k - 1) - 1)) := by rw [h0]
              _ = RatQ.ofNat (2 ^ (k - 1)) := by rw [RatQ.add_comm (RatQ.ofNat (2 ^ (k - 1))), ← RatQ.add_assoc, RatQ.add_right_neg, RatQ.zero_add]
          have he : RatQ.invTwoPow (k - 1) * (RatQ.ofNat (2 ^ (k - 1)) - RatQ.ofNat (2 ^ (k - 1) - 1)) =
              1 - RatQ.invTwoPow (k - 1) * RatQ.ofNat (2 ^ (k - 1) - 1) := by
            show RatQ.invTwoPow (k - 1) * (RatQ.ofNat (2 ^ (k - 1)) + -RatQ.ofNat (2 ^ (k - 1) - 1)) = 1 + -(RatQ.invTwoPow (k - 1) * RatQ.ofNat (2 ^ (k - 1) - 1))
            rw [RatQ.left_distrib, RatQ.mul_neg, RatQ.mul_comm (RatQ.invTwoPow _), RatQ.ofNat_twoPow_mul_invTwoPow]
          rw [he] at hd
          refine ⟨RatQ.sub_nonneg.mp hd.1, fun heq => hd.2 ?_⟩
          rw [heq]; change (0 : RatQ) = 1 + -1; exact (RatQ.add_right_neg 1).symm
        exact RatQ.lt_of_le_of_lt h1 h2
    }

/-- Dyadic exponent `j` of a positive rational `z ∈ (0, 1]` with `2^{-(j+1)} ≤ z < 2^{-j}` (for `z < 1`),
    and `0` for `z = 1`. -/
private theorem dyad_decomp {z : RatQ} (hpos : (0 : RatQ) < z) (hle1 : z ≤ 1) :
    z = 1 ∨ ∃ j : Nat, RatQ.invTwoPow (j + 1) ≤ z ∧ z < RatQ.invTwoPow j := by
  by_cases h1 : z = 1
  · exact Or.inl h1
  · right
    have hlt1 : z < 1 := ⟨hle1, h1⟩
    -- Find `N` with `2^(-N) ≤ z` directly from `z`'s representation `num / den`!
    have hex_pow : ∃ N : Nat, RatQ.invTwoPow N ≤ z := by
      revert hpos
      refine Quotient.ind (motive := fun (q : RatQ) => (0 : RatQ) < q → ∃ N : Nat, RatQ.invTwoPow N ≤ q) (fun x hp => ?_) z
      have hxpos : 0 < x.num := by
        change (0 : Int) * x.den ≤ x.num * (1 : Nat) ∧ _ at hp
        have hne : x.num ≠ 0 := fun h0 => hp.2 (Quotient.sound (by change (0 : Int) * x.den = x.num * (1 : Nat); simp [h0]))
        omega
      refine ⟨x.den, ?_⟩
      change (1 : Int) * (x.den : Nat) ≤ x.num * (2 ^ x.den : Nat)
      have hlt := lt_two_pow x.den
      have h1 : (1 : Int) * x.den ≤ (1 : Int) * (2 ^ x.den : Nat) := by omega
      have h2 : (1 : Int) * (2 ^ x.den : Nat) ≤ x.num * (2 ^ x.den : Nat) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    -- By well-ordering, take the LEAST `m` with `invTwoPow m ≤ z`; since `z < 1`, `m = j + 1`!
    have hwf : ∀ n, (∃ m ≤ n, RatQ.invTwoPow m ≤ z) →
        ∃ m, RatQ.invTwoPow m ≤ z ∧ ∀ r, r < m → z < RatQ.invTwoPow r := by
      intro n; induction n with
      | zero =>
        rintro ⟨m, hm, hle⟩; have hm0 : m = 0 := by omega
        exact ⟨0, hm0 ▸ hle, fun r hr => by omega⟩
      | succ k ih =>
        rintro ⟨m, hm, hle⟩
        by_cases hprev : ∃ m' ≤ k, RatQ.invTwoPow m' ≤ z
        · exact ih hprev
        · refine ⟨k + 1, ?_, fun r hr => ?_⟩
          · have : m = k + 1 := by by_cases hmk : m ≤ k; exact absurd ⟨m, hmk, hle⟩ hprev; omega
            rwa [← this]
          · rcases RatQ.le_total (RatQ.invTwoPow r) z with h1 | h2
            · exact absurd ⟨r, by omega, h1⟩ hprev
            · refine ⟨h2, fun heq => hprev ⟨r, by omega, heq ▸ RatQ.le_refl _⟩⟩
    rcases hex_pow with ⟨N, hN⟩
    rcases hwf N ⟨N, Nat.le_refl N, hN⟩ with ⟨m, hm, hmin⟩
    cases m with
    | zero =>
      rw [RatQ.invTwoPow_zero] at hm
      exact absurd (RatQ.le_antisymm hle1 hm) h1
    | succ j => exact ⟨j, hm, hmin j (Nat.lt_succ_self j)⟩

/-- **Upper bound half of `prop:rho-cut` (Exact Finite Dyadic Rounding):**
    If `X` (`X t = 0`) admits a `DualCert G X t`, then there exist `s ∈ V`, `1 ≤ k ≤ dist(s, t)`,
    and a valid marked set `T` for `(G, s, t, k)` such that `mass G X < 2^k + n - |T|`! -/
theorem dualCert_implies_cut_bound (G : Graph V) (hconn : Connected G) {X : Board V} {t : V}
    (hXt : X t = 0) (D : DualCert G X t) :
    ∃ (s : V) (k d : Nat) (T : List V),
      HasDist G s t d ∧ k ≤ d ∧ ValidMarkedSet G s t k T ∧
      mass G X + T.length < 2 ^ k + G.verts.length := by
  -- Step 1: Cap `z1 v := min 1 (D.z v)` and recompute `c1 v := max 0 (max_{j ~ v} z1 j - z1 v)`.
  let z1 : V → RatQ := fun v => RatQ.rmin 1 (D.z v)
  have hz1_t : z1 t = 1 := by
    unfold z1; rw [D.zt]; exact RatQ.le_antisymm (RatQ.rmin_le_left 1 1) (RatQ.le_rmin (RatQ.le_refl 1) (RatQ.le_refl 1))
  have hz1_le1 : ∀ v, z1 v ≤ 1 := fun v => RatQ.rmin_le_left 1 (D.z v)
  have hz1_leD : ∀ v, z1 v ≤ D.z v := fun v => RatQ.rmin_le_right 1 (D.z v)
  have hz1_nn : ∀ v, (0 : RatQ) ≤ z1 v := fun v => RatQ.le_rmin RatQ.zero_lt_one.1 (D.z_nn v)
  -- Helper: max of `f` over a list `l` starting from `a`
  have hmaxOver_spec : ∀ (f : V → RatQ) (a : RatQ) (l : List V),
      a ≤ maxOverQ f a l ∧ (∀ x ∈ l, f x ≤ maxOverQ f a l) ∧
      (∀ U, a ≤ U → (∀ x ∈ l, f x ≤ U) → maxOverQ f a l ≤ U) ∧
      (maxOverQ f a l = a ∨ ∃ x ∈ l, maxOverQ f a l = f x) := by
    intro f a l; induction l generalizing a with
    | nil => exact ⟨RatQ.le_refl a, by simp, fun _ h _ => h, Or.inl rfl⟩
    | cons x xs ih =>
      rcases ih (RatQ.rmax a (f x)) with ⟨h1, h2, h3, h4⟩
      refine ⟨RatQ.le_trans (RatQ.le_rmax_left _ _) h1, fun y hy => ?_, fun U hU hxs => ?_, ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hm
        · exact RatQ.le_trans (RatQ.le_rmax_right _ _) h1
        · exact h2 y hm
      · exact h3 U (RatQ.rmax_le hU (hxs x (List.Mem.head xs))) (fun y hy => hxs y (List.Mem.tail x hy))
      · rcases h4 with heq | ⟨y, hy, heq⟩
        · by_cases hcmp : a ≤ f x
          · have hr : RatQ.rmax a (f x) = f x := ite_eq_left_iff.mpr (fun hn => absurd hcmp hn)
            exact Or.inr ⟨x, List.Mem.head xs, heq.trans hr⟩
          · have hr : RatQ.rmax a (f x) = a := ite_eq_right_iff.mpr (fun he => absurd he hcmp)
            exact Or.inl (heq.trans hr)
        · exact Or.inr ⟨y, List.Mem.tail x hy, heq⟩
  -- For each `i`, `w1 i = max (z1 i) (max_{j ~ i} z1 j)`, and `c1 i = w1 i - z1 i`!
  let nbrs (i : V) : List V := G.verts.filter (fun j => decide (G.adj i j))
  let w1 (i : V) : RatQ := maxOverQ z1 (z1 i) (nbrs i)
  let c1 (i : V) : RatQ := w1 i - z1 i
  have hw1_mem : ∀ i, ∃ v : V, w1 i = z1 v := by
    intro i; rcases (hmaxOver_spec z1 (z1 i) (nbrs i)).2.2.2 with h | ⟨v, _, hv⟩
    · exact ⟨i, h⟩
    · exact ⟨v, hv⟩
  have hz1_pos : ∀ v, (0 : RatQ) < z1 v := by
    -- Along every edge `u ~ v`, `z1 u ≤ 2 * z1 v` (for `v ≠ t`: `D.z u ≤ D.z v + D.c v ≤ 2 D.z v`; for `v = t`: `z1 t = 1 ≥ z1 u`)!
    have h2edge : ∀ u v, G.adj u v → z1 u ≤ RatQ.ofNat 2 * z1 v := by
      intro u v hadj
      have h2 : RatQ.ofNat 2 * z1 v = z1 v + z1 v := by
        have : RatQ.ofNat 2 = (1 : RatQ) + 1 := RatQ.ofNat_add 1 1
        rw [this, RatQ.right_distrib, RatQ.one_mul]
      rw [h2]
      by_cases hvt : v = t
      · subst hvt; rw [hz1_t]
        exact RatQ.le_trans (hz1_le1 u) (by have := RatQ.add_le_add (RatQ.le_refl (1 : RatQ)) RatQ.zero_lt_one.1; rwa [RatQ.add_zero] at this)
      · by_cases h1 : 1 ≤ D.z v
        · have hz1v : z1 v = 1 := RatQ.le_antisymm (hz1_le1 v) (RatQ.le_rmin (RatQ.le_refl 1) h1)
          rw [hz1v]
          exact RatQ.le_trans (hz1_le1 u) (by have := RatQ.add_le_add (RatQ.le_refl (1 : RatQ)) RatQ.zero_lt_one.1; rwa [RatQ.add_zero] at this)
        · have hz1v : z1 v = D.z v := by
            rcases RatQ.le_total (D.z v) 1 with hle | hge
            · exact RatQ.le_antisymm (hz1_leD v) (RatQ.le_rmin hle (RatQ.le_refl _))
            · exact absurd hge h1
          rw [hz1v]
          exact RatQ.le_trans (hz1_leD u) (RatQ.le_trans (D.edge_ok v u hvt (G.symm hadj)) (RatQ.add_le_add (RatQ.le_refl _) (D.c_le_z v)))
    -- Induct along walk from `t` to `v`!
    intro v
    rcases walk_to_walkLen (hconn t v) with ⟨len, hw⟩
    have haux : ∀ (l : Nat) {a b : V}, WalkLen G a b l → (0 : RatQ) < z1 a → (0 : RatQ) < z1 b := by
      intro l; induction l with
      | zero => intro a b hab ha; subst hab; exact ha
      | succ r ih =>
        intro a b ⟨w, hadj, hwr⟩ ha
        apply ih hwr
        have hle := h2edge a w hadj
        refine ⟨hz1_nn w, fun h0 => ?_⟩
        rw [← h0, RatQ.mul_zero] at hle
        exact ha.2 (RatQ.le_antisymm ha.1 hle)
    exact haux len hw (by rw [hz1_t]; exact RatQ.zero_lt_one)
  have hc1_le_D : ∀ i, i ≠ t → c1 i ≤ D.c i := by
    intro i hit
    have hw_le : w1 i ≤ z1 i + D.c i := by
      apply (hmaxOver_spec z1 (z1 i) (nbrs i)).2.2.1
      · have := RatQ.add_le_add (RatQ.le_refl (z1 i)) (D.c_nn i); rwa [RatQ.add_zero] at this
      · intro j hj
        have hadj : G.adj i j := of_decide_eq_true (List.mem_filter.mp hj).2
        by_cases h1 : 1 ≤ D.z i
        · have hzi : z1 i = 1 := RatQ.le_antisymm (hz1_le1 i) (RatQ.le_rmin (RatQ.le_refl 1) h1)
          rw [hzi]
          have := RatQ.add_le_add (RatQ.le_refl (1 : RatQ)) (D.c_nn i); rw [RatQ.add_zero] at this
          exact RatQ.le_trans (hz1_le1 j) this
        · have hzi : z1 i = D.z i := by
            rcases RatQ.le_total (D.z i) 1 with hle | hge
            · exact RatQ.le_antisymm (hz1_leD i) (RatQ.le_rmin hle (RatQ.le_refl _))
            · exact absurd hge h1
          rw [hzi]; exact RatQ.le_trans (hz1_leD j) (D.edge_ok i j hit hadj)
    have hadd := RatQ.add_le_add_left hw_le (-z1 i)
    have el : -z1 i + w1 i = c1 i := RatQ.add_comm _ _
    have er : -z1 i + (z1 i + D.c i) = D.c i := by rw [← RatQ.add_assoc, RatQ.add_left_neg, RatQ.zero_add]
    rwa [el, er] at hadd
  have hcost1_lt : RatQ.sumList G.verts (fun i =>
      if i = t then 0 else z1 i * RatQ.ofNat (X i / 2) + c1 i * RatQ.ofNat ((X i + 1) / 2)) < 1 := by
    have hle : RatQ.sumList G.verts (fun i =>
        if i = t then 0 else z1 i * RatQ.ofNat (X i / 2) + c1 i * RatQ.ofNat ((X i + 1) / 2)) ≤
        RatQ.sumList G.verts (fun i =>
        if i = t then 0 else D.z i * RatQ.ofNat (X i / 2) + D.c i * RatQ.ofNat ((X i + 1) / 2)) := by
      apply RatQ.sumList_le; intro i _
      by_cases hit : i = t
      · simp [hit]; exact RatQ.le_refl 0
      · simp only [hit, ↓reduceIte]
        exact RatQ.add_le_add
          (RatQ.mul_le_mul_of_nonneg_right (hz1_leD i) (RatQ.ofNat_nonneg _))
          (RatQ.mul_le_mul_of_nonneg_right (hc1_le_D i hit) (RatQ.ofNat_nonneg _))
    exact RatQ.lt_of_le_of_lt hle D.cost_lt_one
  -- Step 2: Dyadic rounding `R_u(z)` over sorted finite rational breakpoints in `[0, 1]`!
  -- For every `z ∈ (0, 1]`, define `dExp z : Nat`, `dThresh z : RatQ`, and `roundQ u z : RatQ`!
  let dExp (z : RatQ) : Nat :=
    if h : (0 : RatQ) < z ∧ z ≤ 1 then
      if h1 : z = 1 then 0
      else Classical.choose ((dyad_decomp h.1 h.2).resolve_left h1)
    else 0
  have hdExp_spec : ∀ {z : RatQ}, (0 : RatQ) < z → z < 1 →
      RatQ.invTwoPow (dExp z + 1) ≤ z ∧ z < RatQ.invTwoPow (dExp z) := by
    intro z hp hlt
    have h1 : (0 : RatQ) < z ∧ z ≤ 1 := ⟨hp, hlt.1⟩
    have h2 : z ≠ 1 := hlt.2
    have heq : dExp z = Classical.choose ((dyad_decomp h1.1 h1.2).resolve_left h2) := by
      unfold dExp; simp [h1, h2]
    rw [heq]; exact Classical.choose_spec ((dyad_decomp h1.1 h1.2).resolve_left h2)
  let dThresh (z : RatQ) : RatQ :=
    if z = 1 then 1 else RatQ.ofNat (2 ^ (dExp z + 1)) * z - 1
  have hdThresh_bounds : ∀ {z : RatQ}, (0 : RatQ) < z → z ≤ 1 → (0 : RatQ) ≤ dThresh z ∧ dThresh z ≤ 1 := by
    intro z hp hle1
    by_cases h1 : z = 1
    · simp [dThresh, h1, RatQ.le_refl]; exact RatQ.zero_lt_one.1
    · simp only [dThresh, h1, ↓reduceIte]
      rcases hdExp_spec hp ⟨hle1, h1⟩ with ⟨hlo, hhi⟩
      constructor
      · have m1 := RatQ.mul_le_mul_of_nonneg_left hlo (RatQ.ofNat_nonneg (2 ^ (dExp z + 1)))
        rw [RatQ.ofNat_twoPow_mul_invTwoPow] at m1
        exact RatQ.sub_nonneg.mpr m1
      · have m2 := RatQ.mul_le_mul_of_nonneg_left hhi.1 (RatQ.ofNat_nonneg (2 ^ (dExp z + 1)))
        have h2 : RatQ.ofNat (2 ^ (dExp z + 1)) * RatQ.invTwoPow (dExp z) = RatQ.ofNat 2 := by
          rw [RatQ.ofNat_twoPow_mul_invTwoPow_of_le (Nat.le_succ _)]; simp
        rw [h2] at m2
        have hsub := RatQ.add_le_add_left m2 (-1 : RatQ)
        have el : (-1 : RatQ) + RatQ.ofNat (2 ^ (dExp z + 1)) * z = RatQ.ofNat (2 ^ (dExp z + 1)) * z - 1 := RatQ.add_comm _ _
        have er : (-1 : RatQ) + RatQ.ofNat 2 = 1 := by
          have : RatQ.ofNat 2 = (1 : RatQ) + 1 := RatQ.ofNat_add 1 1
          rw [this, ← RatQ.add_assoc, RatQ.add_left_neg, RatQ.zero_add]
        rwa [el, er] at hsub
  let roundExp (u z : RatQ) : Nat :=
    if z = 1 then 0 else if u < dThresh z then dExp z else dExp z + 1
  let roundQ (u z : RatQ) : RatQ := RatQ.invTwoPow (roundExp u z)
  -- Property A: `roundQ u` is monotone in `z ∈ (0, 1]` for every `u ∈ [0, 1)`!
  have hround_mono : ∀ {u a b : RatQ}, (0 : RatQ) ≤ u → u < 1 →
      (0 : RatQ) < a → a ≤ b → b ≤ 1 → roundQ u a ≤ roundQ u b := by
    intro u a b _ hu1 ha hab hb1
    unfold roundQ
    apply RatQ.invTwoPow_anti
    unfold roundExp
    by_cases hb : b = 1
    · simp [hb]
    · have ha1 : a ≠ 1 := fun h => hb (RatQ.le_antisymm hb1 (h ▸ hab))
      simp only [hb, ha1, ↓reduceIte]
      rcases hdExp_spec ha ⟨RatQ.le_trans hab hb1, ha1⟩ with ⟨halo, hahi⟩
      rcases hdExp_spec (RatQ.lt_of_lt_of_le ha hab) ⟨hb1, hb⟩ with ⟨hblo, hbhi⟩
      by_cases hcmp : dExp b < dExp a
      · split <;> split <;> omega
      · by_cases heq : dExp b = dExp a
        · rw [heq]
          have hth : dThresh a ≤ dThresh b := by
            simp only [dThresh, ha1, hb, ↓reduceIte, heq]
            have hm := RatQ.mul_le_mul_of_nonneg_left hab (RatQ.ofNat_nonneg (2 ^ (dExp a + 1)))
            have hadd := RatQ.add_le_add_left hm (-1 : RatQ)
            rwa [RatQ.add_comm (-1), RatQ.add_comm (-1)] at hadd
          by_cases h1 : u < dThresh a
          · have h2 : u < dThresh b := RatQ.lt_of_lt_of_le h1 hth
            simp [h1, h2]
          · split <;> omega
        · -- Impossible: `dExp a < dExp b` implies `b < invTwoPow (dExp b) ≤ invTwoPow (dExp a + 1) ≤ a`!
          have hle1 : dExp a + 1 ≤ dExp b := by omega
          have hba : b < a := RatQ.lt_of_lt_of_le hbhi (RatQ.le_trans (RatQ.invTwoPow_anti hle1) halo)
          exact absurd (RatQ.le_antisymm hba.1 hab) hba.2
  -- Property B: Adjacent heights under `roundExp u` differ by at most `1`!
  have hround_edge : ∀ {u : RatQ} (hu0 : (0 : RatQ) ≤ u) (hu1 : u < 1) (i j : V),
      G.adj i j → roundExp u (z1 i) ≤ roundExp u (z1 j) + 1 := by
    intro u hu0 hu1 i j hadj
    -- First note `z1 j ≤ 2 * z1 i`!
    have h2le : z1 j ≤ RatQ.ofNat 2 * z1 i := by
      have h2 : RatQ.ofNat 2 * z1 i = z1 i + z1 i := by
        have : RatQ.ofNat 2 = (1 : RatQ) + 1 := RatQ.ofNat_add 1 1; rw [this, RatQ.right_distrib, RatQ.one_mul]
      rw [h2]
      by_cases hit : i = t
      · subst hit; rw [hz1_t]
        exact RatQ.le_trans (hz1_le1 j) (by have := RatQ.add_le_add (RatQ.le_refl (1 : RatQ)) RatQ.zero_lt_one.1; rwa [RatQ.add_zero] at this)
      · by_cases h1 : 1 ≤ D.z i
        · have hzi : z1 i = 1 := RatQ.le_antisymm (hz1_le1 i) (RatQ.le_rmin (RatQ.le_refl 1) h1)
          rw [hzi]; exact RatQ.le_trans (hz1_le1 j) (by have := RatQ.add_le_add (RatQ.le_refl (1 : RatQ)) RatQ.zero_lt_one.1; rwa [RatQ.add_zero] at this)
        · have hzi : z1 i = D.z i := by
            rcases RatQ.le_total (D.z i) 1 with hle | hge
            · exact RatQ.le_antisymm (hz1_leD i) (RatQ.le_rmin hle (RatQ.le_refl _))
            · exact absurd hge h1
          rw [hzi]
          exact RatQ.le_trans (hz1_leD j) (RatQ.le_trans (D.edge_ok i j hit hadj) (RatQ.add_le_add (RatQ.le_refl _) (D.c_le_z i)))
    -- Show `roundExp u (rmin 1 (2 * z)) + 1 ≥ roundExp u z` for any `z ∈ (0, 1]`!
    have hdouble : ∀ z : RatQ, (0 : RatQ) < z → z ≤ 1 →
        roundExp u z ≤ roundExp u (RatQ.rmin 1 (RatQ.ofNat 2 * z)) + 1 := by
      intro z hz hz1
      by_cases h1 : z = 1
      · simp [roundExp, h1]
      · rcases hdExp_spec hz ⟨hz1, h1⟩ with ⟨hlo, hhi⟩
        by_cases hj0 : dExp z = 0
        · unfold roundExp; simp [h1, hj0]; split <;> omega
        · -- `dExp z ≥ 1`, so `2 * z < 1`, `dExp (2*z) = dExp z - 1`, and `dThresh (2*z) = dThresh z`!
          have h2lt1 : RatQ.ofNat 2 * z < 1 := by
            have hpred : dExp z = (dExp z - 1) + 1 := by omega
            have hm1 : RatQ.ofNat 2 * z < RatQ.ofNat 2 * RatQ.invTwoPow (dExp z) := by
              refine ⟨RatQ.mul_le_mul_of_nonneg_left hhi.1 (RatQ.ofNat_nonneg 2), fun heq => hhi.2 ?_⟩
              have hinv := congrArg (RatQ.inv (RatQ.ofNat 2) * ·) heq
              have h2nz : RatQ.ofNat 2 ≠ 0 := Ne.symm (RatQ.ofNat_pos (by omega)).2
              rwa [← RatQ.mul_assoc, ← RatQ.mul_assoc, RatQ.inv_mul_cancel h2nz, RatQ.one_mul, RatQ.one_mul] at hinv
            rw [hpred, RatQ.two_mul_invTwoPow_succ] at hm1
            exact RatQ.lt_of_lt_of_le hm1 (by rw [← RatQ.invTwoPow_zero]; exact RatQ.invTwoPow_anti (Nat.zero_le _))
          have hmin2 : RatQ.rmin 1 (RatQ.ofNat 2 * z) = RatQ.ofNat 2 * z :=
            RatQ.le_antisymm (RatQ.rmin_le_right _ _) (RatQ.le_rmin h2lt1.1 (RatQ.le_refl _))
          rw [hmin2]
          have h2pos : (0 : RatQ) < RatQ.ofNat 2 * z := RatQ.mul_pos (RatQ.ofNat_pos (by omega)) hz
          rcases hdExp_spec h2pos h2lt1 with ⟨h2lo, h2hi⟩
          have hd2_eq : dExp (RatQ.ofNat 2 * z) = dExp z - 1 := by
            -- Both `invTwoPow (dExp z) ≤ 2*z < invTwoPow (dExp z - 1)` and `invTwoPow (dExp (2z) + 1) ≤ 2z < invTwoPow (dExp (2z))`!
            have hlo' : RatQ.invTwoPow (dExp z) ≤ RatQ.ofNat 2 * z := by
              rw [← RatQ.two_mul_invTwoPow_succ]; exact RatQ.mul_le_mul_of_nonneg_left hlo (RatQ.ofNat_nonneg 2)
            have hhi' : RatQ.ofNat 2 * z < RatQ.invTwoPow (dExp z - 1) := by
              have hpred : dExp z = (dExp z - 1) + 1 := by omega
              have hm1 : RatQ.ofNat 2 * z < RatQ.ofNat 2 * RatQ.invTwoPow (dExp z) := by
                refine ⟨RatQ.mul_le_mul_of_nonneg_left hhi.1 (RatQ.ofNat_nonneg 2), fun heq => hhi.2 ?_⟩
                have hinv := congrArg (RatQ.inv (RatQ.ofNat 2) * ·) heq
                have h2nz : RatQ.ofNat 2 ≠ 0 := Ne.symm (RatQ.ofNat_pos (by omega)).2
                rwa [← RatQ.mul_assoc, ← RatQ.mul_assoc, RatQ.inv_mul_cancel h2nz, RatQ.one_mul, RatQ.one_mul] at hinv
              rwa [hpred, RatQ.two_mul_invTwoPow_succ] at hm1
            by_cases hlt : dExp (RatQ.ofNat 2 * z) < dExp z - 1
            · have : dExp (RatQ.ofNat 2 * z) + 1 ≤ dExp z - 1 := by omega
              have hcon := RatQ.lt_of_lt_of_le hhi' (RatQ.le_trans (RatQ.invTwoPow_anti this) h2lo)
              exact absurd rfl hcon.2
            · by_cases hgt : dExp z - 1 < dExp (RatQ.ofNat 2 * z)
              · have : dExp z ≤ dExp (RatQ.ofNat 2 * z) := by omega
                have hcon := RatQ.lt_of_lt_of_le h2hi (RatQ.le_trans (RatQ.invTwoPow_anti this) hlo')
                exact absurd rfl hcon.2
              · omega
          have hth_eq : dThresh (RatQ.ofNat 2 * z) = dThresh z := by
            simp only [dThresh, h1, h2lt1.2, ↓reduceIte, hd2_eq]
            have hpred : dExp z - 1 + 1 = dExp z := by omega
            rw [hpred, ← RatQ.mul_assoc, ← RatQ.ofNat_mul, ← Nat.pow_succ]
          unfold roundExp; simp only [h1, h2lt1.2, ↓reduceIte, hd2_eq, hth_eq]
          split <;> omega
    have hmon := hround_mono hu0 hu1 (hz1_pos j) (RatQ.le_rmin (hz1_le1 j) h2le) (RatQ.rmin_le_left _ _)
    have hexp_le : roundExp u (RatQ.rmin 1 (RatQ.ofNat 2 * z1 i)) ≤ roundExp u (z1 j) := by
      -- Since `invTwoPow` is strictly decreasing!
      unfold roundQ at hmon
      exact Classical.byContradiction fun hgt => by
        have hlt : roundExp u (z1 j) < roundExp u (RatQ.rmin 1 (RatQ.ofNat 2 * z1 i)) := by omega
        have hs : RatQ.invTwoPow (roundExp u (RatQ.rmin 1 (RatQ.ofNat 2 * z1 i))) < RatQ.invTwoPow (roundExp u (z1 j)) := by
          refine ⟨RatQ.invTwoPow_anti (Nat.le_of_lt hlt), fun heq => ?_⟩
          have hq := Quotient.exact heq
          change (1 : Int) * (2 ^ roundExp u (z1 j) : Nat) = (1 : Int) * (2 ^ roundExp u (RatQ.rmin 1 (RatQ.ofNat 2 * z1 i)) : Nat) at hq
          have hpow : 2 ^ roundExp u (z1 j) < 2 ^ roundExp u (RatQ.rmin 1 (RatQ.ofNat 2 * z1 i)) := by
            have : roundExp u (z1 j) + 1 ≤ roundExp u (RatQ.rmin 1 (RatQ.ofNat 2 * z1 i)) := hlt
            have h1 := Nat.pow_le_pow_right (by omega : 0 < 2) this
            rw [Nat.pow_succ] at h1; have := two_pow_pos (roundExp u (z1 j)); omega
          omega
        exact hs.2 (RatQ.le_antisymm hs.1 hmon)
    have hd := hdouble (z1 i) (hz1_pos i) (hz1_le1 i)
    omega
  -- Property C: Exact finite expectation over sorted breakpoints `pts` of `{0, 1} ∪ {dThresh (z1 v) | v ∈ G.verts}`!
  have hins_mem : ∀ (x y : RatQ) (l : List RatQ), y ∈ insSortQ x l ↔ y = x ∨ y ∈ l := by
    intro x y l; induction l with
    | nil => simp [insSortQ]
    | cons a rest ih =>
      unfold insSortQ
      by_cases h1 : x = a
      · subst h1; simp only [↓reduceIte, List.mem_cons]; constructor
        · rintro (rfl | h); exact Or.inl rfl; exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | h); exact Or.inl rfl; exact Or.inl rfl; exact Or.inr h
      · by_cases h2 : x ≤ a
        · simp only [h1, h2, ↓reduceIte, List.mem_cons]
        · simp only [h1, h2, ↓reduceIte, List.mem_cons, ih]; constructor
          · rintro (rfl | rfl | h); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h)
          · rintro (rfl | rfl | h); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h)
  have hins_inc : ∀ (x : RatQ) (l : List RatQ), StrictlyIncQ l → StrictlyIncQ (insSortQ x l) := by
    intro x l; induction l with
    | nil => intro _; trivial
    | cons a rest ih =>
      intro hs; unfold insSortQ
      by_cases h1 : x = a
      · simp [h1, hs]
      · by_cases h2 : x ≤ a
        · simp only [h1, h2, ↓reduceIte]; exact ⟨⟨h2, h1⟩, hs⟩
        · simp only [h1, h2, ↓reduceIte]
          have hax : a < x := by
            rcases RatQ.le_total x a with hle | hge
            · exact absurd hle h2
            · exact ⟨hge, Ne.symm h1⟩
          cases rest with
          | nil => exact ⟨hax, trivial⟩
          | cons b bs =>
            unfold insSortQ
            by_cases h3 : x = b
            · simp only [h3, ↓reduceIte]; exact hs
            · by_cases h4 : x ≤ b
              · simp only [h3, h4, ↓reduceIte]; exact ⟨hax, ⟨⟨h4, h3⟩, hs.2⟩⟩
              · simp only [h3, h4, ↓reduceIte]
                have hih := ih hs.2
                unfold insSortQ at hih; simp only [h3, h4, ↓reduceIte] at hih
                exact ⟨hs.1, hih⟩
  have hsort_mem : ∀ (y : RatQ) (l : List RatQ), y ∈ sortUniqQ l ↔ y ∈ l := by
    intro y l; induction l with
    | nil => simp [sortUniqQ]
    | cons x xs ih => simp [sortUniqQ, hins_mem, ih]
  have hsort_inc : ∀ l : List RatQ, StrictlyIncQ (sortUniqQ l) := by
    intro l; induction l with
    | nil => trivial
    | cons x xs ih => exact hins_inc x _ ih
  let rawPts : List RatQ := (0 : RatQ) :: (1 : RatQ) :: G.verts.map (fun v => dThresh (z1 v))
  let pts : List RatQ := sortUniqQ rawPts
  have hpts_inc : StrictlyIncQ pts := hsort_inc rawPts
  have hpts_bounds : ∀ x ∈ pts, (0 : RatQ) ≤ x ∧ x ≤ 1 := by
    intro x hx; rw [hsort_mem] at hx
    rcases List.mem_cons.mp hx with rfl | hx1
    · exact ⟨RatQ.le_refl 0, RatQ.zero_lt_one.1⟩
    · rcases List.mem_cons.mp hx1 with rfl | hx2
      · exact ⟨RatQ.zero_lt_one.1, RatQ.le_refl 1⟩
      · rcases List.mem_map.mp hx2 with ⟨v, _, rfl⟩
        exact hdThresh_bounds (hz1_pos v) (hz1_le1 v)
  have hpts_0 : (0 : RatQ) ∈ pts := (hsort_mem 0 rawPts).mpr (List.Mem.head _)
  have hpts_1 : (1 : RatQ) ∈ pts := (hsort_mem 1 rawPts).mpr (List.Mem.tail _ (List.Mem.head _))
  -- Build consecutive intervalsQ `(u_k, u_{k+1})` from `pts`!
  -- Key telescoping identity: for ANY `pts` strictly increasing from `u_first` to `u_last` and any `θ ∈ pts`:
  -- `∑_{(a,b) ∈ intervalsQ pts} (b - a) * (if a < θ then hi else lo) = (θ - u_first) * hi + (u_last - θ) * lo`!
  have htele : ∀ (ls : List RatQ) (hinc : StrictlyIncQ ls) (θ hi lo : RatQ),
      θ ∈ ls →
      ∀ (hne : ls ≠ []),
      RatQ.sumList (intervalsQ ls) (fun p => (p.2 - p.1) * (if p.1 < θ then hi else lo)) =
      (θ - ls.head hne) * hi + (ls.getLast hne - θ) * lo := by
    intro ls; induction ls with
    | nil => intro _ _ _ _ _ hne; exact absurd rfl hne
    | cons a rest ih =>
      intro hinc θ hi lo hmem _
      cases rest with
      | nil =>
        have hθ : θ = a := List.mem_singleton.mp hmem
        subst hθ; simp only [intervalsQ, RatQ.sumList_nil, List.head_cons, List.getLast_singleton]
        have hz : θ - θ = 0 := RatQ.add_right_neg θ
        rw [hz, RatQ.zero_mul, RatQ.zero_mul, RatQ.add_zero]
      | cons b bs =>
        rcases hinc with ⟨hab, hinc'⟩
        simp only [intervalsQ, RatQ.sumList_cons, List.head_cons]
        have hlast : (a :: b :: bs).getLast (by simp) = (b :: bs).getLast (by simp) := rfl
        rw [hlast]
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · have hna : ¬ (θ < θ) := fun h => h.2 rfl
          simp only [hna, ↓reduceIte]
          have hall_lo : ∀ (ys : List RatQ), StrictlyIncQ ys → (∀ y ∈ ys, θ < y) →
              ∀ (hys : ys ≠ []),
              RatQ.sumList (intervalsQ ys) (fun p => (p.2 - p.1) * (if p.1 < θ then hi else lo)) =
              (ys.getLast hys - ys.head hys) * lo := by
            intro ys; induction ys with
            | nil => intro _ _ h; exact absurd rfl h
            | cons x rs ihr =>
              intro hsi hgt _
              cases rs with
              | nil =>
                simp only [intervalsQ, RatQ.sumList_nil, List.head_cons, List.getLast_singleton]
                have hz : x - x = 0 := RatQ.add_right_neg x; rw [hz, RatQ.zero_mul]
              | cons y ys' =>
                simp only [intervalsQ, RatQ.sumList_cons, List.head_cons]
                have hnx : ¬ (x < θ) := fun h => (hgt x (List.Mem.head _)).2 (RatQ.le_antisymm (hgt x (List.Mem.head _)).1 h.1)
                simp only [hnx, ↓reduceIte]
                have hrec := ihr hsi.2 (fun z hz => hgt z (List.Mem.tail x hz)) (by simp)
                rw [hrec]; show (y - x) * lo + ((y :: ys').getLast (by simp) - y) * lo = ((y :: ys').getLast (by simp) - x) * lo
                rw [← RatQ.right_distrib]; congr 1
                show (y + -x) + ((y :: ys').getLast (by simp) + -y) = (y :: ys').getLast (by simp) + -x
                rw [RatQ.add_comm y (-x), RatQ.add_assoc (-x), RatQ.add_comm ((y :: ys').getLast _), ← RatQ.add_assoc y, RatQ.add_right_neg, RatQ.zero_add, RatQ.add_comm]
          have hgt_b : ∀ y ∈ (b :: bs), θ < y := by
            have haux : ∀ (ys : List RatQ), StrictlyIncQ ys → ∀ c, (∀ hne : ys ≠ [], c < ys.head hne) → ∀ y ∈ ys, c < y := by
              intro ys; induction ys with
              | nil => intro _ _ _ _ h; cases h
              | cons x rs ihr =>
                intro hsi c hc y hy
                rcases List.mem_cons.mp hy with rfl | hrs
                · exact hc (by simp)
                · cases rs with
                  | nil => cases hrs
                  | cons w ws => exact ihr hsi.2 c (fun _ => RatQ.lt_of_lt_of_le (hc (by simp)) hsi.1.1) y hrs
            exact haux (b :: bs) hinc' θ (fun _ => hab)
          rw [hall_lo (b :: bs) hinc' hgt_b (by simp)]
          have hz : θ - θ = 0 := RatQ.add_right_neg θ
          rw [hz, RatQ.zero_mul, RatQ.zero_add, ← RatQ.right_distrib]; congr 1
          show (b + -θ) + ((b :: bs).getLast (by simp) + -b) = (b :: bs).getLast (by simp) + -θ
          rw [RatQ.add_comm b (-θ), RatQ.add_assoc (-θ), RatQ.add_comm ((b :: bs).getLast _), ← RatQ.add_assoc b, RatQ.add_right_neg, RatQ.zero_add, RatQ.add_comm]
        · -- `θ ∈ b :: bs`, so `a < b ≤ θ`, hence `a < θ`!
          have hlt_aθ : a < θ := by
            have haux : ∀ (ys : List RatQ), StrictlyIncQ ys → ∀ c, (∀ hne : ys ≠ [], c < ys.head hne) → ∀ y ∈ ys, c < y := by
              intro ys; induction ys with
              | nil => intro _ _ _ _ h; cases h
              | cons x rs ihr =>
                intro hsi c hc y hy
                rcases List.mem_cons.mp hy with rfl | hrs
                · exact hc (by simp)
                · cases rs with
                  | nil => cases hrs
                  | cons w ws => exact ihr hsi.2 c (fun _ => RatQ.lt_of_lt_of_le (hc (by simp)) hsi.1.1) y hrs
            exact haux (b :: bs) hinc' a (fun _ => hab) θ hmem'
          simp only [hlt_aθ, ↓reduceIte]
          have hrec := ih hinc' θ hi lo hmem' (by simp)
          rw [hrec]; simp only [List.head_cons]
          rw [← RatQ.add_assoc, ← RatQ.right_distrib]; congr 1; congr 1
          show (b + -a) + (θ + -b) = θ + -a
          rw [RatQ.add_comm b (-a), RatQ.add_assoc (-a), RatQ.add_comm θ (-b), ← RatQ.add_assoc b, RatQ.add_right_neg, RatQ.zero_add, RatQ.add_comm]
  have hpts_ne : pts ≠ [] := fun h => by rw [h] at hpts_0; cases hpts_0
  -- Prove `pts.head = 0` and `pts.getLast = 1`!
  have hpts_head : pts.head hpts_ne = 0 := by
    have hmin_head : ∀ (ys : List RatQ) (hsi : StrictlyIncQ ys) (hne : ys ≠ []) (y : RatQ), y ∈ ys → ys.head hne ≤ y := by
      intro ys; induction ys with
      | nil => intro _ h; exact absurd rfl h
      | cons x rs ihr =>
        intro hsi _ y hy; rcases List.mem_cons.mp hy with rfl | hrs
        · exact RatQ.le_refl y
        · cases rs with
          | nil => cases hrs
          | cons w ws => exact RatQ.le_trans hsi.1.1 (ihr hsi.2 (by simp) y hrs)
    exact RatQ.le_antisymm (hmin_head pts hpts_inc hpts_ne 0 hpts_0) (hpts_bounds _ (List.head_mem hpts_ne)).1
  have hpts_last : pts.getLast hpts_ne = 1 := by
    have hmax_last : ∀ (ys : List RatQ) (hsi : StrictlyIncQ ys) (hne : ys ≠ []) (y : RatQ), y ∈ ys → y ≤ ys.getLast hne := by
      intro ys; induction ys with
      | nil => intro _ h; exact absurd rfl h
      | cons x rs ihr =>
        intro hsi _ y hy; cases rs with
        | nil => rcases List.mem_singleton.mp hy with rfl; exact RatQ.le_refl y
        | cons w ws =>
          have hlast : (x :: w :: ws).getLast (by simp) = (w :: ws).getLast (by simp) := rfl
          rw [hlast]
          rcases List.mem_cons.mp hy with rfl | hrs
          · exact RatQ.le_trans hsi.1.1 (ihr hsi.2 (by simp) w (List.Mem.head ws))
          · exact ihr hsi.2 (by simp) y hrs
    exact RatQ.le_antisymm (hpts_bounds _ (List.getLast_mem hpts_ne)).2 (hmax_last pts hpts_inc hpts_ne 1 hpts_1)
  -- For EVERY `v : V`, the weighted average of `roundQ p.1 (z1 v)` over `p ∈ intervalsQ pts` equals `z1 v`!
  have hexp_round : ∀ v : V,
      RatQ.sumList (intervalsQ pts) (fun p => (p.2 - p.1) * roundQ p.1 (z1 v)) = z1 v := by
    intro v
    have hmem_th : dThresh (z1 v) ∈ pts :=
      (hsort_mem _ rawPts).mpr (List.Mem.tail _ (List.Mem.tail _ (List.mem_map.mpr ⟨v, G.complete v, rfl⟩)))
    by_cases hv1 : z1 v = 1
    · rw [hv1]
      have h1 : RatQ.sumList (intervalsQ pts) (fun p => (p.2 - p.1) * roundQ p.1 1) =
          RatQ.sumList (intervalsQ pts) (fun p => (p.2 - p.1) * (if p.1 < 1 then 1 else 1)) :=
        RatQ.sumList_congr fun p _ => by simp [roundQ, roundExp, RatQ.invTwoPow_zero]
      rw [h1, htele pts hpts_inc 1 1 1 hpts_1 hpts_ne,
          hpts_head, hpts_last]
      have h0 : -(0 : RatQ) = 0 := RatQ.neg_zero
      have hsub : ∀ p q : RatQ, p - q = p + -q := fun _ _ => rfl
      rw [hsub, hsub, h0, RatQ.add_zero, RatQ.add_right_neg, RatQ.one_mul, RatQ.zero_mul, RatQ.add_zero]
    · have h1 : RatQ.sumList (intervalsQ pts) (fun p => (p.2 - p.1) * roundQ p.1 (z1 v)) =
          RatQ.sumList (intervalsQ pts) (fun p => (p.2 - p.1) * (if p.1 < dThresh (z1 v) then RatQ.invTwoPow (dExp (z1 v)) else RatQ.invTwoPow (dExp (z1 v) + 1))) :=
        RatQ.sumList_congr fun p _ => by unfold roundQ roundExp; simp only [hv1, ↓reduceIte]; split <;> rfl
      rw [h1, htele pts hpts_inc (dThresh (z1 v)) (RatQ.invTwoPow (dExp (z1 v))) (RatQ.invTwoPow (dExp (z1 v) + 1))
          hmem_th hpts_ne, hpts_head, hpts_last]
      -- Simplify `θ * 2^(-j) + (1 - θ) * 2^(-(j+1)) = 2^(-(j+1)) * (1 + θ) = z1 v`!
      have h0 : -(0 : RatQ) = 0 := RatQ.neg_zero
      have hsub0 : dThresh (z1 v) - 0 = dThresh (z1 v) := by change dThresh (z1 v) + -0 = _; rw [h0, RatQ.add_zero]
      rw [hsub0, ← RatQ.two_mul_invTwoPow_succ (dExp (z1 v))]
      have h2 : RatQ.ofNat 2 = (1 : RatQ) + 1 := RatQ.ofNat_add 1 1
      calc dThresh (z1 v) * (RatQ.ofNat 2 * RatQ.invTwoPow (dExp (z1 v) + 1)) + (1 - dThresh (z1 v)) * RatQ.invTwoPow (dExp (z1 v) + 1)
          = (dThresh (z1 v) * RatQ.ofNat 2 + (1 - dThresh (z1 v))) * RatQ.invTwoPow (dExp (z1 v) + 1) := by
            rw [← RatQ.mul_assoc, RatQ.right_distrib]
        _ = (1 + dThresh (z1 v)) * RatQ.invTwoPow (dExp (z1 v) + 1) := by
            congr 1; rw [h2, RatQ.left_distrib, RatQ.mul_one]
            change (dThresh (z1 v) + dThresh (z1 v)) + (1 + -dThresh (z1 v)) = 1 + dThresh (z1 v)
            rw [RatQ.add_assoc (dThresh (z1 v)), RatQ.add_comm (dThresh (z1 v)) (1 + -dThresh (z1 v)),
                RatQ.add_assoc 1, RatQ.add_left_neg, RatQ.add_zero, RatQ.add_comm]
        _ = (RatQ.ofNat (2 ^ (dExp (z1 v) + 1)) * z1 v) * RatQ.invTwoPow (dExp (z1 v) + 1) := by
            congr 1; simp only [dThresh, hv1, ↓reduceIte]
            change 1 + (RatQ.ofNat (2 ^ (dExp (z1 v) + 1)) * z1 v + -1) = _
            rw [RatQ.add_comm _ (-1), ← RatQ.add_assoc, RatQ.add_right_neg, RatQ.zero_add]
        _ = z1 v := by
            rw [RatQ.mul_comm (RatQ.ofNat _) (z1 v), RatQ.mul_assoc, RatQ.mul_comm (RatQ.ofNat _),
                RatQ.mul_comm (RatQ.invTwoPow _), RatQ.ofNat_twoPow_mul_invTwoPow, RatQ.mul_one]
  -- Also `maxOverQ (roundQ u ∘ z1) (roundQ u (z1 i)) (nbrs i) = roundQ u (w1 i)` by monotonicity of `roundQ u`!
  have hround_max : ∀ {u : RatQ}, (0 : RatQ) ≤ u → u < 1 → ∀ i : V,
      maxOverQ (fun v => roundQ u (z1 v)) (roundQ u (z1 i)) (nbrs i) = roundQ u (w1 i) := by
    intro u hu0 hu1 i
    have haux : ∀ (l : List V) (a : RatQ), (0 : RatQ) < a → a ≤ 1 →
        (∀ v ∈ l, (0 : RatQ) < z1 v ∧ z1 v ≤ 1) →
        maxOverQ (fun v => roundQ u (z1 v)) (roundQ u a) l = roundQ u (maxOverQ z1 a l) := by
      intro l; induction l with
      | nil => intro a _ _ _; rfl
      | cons x xs ih =>
        intro a ha ha1 hxs
        change maxOverQ (fun v => roundQ u (z1 v)) (RatQ.rmax (roundQ u a) (roundQ u (z1 x))) xs =
               roundQ u (maxOverQ z1 (RatQ.rmax a (z1 x)) xs)
        have hrmax : RatQ.rmax (roundQ u a) (roundQ u (z1 x)) = roundQ u (RatQ.rmax a (z1 x)) := by
          unfold RatQ.rmax
          by_cases h : a ≤ z1 x
          · simp only [h, ↓reduceIte]
            have hm := hround_mono hu0 hu1 ha h (hxs x (List.Mem.head xs)).2
            simp [hm]
          · simp only [h, ↓reduceIte]
            have hle : z1 x ≤ a := by rcases RatQ.le_total a (z1 x) with h1 | h2; exact absurd h1 h; exact h2
            have hm := hround_mono hu0 hu1 (hxs x (List.Mem.head xs)).1 hle ha1
            by_cases he : roundQ u a ≤ roundQ u (z1 x)
            · simp only [he, ↓reduceIte]; exact RatQ.le_antisymm hm he
            · simp [he]
        rw [hrmax]
        apply ih
        · exact RatQ.lt_of_lt_of_le ha (RatQ.le_rmax_left _ _)
        · exact RatQ.rmax_le ha1 (hxs x (List.Mem.head xs)).2
        · exact fun v hv => hxs v (List.Mem.tail x hv)
    exact haux (nbrs i) (z1 i) (hz1_pos i) (hz1_le1 i) (fun v _ => ⟨hz1_pos v, hz1_le1 v⟩)
  -- Expected cost over `p ∈ intervalsQ pts` equals `cost(z1, c1) < 1`, hence SOME `p ∈ intervalsQ pts` has `cost(p.1) < 1`!
  let costAt (u : RatQ) : RatQ :=
    RatQ.sumList G.verts (fun i =>
      if i = t then 0
      else roundQ u (z1 i) * RatQ.ofNat (X i / 2) +
           (roundQ u (w1 i) - roundQ u (z1 i)) * RatQ.ofNat ((X i + 1) / 2))
  have hexp_cost : RatQ.sumList (intervalsQ pts) (fun p => (p.2 - p.1) * costAt p.1) =
      RatQ.sumList G.verts (fun i =>
        if i = t then 0 else z1 i * RatQ.ofNat (X i / 2) + c1 i * RatQ.ofNat ((X i + 1) / 2)) := by
    have h1 : RatQ.sumList (intervalsQ pts) (fun p => (p.2 - p.1) * costAt p.1) =
        RatQ.sumList (intervalsQ pts) (fun p => RatQ.sumList G.verts (fun i =>
          (p.2 - p.1) * (if i = t then 0
            else roundQ p.1 (z1 i) * RatQ.ofNat (X i / 2) +
                 (roundQ p.1 (w1 i) - roundQ p.1 (z1 i)) * RatQ.ofNat ((X i + 1) / 2)))) :=
      RatQ.sumList_congr fun p _ => (RatQ.sumList_mul_left G.verts (p.2 - p.1) _).symm
    rw [h1, RatQ.sumList_swap]
    apply RatQ.sumList_congr; intro i _
    by_cases hit : i = t
    · simp only [hit, ↓reduceIte, RatQ.mul_zero, RatQ.sumList_zero]
    · simp only [hit, ↓reduceIte]
      rcases hw1_mem i with ⟨vi, hvi⟩
      have hterm : RatQ.sumList (intervalsQ pts) (fun p =>
          (p.2 - p.1) * (roundQ p.1 (z1 i) * RatQ.ofNat (X i / 2) +
          (roundQ p.1 (w1 i) - roundQ p.1 (z1 i)) * RatQ.ofNat ((X i + 1) / 2))) =
          RatQ.sumList (intervalsQ pts) (fun p => (p.2 - p.1) * roundQ p.1 (z1 i)) * RatQ.ofNat (X i / 2) +
          (RatQ.sumList (intervalsQ pts) (fun p => (p.2 - p.1) * roundQ p.1 (w1 i)) -
           RatQ.sumList (intervalsQ pts) (fun p => (p.2 - p.1) * roundQ p.1 (z1 i))) * RatQ.ofNat ((X i + 1) / 2) := by
        have hsp : RatQ.sumList (intervalsQ pts) (fun p =>
            (p.2 - p.1) * (roundQ p.1 (z1 i) * RatQ.ofNat (X i / 2) +
            (roundQ p.1 (w1 i) - roundQ p.1 (z1 i)) * RatQ.ofNat ((X i + 1) / 2))) =
            RatQ.sumList (intervalsQ pts) (fun p =>
              RatQ.ofNat (X i / 2) * ((p.2 - p.1) * roundQ p.1 (z1 i)) +
              (RatQ.ofNat ((X i + 1) / 2) * ((p.2 - p.1) * roundQ p.1 (w1 i)) +
               (-RatQ.ofNat ((X i + 1) / 2)) * ((p.2 - p.1) * roundQ p.1 (z1 i)))) :=
          RatQ.sumList_congr fun p _ => by
            change (p.2 - p.1) * (roundQ p.1 (z1 i) * RatQ.ofNat (X i / 2) +
              (roundQ p.1 (w1 i) + -roundQ p.1 (z1 i)) * RatQ.ofNat ((X i + 1) / 2)) = _
            rw [RatQ.left_distrib, RatQ.right_distrib, RatQ.left_distrib, RatQ.neg_mul, RatQ.mul_neg]
            congr 1
            · rw [RatQ.mul_comm (RatQ.ofNat _), RatQ.mul_assoc]
            · congr 1
              · rw [RatQ.mul_comm (RatQ.ofNat _), RatQ.mul_assoc]
              · rw [RatQ.neg_mul, RatQ.mul_comm (RatQ.ofNat _), RatQ.mul_assoc]
        rw [hsp, RatQ.sumList_add, RatQ.sumList_add, RatQ.sumList_mul_left, RatQ.sumList_mul_left, RatQ.sumList_mul_left]
        rw [RatQ.mul_comm (RatQ.ofNat (X i / 2)), RatQ.neg_mul, RatQ.mul_comm (RatQ.ofNat ((X i + 1) / 2)),
            RatQ.mul_comm (RatQ.ofNat ((X i + 1) / 2))]
        congr 1; show RatQ.sumList (intervalsQ pts) (fun p => (p.2 - p.1) * roundQ p.1 (w1 i)) * RatQ.ofNat ((X i + 1) / 2) + -(RatQ.sumList (intervalsQ pts) (fun p => (p.2 - p.1) * roundQ p.1 (z1 i)) * RatQ.ofNat ((X i + 1) / 2)) = (RatQ.sumList (intervalsQ pts) (fun p => (p.2 - p.1) * roundQ p.1 (w1 i)) + -RatQ.sumList (intervalsQ pts) (fun p => (p.2 - p.1) * roundQ p.1 (z1 i))) * RatQ.ofNat ((X i + 1) / 2)
        rw [RatQ.right_distrib, RatQ.neg_mul]
      rw [hterm, hvi, hexp_round i, hexp_round vi, ← hvi]
  -- Extract a concrete interval `(u0, u1) ∈ intervalsQ pts` with `0 ≤ u0 < 1` and `costAt u0 < 1`!
  have hsum_len : RatQ.sumList (intervalsQ pts) (fun p => p.2 - p.1) = 1 := by
    have h1 := htele pts hpts_inc 1 1 1 hpts_1 hpts_ne
    have h2 : RatQ.sumList (intervalsQ pts) (fun p => (p.2 - p.1) * (if p.1 < 1 then (1 : RatQ) else 1)) =
        RatQ.sumList (intervalsQ pts) (fun p => p.2 - p.1) :=
      RatQ.sumList_congr fun p _ => by split <;> exact RatQ.mul_one _
    rw [h2, hpts_head, hpts_last] at h1
    have h0 : -(0 : RatQ) = 0 := RatQ.neg_zero
    have h1' : RatQ.sumList (intervalsQ pts) (fun p => p.2 - p.1) = (1 + -0) * 1 + (1 + -1) * 1 := h1
    rw [h0, RatQ.add_zero, RatQ.add_right_neg, RatQ.one_mul, RatQ.zero_mul, RatQ.add_zero] at h1'
    exact h1'
  have hint_props : ∀ p ∈ intervalsQ pts, (0 : RatQ) ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 := by
    have haux : ∀ (ls : List RatQ), StrictlyIncQ ls → (∀ x ∈ ls, (0 : RatQ) ≤ x ∧ x ≤ 1) →
        ∀ p ∈ intervalsQ ls, (0 : RatQ) ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 := by
      intro ls; induction ls with
      | nil => intro _ _ _ h; cases h
      | cons a rest ih =>
        intro hsi hb p hp
        cases rest with
        | nil => cases hp
        | cons b bs =>
          rcases List.mem_cons.mp hp with rfl | hrest
          · exact ⟨(hb a (List.Mem.head _)).1, hsi.1, (hb b (List.Mem.tail _ (List.Mem.head _))).2⟩
          · exact ih hsi.2 (fun x hx => hb x (List.Mem.tail a hx)) p hrest
    exact haux pts hpts_inc hpts_bounds
  have hex_u : ∃ u0 : RatQ, (0 : RatQ) ≤ u0 ∧ u0 < 1 ∧ costAt u0 < 1 := by
    apply Classical.byContradiction; intro hno
    have hge1 : ∀ p ∈ intervalsQ pts, (1 : RatQ) ≤ costAt p.1 := by
      intro p hp
      rcases hint_props p hp with ⟨h0, hlt, h1⟩
      have hu1 : p.1 < 1 := RatQ.lt_of_lt_of_le hlt h1
      rcases RatQ.le_total 1 (costAt p.1) with hle | hlt'
      · exact hle
      · by_cases heq : costAt p.1 = 1
        · rw [heq]; exact RatQ.le_refl 1
        · exact absurd ⟨p.1, h0, hu1, ⟨hlt', heq⟩⟩ hno
    have havg : (1 : RatQ) ≤ RatQ.sumList (intervalsQ pts) (fun p => (p.2 - p.1) * costAt p.1) := by
      rw [← hsum_len]
      apply RatQ.sumList_le; intro p hp
      have hpos : (0 : RatQ) ≤ p.2 - p.1 := RatQ.sub_nonneg.mpr (hint_props p hp).2.1.1
      have hm := RatQ.mul_le_mul_of_nonneg_left (hge1 p hp) hpos
      rwa [RatQ.mul_one] at hm
    rw [hexp_cost] at havg
    exact hcost1_lt.2 (RatQ.le_antisymm hcost1_lt.1 havg)
  rcases hex_u with ⟨u0, hu0, hu1, hcost_u0⟩
  -- Step 3: Dyadic height function `h(v) := roundExp u0 (z1 v)` (`h t = 0`, `|h u - h v| ≤ 1`)!
  let h : V → Nat := fun v => roundExp u0 (z1 v)
  have hh_t : h t = 0 := by unfold h roundExp; simp [hz1_t]
  have hh_edge : ∀ u v, G.adj u v → h u ≤ h v + 1 := fun u v hadj => hround_edge hu0 hu1 u v hadj
  -- Partition `V \ {t}` into `T0` (has a lower-height neighbor) and `U0` (no lower-height neighbor)!
  let hasLow (i : V) : Bool := decide (i ≠ t ∧ ∃ j ∈ G.verts, G.adj i j ∧ h j + 1 = h i)
  let inU0 (i : V) : Bool := decide (i ≠ t ∧ ¬ hasLow i)
  let T0 : List V := G.verts.filter hasLow
  let U0 : List V := G.verts.filter inU0
  -- Check `roundQ u0 (w1 i) - roundQ u0 (z1 i)` for `i ∈ T0` vs `i ∈ U0`:
  have hc_at : ∀ i, i ≠ t →
      (if hasLow i then RatQ.invTwoPow (h i) else 0) ≤ roundQ u0 (w1 i) - roundQ u0 (z1 i) := by
    intro i hit
    have hmax := hround_max hu0 hu1 i
    by_cases hL : hasLow i = true
    · simp only [hL, ↓reduceIte]
      rcases (of_decide_eq_true hL).2 with ⟨j, _, hadj, hhj⟩
      have hle_max : roundQ u0 (z1 j) ≤ roundQ u0 (w1 i) := by
        rw [← hmax]
        exact (hmaxOver_spec (fun v => roundQ u0 (z1 v)) (roundQ u0 (z1 i)) (nbrs i)).2.1 j
          (List.mem_filter.mpr ⟨G.complete j, decide_eq_true hadj⟩)
      have h2j : roundQ u0 (z1 j) = roundQ u0 (z1 i) + roundQ u0 (z1 i) := by
        change RatQ.invTwoPow (h j) = RatQ.invTwoPow (h i) + RatQ.invTwoPow (h i)
        rw [← hhj, ← RatQ.two_mul_invTwoPow_succ (h j)]
        have : RatQ.ofNat 2 = (1 : RatQ) + 1 := RatQ.ofNat_add 1 1
        rw [this, RatQ.right_distrib, RatQ.one_mul]
      have ha := RatQ.add_le_add_left hle_max (-roundQ u0 (z1 i))
      rw [h2j, ← RatQ.add_assoc, RatQ.add_left_neg, RatQ.zero_add, RatQ.add_comm (-roundQ u0 (z1 i))] at ha
      exact ha
    · have hLf : hasLow i = false := Bool.eq_false_iff.mpr hL
      simp only [hLf, Bool.false_eq_true, ↓reduceIte]
      rw [← hmax]
      exact RatQ.sub_nonneg.mpr (hmaxOver_spec (fun v => roundQ u0 (z1 v)) (roundQ u0 (z1 i)) (nbrs i)).1
  -- Handle `n = 1` vs `n ≥ 2`!
  by_cases hn1 : ∀ v : V, v = t
  · -- Only 1 vertex `t`, so `mass G X = 0`, pick `s = t, k = 0, T = [t]`!
    have hX0 : mass G X = 0 := by
      unfold mass
      have h0 : ∀ l : List V, BipartiteBalance.total l X = 0 := by
        intro l; induction l with | nil => rfl | cons a r ihr => rw [total_cons, hn1 a, hXt, ihr]
      exact h0 G.verts
    have hlen1 : G.verts.length = 1 := by
      cases hV : G.verts with
      | nil => have := G.complete t; rw [hV] at this; cases this
      | cons a rest =>
        cases rest with
        | nil => rfl
        | cons b _ =>
          have hnd := G.nodup; rw [hV, List.nodup_cons] at hnd
          have heq : a = b := by rw [hn1 a, hn1 b]
          exact absurd (heq ▸ List.Mem.head _) hnd.1
    refine ⟨t, 0, 0, [t], ⟨rfl, fun _ _ => Nat.zero_le _⟩, Nat.le_refl 0,
      ⟨(by simp), List.Mem.head [], List.Mem.head [], fun P => ?_⟩, ?_⟩
    · have ht_in : t ∈ P.verts := P.mem_head
      have hpos : ∀ l : List V, t ∈ l → 1 ≤ (l.filter (fun v => decide (v ∈ [t]))).length := by
        intro l hm; induction l with
        | nil => cases hm
        | cons a r ihr =>
          rw [List.filter_cons]
          rcases List.mem_cons.mp hm with rfl | hr
          · simp
          · by_cases ha : a ∈ [t] <;> (simp only [ha, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]; have := ihr hr; omega)
      exact hpos P.verts ht_in
    · simp [hX0, hlen1]
  · -- `n ≥ 2`: define `score i = h i + (if inU0 i then 1 else 0)` on `i ≠ t`, and maximize!
    have hex_ne : ∃ v : V, v ≠ t := Classical.byContradiction fun h => hn1 (fun v => Classical.byContradiction fun hne => h ⟨v, hne⟩)
    let nonT := G.verts.filter (fun v => decide (v ≠ t))
    have hnonT_ne : nonT ≠ [] := by
      rcases hex_ne with ⟨v, hv⟩
      intro hnil
      have hm : v ∈ nonT := List.mem_filter.mpr ⟨G.complete v, decide_eq_true hv⟩
      rw [hnil] at hm; cases hm
    let score (i : V) : Nat := h i + (if inU0 i then 1 else 0)
    -- Helper: find maximizer of a `Nat`-valued function on a nonempty list!
    have hmax_nat : ∀ (f : V → Nat) (l : List V), l ≠ [] → ∃ s ∈ l, ∀ x ∈ l, f x ≤ f s := by
      intro f l; induction l with
      | nil => intro h; exact absurd rfl h
      | cons a rest ih =>
        intro _
        cases rest with
        | nil => exact ⟨a, List.Mem.head [], fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact Nat.le_refl _⟩
        | cons b bs =>
          rcases ih (by simp) with ⟨m, hm, hmax⟩
          by_cases hcmp : f a ≤ f m
          · refine ⟨m, List.Mem.tail a hm, fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hr; exact hcmp; exact hmax x hr
          · refine ⟨a, List.Mem.head _, fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hr; exact Nat.le_refl _; have := hmax x hr; omega
    rcases hmax_nat score nonT hnonT_ne with ⟨s0, hs0_mem, hs0_max⟩
    let k := score s0
    have hk_pos : 1 ≤ k := by
      have hs0_ne : s0 ≠ t := of_decide_eq_true (List.mem_filter.mp hs0_mem).2
      dsimp only [k, score]
      by_cases hL : hasLow s0 = true
      · rcases (of_decide_eq_true hL).2 with ⟨j, _, _, hhj⟩; omega
      · have hu : inU0 s0 = true := decide_eq_true ⟨hs0_ne, by simp [hL]⟩
        simp [hu]
    -- Scale the dyadic dual cost `< 1` by `2^k` to get an EXACT `Nat` inequality!
    let termNat (i : V) : Nat :=
      if i = t then 0
      else if hasLow i then 2 ^ (k - h i) * X i
      else 2 ^ (k - h i) * (X i / 2)
    have hhi_le_k : ∀ i, i ≠ t → h i ≤ k := fun i hit => by
      have hm := hs0_max i (List.mem_filter.mpr ⟨G.complete i, decide_eq_true hit⟩)
      dsimp only [k, score] at hm ⊢; omega
    have hnat_lt : BipartiteBalance.total G.verts termNat < 2 ^ k := by
      have hq : RatQ.ofNat (BipartiteBalance.total G.verts termNat) ≤ RatQ.ofNat (2 ^ k) * costAt u0 := by
        rw [← RatQ.sumList_ofNat, ← RatQ.sumList_mul_left]
        apply RatQ.sumList_le; intro i _
        by_cases hit : i = t
        · simp [hit, termNat, RatQ.mul_zero]; exact RatQ.le_refl 0
        · simp only [hit, ↓reduceIte, termNat]
          have hci := hc_at i hit
          have hle_i := hhi_le_k i hit
          have h1 : RatQ.ofNat (2 ^ k) * (RatQ.invTwoPow (h i) * RatQ.ofNat (X i / 2) +
              (if hasLow i then RatQ.invTwoPow (h i) else 0) * RatQ.ofNat ((X i + 1) / 2)) ≤
              RatQ.ofNat (2 ^ k) * (roundQ u0 (z1 i) * RatQ.ofNat (X i / 2) +
              (roundQ u0 (w1 i) - roundQ u0 (z1 i)) * RatQ.ofNat ((X i + 1) / 2)) := by
            apply RatQ.mul_le_mul_of_nonneg_left _ (RatQ.ofNat_nonneg _)
            exact RatQ.add_le_add (RatQ.le_refl _) (RatQ.mul_le_mul_of_nonneg_right hci (RatQ.ofNat_nonneg _))
          refine RatQ.le_trans ?_ h1
          rw [RatQ.left_distrib, ← RatQ.mul_assoc, ← RatQ.mul_assoc, RatQ.ofNat_twoPow_mul_invTwoPow_of_le hle_i]
          by_cases hL : hasLow i = true
          · simp only [hL, ↓reduceIte]
            rw [RatQ.ofNat_twoPow_mul_invTwoPow_of_le hle_i, ← RatQ.left_distrib, ← RatQ.ofNat_add, ← RatQ.ofNat_mul]
            have hx : X i / 2 + (X i + 1) / 2 = X i := by omega
            rw [hx]; exact RatQ.le_refl _
          · have hLf : hasLow i = false := Bool.eq_false_iff.mpr hL
            simp only [hLf, Bool.false_eq_true, ↓reduceIte, RatQ.mul_zero, RatQ.zero_mul, RatQ.add_zero, RatQ.ofNat_mul]
            exact RatQ.le_refl _
      have hlt_q : RatQ.ofNat (BipartiteBalance.total G.verts termNat) < RatQ.ofNat (2 ^ k) := by
        have hlt2 : RatQ.ofNat (2 ^ k) * costAt u0 < RatQ.ofNat (2 ^ k) := by
          have hd : (0 : RatQ) < RatQ.ofNat (2 ^ k) * (1 - costAt u0) := by
            apply RatQ.mul_pos (RatQ.ofNat_pos (two_pow_pos k))
            refine ⟨RatQ.sub_nonneg.mpr hcost_u0.1, fun hz => hcost_u0.2 ?_⟩
            have h0 : (1 : RatQ) + -costAt u0 = 0 := hz.symm
            calc costAt u0 = costAt u0 + 0 := (RatQ.add_zero _).symm
              _ = costAt u0 + (1 + -costAt u0) := by rw [h0]
              _ = 1 := by rw [RatQ.add_comm 1, ← RatQ.add_assoc, RatQ.add_right_neg, RatQ.zero_add]
          have he : RatQ.ofNat (2 ^ k) * (1 - costAt u0) = RatQ.ofNat (2 ^ k) - RatQ.ofNat (2 ^ k) * costAt u0 := by
            show RatQ.ofNat (2 ^ k) * (1 + -costAt u0) = RatQ.ofNat (2 ^ k) + -(RatQ.ofNat (2 ^ k) * costAt u0); rw [RatQ.left_distrib, RatQ.mul_one, RatQ.mul_neg]
          rw [he] at hd
          refine ⟨RatQ.sub_nonneg.mp hd.1, fun heq => hd.2 ?_⟩
          rw [heq]; change (0 : RatQ) = _ + -_; exact (RatQ.add_right_neg _).symm
        exact RatQ.lt_of_le_of_lt hq hlt2
      have hle_n := RatQ.ofNat_le.mp hlt_q.1
      have hne_n : BipartiteBalance.total G.verts termNat ≠ 2 ^ k := fun h => hlt_q.2 (by rw [h])
      omega
    -- Relate `total G.verts termNat` to `mass G X - U0.length`!
    have hterm_ge : ∀ i, i ≠ t → X i ≤ termNat i + (if inU0 i then 1 else 0) := by
      intro i hit
      dsimp only [termNat]
      simp only [hit, ↓reduceIte]
      by_cases hL : hasLow i = true
      · have hU : inU0 i = false := by simp [inU0, hL]
        simp only [hL, hU, Bool.false_eq_true, ↓reduceIte]
        have hp : 1 ≤ 2 ^ (k - h i) := two_pow_pos _
        have hm := Nat.mul_le_mul_right (X i) hp; omega
      · have hLf : hasLow i = false := Bool.eq_false_iff.mpr hL
        have hU : inU0 i = true := decide_eq_true ⟨hit, by simp [hLf]⟩
        simp only [hLf, hU, Bool.false_eq_true, ↓reduceIte]
        have hsc := hs0_max i (List.mem_filter.mpr ⟨G.complete i, decide_eq_true hit⟩)
        have h1 : h i + 1 ≤ k := by dsimp only [k, score] at hsc; simp only [hU, ↓reduceIte] at hsc; exact hsc
        have hge2 : 2 ≤ 2 ^ (k - h i) := by
          have : 2 ^ 1 ≤ 2 ^ (k - h i) := Nat.pow_le_pow_right (by omega) (by omega)
          exact this
        have hm := Nat.mul_le_mul_right (X i / 2) hge2; omega
    have hmass_le : mass G X ≤ BipartiteBalance.total G.verts termNat + U0.length := by
      have haux : ∀ l : List V, BipartiteBalance.total l X ≤ BipartiteBalance.total l termNat + (l.filter inU0).length := by
        intro l; induction l with
        | nil => simp [BipartiteBalance.total]
        | cons a rest ih =>
          rw [total_cons, total_cons, List.filter_cons]
          by_cases hat : a = t
          · subst hat; have ht0 : termNat a = 0 := by simp [termNat]
            have hUt : inU0 a = false := by simp [inU0]
            rw [hXt, ht0, hUt]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
          · have ha := hterm_ge a hat
            cases hU : inU0 a <;> simp [hU] at ha ⊢ <;> omega
      exact haux G.verts
    -- Partition identity: `T0.length + U0.length + 1 = G.verts.length`!
    have hpart_len : T0.length + U0.length + 1 = G.verts.length := by
      have haux : ∀ l : List V, l.Nodup → t ∈ l →
          (l.filter hasLow).length + (l.filter inU0).length + 1 = l.length := by
        intro l hnd hm; induction l with
        | nil => cases hm
        | cons a rest ih =>
          rw [List.nodup_cons] at hnd; rw [List.filter_cons, List.filter_cons, List.length_cons]
          rcases List.mem_cons.mp hm with rfl | ht
          · have hf1 : hasLow t = false := by simp [hasLow]
            have hf2 : inU0 t = false := by simp [inU0]
            simp only [hf1, hf2, Bool.false_eq_true, ↓reduceIte]
            have hrest : ∀ l' : List V, t ∉ l' → (l'.filter hasLow).length + (l'.filter inU0).length = l'.length := by
              intro l' hna; induction l' with
              | nil => simp
              | cons b r ihr =>
                have hba : b ≠ t := fun h => hna (h ▸ List.Mem.head r)
                rw [List.filter_cons, List.filter_cons, List.length_cons]
                by_cases hL : hasLow b = true
                · have hU : inU0 b = false := by simp [inU0, hL]
                  simp only [hL, hU, Bool.false_eq_true, ↓reduceIte, List.length_cons]
                  have := ihr (fun hm' => hna (List.Mem.tail b hm')); omega
                · have hLf : hasLow b = false := Bool.eq_false_iff.mpr hL
                  have hU : inU0 b = true := decide_eq_true ⟨hba, by simp [hLf]⟩
                  simp only [hLf, hU, Bool.false_eq_true, ↓reduceIte, List.length_cons]
                  have := ihr (fun hm' => hna (List.Mem.tail b hm')); omega
            have := hrest rest hnd.1; omega
          · have hat : a ≠ t := fun h => hnd.1 (h ▸ ht)
            by_cases hL : hasLow a = true
            · have hU : inU0 a = false := by simp [inU0, hL]
              simp only [hL, hU, Bool.false_eq_true, ↓reduceIte, List.length_cons]
              have := ih hnd.2 ht; omega
            · have hLf : hasLow a = false := Bool.eq_false_iff.mpr hL
              have hU : inU0 a = true := decide_eq_true ⟨hat, by simp [hLf]⟩
              simp only [hLf, hU, Bool.false_eq_true, ↓reduceIte, List.length_cons]
              have := ih hnd.2 ht; omega
      exact haux G.verts G.nodup (G.complete t)
    -- Every simple `s`--`t` path visits at least `h s` vertices of `T0`!
    have hpath_T0 : ∀ (s : V) (P : SimplePath G s t), h s ≤ (P.verts.filter hasLow).length := by
      intro s P
      have haux : ∀ (l : List V) (hne : l ≠ []),
          (∀ i, (h : i + 1 < l.length) → G.adj (l[i]'(by omega)) (l[i + 1]'h)) →
          h (l.head hne) ≤ h (l.getLast hne) + (l.filter hasLow).length := by
        intro l; induction l with
        | nil => intro h; exact absurd rfl h
        | cons a rest ih =>
          intro _ hch
          cases rest with
          | nil => simp
          | cons b bs =>
            have hch' : ∀ i, (h : i + 1 < (b :: bs).length) → G.adj ((b :: bs)[i]'(by omega)) ((b :: bs)[i + 1]'h) :=
              fun i hi => hch (i + 1) (by simp at hi ⊢; omega)
            have ih' := ih (by simp) hch'
            have hadj : G.adj a b := hch 0 (by simp)
            have hed := hh_edge a b hadj
            simp only [List.head_cons, List.filter_cons] at ih' ⊢
            have hlast : (a :: b :: bs).getLast (by simp) = (b :: bs).getLast (by simp) := rfl
            rw [hlast]
            by_cases hinc : h b + 1 = h a
            · have hne_t : a ≠ t := fun ht => by subst ht; rw [hh_t] at hinc; omega
              have hL : hasLow a = true := decide_eq_true ⟨hne_t, b, G.complete b, hadj, hinc⟩
              simp only [hL, ↓reduceIte, List.length_cons]; omega
            · have hle : h a ≤ h b := by omega
              cases hasLow a <;> simp <;> omega
      have hf := haux P.verts P.ne_nil P.adj_chain
      rw [P.head_eq, P.last_eq, hh_t, Nat.zero_add] at hf
      exact hf
    have hT0_nd : T0.Nodup := by
      have hfil : ∀ (l : List V) (p : V → Bool), l.Nodup → (l.filter p).Nodup := by
        intro l p hl; induction l with
        | nil => simp
        | cons a r ihr =>
          rw [List.nodup_cons] at hl; rw [List.filter_cons]; cases p a
          · exact ihr hl.2
          · simp only [↓reduceIte, List.nodup_cons]; exact ⟨fun hm => hl.1 (List.mem_filter.mp hm).1, ihr hl.2⟩
      exact hfil _ _ G.nodup
    have ht_not_T0 : t ∉ T0 := fun hm => (of_decide_eq_true (List.mem_filter.mp hm).2).1 rfl
    -- Case split: Case 1 (some maximizer `s` lies in `T0`) vs Case 2 (every maximizer lies in `U0`)!
    by_cases hcase1 : ∃ s ∈ T0, score s = k
    · rcases hcase1 with ⟨s, hs_T0, hs_k⟩
      have hL_s : hasLow s = true := (List.mem_filter.mp hs_T0).2
      have hU_s : inU0 s = false := by simp [inU0, hL_s]
      have hhs : h s = k := by dsimp only [score] at hs_k; simp [hU_s] at hs_k; exact hs_k
      rcases exists_hasDist hconn s t with ⟨d, hd⟩
      have hk_le_d : k ≤ d := by
        rcases walkLen_to_simplePath d hd.1 with ⟨P, hPlen⟩
        have h1 := hpath_T0 s P
        -- `t ∈ P.verts` and `hasLow t = false`, so `(P.verts.filter hasLow).length ≤ P.verts.length - 1 = P.len`!
        have hlt_len : (P.verts.filter hasLow).length + 1 ≤ P.verts.length := by
          have ht_in : t ∈ P.verts := P.mem_last
          have ht_f : hasLow t = false := by simp [hasLow]
          have haux : ∀ l : List V, t ∈ l → (l.filter hasLow).length + 1 ≤ l.length := by
            intro l hm; induction l with
            | nil => cases hm
            | cons a r ihr =>
              rw [List.filter_cons, List.length_cons]
              rcases List.mem_cons.mp hm with rfl | hr
              · simp only [ht_f, Bool.false_eq_true, ↓reduceIte]
                have := List.length_filter_le hasLow r; omega
              · cases hasLow a <;> simp <;> have := ihr hr <;> omega
          exact haux P.verts ht_in
        unfold SimplePath.len at hPlen; omega
      let T := t :: T0
      have hT_valid : ValidMarkedSet G s t k T := by
        refine ⟨List.nodup_cons.mpr ⟨ht_not_T0, hT0_nd⟩, List.Mem.tail t hs_T0, List.Mem.head T0, fun P => ?_⟩
        have h1 := hpath_T0 s P
        have ht_in : t ∈ P.verts := P.mem_last
        have hge : (P.verts.filter hasLow).length + 1 ≤ (P.verts.filter (fun v => decide (v ∈ T))).length := by
          have haux : ∀ l : List V, l.Nodup → t ∈ l →
              (l.filter hasLow).length + 1 ≤ (l.filter (fun v => decide (v ∈ T))).length := by
            intro l hnd hm; induction l with
            | nil => cases hm
            | cons a r ihr =>
              rw [List.nodup_cons] at hnd; rw [List.filter_cons, List.filter_cons]
              rcases List.mem_cons.mp hm with rfl | hr
              · have ht_f : hasLow t = false := by simp [hasLow]
                have ht_T : decide (t ∈ T) = true := decide_eq_true (List.Mem.head T0)
                simp only [ht_f, ht_T, Bool.false_eq_true, ↓reduceIte, List.length_cons]
                have hsub : ∀ l' : List V, (l'.filter hasLow).length ≤ (l'.filter (fun v => decide (v ∈ T))).length := by
                  intro l'; induction l' with
                  | nil => simp
                  | cons b s ihs =>
                    rw [List.filter_cons, List.filter_cons]
                    by_cases hLb : hasLow b = true
                    · have hbT : decide (b ∈ T) = true := decide_eq_true (List.Mem.tail t (List.mem_filter.mpr ⟨G.complete b, hLb⟩))
                      simp [hLb, hbT]; omega
                    · have hLf : hasLow b = false := Bool.eq_false_iff.mpr hLb
                      cases decide (b ∈ T) <;> simp [hLf] <;> omega
                have := hsub r; omega
              · have hne : a ≠ t := fun h => hnd.1 (h ▸ hr)
                by_cases hLa : hasLow a = true
                · have haT : decide (a ∈ T) = true := decide_eq_true (List.Mem.tail t (List.mem_filter.mpr ⟨G.complete a, hLa⟩))
                  simp only [hLa, haT, ↓reduceIte, List.length_cons]; have := ihr hnd.2 hr; omega
                · have hLf : hasLow a = false := Bool.eq_false_iff.mpr hLa
                  cases decide (a ∈ T) <;> simp [hLf] <;> have := ihr hnd.2 hr <;> omega
          exact haux P.verts P.nodup ht_in
        omega
      refine ⟨s, k, d, T, hd, hk_le_d, hT_valid, ?_⟩
      simp only [T, List.length_cons]; omega
    · -- Case 2: Every maximizer lies in `U0`, so `h i ≤ k - 1` for EVERY `i ≠ t`!
      have hall_le : ∀ i, i ≠ t → h i + 1 ≤ k := by
        intro i hit
        by_cases hL : hasLow i = true
        · have hiT0 : i ∈ T0 := List.mem_filter.mpr ⟨G.complete i, hL⟩
          have hne : score i ≠ k := fun heq => hcase1 ⟨i, hiT0, heq⟩
          have hle := hs0_max i (List.mem_filter.mpr ⟨G.complete i, decide_eq_true hit⟩)
          have hU : inU0 i = false := by simp [inU0, hL]
          have h1 : h i ≠ k := by dsimp only [k, score] at hne; simp [hU] at hne; exact hne
          have h2 : h i ≤ k := by dsimp only [k, score] at hle; simp [hU] at hle; exact hle
          omega
        · have hLf : hasLow i = false := Bool.eq_false_iff.mpr hL
          have hU : inU0 i = true := decide_eq_true ⟨hit, by simp [hLf]⟩
          have hle := hs0_max i (List.mem_filter.mpr ⟨G.complete i, decide_eq_true hit⟩)
          dsimp only [k, score] at hle; simp [hU] at hle; omega
      -- Every term `termNat i` is EVEN, so `BipartiteBalance.total G.verts termNat` is even and `< 2^k`, hence `≤ 2^k - 2`!
      have hterm_even : ∀ i, ∃ q, termNat i = 2 * q := by
        intro i; dsimp only [termNat]
        by_cases hit : i = t
        · exact ⟨0, by simp [hit]⟩
        · simp only [hit, ↓reduceIte]
          have h1 := hall_le i hit
          have h2div : 2 ^ (k - h i) = 2 * 2 ^ (k - h i - 1) := by
            calc 2 ^ (k - h i) = 2 ^ ((k - h i - 1) + 1) := by congr 1; omega
              _ = 2 * 2 ^ (k - h i - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          by_cases hL : hasLow i = true
          · simp only [hL, ↓reduceIte]; exact ⟨2 ^ (k - h i - 1) * X i, by rw [h2div, Nat.mul_assoc]⟩
          · simp only [hL, Bool.false_eq_true, ↓reduceIte]; exact ⟨2 ^ (k - h i - 1) * (X i / 2), by rw [h2div, Nat.mul_assoc]⟩
      have hsum_even : ∃ q, BipartiteBalance.total G.verts termNat = 2 * q := by
        have haux : ∀ l : List V, ∃ q, BipartiteBalance.total l termNat = 2 * q := by
          intro l; induction l with
          | nil => exact ⟨0, rfl⟩
          | cons a r ih =>
            rcases hterm_even a with ⟨q1, hq1⟩; rcases ih with ⟨q2, hq2⟩
            exact ⟨q1 + q2, by rw [total_cons, hq1, hq2]; omega⟩
        exact haux G.verts
      have h2k_even : ∃ q, 2 ^ k = 2 * q := ⟨2 ^ (k - 1), by
        calc 2 ^ k = 2 ^ ((k - 1) + 1) := by congr 1; omega
          _ = 2 * 2 ^ (k - 1) := by rw [Nat.pow_succ, Nat.mul_comm]⟩
      have hnat_le : BipartiteBalance.total G.verts termNat + 2 ≤ 2 ^ k := by
        rcases hsum_even with ⟨q1, hq1⟩; rcases h2k_even with ⟨q2, hq2⟩; omega
      -- Fix maximizer `s0`: since `s0 ∉ T0`, `inU0 s0 = true` and `h s0 = k - 1`!
      have hs0_ne : s0 ≠ t := of_decide_eq_true (List.mem_filter.mp hs0_mem).2
      have hs0_notT0 : s0 ∉ T0 := fun hm => hcase1 ⟨s0, hm, rfl⟩
      have hs0_nL : hasLow s0 = false := Bool.eq_false_iff.mpr (fun hL => hs0_notT0 (List.mem_filter.mpr ⟨G.complete s0, hL⟩))
      have hs0_U0 : inU0 s0 = true := decide_eq_true ⟨hs0_ne, by simp [hs0_nL]⟩
      have hhs0 : h s0 = k - 1 := by
        have : score s0 = k := rfl
        dsimp only [score] at this; simp [hs0_U0] at this; omega
      rcases exists_hasDist hconn s0 t with ⟨d, hd⟩
      -- Prove `k ≤ d`: if `d ≤ k - 1`, along a shortest `s0`--`t` path `h` must drop by 1 at EVERY step, giving `s0` a lower-height neighbor!
      have hk_le_d : k ≤ d := by
        rcases walkLen_to_simplePath d hd.1 with ⟨P, hPlen⟩
        have hlen_ge : h s0 ≤ P.len := by
          -- Induct along `P.verts`: `h (head) - h (last) ≤ length - 1`!
          have haux : ∀ (l : List V) (hne : l ≠ []),
              (∀ i, (h : i + 1 < l.length) → G.adj (l[i]'(by omega)) (l[i + 1]'h)) →
              h (l.head hne) ≤ h (l.getLast hne) + (l.length - 1) := by
            intro l; induction l with
            | nil => intro h; exact absurd rfl h
            | cons a rest ih =>
              intro _ hch; cases rest with
              | nil => simp
              | cons b bs =>
                have ih' := ih (by simp) (fun i hi => hch (i + 1) (by simp at hi ⊢; omega))
                have hed := hh_edge a b (hch 0 (by simp))
                have hlast : (a :: b :: bs).getLast (by simp) = (b :: bs).getLast (by simp) := rfl
                rw [hlast]; simp at ih' ⊢; omega
          have hf := haux P.verts P.ne_nil P.adj_chain
          rw [P.head_eq, P.last_eq, hh_t, Nat.zero_add] at hf; exact hf
        by_cases hdeq : d = k - 1
        · -- Contradiction: `P.len = k - 1 = h s0` forces `h (P.verts[1]) + 1 = h s0`, contradicting `hasLow s0 = false`!
          have hPl : P.len = k - 1 := by omega
          cases hPv : P.verts with
          | nil => exact absurd hPv P.ne_nil
          | cons a rest =>
            cases rest with
            | nil =>
              have hs1 := P.head_eq; have ht1 := P.last_eq
              simp only [hPv, List.head_cons, List.getLast_singleton] at hs1 ht1
              exact absurd (hs1.symm.trans ht1) hs0_ne
            | cons b bs =>
              have ha : a = s0 := by have := P.head_eq; simp [hPv] at this; exact this
              have hadj : G.adj s0 b := by
                have := P.adj_chain 0 (by simp [hPv])
                simp [hPv, ha] at this; exact this
              have hb_le : h b ≤ (b :: bs).length - 1 := by
                have haux : ∀ (l : List V) (hne : l ≠ []),
                    (∀ i, (h : i + 1 < l.length) → G.adj (l[i]'(by omega)) (l[i + 1]'h)) →
                    h (l.head hne) ≤ h (l.getLast hne) + (l.length - 1) := by
                  intro l; induction l with
                  | nil => intro h; exact absurd rfl h
                  | cons x rs ihr =>
                    intro _ hch; cases rs with
                    | nil => simp
                    | cons y ys =>
                      have ihr' := ihr (by simp) (fun i hi => hch (i + 1) (by simp at hi ⊢; omega))
                      have hed := hh_edge x y (hch 0 (by simp))
                      have hlast : (x :: y :: ys).getLast (by simp) = (y :: ys).getLast (by simp) := rfl
                      rw [hlast]; simp at ihr' ⊢; omega
                have hch' : ∀ i, (h : i + 1 < (b :: bs).length) → G.adj ((b :: bs)[i]'(by omega)) ((b :: bs)[i + 1]'h) :=
                  fun i hi => by have := P.adj_chain (i + 1) (by simp [hPv] at hi ⊢; omega); simp [hPv] at this; exact this
                have hf := haux (b :: bs) (by simp) hch'
                have hlt : (b :: bs).getLast (by simp) = t := by
                  have := P.last_eq; simp only [hPv] at this; exact this
                rw [hlt, hh_t, Nat.zero_add] at hf; exact hf
              have hk2 : 2 ≤ k := by
                unfold SimplePath.len at hPl; simp only [hPv, List.length_cons] at hPl; omega
              have hlen_b : (b :: bs).length - 1 = k - 2 := by
                unfold SimplePath.len at hPl; simp only [hPv, List.length_cons] at hPl ⊢; omega
              have hed := hh_edge s0 b hadj
              have hdrop : h b + 1 = h s0 := by omega
              have hL : hasLow s0 = true := decide_eq_true ⟨hs0_ne, b, G.complete b, hadj, hdrop⟩
              rw [hs0_nL] at hL; cases hL
        · omega
      let T := s0 :: t :: T0
      have hT_valid : ValidMarkedSet G s0 t k T := by
        have hndT : T.Nodup :=
          List.nodup_cons.mpr ⟨fun hm => by rcases List.mem_cons.mp hm with h | h; exact hs0_ne h; exact hs0_notT0 h,
            List.nodup_cons.mpr ⟨ht_not_T0, hT0_nd⟩⟩
        refine ⟨hndT, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), fun P => ?_⟩
        have h1 := hpath_T0 s0 P
        have hs_in : s0 ∈ P.verts := P.mem_head
        have ht_in : t ∈ P.verts := P.mem_last
        -- `s0, t` are distinct and neither has `hasLow`, while every `hasLow` vertex is in `T0 ⊂ T`!
        have hge : (P.verts.filter hasLow).length + 2 ≤ (P.verts.filter (fun v => decide (v ∈ T))).length := by
          have haux : ∀ l : List V, l.Nodup →
              (l.filter hasLow).length + (if s0 ∈ l then 1 else 0) + (if t ∈ l then 1 else 0) ≤
              (l.filter (fun v => decide (v ∈ T))).length := by
            intro l; induction l with
            | nil => intro _; simp
            | cons a r ihr =>
              intro hnd; rw [List.nodup_cons] at hnd
              have ih' := ihr hnd.2
              rw [List.filter_cons, List.filter_cons]
              by_cases has : a = s0
              · subst has
                have haT : decide (a ∈ T) = true := decide_eq_true (List.Mem.head _)
                simp only [hs0_nL, haT, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.mem_cons, true_or]
                have hns : a ∉ r := hnd.1
                simp only [hns, ↓reduceIte] at ih'
                by_cases htr : t ∈ r <;> simp [htr, Ne.symm hs0_ne] at ih' ⊢ <;> omega
              · by_cases hat : a = t
                · subst hat
                  have htL : hasLow a = false := by simp [hasLow]
                  have haT : decide (a ∈ T) = true := decide_eq_true (List.Mem.tail _ (List.Mem.head _))
                  simp only [htL, haT, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.mem_cons, true_or]
                  have hnt : a ∉ r := hnd.1
                  simp only [hnt, ↓reduceIte] at ih'
                  by_cases hsr : s0 ∈ r <;> simp [hsr, hs0_ne] at ih' ⊢ <;> omega
                · simp only [List.mem_cons, Ne.symm has, Ne.symm hat, false_or]
                  by_cases hLa : hasLow a = true
                  · have haT : decide (a ∈ T) = true := decide_eq_true (List.Mem.tail _ (List.Mem.tail _ (List.mem_filter.mpr ⟨G.complete a, hLa⟩)))
                    simp only [hLa, haT, ↓reduceIte, List.length_cons]; omega
                  · have hLf : hasLow a = false := Bool.eq_false_iff.mpr hLa
                    cases decide (a ∈ T) <;> simp [hLf] <;> omega
          have := haux P.verts P.nodup
          simp only [hs_in, ht_in, ↓reduceIte] at this; omega
        omega
      refine ⟨s0, k, d, T, hd, hk_le_d, hT_valid, ?_⟩
      simp only [T, List.length_cons]; omega

/-- **Proposition `prop:rho-cut` (Cut Characterization of `ρ(G, t)`):**
    For every finite connected graph `G` of order `n`, every target `t`, and EVERY `OrderedField K`,
    `M` is the exact value of `ρ_K(G, t)` if and only if `M = max_{s, 0 ≤ k ≤ dist(s, t)} (2^k + n - τ(G, s, t, k))`! -/
theorem prop_rho_cut (K : Type) [OrderedField K] (G : Graph V) (hconn : Connected G) (t : V) (M : Nat) :
    HasExactRhoK G K t M ↔
    (∀ s k d τ, HasDist G s t d → k ≤ d → HasTau G s t k τ → 2 ^ k + G.verts.length - τ ≤ M) ∧
    (∃ s k d τ, HasDist G s t d ∧ k ≤ d ∧ HasTau G s t k τ ∧ M = 2 ^ k + G.verts.length - τ) := by
  -- First show `HasUpperRhoK G K t M ↔ ∀ s k d τ, ... → 2^k + n - τ ≤ M`!
  have hupper_iff : HasUpperRhoK G K t M ↔
      ∀ s k d τ, HasDist G s t d → k ≤ d → HasTau G s t k τ → 2 ^ k + G.verts.length - τ ≤ M := by
    constructor
    · intro hup s k d τ hd hk htau
      rcases htau.1 with ⟨T, hT, hTlen⟩
      rcases rho_cut_lower_witness K G hconn s t k T hT with ⟨X, hXm, hXfail⟩
      rw [hTlen] at hXm
      exact Classical.byContradiction fun hgt => hXfail (hup X (by omega))
    · intro hbd X hXm
      rw [flowSolves_iff_ratQ]
      by_cases hXt : 1 ≤ X t
      · exact Or.inl hXt
      · have hX0 : X t = 0 := by omega
        rcases realFlow_duality G X t hX0 with ⟨y, hy, hat⟩ | hD
        · exact Or.inr ⟨y, hy, hat⟩
        · rcases hD with ⟨D⟩; rcases dualCert_implies_cut_bound G hconn hX0 D with ⟨s, k, d, T, hd, hk, hT, hlt⟩
          rcases exists_hasTau hd hk with ⟨τ, htau⟩
          have hτ_le : τ ≤ T.length := htau.2 T hT
          have hM := hbd s k d τ hd hk htau
          have hTle : T.length ≤ G.verts.length := nodup_length_le_verts G hT.1
          omega
  constructor
  · intro ⟨hup, hlow⟩
    have hbd := hupper_iff.mp hup
    refine ⟨hbd, ?_⟩
    have hMpos : 1 ≤ M := by
      have hpos : 1 ≤ G.verts.length := by
        cases hV : G.verts with
        | nil => have := G.complete t; rw [hV] at this; cases this
        | cons _ _ => simp
      rcases exists_hasDist hconn t t with ⟨d0, hd0⟩
      rcases exists_hasTau hd0 (Nat.zero_le d0) with ⟨τ0, htau0⟩
      have hτ0 : τ0 ≤ 1 := htau0.2 [t] ⟨(by simp), List.Mem.head [], List.Mem.head [], fun P => by
        have ht_in : t ∈ P.verts := P.mem_head
        have haux : ∀ l : List V, t ∈ l → 1 ≤ (l.filter (fun v => decide (v ∈ [t]))).length := by
          intro l hm; induction l with
          | nil => cases hm
          | cons a r ihr =>
            rw [List.filter_cons]; rcases List.mem_cons.mp hm with rfl | hr
            · simp
            · by_cases ha : a ∈ [t] <;> (simp only [ha, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]; have := ihr hr; omega)
        exact haux P.verts ht_in⟩
      have h1 := hbd t 0 d0 τ0 hd0 (Nat.zero_le _) htau0
      simp at h1; omega
    rcases hlow hMpos with ⟨X, hXm, hXfail⟩
    have hX0 : X t = 0 := Classical.byContradiction fun hne => hXfail (Or.inl (by omega))
    rw [flowSolves_iff_ratQ] at hXfail
    rcases realFlow_duality G X t hX0 with ⟨y, hy, hat⟩ | hD
    · exact absurd (Or.inr ⟨y, hy, hat⟩) hXfail
    · rcases hD with ⟨D⟩; rcases dualCert_implies_cut_bound G hconn hX0 D with ⟨s, k, d, T, hd, hk, hT, hlt⟩
      rcases exists_hasTau hd hk with ⟨τ, htau⟩
      have hτ_le : τ ≤ T.length := htau.2 T hT
      have hM := hbd s k d τ hd hk htau
      have hTle : T.length ≤ G.verts.length := nodup_length_le_verts G hT.1
      exact ⟨s, k, d, τ, hd, hk, htau, by omega⟩
  · rintro ⟨hbd, ⟨s, k, d, τ, hd, hk, htau, hMeq⟩⟩
    refine ⟨hupper_iff.mpr hbd, fun _ => ?_⟩
    rcases htau.1 with ⟨T, hT, hTlen⟩
    rcases rho_cut_lower_witness K G hconn s t k T hT with ⟨X, hXm, hXfail⟩
    rw [hTlen, ← hMeq] at hXm
    exact ⟨X, hXm, hXfail⟩

/-- Existence and uniqueness of `ρ(G, t)` for any connected graph `G` (independent of `K`)! -/
theorem exists_hasExactRho (K : Type) [OrderedField K] (G : Graph V) (hconn : Connected G) (t : V) :
    ∃ M, HasExactRhoK G K t M := by
  -- Every board of mass `n * 2^n` (or just `|V| * 2^|V|`) solves `t` via `prop_rho_cut` upper bound `2^n + n`!
  have hup : HasUpperRhoK G K t (2 ^ G.verts.length + G.verts.length) := by
    intro X hXm
    rw [flowSolves_iff_ratQ]
    by_cases hXt : 1 ≤ X t
    · exact Or.inl hXt
    · have hX0 : X t = 0 := by omega
      rcases realFlow_duality G X t hX0 with ⟨y, hy, hat⟩ | hD
      · exact Or.inr ⟨y, hy, hat⟩
      · rcases hD with ⟨D⟩; rcases dualCert_implies_cut_bound G hconn hX0 D with ⟨s, k, d, T, hd, hk, hT, hlt⟩
        rcases walkLen_to_simplePath d hd.1 with ⟨P, hPlen⟩
        have hd_le : d ≤ G.verts.length := by
          have h1 := nodup_length_le_verts G P.nodup
          have h2 := hd.2 P.len (simplePath_to_walkLen P)
          unfold SimplePath.len at h2; omega
        have hpow : 2 ^ k ≤ 2 ^ G.verts.length := Nat.pow_le_pow_right (by omega) (by omega)
        omega
  have hwf : ∀ n, HasUpperRhoK G K t n → ∃ M, HasExactRhoK G K t M := by
    intro n; induction n with
    | zero => intro h0; exact ⟨0, h0, fun h => by omega⟩
    | succ r ih =>
      intro hr1
      by_cases hprev : HasUpperRhoK G K t r
      · exact ih hprev
      · refine ⟨r + 1, hr1, fun _ => ?_⟩
        -- Since `¬ HasUpperRhoK G K t r`, there is a board of mass `≥ r` that fails;
        -- if mass `≥ r + 1` it would succeed by `hr1`, so mass `= r`!
        have hex : ∃ X, r ≤ mass G X ∧ ¬ FlowSolvesK G K X t :=
          Classical.byContradiction fun h => hprev (fun X hm => Classical.byContradiction fun hf => h ⟨X, hm, hf⟩)
        rcases hex with ⟨X, hXm, hXf⟩
        have hmeq : mass G X = r := Classical.byContradiction fun hne => hXf (hr1 X (by omega))
        exact ⟨X, by omega, hXf⟩
  exact hwf _ hup

end CutFormula

end GraphPebbling.PaperA.AppendixB
