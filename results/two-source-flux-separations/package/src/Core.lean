import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

namespace PaperL2

/-! ## Core graph pebbling definitions over `SimpleGraph` -/

abbrev Board (V : Type*) := V → Nat

def addBoard {V : Type*} (A B : Board V) : Board V := fun v => A v + B v
def minus {V : Type*} (A B : Board V) : Board V := fun v => A v - B v
def scale {V : Type*} (k : Nat) (A : Board V) : Board V := fun v => k * A v
def leBoard {V : Type*} (A B : Board V) : Prop := ∀ v, A v ≤ B v
def single {V : Type*} [DecidableEq V] (r : V) (k : Nat) : Board V :=
  fun v => if v = r then k else 0
def decAt {V : Type*} [DecidableEq V] (B : Board V) (r : V) : Board V :=
  fun v => if v = r then B v - 1 else B v

def mass {V : Type*} [Fintype V] (B : Board V) : Nat := ∑ v : V, B v
def load {V : Type*} [Fintype V] (w B : Board V) : Nat := ∑ v : V, w v * B v
def marks {V : Type*} (B : Board V) : Board V := fun v => if 0 < B v then 1 else 0
def supportSize {V : Type*} [Fintype V] (B : Board V) : Nat := mass (marks B)

def spread {V : Type*} (B : Board V) : Prop := ∃ x y, x ≠ y ∧ 0 < B x ∧ 0 < B y

section BasicBoard
variable {V : Type*}

theorem leBoard_refl (A : Board V) : leBoard A A := fun _ => Nat.le_refl _
theorem leBoard_trans {A B C : Board V} (h1 : leBoard A B) (h2 : leBoard B C) : leBoard A C :=
  fun v => Nat.le_trans (h1 v) (h2 v)

theorem addBoard_comm (A B : Board V) : addBoard A B = addBoard B A := by
  funext v; simp [addBoard, Nat.add_comm]

theorem addBoard_assoc (A B C : Board V) :
    addBoard (addBoard A B) C = addBoard A (addBoard B C) := by
  funext v; simp [addBoard, Nat.add_assoc]

theorem addBoard_zero (A : Board V) : addBoard A (fun _ => 0) = A := by
  funext v; simp [addBoard]

theorem zero_addBoard (A : Board V) : addBoard (fun _ => 0) A = A := by
  funext v; simp [addBoard]

theorem addBoard_decAt_single [DecidableEq V] {B : Board V} {v : V} (hv : 0 < B v) :
    addBoard (decAt B v) (single v 1) = B := by
  funext u; by_cases e : u = v
  · subst e; simp [addBoard, decAt, single]; omega
  · simp [addBoard, decAt, single, e]

theorem single_add [DecidableEq V] (v : V) (a b : Nat) :
    addBoard (single v a) (single v b) = single v (a + b) := by
  funext u; by_cases e : u = v <;> simp [addBoard, single, e]

theorem single_zero [DecidableEq V] (v : V) : single v 0 = (fun _ => 0) := by
  funext u; simp [single]

variable [Fintype V]

theorem mass_zero : mass (fun _ : V => 0) = 0 := by simp [mass]

theorem mass_add (A B : Board V) : mass (addBoard A B) = mass A + mass B := by
  simp [mass, addBoard, Finset.sum_add_distrib]

theorem mass_mono {A B : Board V} (h : leBoard A B) : mass A ≤ mass B :=
  Finset.sum_le_sum fun v _ => h v

theorem scale_mass (k : Nat) (A : Board V) : mass (scale k A) = k * mass A := by
  simp [mass, scale, Finset.mul_sum]

theorem mass_single [DecidableEq V] (r : V) (k : Nat) : mass (single r k) = k := by
  simp [mass, single]

theorem le_mass_of_mem (B : Board V) (v : V) : B v ≤ mass B :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)

theorem mass_eq_zero_iff {B : Board V} : mass B = 0 ↔ ∀ v, B v = 0 := by
  constructor
  · intro h v; exact Nat.eq_zero_of_le_zero (h ▸ le_mass_of_mem B v)
  · intro h; simp [mass, h]

theorem equal_of_mass [DecidableEq V] {A B : Board V} (hle : leBoard A B)
    (heq : mass A = mass B) : A = B := by
  have hsub : ∀ v, B v - A v = 0 := by
    apply mass_eq_zero_iff.mp
    have hsum : mass A + mass (minus B A) = mass B := by
      rw [← mass_add]
      congr 1; funext v; simp [addBoard, minus]; exact Nat.add_sub_of_le (hle v)
    change mass (minus B A) = 0; omega
  funext v
  have := hle v; have := hsub v; omega

theorem minus_mass {A B : Board V} (h : leBoard B A) :
    mass (minus A B) + mass B = mass A := by
  rw [← mass_add]
  congr 1; funext v; simp [addBoard, minus]; exact Nat.sub_add_cancel (h v)

theorem mass_decAt [DecidableEq V] {B : Board V} {v : V} (hv : 0 < B v) :
    mass (decAt B v) + 1 = mass B := by
  have := congrArg mass (addBoard_decAt_single hv)
  rw [mass_add, mass_single] at this
  exact this

theorem positive_site {B : Board V} (h : 0 < mass B) : ∃ v, 0 < B v := by
  by_contra hc
  push Not at hc
  have hz : mass B = 0 := mass_eq_zero_iff.mpr fun v => Nat.eq_zero_of_le_zero (hc v)
  omega

theorem load_add (w A B : Board V) : load w (addBoard A B) = load w A + load w B := by
  simp [load, addBoard, Nat.mul_add, Finset.sum_add_distrib]

theorem load_mono (w : Board V) {A B : Board V} (h : leBoard A B) : load w A ≤ load w B :=
  Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

theorem single_load [DecidableEq V] (w : Board V) (v : V) (k : Nat) :
    load w (single v k) = w v * k := by
  simp [load, single]

theorem le_load_of_mem (w B : Board V) (v : V) : w v * B v ≤ load w B :=
  Finset.single_le_sum (f := fun u => w u * B u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)

theorem supportSize_mono {A B : Board V} (h : leBoard A B) :
    supportSize A ≤ supportSize B :=
  mass_mono fun v => by
    have := h v; unfold marks; split <;> split <;> omega

theorem supportSize_le_mass (B : Board V) : supportSize B ≤ mass B :=
  mass_mono fun v => by unfold marks; split <;> omega

theorem supportSize_le_card (B : Board V) : supportSize B ≤ Fintype.card V := by
  calc supportSize B = ∑ v : V, marks B v := rfl
    _ ≤ ∑ _v : V, 1 := Finset.sum_le_sum fun v _ => by unfold marks; split <;> omega
    _ = Fintype.card V := by simp

theorem supportSize_pos_of_mass {B : Board V} (h : 0 < mass B) : 0 < supportSize B := by
  obtain ⟨v, hv⟩ := positive_site h
  have : marks B v = 1 := by simp [marks, hv]
  exact Nat.lt_of_lt_of_le (by omega) (le_mass_of_mem (marks B) v)

theorem supportSize_decAt_ge [DecidableEq V] (B : Board V) (v : V) :
    supportSize B ≤ supportSize (decAt B v) + 1 := by
  have hle : leBoard (marks B) (addBoard (marks (decAt B v)) (single v 1)) := by
    intro u; by_cases e : u = v
    · subst e; simp [marks, addBoard, decAt, single]; split <;> omega
    · simp [marks, addBoard, decAt, single, e]
  have := mass_mono hle
  rw [mass_add, mass_single] at this
  exact this

theorem supportSize_add_le (A B : Board V) :
    supportSize (addBoard A B) ≤ supportSize A + supportSize B := by
  have hle : leBoard (marks (addBoard A B)) (addBoard (marks A) (marks B)) := by
    intro v; simp [marks, addBoard]; split <;> split <;> split <;> omega
  have := mass_mono hle; rwa [mass_add] at this

theorem supportSize_eq_mass_of_le_one {B : Board V} (h : ∀ v, B v ≤ 1) :
    supportSize B = mass B := by
  unfold supportSize; congr 1; funext v; have := h v; unfold marks; split <;> omega

theorem two_marks_of_spread [DecidableEq V] {B : Board V} (h : spread B) : 2 ≤ supportSize B := by
  obtain ⟨x, y, hne, hx, hy⟩ := h
  have hle : leBoard (addBoard (single x 1) (single y 1)) (marks B) := by
    intro v
    by_cases ex : v = x
    · subst ex; simp [addBoard, single, marks, hne, hx]
    by_cases ey : v = y
    · subst ey; simp [addBoard, single, marks, ex, hy]
    simp [addBoard, single, ex, ey]
  have := mass_mono hle
  rw [mass_add, mass_single, mass_single] at this
  exact this

theorem pigeonhole_support (B : Board V) {k : Nat} (hk : 0 < k)
    (hm : supportSize B * (k - 1) < mass B) : ∃ v, k ≤ B v := by
  by_contra hc
  push Not at hc
  have hle : leBoard B (scale (k - 1) (marks B)) := by
    intro v
    have := hc v
    unfold scale marks
    split <;> omega
  have hms := mass_mono hle
  rw [scale_mass, Nat.mul_comm] at hms
  change mass B ≤ supportSize B * (k - 1) at hms
  omega

theorem trim_board [DecidableEq V] (B : Board V) (m : Nat) (hm : m ≤ mass B) :
    ∃ A, leBoard A B ∧ mass A = m := by
  induction m with
  | zero => exact ⟨fun _ => 0, fun _ => Nat.zero_le _, mass_zero⟩
  | succ m ih =>
    obtain ⟨A, hle, hma⟩ := ih (Nat.le_of_succ_le hm)
    have hpos : 0 < mass (minus B A) := by
      have := minus_mass hle; omega
    obtain ⟨v, hv⟩ := positive_site hpos
    refine ⟨addBoard A (single v 1), ?_, by rw [mass_add, mass_single, hma]⟩
    intro u
    by_cases e : u = v
    · subst e; simp [addBoard, single]; unfold minus at hv; have := hle u; omega
    · simpa [addBoard, single, e] using hle u

theorem take_pile [DecidableEq V] {B : Board V} {v : V} {a : Nat} (ha : a ≤ B v) :
    ∃ R, B = addBoard R (single v a) ∧ leBoard R B ∧ mass R + a = mass B := by
  let R := minus B (single v a)
  have hsub : leBoard (single v a) B := by
    intro u; by_cases e : u = v <;> simp [single, e, ha]
  have heq : B = addBoard R (single v a) := by
    funext u; by_cases e : u = v
    · subst e; simp [R, minus, addBoard, single]; exact (Nat.sub_add_cancel ha).symm
    · simp [R, minus, addBoard, single, e]
  exact ⟨R, heq, fun u => Nat.sub_le _ _, by have := minus_mass hsub; rwa [mass_single] at this⟩

theorem nat_least (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ k, k < n → ¬ P k := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun k hk => Nat.find_min h hk⟩

end BasicBoard

/-! ## Pebbling moves, reachability, and solvability -/

section Pebbling
variable {V : Type*} (G : SimpleGraph V)

def Step (A B : Board V) : Prop :=
  ∃ u v : V, G.Adj u v ∧ 2 ≤ A u ∧
    B u + 2 = A u ∧ B v = A v + 1 ∧ ∀ w, w ≠ u → w ≠ v → B w = A w

inductive Reach : Board V → Board V → Prop
  | refl (A : Board V) : Reach A A
  | tail {A B C : Board V} : Reach A B → Step G B C → Reach A C

def Solves (C : Board V) (r : V) : Prop := ∃ E, Reach G C E ∧ 1 ≤ E r
def Delivers (C : Board V) (r : V) (t : Nat) : Prop := ∃ E, Reach G C E ∧ t ≤ E r
def CoversDist (C D : Board V) : Prop := ∃ E, Reach G C E ∧ leBoard D E

theorem reach_trans {A B C : Board V} (h1 : Reach G A B) (h2 : Reach G B C) :
    Reach G A C := by
  induction h2 with
  | refl => exact h1
  | tail _ s ih => exact .tail ih s

theorem reach_head {A B C : Board V} (s : Step G A B) (h : Reach G B C) :
    Reach G A C :=
  reach_trans G (.tail (.refl A) s) h

theorem step_add_right {A B : Board V} (D : Board V) (s : Step G A B) :
    Step G (addBoard A D) (addBoard B D) := by
  obtain ⟨u, v, hadj, h2, hu, hv, hoth⟩ := s
  refine ⟨u, v, hadj, by unfold addBoard; omega, ?_, ?_, ?_⟩
  · unfold addBoard; omega
  · unfold addBoard; omega
  · intro w hwu hwv; unfold addBoard; rw [hoth w hwu hwv]

theorem step_add_left {A B : Board V} (D : Board V) (s : Step G A B) :
    Step G (addBoard D A) (addBoard D B) := by
  rw [addBoard_comm D A, addBoard_comm D B]
  exact step_add_right G D s

theorem reach_add_right {A B : Board V} (D : Board V) (h : Reach G A B) :
    Reach G (addBoard A D) (addBoard B D) := by
  induction h with
  | refl => exact .refl _
  | tail _ s ih => exact .tail ih (step_add_right G D s)

theorem reach_add {A1 B1 A2 B2 : Board V} (h1 : Reach G A1 B1) (h2 : Reach G A2 B2) :
    Reach G (addBoard A1 A2) (addBoard B1 B2) := by
  have r1 := reach_add_right G A2 h1
  have r2 := reach_add_right G B1 h2
  rw [addBoard_comm A2 B1, addBoard_comm B2 B1] at r2
  exact reach_trans G r1 r2

theorem reach_mono {A B C : Board V} (hle : leBoard A B) (h : Reach G A C) :
    ∃ E, Reach G B E ∧ leBoard C E := by
  have eqB : B = addBoard A (minus B A) := by
    funext v; simp [addBoard, minus]; exact (Nat.add_sub_of_le (hle v)).symm
  refine ⟨addBoard C (minus B A), ?_, fun v => Nat.le_add_right _ _⟩
  conv_lhs => rw [eqB]
  exact reach_add_right G (minus B A) h

theorem solves_mono {A B : Board V} {r : V} (hle : leBoard A B) (h : Solves G A r) :
    Solves G B r := by
  obtain ⟨C, hc, hr⟩ := h
  obtain ⟨E, he, hce⟩ := reach_mono G hle hc
  exact ⟨E, he, Nat.le_trans hr (hce r)⟩

theorem delivers_mono {A B : Board V} {r : V} {t : Nat} (hle : leBoard A B)
    (h : Delivers G A r t) : Delivers G B r t := by
  obtain ⟨C, hc, hr⟩ := h
  obtain ⟨E, he, hce⟩ := reach_mono G hle hc
  exact ⟨E, he, Nat.le_trans hr (hce r)⟩

theorem coversDist_mono {A B D : Board V} (hle : leBoard A B) (h : CoversDist G A D) :
    CoversDist G B D := by
  obtain ⟨C, hc, hr⟩ := h
  obtain ⟨E, he, hce⟩ := reach_mono G hle hc
  exact ⟨E, he, leBoard_trans hr hce⟩

theorem coversDist_add {A1 A2 D1 D2 : Board V}
    (h1 : CoversDist G A1 D1) (h2 : CoversDist G A2 D2) :
    CoversDist G (addBoard A1 A2) (addBoard D1 D2) := by
  obtain ⟨E1, r1, d1⟩ := h1
  obtain ⟨E2, r2, d2⟩ := h2
  exact ⟨addBoard E1 E2, reach_add G r1 r2, fun v => Nat.add_le_add (d1 v) (d2 v)⟩

theorem delivers_iff_coversDist_single [DecidableEq V] {C : Board V} {r : V} {t : Nat} :
    Delivers G C r t ↔ CoversDist G C (single r t) := by
  constructor
  · rintro ⟨E, hr, ht⟩
    exact ⟨E, hr, fun v => by by_cases e : v = r <;> simp [single, e, ht]⟩
  · rintro ⟨E, hr, hle⟩
    exact ⟨E, hr, by simpa [single] using hle r⟩

theorem coversDist_zero (C : Board V) : CoversDist G C (fun _ => 0) :=
  ⟨C, .refl C, fun _ => Nat.zero_le _⟩

theorem step_mass [Fintype V] {A B : Board V} (s : Step G A B) :
    mass B + 1 = mass A := by
  classical
  obtain ⟨u, v, hadj, h2, hu, hv, hoth⟩ := s
  have hne : u ≠ v := G.ne_of_adj hadj
  have hA : A = addBoard (addBoard (minus A (addBoard (single u 2) (single v 0))) (single u 2))
      (single v 0) := by
    funext w
    by_cases eu : w = u
    · subst eu; simp [addBoard, minus, single, hne]; omega
    simp [addBoard, minus, single, eu]
  have hsum := Finset.sum_erase_add (Finset.univ : Finset V) A (Finset.mem_univ u)
  have hsumB := Finset.sum_erase_add (Finset.univ : Finset V) B (Finset.mem_univ u)
  have hmemv : v ∈ (Finset.univ : Finset V).erase u :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩
  have hsum2 := Finset.sum_erase_add ((Finset.univ : Finset V).erase u) A hmemv
  have hsumB2 := Finset.sum_erase_add ((Finset.univ : Finset V).erase u) B hmemv
  have hrest : ∑ w ∈ ((Finset.univ : Finset V).erase u).erase v, B w =
      ∑ w ∈ ((Finset.univ : Finset V).erase u).erase v, A w :=
    Finset.sum_congr rfl fun w hw => by
      have hwv := (Finset.mem_erase.mp hw).1
      have hwu := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      exact hoth w hwu hwv
  unfold mass; omega

theorem reach_mass_le [Fintype V] {A B : Board V} (h : Reach G A B) : mass B ≤ mass A := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ s ih => have := step_mass G s; omega

theorem tariff_step [Fintype V] (f : V → Nat → Nat) (c : V → Nat)
    (hgain : ∀ u v, G.Adj u v → ∀ j, f v (j + 1) ≤ f v j + c u)
    (hpay : ∀ u j, f u j + c u ≤ f u (j + 2))
    {A B : Board V} (s : Step G A B) :
    ∑ w : V, f w (B w) ≤ ∑ w : V, f w (A w) := by
  classical
  obtain ⟨u, v, hadj, _, hu, hv, hoth⟩ := s
  have hne : u ≠ v := G.ne_of_adj hadj
  have hA1 := Finset.sum_erase_add (Finset.univ : Finset V) (fun w => f w (A w)) (Finset.mem_univ u)
  have hB1 := Finset.sum_erase_add (Finset.univ : Finset V) (fun w => f w (B w)) (Finset.mem_univ u)
  have hmemv : v ∈ (Finset.univ : Finset V).erase u :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩
  have hA2 := Finset.sum_erase_add ((Finset.univ : Finset V).erase u) (fun w => f w (A w)) hmemv
  have hB2 := Finset.sum_erase_add ((Finset.univ : Finset V).erase u) (fun w => f w (B w)) hmemv
  have hrest : ∑ w ∈ ((Finset.univ : Finset V).erase u).erase v, f w (B w) =
      ∑ w ∈ ((Finset.univ : Finset V).erase u).erase v, f w (A w) :=
    Finset.sum_congr rfl fun w hw => by
      have hwv := (Finset.mem_erase.mp hw).1
      have hwu := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      rw [hoth w hwu hwv]
  have hp := hpay u (B u)
  rw [hu] at hp
  have hg := hgain u v hadj (A v)
  rw [← hv] at hg
  omega

theorem tariff [Fintype V] (f : V → Nat → Nat) (c : V → Nat)
    (hgain : ∀ u v, G.Adj u v → ∀ j, f v (j + 1) ≤ f v j + c u)
    (hpay : ∀ u j, f u j + c u ≤ f u (j + 2))
    {A B : Board V} (h : Reach G A B) :
    ∑ w : V, f w (B w) ≤ ∑ w : V, f w (A w) := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ s ih => exact Nat.le_trans (tariff_step G f c hgain hpay s) ih

/-- **General splitting theorem:** a play covering `D1 + D2` from `C` splits into disjoint
    subboards `A + B ≤ C` covering `D1` and `D2` respectively. -/
theorem coversDist_split [DecidableEq V] {C D1 D2 : Board V} :
    CoversDist G C (addBoard D1 D2) ↔
      ∃ A B, leBoard (addBoard A B) C ∧ CoversDist G A D1 ∧ CoversDist G B D2 := by
  constructor
  · rintro ⟨E, hr, hcov⟩
    induction hr generalizing D1 D2 with
    | refl =>
      rename_i X
      refine ⟨D1, D2, hcov, ⟨D1, .refl D1, leBoard_refl D1⟩, ⟨D2, .refl D2, leBoard_refl D2⟩⟩
    | @tail X Y hXY s ih =>
      obtain ⟨u, v, hadj, _, hu, hv, hoth⟩ := s
      have hne : u ≠ v := G.ne_of_adj hadj
      by_cases h1 : 0 < D1 v
      · let D1' : Board V := addBoard (decAt D1 v) (single u 2)
        have hcovX : leBoard (addBoard D1' D2) X := by
          intro w
          have hw := hcov w
          by_cases ewu : w = u
          · subst ewu; simp [D1', addBoard, decAt, single, hne] at hw ⊢; omega
          by_cases ewv : w = v
          · subst ewv; simp [D1', addBoard, decAt, single, hne.symm] at hw ⊢; omega
          simp [D1', addBoard, decAt, single, ewu, ewv, ← hoth w ewu ewv] at hw ⊢; exact hw
        obtain ⟨A, B, hle, hA, hB⟩ := ih hcovX
        obtain ⟨E1, r1, c1⟩ := hA
        have hu2 : 2 ≤ E1 u := Nat.le_trans (by simp [D1', addBoard, single]) (c1 u)
        let E1' : Board V := fun w => if w = u then E1 u - 2 else if w = v then E1 v + 1 else E1 w
        have hs1 : Step G E1 E1' :=
          ⟨u, v, hadj, hu2, by simp [E1']; omega, by simp [E1', hne.symm],
            fun w a b => by simp [E1', a, b]⟩
        have hD1' : leBoard D1 E1' := by
          intro w
          have cw := c1 w
          by_cases ewu : w = u
          · subst ewu
            have : D1 w + 2 ≤ E1 w := by simpa [D1', addBoard, decAt, single, hne] using cw
            simp [E1']; omega
          by_cases ewv : w = v
          · subst ewv
            have : D1 w - 1 ≤ E1 w := by simpa [D1', addBoard, decAt, single, hne.symm] using cw
            simp [E1', hne.symm]; omega
          simp [E1', ewu, ewv]
          simpa [D1', addBoard, decAt, single, ewu, ewv] using cw
        exact ⟨A, B, hle, ⟨E1', .tail r1 hs1, hD1'⟩, hB⟩
      · by_cases h2 : 0 < D2 v
        · let D2' : Board V := addBoard (decAt D2 v) (single u 2)
          have hcovX : leBoard (addBoard D1 D2') X := by
            intro w
            have hw := hcov w
            by_cases ewu : w = u
            · subst ewu; simp [D2', addBoard, decAt, single, hne] at hw ⊢; omega
            by_cases ewv : w = v
            · subst ewv; simp [D2', addBoard, decAt, single, hne.symm] at hw ⊢; omega
            simp [D2', addBoard, decAt, single, ewu, ewv, ← hoth w ewu ewv] at hw ⊢; exact hw
          obtain ⟨A, B, hle, hA, hB⟩ := ih hcovX
          obtain ⟨E2, r2, c2⟩ := hB
          have hu2 : 2 ≤ E2 u := Nat.le_trans (by simp [D2', addBoard, single]) (c2 u)
          let E2' : Board V := fun w => if w = u then E2 u - 2 else if w = v then E2 v + 1 else E2 w
          have hs2 : Step G E2 E2' :=
            ⟨u, v, hadj, hu2, by simp [E2']; omega, by simp [E2', hne.symm],
              fun w a b => by simp [E2', a, b]⟩
          have hD2' : leBoard D2 E2' := by
            intro w
            have cw := c2 w
            by_cases ewu : w = u
            · subst ewu
              have : D2 w + 2 ≤ E2 w := by simpa [D2', addBoard, decAt, single, hne] using cw
              simp [E2']; omega
            by_cases ewv : w = v
            · subst ewv
              have : D2 w - 1 ≤ E2 w := by simpa [D2', addBoard, decAt, single, hne.symm] using cw
              simp [E2', hne.symm]; omega
            simp [E2', ewu, ewv]
            simpa [D2', addBoard, decAt, single, ewu, ewv] using cw
          exact ⟨A, B, hle, hA, ⟨E2', .tail r2 hs2, hD2'⟩⟩
        · have hcovX : leBoard (addBoard D1 D2) X := by
            intro w
            have hw := hcov w
            by_cases ewu : w = u
            · subst ewu; simp [addBoard] at hw ⊢; omega
            by_cases ewv : w = v
            · subst ewv; simp [addBoard] at hw ⊢; omega
            simp [addBoard, ← hoth w ewu ewv] at hw ⊢; exact hw
          exact ih hcovX
  · rintro ⟨A, B, hle, hA, hB⟩
    exact coversDist_mono G hle (coversDist_add G hA hB)

theorem delivers_split [DecidableEq V] {C : Board V} {r : V} {a b : Nat} :
    Delivers G C r (a + b) ↔
      ∃ A B, leBoard (addBoard A B) C ∧ Delivers G A r a ∧ Delivers G B r b := by
  simp only [delivers_iff_coversDist_single]
  rw [← single_add]
  exact coversDist_split G

theorem cover_from_decAt [DecidableEq V] [Fintype V] {C D U : Board V} {z : V}
    (hz : 0 < D z) (hsub : leBoard U C) (hsol : Solves G U z)
    (hrest : CoversDist G (minus C U) (decAt D z)) : CoversDist G C D := by
  have heqD : D = addBoard (decAt D z) (single z 1) := (addBoard_decAt_single hz).symm
  have heqC : leBoard (addBoard (minus C U) U) C := fun v => by
    have := hsub v; simp [addBoard, minus]; omega
  rw [heqD]
  exact coversDist_mono G heqC (coversDist_add G hrest ((delivers_iff_coversDist_single G).mp hsol))

theorem last_entry [DecidableEq V] {C E : Board V} {v : V}
    (hr : Reach G C E) (hv : 1 ≤ E v) :
    1 ≤ C v ∨ ∃ u, G.Adj u v ∧ Delivers G C u 2 := by
  induction hr with
  | refl => exact .inl hv
  | @tail X Y hXY s ih =>
    obtain ⟨a, b, hadj, hge, ha, hb, hoth⟩ := s
    by_cases hbv : b = v
    · subst hbv; exact .inr ⟨a, hadj, X, hXY, hge⟩
    · apply ih
      by_cases hav : v = a
      · subst hav; omega
      · rw [← hoth v hav (Ne.symm hbv)]; exact hv

theorem step_edge_push [DecidableEq V] {u v : V} (hadj : G.Adj u v) (k : Nat) :
    Step G (single u (2 * (k + 1))) (addBoard (single u (2 * k)) (single v 1)) := by
  have hne : u ≠ v := G.ne_of_adj hadj
  refine ⟨u, v, hadj, by simp [single], ?_, ?_, ?_⟩
  · simp [addBoard, single, hne]; omega
  · simp [addBoard, single, hne.symm]
  · intro w hwu hwv; simp [addBoard, single, hwu, hwv]

theorem reach_edge_push [DecidableEq V] {u v : V} (hadj : G.Adj u v) (k : Nat) :
    Reach G (single u (2 * k)) (single v k) := by
  induction k with
  | zero => simp [single_zero]; exact .refl _
  | succ k ih =>
    have hs := step_edge_push G hadj k
    have hadd := reach_add_right G (single v 1) ih
    rw [single_add] at hadd
    exact reach_head G hs hadd

theorem step_of_not_pair {C E : Board V} (h : Reach G C E)
    (hno : ∀ v, C v < 2) : E = C := by
  induction h with
  | refl => rfl
  | tail _ s ih =>
    obtain ⟨u, _, _, hu, _⟩ := s
    rw [ih] at hu
    have := hno u; omega

end Pebbling

/-! ## Walks, distances, diameter, and delivery costs over `SimpleGraph` -/

section Metric
variable {V : Type*} (G : SimpleGraph V)

inductive WalkLen : V → V → Nat → Prop
  | refl (v : V) : WalkLen v v 0
  | step {u v w : V} {k : Nat} : G.Adj u v → WalkLen v w k → WalkLen u w (k + 1)

def Connected : Prop := ∀ u v : V, ∃ k, WalkLen G u v k

def HasDist (u v : V) (k : Nat) : Prop :=
  WalkLen G u v k ∧ ∀ j, WalkLen G u v j → k ≤ j

def HasDiam (m : Nat) : Prop :=
  (∀ u v : V, ∃ k, k ≤ m ∧ WalkLen G u v k) ∧ ∃ u v : V, HasDist G u v m

theorem walkLen_trans {u v w : V} {i j : Nat}
    (h1 : WalkLen G u v i) (h2 : WalkLen G v w j) : WalkLen G u w (i + j) := by
  induction h1 with
  | refl => simpa using h2
  | step e _ ih => rw [Nat.succ_add]; exact .step e (ih h2)

theorem walkLen_symm {u v : V} {k : Nat} (h : WalkLen G u v k) : WalkLen G v u k := by
  induction h with
  | refl x => exact .refl x
  | step e _ ih =>
    have := walkLen_trans G ih (.step e.symm (.refl _))
    simpa [Nat.add_comm] using this

theorem delivers_of_walkLen [DecidableEq V] {u v : V} {k m : Nat}
    (w : WalkLen G u v k) {C : Board V} (hC : m * 2 ^ k ≤ C u) : Delivers G C v m := by
  have hpush : ∀ {a b : V} {j n : Nat}, WalkLen G a b j →
      Reach G (single a (n * 2 ^ j)) (single b n) := by
    intro a b j n hw
    induction hw generalizing n with
    | refl x => simp; exact .refl _
    | @step x y z l e _ ih =>
      have eq : n * 2 ^ (l + 1) = 2 * (n * 2 ^ l) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ l) 2, Nat.mul_left_comm]
      rw [eq]
      exact reach_trans G (reach_edge_push G e (n * 2 ^ l)) (ih (n := n))
  have hle : leBoard (single u (m * 2 ^ k)) C := fun x => by
    by_cases e : x = u <;> simp [single, e, hC]
  exact delivers_mono G hle ⟨single v m, hpush w, by simp [single]⟩

variable {G}

noncomputable def dist (h : Connected G) (u v : V) : Nat :=
  Classical.choose (nat_least (WalkLen G u v) (h u v))

theorem metric (h : Connected G) (u v : V) : HasDist G u v (dist h u v) := by
  have spec := Classical.choose_spec (nat_least (WalkLen G u v) (h u v))
  exact ⟨spec.1, fun j hw => Nat.le_of_not_gt fun lt => spec.2 j lt hw⟩

theorem dist_eq (h : Connected G) {u v : V} {k : Nat} (hd : HasDist G u v k) :
    dist h u v = k :=
  Nat.le_antisymm ((metric h u v).2 k hd.1) (hd.2 _ (metric h u v).1)

theorem dist_self (h : Connected G) (u : V) : dist h u u = 0 :=
  Nat.le_zero.mp ((metric h u u).2 0 (.refl u))

theorem dist_symm (h : Connected G) (u v : V) : dist h u v = dist h v u :=
  Nat.le_antisymm
    ((metric h u v).2 _ (walkLen_symm G (metric h v u).1))
    ((metric h v u).2 _ (walkLen_symm G (metric h u v).1))

theorem dist_step (h : Connected G) (x : V) {u v : V} (e : G.Adj u v) :
    dist h x v ≤ dist h x u + 1 :=
  (metric h x v).2 _ (walkLen_trans G (metric h x u).1 (.step e (.refl v)))

theorem dist_triangle (h : Connected G) (u v w : V) :
    dist h u w ≤ dist h u v + dist h v w :=
  (metric h u w).2 _ (walkLen_trans G (metric h u v).1 (metric h v w).1)

theorem dist_le_diam (h : Connected G) {m : Nat} (diam : HasDiam G m) (u v : V) :
    dist h u v ≤ m := by
  obtain ⟨k, hkm, hw⟩ := diam.1 u v
  exact Nat.le_trans ((metric h u v).2 k hw) hkm

theorem dist_eq_zero_iff (h : Connected G) {u v : V} : dist h u v = 0 ↔ u = v := by
  constructor
  · intro hz; have hw := (metric h u v).1; rw [hz] at hw; cases hw; rfl
  · rintro rfl; exact dist_self h u

noncomputable def cost (h : Connected G) (x y : V) : Nat := 2 ^ dist h x y

theorem cost_self (h : Connected G) (x : V) : cost h x x = 1 := by
  simp [cost, dist_self]

theorem cost_pos (h : Connected G) (x y : V) : 0 < cost h x y := Nat.one_le_two_pow

theorem cost_step (h : Connected G) (x : V) {u v : V} (e : G.Adj u v) :
    cost h x v ≤ 2 * cost h x u := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (dist_step h x e)
  rw [Nat.pow_succ, Nat.mul_comm] at this
  exact this

/-! ## Rooted, global, and demand pebbling numbers -/

section Prices
variable [Fintype V] [DecidableEq V]

theorem exists_bound_rooted (h : Connected G) (r : V) (t : Nat) :
    ∃ m, ∀ C : Board V, m ≤ mass C → Delivers G C r t := by
  by_cases hn : Fintype.card V = 0
  · exact ⟨0, fun C _ => (hn ▸ Fintype.card_pos_iff.mpr ⟨r⟩ |> Nat.lt_irrefl 0).elim⟩
  let Q := 1 + ∑ v : V, 2 ^ dist h v r
  refine ⟨t * Q + Fintype.card V * Q, fun C hm => ?_⟩
  have hQpos : 0 < Q := by omega
  induction t generalizing C with
  | zero => exact ⟨C, .refl C, Nat.zero_le _⟩
  | succ t ih =>
    have hgt : supportSize C * (Q - 1) < mass C := by
      have hs := supportSize_le_card C
      have h1 := Nat.mul_le_mul_right (Q - 1) hs
      have h2 : Fintype.card V * (Q - 1) < Fintype.card V * Q :=
        Nat.mul_lt_mul_of_pos_left (show Q - 1 < Q by omega) (Fintype.card_pos_iff.mpr ⟨r⟩)
      rw [Nat.succ_mul] at hm
      omega
    obtain ⟨v, hv⟩ := pigeonhole_support C hQpos hgt
    have hcost : 1 * 2 ^ dist h v r ≤ Q := by
      have := Finset.single_le_sum (f := fun u : V => 2 ^ dist h u r)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      omega
    obtain ⟨R, hC, _, hmR⟩ := take_pile (a := Q) hv
    have h1 : Solves G (single v Q) r :=
      delivers_of_walkLen G (metric h v r).1 (by simpa [single] using hcost)
    have hrest : Delivers G R r t := ih R (by rw [Nat.succ_mul] at hm; omega)
    rw [hC]
    have hadd := coversDist_add G
      ((delivers_iff_coversDist_single G).mp hrest)
      ((delivers_iff_coversDist_single G).mp h1)
    rw [single_add] at hadd
    exact (delivers_iff_coversDist_single G).mpr hadd

noncomputable def piRooted (h : Connected G) (r : V) (t : Nat) : Nat :=
  Classical.choose (nat_least (fun m => ∀ C : Board V, m ≤ mass C → Delivers G C r t)
    (exists_bound_rooted h r t))

theorem piRooted_spec (h : Connected G) (r : V) (t : Nat) :
    (∀ C : Board V, piRooted h r t ≤ mass C → Delivers G C r t) ∧
    (∀ m, m < piRooted h r t → ∃ C : Board V, m ≤ mass C ∧ ¬ Delivers G C r t) := by
  have spec := Classical.choose_spec
    (nat_least (fun m => ∀ C : Board V, m ≤ mass C → Delivers G C r t)
      (exists_bound_rooted h r t))
  refine ⟨spec.1, fun m hm => ?_⟩
  have hn := spec.2 m hm
  push Not at hn
  exact hn

theorem piRooted_gt_of_fail (h : Connected G) (r : V) (t : Nat) {C : Board V}
    (hf : ¬ Delivers G C r t) : mass C < piRooted h r t := by
  by_contra hc; push Not at hc
  exact hf ((piRooted_spec h r t).1 C hc)

theorem exists_bound_global (h : Connected G) (t : Nat) :
    ∃ m, ∀ r : V, piRooted h r t ≤ m := by
  refine ⟨∑ r : V, piRooted h r t, fun r =>
    Finset.single_le_sum (f := fun u : V => piRooted h u t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)⟩

noncomputable def piK (h : Connected G) (t : Nat) : Nat :=
  Classical.choose (nat_least (fun m => ∀ r : V, piRooted h r t ≤ m)
    (exists_bound_global h t))

theorem piK_spec (h : Connected G) (t : Nat) :
    (∀ r : V, ∀ C : Board V, piK h t ≤ mass C → Delivers G C r t) ∧
    (∀ r : V, piRooted h r t ≤ piK h t) := by
  have spec := Classical.choose_spec
    (nat_least (fun m => ∀ r : V, piRooted h r t ≤ m) (exists_bound_global h t))
  exact ⟨fun r C hC => (piRooted_spec h r t).1 C (Nat.le_trans (spec.1 r) hC), spec.1⟩

theorem piRooted_le_piK (h : Connected G) (r : V) (t : Nat) :
    piRooted h r t ≤ piK h t := (piK_spec h t).2 r

theorem piRooted_ge_pow (h : Connected G) {r x : V} {m : Nat} (hd : dist h r x = m) (t : Nat) :
    t * 2 ^ m ≤ piRooted h r t := by
  by_cases ht : t = 0
  · subst ht; simp
  let C : Board V := single x (t * 2 ^ m - 1)
  have hloss : ¬ Delivers G C r t := by
    rintro ⟨E, hr, hEr⟩
    have htar := tariff G (fun v j => cost h x v * j) (fun v => 2 * cost h x v)
      (fun u v e j => by
        rw [Nat.mul_succ]
        exact Nat.add_le_add_left (cost_step h x e) (cost h x v * j))
      (fun u j => by
        rw [Nat.mul_add, Nat.mul_comm (cost h x u) 2]) hr
    have hinit : ∑ w : V, cost h x w * C w = t * 2 ^ m - 1 := by
      change load (cost h x) C = _
      simp [C, single_load, cost_self]
    have hfin : cost h x r * E r ≤ ∑ w : V, cost h x w * E w :=
      le_load_of_mem (cost h x) E r
    have hcr : cost h x r = 2 ^ m := by simp [cost, dist_symm h x r, hd]
    rw [hcr] at hfin
    have hmul : 2 ^ m * t ≤ 2 ^ m * E r := Nat.mul_le_mul_left (2 ^ m) hEr
    rw [Nat.mul_comm (2 ^ m) t] at hmul
    have hpos : 0 < t * 2 ^ m := Nat.mul_pos (Nat.pos_of_ne_zero ht) Nat.one_le_two_pow
    omega
  have := piRooted_gt_of_fail h r t hloss
  simp only [C, mass_single] at this
  have hpos : 0 < t * 2 ^ m := Nat.mul_pos (Nat.pos_of_ne_zero ht) Nat.one_le_two_pow
  omega

theorem stack_floor (h : Connected G) {m : Nat} (diam : HasDiam G m) (t : Nat) :
    t * 2 ^ m ≤ piK h t := by
  obtain ⟨u, v, hd⟩ := diam.2
  exact Nat.le_trans (piRooted_ge_pow h (dist_eq h hd) t) (piRooted_le_piK h u t)

theorem piRooted_ge_n_add_2t_sub_2 (h : Connected G) (hn : 2 ≤ Fintype.card V)
    (r : V) (t : Nat) (ht : 0 < t) :
    Fintype.card V + 2 * t - 2 ≤ piRooted h r t := by
  have hex : ∃ x : V, x ≠ r := by
    by_contra hc; push Not at hc
    have : Fintype.card V ≤ 1 := by
      calc Fintype.card V = (Finset.univ : Finset V).card := rfl
        _ ≤ ({r} : Finset V).card := Finset.card_le_card fun v _ => Finset.mem_singleton.mpr (hc v)
        _ = 1 := Finset.card_singleton r
    omega
  obtain ⟨x, hxr⟩ := hex
  let C : Board V := fun v => if v = r then 0 else if v = x then 2 * t - 1 else 1
  have hloss : ¬ Delivers G C r t := by
    rintro ⟨E, hr, hEr⟩
    let f : V → Nat → Nat := fun v j => if v = r then 2 * j else 2 * (j / 2)
    let c : V → Nat := fun _ => 2
    have hgain : ∀ u v, G.Adj u v → ∀ j, f v (j + 1) ≤ f v j + c u := by
      intro u v _ j
      by_cases ev : v = r <;> simp [f, c, ev] <;> omega
    have hpay : ∀ u j, f u j + c u ≤ f u (j + 2) := by
      intro u j; by_cases eu : u = r <;> simp [f, c, eu] <;> omega
    have htar := tariff G f c hgain hpay hr
    have hinit : ∑ w : V, f w (C w) = 2 * t - 2 := by
      have : ∀ w : V, f w (C w) = if w = x then 2 * t - 2 else 0 := fun w => by
        by_cases er : w = r
        · subst er; simp [f, C, hxr.symm]
        by_cases ex : w = x
        · subst ex; simp [f, C, er]; omega
        simp [f, C, er, ex]
      simp [this]
    have hfin : f r (E r) ≤ ∑ w : V, f w (E w) :=
      Finset.single_le_sum (f := fun w : V => f w (E w)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    rw [show f r (E r) = 2 * E r by simp [f]] at hfin
    omega
  have hmass : mass C = Fintype.card V + 2 * t - 3 := by
    have heq : C = addBoard (fun v => if v = r then 0 else 1) (single x (2 * t - 2)) := by
      funext v
      by_cases er : v = r
      · subst er; simp [C, addBoard, single, hxr.symm]
      by_cases ex : v = x
      · subst ex; simp [C, addBoard, single, er]; omega
      simp [C, addBoard, single, er, ex]
    have hones : mass (fun v : V => if v = r then 0 else 1) + 1 = Fintype.card V := by
      have h1 := Finset.sum_erase_add (Finset.univ : Finset V) (fun v => if v = r then 0 else 1) (Finset.mem_univ r)
      have hrest : ∑ w ∈ (Finset.univ : Finset V).erase r, (if w = r then 0 else 1) =
          ((Finset.univ : Finset V).erase r).card := by
        calc ∑ w ∈ (Finset.univ : Finset V).erase r, (if w = r then 0 else 1)
            = ∑ _w ∈ (Finset.univ : Finset V).erase r, 1 :=
              Finset.sum_congr rfl fun w hw => by simp [(Finset.mem_erase.mp hw).1]
          _ = ((Finset.univ : Finset V).erase r).card := by simp
      have hcard : ((Finset.univ : Finset V).erase r).card + 1 = Fintype.card V :=
        Finset.card_erase_add_one (Finset.mem_univ r)
      have hr0 : (if r = r then (0 : Nat) else 1) = 0 := by simp
      change (∑ v : V, if v = r then 0 else 1) + 1 = Fintype.card V
      omega
    rw [heq, mass_add, mass_single]; omega
  have := piRooted_gt_of_fail h r t hloss
  omega

/-! ### Free-singleton lower bound (`FreeSites`) -/

theorem free_sites_price (h : Connected G) {A w : Board V} {x r : V} {t : Nat}
    (hw : w x = 1) (hr : A r = 0) (bit : ∀ v, A v ≤ 1)
    (edge : ∀ u v, G.Adj u v → w v ≤ if A u = 0 then 2 * w u else w u)
    (pos : 0 < t * w r) :
    t * w r + mass A ≤ piRooted h r t := by
  let k := t * w r - 1
  let B := addBoard (single x k) A
  let f : V → Nat → Nat := fun v j => (j - A v) * w v
  let c : V → Nat := fun u => if A u = 0 then 2 * w u else w u
  have pay (u : V) (j : Nat) : f u j + c u ≤ f u (j + 2) := by
    have := bit u
    by_cases e : A u = 0
    · simp [f, c, e, Nat.add_mul]
    · have e1 : A u = 1 := by omega
      simp only [f, c, e1, show j + 2 - 1 = j + 1 by omega, Nat.succ_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
  have gain (u v : V) (e : G.Adj u v) (j : Nat) : f v (j + 1) ≤ f v j + c u := by
    have a := Nat.mul_le_mul_right (w v) (show j + 1 - A v ≤ (j - A v) + 1 by omega)
    rw [Nat.succ_mul] at a
    exact Nat.le_trans a (Nat.add_le_add_left (edge u v e) _)
  have init : (fun v => f v (B v)) = single x k := by
    funext v
    by_cases e : v = x
    · subst e; simp [f, B, addBoard, single, hw]
    · simp [f, B, addBoard, single, e]
  have loss : ¬ Delivers G B r t := by
    rintro ⟨E, p, done⟩
    have q := tariff G f c gain pay p
    rw [init, show ∑ v : V, single x k v = k from mass_single x k] at q
    have z := Nat.le_trans
      (Finset.single_le_sum (f := fun v => f v (E v)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)) q
    simp only [f, hr, Nat.sub_zero] at z
    have := Nat.mul_le_mul_right (w r) done
    unfold k at z; omega
  have b := piRooted_gt_of_fail h r t loss
  unfold B at b
  rw [mass_add, mass_single] at b
  unfold k at b; omega

theorem free_sites_gap (h : Connected G) {A : Board V} {x r : V} {m j t : Nat}
    (hd : dist h r x = m) (ht : 0 < t) (ar : A r = 0) (bit : ∀ v, A v ≤ 1)
    (out : ∀ v, 0 < A v → j ≤ dist h x v ∧ m < j + dist h r v) :
    t * 2 ^ m + mass A ≤ piRooted h r t := by
  let L : V → Nat := fun v => max (m - dist h r v) (min j (dist h x v))
  have lx : L x = 0 := by simp [L, hd, dist_self]
  have lr : m ≤ L r := by simp [L, dist_self]
  have ledge (u v : V) (e : G.Adj u v) :
      2 ^ L v ≤ if A u = 0 then 2 * 2 ^ L u else 2 ^ L u := by
    have a := dist_step h x e
    have b := dist_step h r e.symm
    split
    · rw [Nat.mul_comm 2, ← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by unfold L; omega)
    · next ne =>
      obtain ⟨_, _⟩ := out u (by omega)
      exact Nat.pow_le_pow_right (by decide) (by unfold L; omega)
  have dom := Nat.mul_le_mul_left t (Nat.pow_le_pow_right (by decide : 0 < 2) lr)
  exact Nat.le_trans (Nat.add_le_add_right dom _)
    (free_sites_price (w := fun v => 2 ^ L v) (x := x) h (by simp [lx]) ar bit ledge
      (Nat.mul_pos ht Nat.one_le_two_pow))

end Prices

/-! ## Two-source stocks and exact Pareto frontier certificates -/

abbrev Fee := Nat × Nat
def fits (a b : Fee) : Prop := a.1 ≤ b.1 ∧ a.2 ≤ b.2
def together (a b : Fee) : Fee := (a.1 + b.1, a.2 + b.2)

instance (a b : Fee) : Decidable (fits a b) :=
  inferInstanceAs (Decidable (a.1 ≤ b.1 ∧ a.2 ≤ b.2))

def supply [DecidableEq V] (x y : V) (a : Fee) : Board V :=
  addBoard (single x a.1) (single y a.2)

def PairStock (C : Board V) (x y : V) : Prop :=
  ∀ v, v ≠ x → v ≠ y → C v = 0

theorem supply_sum [DecidableEq V] (x y : V) (a b : Fee) :
    addBoard (supply x y a) (supply x y b) = supply x y (together a b) := by
  funext v
  by_cases ex : v = x <;> by_cases ey : v = y
  · subst ex; subst ey; simp [supply, together, addBoard, single]; omega
  · have hxy : x ≠ y := fun h => ey (ex.trans h)
    simp [supply, together, addBoard, single, ex, hxy]
  · have hyx : y ≠ x := fun h => ex (ey.trans h)
    simp [supply, together, addBoard, single, ey, hyx]
  · simp [supply, addBoard, single, ex, ey]

theorem supply_le [DecidableEq V] (x y : V) {a b : Fee} (h : fits a b) :
    leBoard (supply x y a) (supply x y b) := by
  intro v; simp [supply, addBoard, single]
  have := h.1; have := h.2
  split <;> split <;> omega

theorem thinner {C D : Board V} {x y : V} (h : PairStock C x y) (hle : leBoard D C) :
    PairStock D x y :=
  fun v vx vy => Nat.eq_zero_of_le_zero (h v vx vy ▸ hle v)

theorem pair_form [DecidableEq V] {C : Board V} {x y : V} (hne : x ≠ y)
    (h : PairStock C x y) : C = supply x y (C x, C y) := by
  funext v
  by_cases ex : v = x
  · subst ex; simp [supply, addBoard, single, hne]
  by_cases ey : v = y
  · subst ey; simp [supply, addBoard, single, ex]
  simp [supply, addBoard, single, ex, ey, h v ex ey]

theorem pair_sum [Fintype V] [DecidableEq V] {C : Board V} {x y : V} (hne : x ≠ y)
    (h : PairStock C x y) : mass C = C x + C y := by
  conv_lhs => rw [pair_form hne h]
  simp [supply, mass_add, mass_single]

structure Exact [Fintype V] (G : SimpleGraph V) (x y : V) (M : V → List Fee) : Prop where
  left : (1, 0) ∈ M x
  right : (0, 1) ∈ M y
  close : ∀ v w, G.Adj v w → ∀ a ∈ M v, ∀ b ∈ M v, ∃ c ∈ M w, fits c (together a b)
  make : ∀ v, ∀ c ∈ M v, (v = x ∧ c = (1, 0)) ∨ (v = y ∧ c = (0, 1)) ∨
    ∃ w, G.Adj w v ∧ ∃ a ∈ M w, ∃ b ∈ M w,
      c = together a b ∧ 0 < a.1 + a.2 ∧ 0 < b.1 + b.2

section Frontier
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V} {M : V → List Fee}

theorem exact_necessary (tab : Exact G x y M) {C : Board V} {z : V}
    (thin : PairStock C x y) (hsol : Solves G C z) :
    ∃ c ∈ M z, fits c (C x, C y) := by
  have haux : ∀ n : Nat, ∀ A : Board V, PairStock A x y → mass A = n →
      ∀ v, Solves G A v → ∃ c ∈ M v, fits c (A x, A y) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro A tA hn v hsol
      by_cases hp : 0 < A v
      · by_cases evx : v = x
        · subst evx; exact ⟨(1, 0), tab.left, by simp [fits]; omega⟩
        by_cases evy : v = y
        · subst evy; exact ⟨(0, 1), tab.right, by simp [fits]; omega⟩
        have := tA v evx evy; omega
      · obtain ⟨E, hr, hEv⟩ := hsol
        rcases last_entry G hr hEv with hc | ⟨u, hadj, hdel⟩
        · omega
        · obtain ⟨A1, A2, hsub, h1, h2⟩ := (delivers_split G (a := 1) (b := 1)).mp hdel
          have h1l : leBoard A1 A := fun w => Nat.le_trans (Nat.le_add_right _ _) (hsub w)
          have h2l : leBoard A2 A := fun w => Nat.le_trans (Nat.le_add_left _ _) (hsub w)
          have m1 : 0 < mass A1 := by
            obtain ⟨F, rF, hF⟩ := h1
            exact Nat.lt_of_lt_of_le (Nat.le_trans hF (le_mass_of_mem F u)) (reach_mass_le G rF)
          have m2 : 0 < mass A2 := by
            obtain ⟨F, rF, hF⟩ := h2
            exact Nat.lt_of_lt_of_le (Nat.le_trans hF (le_mass_of_mem F u)) (reach_mass_le G rF)
          have hms : mass A1 + mass A2 ≤ mass A := by
            rw [← mass_add]; exact mass_mono hsub
          obtain ⟨a, ha, fa⟩ := ih (mass A1) (by omega) A1 (thinner tA h1l) rfl u h1
          obtain ⟨b, hb, fb⟩ := ih (mass A2) (by omega) A2 (thinner tA h2l) rfl u h2
          obtain ⟨c, hc, fc⟩ := tab.close u v hadj a ha b hb
          have sx := hsub x; have sy := hsub y
          simp only [addBoard] at sx sy
          exact ⟨c, hc, by simp only [fits, together] at fa fb fc ⊢; omega⟩
  exact haux (mass C) C thin rfl z hsol

theorem exact_realize (tab : Exact G x y M) {z : V} {c : Fee} (hc : c ∈ M z) :
    Solves G (supply x y c) z := by
  have haux : ∀ s : Nat, ∀ v, ∀ d ∈ M v, d.1 + d.2 = s → Solves G (supply x y d) v := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro v d hd hs
      rcases tab.make v d hd with ⟨hx, hc⟩ | ⟨hy, hc⟩ | ⟨w, hadj, a, ha, b, hb, rfl, hpa, hpb⟩
      · subst hx; subst hc; exact ⟨supply v y (1, 0), .refl _, by simp [supply, addBoard, single]⟩
      · subst hy; subst hc; exact ⟨supply x v (0, 1), .refl _, by simp [supply, addBoard, single]⟩
      · have h1 := ih (a.1 + a.2) (by simp [together] at hs; omega) w a ha rfl
        have h2 := ih (b.1 + b.2) (by simp [together] at hs; omega) w b hb rfl
        obtain ⟨E1, r1, c1⟩ := h1
        obtain ⟨E2, r2, c2⟩ := h2
        have hcomb := reach_add G r1 r2
        rw [supply_sum] at hcomb
        have h2w : 2 ≤ addBoard E1 E2 w := by unfold addBoard; omega
        let E' : Board V := fun u =>
          if u = w then addBoard E1 E2 w - 2 else if u = v then addBoard E1 E2 v + 1 else addBoard E1 E2 u
        have hstep : Step G (addBoard E1 E2) E' :=
          ⟨w, v, hadj, h2w, by simp [E']; omega, by simp [E', (G.ne_of_adj hadj).symm],
            fun u h1 h2 => by simp [E', h1, h2]⟩
        exact ⟨E', .tail hcomb hstep, by simp [E', (G.ne_of_adj hadj).symm]⟩
  exact haux (c.1 + c.2) z c hc rfl

theorem exact_one (hne : x ≠ y) (tab : Exact G x y M) {a : Fee} {z : V} :
    Solves G (supply x y a) z ↔ ∃ c ∈ M z, fits c a := by
  constructor
  · intro hsol
    have thin : PairStock (supply x y a) x y := fun v vx vy => by
      simp [supply, addBoard, single, vx, vy]
    obtain ⟨c, hc, fc⟩ := exact_necessary tab thin hsol
    have hx : supply x y a x = a.1 := by simp [supply, addBoard, single, hne]
    have hy : supply x y a y = a.2 := by simp [supply, addBoard, single, hne.symm]
    rw [hx, hy] at fc
    exact ⟨c, hc, fc⟩
  · rintro ⟨c, hc, fc⟩
    exact solves_mono G (supply_le x y fc) (exact_realize tab hc)

theorem exact_two (hne : x ≠ y) (tab : Exact G x y M) {a : Fee} {z : V} :
    Delivers G (supply x y a) z 2 ↔ ∃ b ∈ M z, ∃ c ∈ M z, fits (together b c) a := by
  rw [delivers_split G (a := 1) (b := 1)]
  constructor
  · rintro ⟨A, B, hsub, h1, h2⟩
    have thinS : PairStock (supply x y a) x y := fun v vx vy => by
      simp [supply, addBoard, single, vx, vy]
    have tA := thinner thinS fun v => Nat.le_trans (Nat.le_add_right _ _) (hsub v)
    have tB := thinner thinS fun v => Nat.le_trans (Nat.le_add_left _ _) (hsub v)
    obtain ⟨b, hb, fb⟩ := exact_necessary tab tA h1
    obtain ⟨c, hc, fc⟩ := exact_necessary tab tB h2
    have sx := hsub x; have sy := hsub y
    simp only [supply, addBoard, single, hne, hne.symm, ↓reduceIte, Nat.add_zero, Nat.zero_add] at sx sy
    exact ⟨b, hb, c, hc, by simp only [fits, together] at fb fc ⊢; omega⟩
  · rintro ⟨b, hb, c, hc, fc⟩
    exact ⟨supply x y b, supply x y c, by rw [supply_sum]; exact supply_le x y fc,
      exact_realize tab hb, exact_realize tab hc⟩

theorem exact_mixed (hne : x ≠ y) (tab : Exact G x y M) {a : Fee} {r s : V} :
    CoversDist G (supply x y a) (addBoard (single r 1) (single s 1)) ↔
      ∃ b ∈ M r, ∃ c ∈ M s, fits (together b c) a := by
  rw [coversDist_split G]
  constructor
  · rintro ⟨A, B, hsub, h1, h2⟩
    have thinS : PairStock (supply x y a) x y := fun v vx vy => by
      simp [supply, addBoard, single, vx, vy]
    have tA := thinner thinS fun v => Nat.le_trans (Nat.le_add_right _ _) (hsub v)
    have tB := thinner thinS fun v => Nat.le_trans (Nat.le_add_left _ _) (hsub v)
    obtain ⟨b, hb, fb⟩ := exact_necessary tab tA ((delivers_iff_coversDist_single G).mpr h1)
    obtain ⟨c, hc, fc⟩ := exact_necessary tab tB ((delivers_iff_coversDist_single G).mpr h2)
    have sx := hsub x; have sy := hsub y
    simp only [supply, addBoard, single, hne, hne.symm, ↓reduceIte, Nat.add_zero, Nat.zero_add] at sx sy
    exact ⟨b, hb, c, hc, by simp only [fits, together] at fb fc ⊢; omega⟩
  · rintro ⟨b, hb, c, hc, fc⟩
    exact ⟨supply x y b, supply x y c, by rw [supply_sum]; exact supply_le x y fc,
      (delivers_iff_coversDist_single G).mp (exact_realize tab hb),
      (delivers_iff_coversDist_single G).mp (exact_realize tab hc)⟩

end Frontier

/-! ## Remainder decomposition and common-remainder obstruction -/

section Remainder
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def chunks (m : Nat) (C : Board V) : Board V := fun v => C v / 2 ^ m
def tail (m : Nat) (C : Board V) : Board V := fun v => C v % 2 ^ m

omit [Fintype V] [DecidableEq V] in
theorem remainder_split (m : Nat) (C : Board V) :
    addBoard (scale (2 ^ m) (chunks m C)) (tail m C) = C := by
  funext v; simp [addBoard, scale, chunks, tail, Nat.div_add_mod]

omit [DecidableEq V] in
theorem remainder_count (m : Nat) (C : Board V) :
    mass (chunks m C) * 2 ^ m + mass (tail m C) = mass C := by
  have := congrArg mass (remainder_split m C)
  rw [mass_add, scale_mass, Nat.mul_comm] at this
  exact this

omit [DecidableEq V] in
theorem tail_mass_le_support (m : Nat) (C : Board V) :
    mass (tail m C) ≤ supportSize C * (2 ^ m - 1) := by
  calc mass (tail m C) = ∑ v : V, tail m C v := rfl
    _ ≤ ∑ v : V, marks C v * (2 ^ m - 1) := Finset.sum_le_sum fun v _ => by
        unfold tail marks
        by_cases hp : 0 < C v
        · simp [hp]; have := Nat.mod_lt (C v) (Nat.one_le_two_pow (n := m)); omega
        · have hz : C v = 0 := Nat.eq_zero_of_not_pos hp; simp [hz]
    _ = supportSize C * (2 ^ m - 1) := by simp [supportSize, mass, Finset.sum_mul]

theorem chunk_play (h : Connected G) {m : Nat} (diam : HasDiam G m)
    (F D : Board V) (hm : mass D ≤ mass F) :
    CoversDist G (scale (2 ^ m) F) D := by
  induction n : mass D generalizing F D with
  | zero =>
    have hz := mass_eq_zero_iff.mp n
    exact ⟨scale (2 ^ m) F, .refl _, fun v => by simp [hz v]⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := positive_site (B := D) (by omega)
    obtain ⟨x, hx⟩ := positive_site (B := F) (by omega)
    have hrest := ih (decAt F x) (decAt D r)
      (by have := mass_decAt hx; have := mass_decAt hr; omega)
      (by have := mass_decAt hr; omega)
    have h1 : Solves G (single x (2 ^ m)) r :=
      delivers_of_walkLen G (metric h x r).1 (by
        simpa [single] using Nat.pow_le_pow_right (by decide : 0 < 2) (dist_le_diam h diam x r))
    have hjoin := coversDist_add G hrest ((delivers_iff_coversDist_single G).mp h1)
    rw [← addBoard_decAt_single hr]
    apply coversDist_mono G _ hjoin
    intro v
    by_cases e : v = x
    · subst e
      simp only [addBoard, scale, decAt, single, ↓reduceIte]
      have := Nat.mul_sub_left_distrib (2 ^ m) (F v) 1
      have : 2 ^ m * 1 ≤ 2 ^ m * F v := Nat.mul_le_mul_left _ hx
      omega
    · simp [addBoard, scale, decAt, single, e]

theorem remainder_miss (h : Connected G) {m : Nat} (diam : HasDiam G m)
    {C D : Board V} (fail : ¬ CoversDist G C D) (E : Board V)
    (hE : leBoard E D) (hbig : mass D ≤ mass (chunks m C) + mass E) :
    ¬ CoversDist G (tail m C) E := by
  intro hwin
  apply fail
  have h1 := chunk_play h diam (chunks m C) (minus D E) (by have := minus_mass hE; omega)
  have hboth := coversDist_add G h1 hwin
  have hEqD : addBoard (minus D E) E = D := by
    funext v; simp [addBoard, minus]; exact Nat.sub_add_cancel (hE v)
  rw [hEqD, remainder_split m C] at hboth
  exact hboth

theorem residue_loss (h : Connected G) {m : Nat} (diam : HasDiam G m)
    {C D : Board V} (fail : ¬ CoversDist G C D)
    (_hbase : mass D * 2 ^ m ≤ mass C) :
    mass (chunks m C) < mass D ∧
    (∀ Z : Board V, mass (chunks m C) * 2 ^ m ≤ mass Z →
      ∀ r, (piK h (mass D) ≤ mass C → Delivers G (addBoard (tail m C) Z) r (mass D))) := by
  have hk : mass (chunks m C) < mass D := by
    by_contra hc; push Not at hc
    exact fail (coversDist_mono G (fun v => by
      have := congrFun (remainder_split m C) v; simp [addBoard] at this ⊢; omega)
      (chunk_play h diam (chunks m C) D hc))
  refine ⟨hk, fun Z hZ r hp => ?_⟩
  apply (piK_spec h (mass D)).1 r
  have := remainder_count m C
  rw [mass_add]; omega

theorem pair_loss (h : Connected G) {m : Nat} (diam : HasDiam G m)
    {C D : Board V} {x y : V} (hne : x ≠ y) (thin : PairStock C x y)
    (fail : ¬ CoversDist G C D) (hbase : mass D * 2 ^ m ≤ mass C) :
    mass (chunks m C) + 1 = mass D ∧
    tail m C x + tail m C y + mass (chunks m C) * 2 ^ m = mass C ∧
    2 ^ m ≤ tail m C x + tail m C y ∧
    ∀ z, 0 < D z → ¬ Solves G (tail m C) z := by
  have hk := (residue_loss h diam fail hbase).1
  have tsub : PairStock (tail m C) x y := fun v vx vy => by simp [tail, thin v vx vy]
  have tsum : mass (tail m C) = tail m C x + tail m C y := pair_sum hne tsub
  have tx : tail m C x < 2 ^ m := Nat.mod_lt _ Nat.one_le_two_pow
  have ty : tail m C y < 2 ^ m := Nat.mod_lt _ Nat.one_le_two_pow
  have hcnt := remainder_count m C
  have hk1 : mass (chunks m C) + 1 = mass D := by
    by_contra hne1
    have hle : mass (chunks m C) + 2 ≤ mass D := by omega
    have := Nat.mul_le_mul_right (2 ^ m) hle
    rw [Nat.add_mul] at this
    omega
  refine ⟨hk1, by omega, ?_, ?_⟩
  · have hmul : (mass (chunks m C) + 1) * 2 ^ m = mass D * 2 ^ m := congrArg (· * 2 ^ m) hk1
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  · intro z hz hsol
    exact remainder_miss h diam fail (single z 1)
      (fun v => by by_cases e : v = z <;> simp [single, e]; omega)
      (by rw [mass_single]; omega)
      ((delivers_iff_coversDist_single G).mp hsol)

theorem common_far (h : Connected G) {m : Nat} (diam : HasDiam G m)
    {C D : Board V} {x y : V} (hne : x ≠ y) (thin : PairStock C x y)
    (fail : ¬ CoversDist G C D) (hbase : mass D * 2 ^ m ≤ mass C) :
    (∀ z, 0 < D z → dist h x z = m) ∨ (∀ z, 0 < D z → dist h y z = m) := by
  obtain ⟨_, _, hsum, hno⟩ := pair_loss h diam hne thin fail hbase
  have hhalf : ∀ u, 2 ^ m ≤ 2 * tail m C u → ∀ z, 0 < D z → dist h u z = m := by
    intro u hu z hz
    apply Nat.le_antisymm (dist_le_diam h diam u z)
    by_contra hlt; push Not at hlt
    have hp : 2 * 2 ^ dist h u z ≤ 2 ^ m := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show dist h u z + 1 ≤ m by omega)
      rw [Nat.pow_succ] at this; omega
    exact hno z hz (delivers_of_walkLen G (metric h u z).1 (by omega))
  by_cases hx : 2 ^ m ≤ 2 * tail m C x
  · exact .inl (hhalf x hx)
  · exact .inr (hhalf y (by omega))

/-! ### Marked first-hit redirection (`UniversalSaving` + `WeightedRedirect`) -/

def Extra (D A : Board V) : Prop := ∀ x, A x ≤ 1 ∧ (0 < A x → 0 < D x)
def Hit (G : SimpleGraph V) (C D : Board V) : Prop := ∃ x, 0 < D x ∧ Solves G C x

theorem first_hit {C A D E : Board V} (ex : Extra D A) (play : Reach G (addBoard C A) E) :
    Hit G C D ∨ ∃ F, Reach G C F ∧ E = addBoard F A := by
  induction play with
  | refl => exact .inr ⟨C, .refl C, rfl⟩
  | @tail X Y _ step ih =>
    rcases ih with win | ⟨F, rF, rfl⟩
    · exact .inl win
    obtain ⟨u, v, hadj, src, fromU, toV, other⟩ := step
    have hne : u ≠ v := G.ne_of_adj hadj
    unfold addBoard at src fromU toV other
    by_cases hA : 0 < A u
    · exact .inl ⟨u, (ex u).2 hA, F, rF, by have := (ex u).1; omega⟩
    let B : Board V := fun w => Y w - A w
    have hle : ∀ w, A w ≤ Y w := fun w => by
      by_cases eu : w = u
      · subst eu; omega
      by_cases ev : w = v
      · subst ev; have : Y w = F w + A w + 1 := by simpa using toV
        omega
      rw [other w eu ev]; omega
    have hst : Step G F B :=
      ⟨u, v, hadj, by omega, by unfold B; omega, by unfold B; omega,
        fun w hu hv => by unfold B; rw [other w hu hv]; omega⟩
    exact .inr ⟨B, .tail rF hst, funext fun w => (Nat.sub_add_cancel (hle w)).symm⟩

theorem hit_count_load (w : Board V) {C A D : Board V} {r : V} {u Q : Nat}
    (extra : Extra D A) (zero : A r = 0)
    (win : Delivers G (addBoard C A) r u)
    (floor : ∀ U z, leBoard U C → (z = r ∨ 0 < D z) → Solves G U z → Q ≤ load w U) :
    u * Q ≤ load w C := by
  induction u generalizing C A with
  | zero => simp
  | succ u ih =>
    obtain ⟨L, R, s, l, rdel⟩ :=
      (delivers_split G (a := 1) (b := u)).mp (by rw [Nat.add_comm]; exact win)
    let U : Board V := fun i => min (C i) (L i)
    let F : Board V := minus L U
    have su : leBoard U C := fun i => Nat.min_le_left _ _
    have sf : leBoard F A := fun i => by
      have := s i; simp only [addBoard, F, U, minus] at *; omega
    have eL : L = addBoard U F := funext fun i => by
      simp only [addBoard, F, U, minus]; omega
    have f0 : F r = 0 := Nat.eq_zero_of_le_zero (zero ▸ sf r)
    have uq : Q ≤ load w U := by
      obtain ⟨E, p, hr⟩ := l
      rw [eL] at p
      have ff : Extra F F := fun i => ⟨Nat.le_trans (sf i) (extra i).1, fun h => h⟩
      rcases first_hit ff p with ⟨x, fx, sol⟩ | ⟨B, rB, rfl⟩
      · exact floor U x su (.inr ((extra x).2 (Nat.lt_of_lt_of_le fx (sf x)))) sol
      · exact floor U r su (.inl rfl) ⟨B, rB, by simpa [addBoard, f0] using hr⟩
    have rem : leBoard R (addBoard (minus C U) (minus A F)) := fun i => by
      have := s i; simp only [addBoard, U, F, minus] at *; omega
    have ex' : Extra D (minus A F) := fun i =>
      ⟨Nat.le_trans (Nat.sub_le _ _) (extra i).1, fun h => (extra i).2 (by unfold minus at h; omega)⟩
    have rest := ih ex' (by unfold minus; omega) (delivers_mono G rem rdel)
      (fun X z hX hz sol => floor X z (fun i => Nat.le_trans (hX i) (Nat.sub_le _ _)) hz sol)
    have splitC : load w (minus C U) + load w U = load w C := by
      rw [← load_add]
      congr 1; funext i; simp [addBoard, minus]; exact Nat.sub_add_cancel (su i)
    rw [Nat.succ_mul]; omega

theorem redirect_real (w : Board V) {C A D : Board V} {r : V} {u Q δ : Nat}
    (extra : Extra D A) (zero : A r = 0) (u_le : u ≤ mass D)
    (win : Delivers G (addBoard C A) r u)
    (floor : ∀ U z, leBoard U C → (z = r ∨ 0 < D z) → Solves G U z → Q ≤ load w U)
    (cheap : ∀ U, leBoard U C → Solves G U r → load w U < Q + δ →
      ∀ z, 0 < D z → Solves G U z)
    (budget : load w C < u * Q + (D r + 1) * δ) :
    ∃ B, leBoard B D ∧ mass B = u ∧ CoversDist G C B := by
  induction u generalizing C A D with
  | zero =>
    exact ⟨fun _ => 0, fun _ => Nat.zero_le _, mass_zero, coversDist_zero G C⟩
  | succ u ih =>
    obtain ⟨L, R, s, l, rdel⟩ :=
      (delivers_split G (a := 1) (b := u)).mp (by rw [Nat.add_comm]; exact win)
    let U : Board V := fun i => min (C i) (L i)
    let F : Board V := minus L U
    let C' : Board V := minus C U
    let A' : Board V := minus A F
    have su : leBoard U C := fun i => Nat.min_le_left _ _
    have sf : leBoard F A := fun i => by
      have := s i; simp only [addBoard, F, U, minus] at *; omega
    have eL : L = addBoard U F := funext fun i => by
      simp only [addBoard, F, U, minus]; omega
    have f0 : F r = 0 := Nat.eq_zero_of_le_zero (zero ▸ sf r)
    have a0' : A' r = 0 := by unfold A' minus; omega
    have rem : leBoard R (addBoard C' A') := fun i => by
      have := s i; simp only [addBoard, C', A', U, F, minus] at *; omega
    have rwin : Delivers G (addBoard C' A') r u := delivers_mono G rem rdel
    have splitC : load w C' + load w U = load w C := by
      rw [← load_add]
      congr 1; funext i; simp [C', addBoard, minus]; exact Nat.sub_add_cancel (su i)
    have choice : (∃ x, 0 < F x ∧ Solves G U x) ∨ Solves G U r := by
      obtain ⟨E, p, hr⟩ := l
      rw [eL] at p
      have ff : Extra F F := fun i => ⟨Nat.le_trans (sf i) (extra i).1, fun h => h⟩
      rcases first_hit ff p with ⟨x, fx, sol⟩ | ⟨B, rB, rfl⟩
      · exact .inl ⟨x, fx, sol⟩
      · exact .inr ⟨B, rB, by simpa [addBoard, f0] using hr⟩
    have stepSub (D' : Board V) (hD' : leBoard D' D) (hde : mass D' + 1 = mass D)
        (ex' : Extra D' A') (hbud : load w C' < u * Q + (D' r + 1) * δ)
        (hx : V) (hDsum : D = addBoard D' (single hx 1)) (hU : Solves G U hx) :
        ∃ B, leBoard B D ∧ mass B = u + 1 ∧ CoversDist G C B := by
      obtain ⟨B', bsub, bm, bcov⟩ := ih ex' a0' (by omega) rwin
        (fun X z hX hz sol => floor X z (fun i => Nat.le_trans (hX i) (Nat.sub_le _ _))
          (by rcases hz with rfl | p
              · exact .inl rfl
              · exact .inr (Nat.lt_of_lt_of_le p (hD' z))) sol)
        (fun X hX sol lt z hz => cheap X (fun i => Nat.le_trans (hX i) (Nat.sub_le _ _))
          sol lt z (Nat.lt_of_lt_of_le hz (hD' z)))
        hbud
      refine ⟨addBoard B' (single hx 1), ?_, by rw [mass_add, mass_single, bm], ?_⟩
      · rw [hDsum]; exact fun i => Nat.add_le_add (bsub i) (Nat.le_refl _)
      · have hCsplit : leBoard (addBoard C' U) C := fun i => by
          simp [C', addBoard, minus]; exact Nat.le_of_eq (Nat.sub_add_cancel (su i))
        exact coversDist_mono G hCsplit
          (coversDist_add G bcov ((delivers_iff_coversDist_single G).mp hU))
    rcases choice with ⟨x, fx, solx⟩ | solr
    · have xnr : x ≠ r := by rintro rfl; omega
      have dx : 1 ≤ D x := (extra x).2 (Nat.lt_of_lt_of_le fx (sf x))
      have uq : Q ≤ load w U := floor U x su (.inr dx) solx
      let D' := decAt D x
      have ex' : Extra D' A' := fun z => by
        have ez := extra z
        refine ⟨Nat.le_trans (Nat.sub_le _ _) ez.1, fun hz => ?_⟩
        have hAz : 0 < A z := by unfold A' minus at hz; omega
        have dz := ez.2 hAz
        by_cases hzx : z = x
        · subst hzx
          have := ez.1
          have hFz : 1 ≤ F z := fx
          unfold A' minus at hz; omega
        · simp [D', decAt, hzx, dz]
      exact stepSub D' (fun i => by by_cases e : i = x <;> simp [D', decAt, e] <;> omega)
        (mass_decAt dx) ex' (by simp [D', decAt, xnr.symm]; rw [Nat.succ_mul] at budget; omega)
        x (addBoard_decAt_single dx).symm solx
    · by_cases hbig : Q + δ ≤ load w U
      · by_cases hDr : 0 < D r
        · let D' := decAt D r
          have ex' : Extra D' A' := fun z => by
            have ez := extra z
            refine ⟨Nat.le_trans (Nat.sub_le _ _) ez.1, fun hz => ?_⟩
            have hzr : z ≠ r := by rintro rfl; omega
            have hAz : 0 < A z := by unfold A' minus at hz; omega
            simp [D', decAt, hzr, ez.2 hAz]
          exact stepSub D' (fun i => by by_cases e : i = r <;> simp [D', decAt, e] <;> omega)
            (mass_decAt hDr) ex'
            (by simp [D', decAt]; rw [Nat.succ_mul] at budget
                have : (D r - 1 + 1) * δ = D r * δ := by congr 1; omega
                rw [this]; rw [Nat.add_mul, Nat.one_mul] at budget; omega)
            r (addBoard_decAt_single hDr).symm solr
        · have hDr0 : D r = 0 := Nat.eq_zero_of_not_pos hDr
          have ex_same : Extra D A' := fun z =>
            ⟨Nat.le_trans (Nat.sub_le _ _) (extra z).1,
              fun p => (extra z).2 (by unfold A' minus at p; omega)⟩
          have hbound := hit_count_load w ex_same a0' rwin
            (fun X z hX hz sol => floor X z (fun i => Nat.le_trans (hX i) (Nat.sub_le _ _)) hz sol)
          rw [hDr0, Nat.zero_add, Nat.one_mul, Nat.succ_mul] at budget
          omega
      · have hlt : load w U < Q + δ := Nat.lt_of_not_ge hbig
        have uq : Q ≤ load w U := floor U r su (.inl rfl) solr
        have ex' : Extra D A' := fun z =>
          ⟨Nat.le_trans (Nat.sub_le _ _) (extra z).1,
            fun p => (extra z).2 (by unfold A' minus at p; omega)⟩
        have fl' : ∀ X z, leBoard X C' → (z = r ∨ 0 < D z) → Solves G X z → Q ≤ load w X :=
          fun X z hX hz sol => floor X z (fun i => Nat.le_trans (hX i) (Nat.sub_le _ _)) hz sol
        have ch' : ∀ X, leBoard X C' → Solves G X r → load w X < Q + δ →
            ∀ z, 0 < D z → Solves G X z :=
          fun X hX sr lt z hz => cheap X (fun i => Nat.le_trans (hX i) (Nat.sub_le _ _)) sr lt z hz
        have bud' : load w C' < u * Q + (D r + 1) * δ := by
          rw [Nat.succ_mul] at budget; omega
        obtain ⟨B, bsub, bm, bcov⟩ := ih ex' a0' (by omega) rwin fl' ch' bud'
        have remD := minus_mass bsub
        obtain ⟨z, hz⟩ := positive_site (B := minus D B) (by omega)
        have dz : 0 < D z := by unfold minus at hz; omega
        have solz : Solves G U z := cheap U su solr hlt z dz
        refine ⟨addBoard B (single z 1), ?_, by rw [mass_add, mass_single, bm], ?_⟩
        · intro i
          by_cases iz : i = z
          · subst iz; simp only [addBoard, single, ↓reduceIte]; unfold minus at hz; omega
          · simp only [addBoard, single, iz, ↓reduceIte, Nat.add_zero]; exact bsub i
        · have hCsplit : leBoard (addBoard C' U) C := fun i => by
            simp [C', addBoard, minus]; exact Nat.le_of_eq (Nat.sub_add_cancel (su i))
          exact coversDist_mono G hCsplit
            (coversDist_add G bcov ((delivers_iff_coversDist_single G).mp solz))

theorem redirect_unit {C A D : Board V} {r : V} {u Q δ : Nat}
    (extra : Extra D A) (zero : A r = 0) (u_le : u ≤ mass D)
    (win : Delivers G (addBoard C A) r u)
    (floor : ∀ U z, leBoard U C → (z = r ∨ 0 < D z) → Solves G U z → Q ≤ mass U)
    (cheap : ∀ U, leBoard U C → Solves G U r → mass U < Q + δ →
      ∀ z, 0 < D z → Solves G U z)
    (budget : mass C < u * Q + (D r + 1) * δ) :
    ∃ B, leBoard B D ∧ mass B = u ∧ CoversDist G C B := by
  have hunit : ∀ X : Board V, load (fun _ => 1) X = mass X := fun X => by
    simp [load, mass]
  exact redirect_real (fun _ => 1) extra zero u_le win
    (fun U z hU hz sol => by rw [hunit]; exact floor U z hU hz sol)
    (fun U hU sol lt => cheap U hU sol (by rwa [hunit] at lt))
    (by rwa [hunit])

end Remainder

end Metric

end PaperL2
