import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PaperS

open scoped BigOperators

section Configurations

variable {V : Type*}

abbrev Config (V : Type*) := V → ℕ

def zeroCfg : Config V := fun _ => 0

def singleCfg [DecidableEq V] (u : V) (k : ℕ) : Config V :=
  fun v => if v = u then k else 0

def addCfg (C D : Config V) : Config V := fun v => C v + D v

def subCfg (C D : Config V) : Config V := fun v => C v - D v

def floorHalf (C : Config V) : Config V := fun v => C v / 2

def ceilHalf (C : Config V) : Config V := fun v => (C v + 1) / 2

def oddPart (C : Config V) : Config V := fun v => C v % 2

def oddize (C : Config V) : Config V :=
  fun v => if C v = 0 then 0 else if C v % 2 = 0 then C v - 1 else C v

def leCfg (C D : Config V) : Prop := ∀ v, C v ≤ D v

lemma leCfg_refl (C : Config V) : leCfg C C := fun _ => le_rfl

lemma leCfg_trans {C D E : Config V} (h1 : leCfg C D) (h2 : leCfg D E) : leCfg C E :=
  fun v => le_trans (h1 v) (h2 v)

lemma oddize_le (C : Config V) : leCfg (oddize C) C := by
  intro v; dsimp [oddize]; split_ifs <;> omega

lemma ceilHalf_oddize (C : Config V) : ceilHalf (oddize C) = ceilHalf C := by
  funext v; dsimp [ceilHalf, oddize]; split_ifs <;> omega

lemma oddize_odd_or_zero (C : Config V) (v : V) :
    oddize C v = 0 ∨ oddize C v % 2 = 1 := by
  dsimp [oddize]; split_ifs <;> omega

variable [Fintype V]

def mass (C : Config V) : ℕ := ∑ v : V, C v

def floorHalfMass (C : Config V) : ℕ := ∑ v : V, C v / 2

def ceilHalfMass (C : Config V) : ℕ := ∑ v : V, (C v + 1) / 2

def oddCount (C : Config V) : ℕ := ∑ v : V, C v % 2

def supportCount (C : Config V) : ℕ := ∑ v : V, if 0 < C v then 1 else 0

def supportScore (C : Config V) : ℕ := mass C + supportCount C

def oddScore (C : Config V) : ℕ := mass C + oddCount C

lemma mass_zeroCfg : mass (zeroCfg (V := V)) = 0 := by
  simp [mass, zeroCfg]

lemma mass_singleCfg [DecidableEq V] (u : V) (k : ℕ) : mass (singleCfg u k) = k := by
  simp [mass, singleCfg]

lemma mass_addCfg (C D : Config V) : mass (addCfg C D) = mass C + mass D := by
  simp [mass, addCfg, Finset.sum_add_distrib]

lemma mass_mono {C D : Config V} (h : leCfg C D) : mass C ≤ mass D :=
  Finset.sum_le_sum fun v _ => h v

lemma mass_subCfg_of_le {C D : Config V} (h : leCfg D C) :
    mass (subCfg C D) + mass D = mass C := by
  simp only [mass, subCfg, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (h v)

lemma addCfg_subCfg_of_le {C D : Config V} (h : leCfg D C) :
    addCfg (subCfg C D) D = C := by
  funext v; exact Nat.sub_add_cancel (h v)

lemma two_mul_floorHalf_add_odd (C : Config V) :
    2 * floorHalfMass C + oddCount C = mass C := by
  simp only [floorHalfMass, oddCount, mass, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by omega

lemma two_mul_ceilHalfMass_eq (C : Config V) :
    2 * ceilHalfMass C = mass C + oddCount C := by
  simp only [ceilHalfMass, mass, oddCount, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by omega

lemma oddScore_eq_two_mul_ceilHalf (C : Config V) :
    oddScore C = 2 * ceilHalfMass C := by
  exact (two_mul_ceilHalfMass_eq C).symm

lemma oddCount_le_supportCount (C : Config V) :
    oddCount C ≤ supportCount C := by
  apply Finset.sum_le_sum; intro v _; split_ifs <;> omega

lemma oddScore_le_supportScore (C : Config V) :
    oddScore C ≤ supportScore C := by
  dsimp [oddScore, supportScore]
  have := oddCount_le_supportCount C
  omega

lemma oddCount_le_card (C : Config V) : oddCount C ≤ Fintype.card V := by
  calc oddCount C = ∑ v : V, C v % 2 := rfl
    _ ≤ ∑ _v : V, 1 := Finset.sum_le_sum fun v _ => by omega
    _ = Fintype.card V := by simp

lemma supportCount_le_card (C : Config V) : supportCount C ≤ Fintype.card V := by
  calc supportCount C = ∑ v : V, if 0 < C v then 1 else 0 := rfl
    _ ≤ ∑ _v : V, 1 := Finset.sum_le_sum fun v _ => by split_ifs <;> omega
    _ = Fintype.card V := by simp

lemma ceilHalfMass_le_mass (C : Config V) : ceilHalfMass C ≤ mass C :=
  Finset.sum_le_sum fun v _ => by omega

lemma mass_le_two_mul_ceilHalfMass (C : Config V) : mass C ≤ 2 * ceilHalfMass C := by
  have := two_mul_ceilHalfMass_eq C; omega

lemma ceilHalfMass_mono {C D : Config V} (h : leCfg C D) :
    ceilHalfMass C ≤ ceilHalfMass D :=
  Finset.sum_le_sum fun v _ => by have := h v; omega

lemma ceilHalfMass_add_le (C D : Config V) :
    ceilHalfMass (addCfg C D) ≤ ceilHalfMass C + ceilHalfMass D := by
  simp only [ceilHalfMass, addCfg, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ => by omega

lemma floorHalfMass_add_ge (C D : Config V) :
    floorHalfMass C + floorHalfMass D ≤ floorHalfMass (addCfg C D) := by
  simp only [floorHalfMass, addCfg, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ => by omega

lemma ceilHalfMass_oddize (C : Config V) : ceilHalfMass (oddize C) = ceilHalfMass C := by
  refine Finset.sum_congr rfl fun v _ => ?_
  have := congrFun (ceilHalf_oddize C) v
  simpa [ceilHalf] using this

lemma oddCount_sub_even {C E : Config V} (hE : leCfg E C) (heven : ∀ v, E v % 2 = 0) :
    oddCount (subCfg C E) = oddCount C := by
  refine Finset.sum_congr rfl fun v _ => ?_
  have := hE v; have := heven v; dsimp [subCfg]; omega

lemma supportCount_sub_le_of_keep_supp {C E : Config V} :
    supportCount (subCfg C E) ≤ supportCount C := by
  refine Finset.sum_le_sum fun v _ => ?_
  dsimp [subCfg]
  by_cases h1 : 0 < C v - E v
  · have h2 : 0 < C v := by omega
    simp [h1, h2]
  · simp [h1]

lemma supportCount_add_le (C D : Config V) :
    supportCount (addCfg C D) ≤ supportCount C + supportCount D := by
  simp only [supportCount, addCfg, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases h1 : 0 < C v <;> by_cases h2 : 0 < D v <;> simp [h1, h2] <;> omega

lemma mass_eq_floor_add_ceil (C : Config V) :
    mass C = floorHalfMass C + ceilHalfMass C := by
  simp only [mass, floorHalfMass, ceilHalfMass, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by omega

lemma ceilHalfMass_eq_floor_add_odd (C : Config V) :
    ceilHalfMass C = floorHalfMass C + oddCount C := by
  simp only [ceilHalfMass, floorHalfMass, oddCount, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by omega

lemma mass_odd_eq_two_ceil_sub_odd {C : Config V} (hodd : ∀ v, C v = 0 ∨ C v % 2 = 1) :
    oddCount C = supportCount C ∧ mass C + supportCount C = 2 * ceilHalfMass C := by
  have h1 : oddCount C = supportCount C := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rcases hodd v with h | h <;> simp [h] <;> omega
  refine ⟨h1, ?_⟩
  have h2 := two_mul_ceilHalfMass_eq C
  omega

lemma exists_even_sub_of_le (C : Config V) (k : ℕ) (hk : k ≤ floorHalfMass C) :
    ∃ E : Config V, leCfg E C ∧ (∀ v, E v % 2 = 0) ∧ mass E = 2 * k := by
  classical
  have hbound : ∀ (s : Finset V) (m : ℕ), m ≤ ∑ v ∈ s, C v / 2 →
      ∃ e : V → ℕ, (∀ v, v ∉ s → e v = 0) ∧ (∀ v, e v ≤ C v / 2) ∧ (∑ v ∈ s, e v) = m := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro m hm
      have : m = 0 := by simpa using hm
      subst this
      exact ⟨fun _ => 0, by simp, by simp, by simp⟩
    | @insert a s ha ih =>
      intro m hm
      rw [Finset.sum_insert ha] at hm
      let take := min m (C a / 2)
      have hrem : m - take ≤ ∑ v ∈ s, C v / 2 := by omega
      obtain ⟨e', h0, hle, hsum⟩ := ih (m - take) hrem
      refine ⟨fun v => if v = a then take else e' v, ?_, ?_, ?_⟩
      · intro v hv
        have hva : v ≠ a := fun h => hv (by simp [h])
        have hvs : v ∉ s := fun h => hv (by simp [h])
        simp [hva, h0 v hvs]
      · intro v
        by_cases hva : v = a
        · subst hva; simp [take]
        · simp [hva, hle v]
      · rw [Finset.sum_insert ha]
        have hcong : ∑ v ∈ s, (if v = a then take else e' v) = ∑ v ∈ s, e' v :=
          Finset.sum_congr rfl fun v hv => if_neg (fun h => by subst h; exact ha hv)
        rw [if_pos rfl, hcong, hsum]
        omega
  obtain ⟨e, _, hle, hsum⟩ := hbound Finset.univ k hk
  refine ⟨fun v => 2 * e v, ?_, ?_, ?_⟩
  · intro v; dsimp only; have := hle v; omega
  · intro v; dsimp only; omega
  · simp [mass, ← Finset.mul_sum, hsum]

lemma exists_keep_supp_sub (C : Config V) (k : ℕ) (hk : k ≤ mass C - supportCount C) :
    ∃ E : Config V, leCfg E C ∧ supportCount (subCfg C E) = supportCount C ∧ mass E = k := by
  classical
  have hcap : mass C - supportCount C = ∑ v : V, (C v - 1) := by
    have hsum : mass C = (∑ v : V, (C v - 1)) + supportCount C := by
      simp only [mass, supportCount, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
    omega
  rw [hcap] at hk
  have hbound : ∀ (s : Finset V) (m : ℕ), m ≤ ∑ v ∈ s, (C v - 1) →
      ∃ e : V → ℕ, (∀ v, v ∉ s → e v = 0) ∧ (∀ v, e v ≤ C v - 1) ∧ (∑ v ∈ s, e v) = m := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro m hm
      have : m = 0 := by simpa using hm
      subst this
      exact ⟨fun _ => 0, by simp, by simp, by simp⟩
    | @insert a s ha ih =>
      intro m hm
      rw [Finset.sum_insert ha] at hm
      let take := min m (C a - 1)
      have hrem : m - take ≤ ∑ v ∈ s, (C v - 1) := by omega
      obtain ⟨e', h0, hle, hsum⟩ := ih (m - take) hrem
      refine ⟨fun v => if v = a then take else e' v, ?_, ?_, ?_⟩
      · intro v hv
        have hva : v ≠ a := fun h => hv (by simp [h])
        have hvs : v ∉ s := fun h => hv (by simp [h])
        simp [hva, h0 v hvs]
      · intro v
        by_cases hva : v = a
        · subst hva; simp [take]
        · simp [hva, hle v]
      · rw [Finset.sum_insert ha]
        have hcong : ∑ v ∈ s, (if v = a then take else e' v) = ∑ v ∈ s, e' v :=
          Finset.sum_congr rfl fun v hv => if_neg (fun h => by subst h; exact ha hv)
        rw [if_pos rfl, hcong, hsum]
        omega
  obtain ⟨e, _, hle, hsum⟩ := hbound Finset.univ k hk
  refine ⟨e, fun v => by have := hle v; omega, ?_, hsum⟩
  refine Finset.sum_congr rfl fun v _ => ?_
  have := hle v; dsimp [subCfg]
  by_cases hpos : 0 < C v
  · have : 0 < C v - e v := by omega
    simp [hpos, this]
  · have h0 : C v = 0 := by omega
    simp [h0]

end Configurations

section Pebbling

variable {V : Type*} [Fintype V] [DecidableEq V]

def fire (u v : V) (C : Config V) : Config V :=
  fun w => if w = u then C w - 2 else if w = v then C w + 1 else C w

inductive Step (G : SimpleGraph V) : Config V → Config V → Prop
  | move {u v : V} (hadj : G.Adj u v) {C : Config V} (h2 : 2 ≤ C u) :
      Step G C (fire u v C)

inductive Moves (G : SimpleGraph V) : Config V → Config V → Prop
  | refl (C : Config V) : Moves G C C
  | step {C D E : Config V} : Step G C D → Moves G D E → Moves G C E

lemma moves_trans {G : SimpleGraph V} {C D E : Config V}
    (h1 : Moves G C D) (h2 : Moves G D E) : Moves G C E := by
  induction h1 with
  | refl _ => exact h2
  | step s _ ih => exact Moves.step s (ih h2)

lemma step_mono_graph {G G' : SimpleGraph V} (hle : G ≤ G') {C D : Config V}
    (hs : Step G C D) : Step G' C D := by
  cases hs with
  | move hadj h2 => exact Step.move (hle hadj) h2

lemma moves_mono_graph {G G' : SimpleGraph V} (hle : G ≤ G') {C D : Config V}
    (hm : Moves G C D) : Moves G' C D := by
  induction hm with
  | refl C => exact Moves.refl C
  | step s _ ih => exact Moves.step (step_mono_graph hle s) ih

lemma fire_add_right {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v)
    (C D : Config V) (h2 : 2 ≤ C u) :
    fire u v (addCfg C D) = addCfg (fire u v C) D := by
  have hne : u ≠ v := hadj.ne
  funext w
  dsimp [fire, addCfg]
  by_cases hwu : w = u
  · subst hwu; simp; omega
  · by_cases hwv : w = v
    · subst hwv; simp [hne.symm]; omega
    · simp [hwu, hwv]

lemma step_add_right {G : SimpleGraph V} {C C' D : Config V}
    (hs : Step G C C') : Step G (addCfg C D) (addCfg C' D) := by
  cases hs with
  | @move u v hadj C h2 =>
    rw [← fire_add_right hadj C D h2]
    exact Step.move hadj (by dsimp [addCfg]; omega)

lemma moves_add_right {G : SimpleGraph V} {C C' D : Config V}
    (hm : Moves G C C') : Moves G (addCfg C D) (addCfg C' D) := by
  induction hm with
  | refl C => exact Moves.refl _
  | step s _ ih => exact Moves.step (step_add_right s) ih

lemma moves_add_left {G : SimpleGraph V} {C D D' : Config V}
    (hm : Moves G D D') : Moves G (addCfg C D) (addCfg C D') := by
  have hcomm : ∀ X Y : Config V, addCfg X Y = addCfg Y X := fun X Y => by
    funext w; dsimp [addCfg]; omega
  rw [hcomm C D, hcomm C D']
  exact moves_add_right hm

lemma moves_add_both {G : SimpleGraph V} {C C' D D' : Config V}
    (h1 : Moves G C C') (h2 : Moves G D D') :
    Moves G (addCfg C D) (addCfg C' D') :=
  moves_trans (moves_add_right h1) (moves_add_left h2)

lemma step_mass_drop {G : SimpleGraph V} {C D : Config V} (hs : Step G C D) :
    mass D + 1 = mass C := by
  cases hs with
  | @move u v hadj C h2 =>
    have hne : u ≠ v := hadj.ne
    have hsum : ∑ w : V, (fire u v C w + if w = u then 2 else 0) =
        ∑ w : V, (C w + if w = v then 1 else 0) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      dsimp [fire]
      by_cases hwu : w = u
      · subst hwu; simp [hne]; omega
      · by_cases hwv : w = v
        · subst hwv; simp [hne.symm]
        · simp [hwu, hwv]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    dsimp [mass]
    omega

lemma moves_mass_le {G : SimpleGraph V} {C D : Config V} (hm : Moves G C D) :
    mass D ≤ mass C := by
  induction hm with
  | refl _ => exact le_rfl
  | step s _ ih =>
    have := step_mass_drop s
    omega

lemma step_floorHalfMass_le {G : SimpleGraph V} {C D : Config V} (hs : Step G C D) :
    floorHalfMass D ≤ floorHalfMass C := by
  cases hs with
  | @move u v hadj C h2 =>
    have hne : u ≠ v := hadj.ne
    have hsum : ∑ w : V, (fire u v C w / 2 + if w = u then 1 else 0) ≤
        ∑ w : V, (C w / 2 + if w = v then 1 else 0) := by
      refine Finset.sum_le_sum fun w _ => ?_
      dsimp [fire]
      by_cases hwu : w = u
      · subst hwu; simp; omega
      · by_cases hwv : w = v
        · subst hwv; simp [hne.symm]; omega
        · simp [hwu, hwv]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    dsimp [floorHalfMass]
    omega

lemma moves_floorHalfMass_le {G : SimpleGraph V} {C D : Config V} (hm : Moves G C D) :
    floorHalfMass D ≤ floorHalfMass C := by
  induction hm with
  | refl _ => exact le_rfl
  | step s _ ih => exact le_trans ih (step_floorHalfMass_le s)

lemma step_floorHalfMass_zero_loss_iff {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) {C : Config V} (h2 : 2 ≤ C u) :
    floorHalfMass (fire u v C) = floorHalfMass C ↔ C v % 2 = 1 := by
  have hne : u ≠ v := hadj.ne
  have hdiff : ∀ w : V, (fire u v C w / 2 + if w = u then 1 else 0) =
      (C w / 2 + if w = v then C v % 2 else 0) := by
    intro w; dsimp [fire]
    by_cases hwu : w = u
    · subst hwu; simp [hne]; omega
    · by_cases hwv : w = v
      · subst hwv; simp [hne.symm]; omega
      · simp [hwu, hwv]
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset V) = Finset.univ) (fun w _ => hdiff w)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  dsimp [floorHalfMass]
  omega

def Delivers (G : SimpleGraph V) (r : V) (t : ℕ) (C : Config V) : Prop :=
  ∃ C', Moves G C C' ∧ t ≤ C' r

lemma delivers_zero (G : SimpleGraph V) (r : V) (C : Config V) : Delivers G r 0 C :=
  ⟨C, Moves.refl C, Nat.zero_le _⟩

lemma delivers_of_self {G : SimpleGraph V} {r : V} {t : ℕ} {C : Config V}
    (h : t ≤ C r) : Delivers G r t C :=
  ⟨C, Moves.refl C, h⟩

lemma delivers_mono_target {G : SimpleGraph V} {r : V} {t1 t2 : ℕ} {C : Config V}
    (ht : t1 ≤ t2) (hd : Delivers G r t2 C) : Delivers G r t1 C := by
  obtain ⟨C', hm, hr⟩ := hd
  exact ⟨C', hm, le_trans ht hr⟩

lemma delivers_mono_cfg {G : SimpleGraph V} {r : V} {t : ℕ} {C D : Config V}
    (hle : leCfg C D) (hd : Delivers G r t C) : Delivers G r t D := by
  obtain ⟨C', hm, hr⟩ := hd
  have hEq : D = addCfg C (subCfg D C) := by
    funext v; dsimp [addCfg, subCfg]; have := hle v; omega
  rw [hEq]
  exact ⟨addCfg C' (subCfg D C), moves_add_right hm, by dsimp [addCfg]; omega⟩

lemma delivers_mono_graph {G G' : SimpleGraph V} (hle : G ≤ G') {r : V} {t : ℕ} {C : Config V}
    (hd : Delivers G r t C) : Delivers G' r t C := by
  obtain ⟨C', hm, hr⟩ := hd
  exact ⟨C', moves_mono_graph hle hm, hr⟩

lemma delivers_add {G : SimpleGraph V} {r : V} {t1 t2 : ℕ} {C D : Config V}
    (h1 : Delivers G r t1 C) (h2 : Delivers G r t2 D) :
    Delivers G r (t1 + t2) (addCfg C D) := by
  obtain ⟨C', hm1, hr1⟩ := h1
  obtain ⟨D', hm2, hr2⟩ := h2
  exact ⟨addCfg C' D', moves_add_both hm1 hm2, by dsimp [addCfg]; omega⟩

lemma delivers_of_sub {G : SimpleGraph V} {r : V} {t1 t2 : ℕ} {C E : Config V}
    (hE : leCfg E C) (h1 : Delivers G r t1 E) (h2 : Delivers G r t2 (subCfg C E)) :
    Delivers G r (t1 + t2) C := by
  have h := delivers_add h2 h1
  rw [addCfg_subCfg_of_le hE] at h
  simpa [Nat.add_comm] using h

lemma delivers_of_move {G : SimpleGraph V} {r : V} {t : ℕ} {C D : Config V}
    (hm : Moves G C D) (hd : Delivers G r t D) : Delivers G r t C := by
  obtain ⟨E, hm2, hr⟩ := hd
  exact ⟨E, moves_trans hm hm2, hr⟩

lemma delivers_one_step {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v)
    {C : Config V} (h2 : 2 ≤ C u) : Delivers G v 1 C :=
  ⟨fire u v C, Moves.step (Step.move hadj h2) (Moves.refl _), by
    dsimp [fire]; simp [hadj.ne.symm]⟩

lemma not_delivers_all_ones_off_root (G : SimpleGraph V) (r : V) :
    ¬ Delivers G r 1 (fun v => if v = r then 0 else 1) := by
  rintro ⟨C', hm, hr⟩
  cases hm with
  | refl => simp at hr
  | step hs _ =>
    cases hs with
    | @move u v _ _ h2 =>
      by_cases h : u = r <;> simp [h] at h2

def SolvesPrice (G : SimpleGraph V) (r : V) (p : ℕ) : Prop :=
  ∀ C : Config V, p ≤ mass C → Delivers G r 1 C

def IsRootedPrice (G : SimpleGraph V) (r : V) (p : ℕ) : Prop :=
  SolvesPrice G r p ∧ (∃ C : Config V, mass C + 1 = p ∧ ¬ Delivers G r 1 C)

def IsClass0 (G : SimpleGraph V) : Prop :=
  ∀ r : V, IsRootedPrice G r (Fintype.card V)

lemma card_le_of_solvesPrice {G : SimpleGraph V} {r : V} {p : ℕ}
    (hp : SolvesPrice G r p) : Fintype.card V ≤ p := by
  by_contra hlt
  have hle : p ≤ mass (fun v => if v = r then 0 else 1) := by
    have hm : mass (fun v => if v = r then 0 else 1) + 1 = Fintype.card V := by
      have h : ∑ v : V, ((if v = r then 0 else 1) + (if v = r then 1 else 0)) = ∑ _v : V, 1 :=
        Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
      exact h
    omega
  exact not_delivers_all_ones_off_root G r (hp _ hle)

lemma solvesPrice_mono_graph {G G' : SimpleGraph V} (hle : G ≤ G') {r : V} {p : ℕ}
    (hp : SolvesPrice G r p) : SolvesPrice G' r p :=
  fun C hC => delivers_mono_graph hle (hp C hC)

def HasStdTPP (G : SimpleGraph V) (r : V) (p t : ℕ) : Prop :=
  ∀ C : Config V, t * p + 1 ≤ supportScore C → Delivers G r t C

def HasOddTPP (G : SimpleGraph V) (r : V) (p t : ℕ) : Prop :=
  ∀ C : Config V, t * p + 1 ≤ oddScore C → Delivers G r t C

def HasStd2PP (G : SimpleGraph V) (r : V) (p : ℕ) : Prop := HasStdTPP G r p 2

def HasOdd2PP (G : SimpleGraph V) (r : V) (p : ℕ) : Prop := HasOddTPP G r p 2

def StrongOdd2PP (G : SimpleGraph V) (r : V) (p : ℕ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → HasOddTPP G r p (s + 1)

def StrongStd2PP (G : SimpleGraph V) (r : V) (p : ℕ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → HasStdTPP G r p (s + 1)

lemma stdTPP_implies_oddTPP {G : SimpleGraph V} {r : V} {p t : ℕ}
    (h : HasStdTPP G r p t) : HasOddTPP G r p t :=
  fun C hC => h C (le_trans hC (oddScore_le_supportScore C))

lemma std2PP_implies_odd2PP {G : SimpleGraph V} {r : V} {p : ℕ}
    (h : HasStd2PP G r p) : HasOdd2PP G r p :=
  stdTPP_implies_oddTPP h

lemma strongStd2PP_implies_strongOdd2PP {G : SimpleGraph V} {r : V} {p : ℕ}
    (h : StrongStd2PP G r p) : StrongOdd2PP G r p :=
  fun s hs => stdTPP_implies_oddTPP (h s hs)

lemma strongOdd2PP_ceil_bound {G : SimpleGraph V} {r : V} {p : ℕ}
    (h : StrongOdd2PP G r p) {s : ℕ} (hs : 1 ≤ s) {C : Config V}
    (hlose : ¬ Delivers G r (s + 1) C) :
    2 * ceilHalfMass C ≤ (s + 1) * p := by
  by_contra hlt
  push_neg at hlt
  have hsc : (s + 1) * p + 1 ≤ oddScore C := by
    rw [oddScore_eq_two_mul_ceilHalf]; omega
  exact hlose (h s hs C hsc)

lemma odd_peeling_step {G : SimpleGraph V} {r : V} {p t : ℕ}
    (hcard : Fintype.card V ≤ p) (ht : 4 ≤ t)
    (h2 : ∀ C : Config V, 2 * p ≤ mass C → Delivers G r 2 C)
    (hprev : HasOddTPP G r p (t - 2)) :
    HasOddTPP G r p t := by
  intro C hC
  have hodd_le : oddCount C ≤ p := le_trans (oddCount_le_card C) hcard
  have hmass_eq := two_mul_floorHalf_add_odd C
  have hsc : oddScore C = mass C + oddCount C := rfl
  have hfloor : p ≤ floorHalfMass C := by
    have : t * p ≥ 4 * p := Nat.mul_le_mul_right p ht
    omega
  obtain ⟨E, hEle, hEeven, hEmass⟩ := exists_even_sub_of_le C p hfloor
  have hEdel : Delivers G r 2 E := h2 E (by omega)
  have hrem_odd : oddCount (subCfg C E) = oddCount C := oddCount_sub_even hEle hEeven
  have hrem_mass : mass (subCfg C E) + 2 * p = mass C := by
    rw [← hEmass]; exact mass_subCfg_of_le hEle
  have hrem_sc : (t - 2) * p + 1 ≤ oddScore (subCfg C E) := by
    dsimp [oddScore] at hC ⊢
    rw [hrem_odd]
    have ht_eq : (t - 2) * p + 2 * p = t * p := by
      have : t - 2 + 2 = t := by omega
      calc (t - 2) * p + 2 * p = (t - 2 + 2) * p := (Nat.add_mul _ _ _).symm
        _ = t * p := by rw [this]
    omega
  have hRdel : Delivers G r (t - 2) (subCfg C E) := hprev (subCfg C E) hrem_sc
  have htot := delivers_of_sub hEle hEdel hRdel
  exact delivers_mono_target (by omega) htot

lemma std_peeling_step {G : SimpleGraph V} {r : V} {p t : ℕ}
    (hcard : Fintype.card V ≤ p) (ht : 4 ≤ t)
    (h2 : ∀ C : Config V, 2 * p ≤ mass C → Delivers G r 2 C)
    (hprev : HasStdTPP G r p (t - 2)) :
    HasStdTPP G r p t := by
  intro C hC
  have hsupp_le : supportCount C ≤ p := le_trans (supportCount_le_card C) hcard
  have hsc : supportScore C = mass C + supportCount C := rfl
  have havail : 2 * p ≤ mass C - supportCount C := by
    have : t * p ≥ 4 * p := Nat.mul_le_mul_right p ht
    omega
  obtain ⟨E, hEle, hsupp_eq, hEmass⟩ := exists_keep_supp_sub C (2 * p) havail
  have hEdel : Delivers G r 2 E := h2 E (by omega)
  have hrem_mass : mass (subCfg C E) + 2 * p = mass C := by
    rw [← hEmass]; exact mass_subCfg_of_le hEle
  have hrem_sc : (t - 2) * p + 1 ≤ supportScore (subCfg C E) := by
    dsimp [supportScore] at hC ⊢
    rw [hsupp_eq]
    have ht_eq : (t - 2) * p + 2 * p = t * p := by
      have : t - 2 + 2 = t := by omega
      calc (t - 2) * p + 2 * p = (t - 2 + 2) * p := (Nat.add_mul _ _ _).symm
        _ = t * p := by rw [this]
    omega
  have hRdel : Delivers G r (t - 2) (subCfg C E) := hprev (subCfg C E) hrem_sc
  have htot := delivers_of_sub hEle hEdel hRdel
  exact delivers_mono_target (by omega) htot

lemma odd_34_implies_all_ge_3 {G : SimpleGraph V} {r : V} {p : ℕ}
    (hcard : Fintype.card V ≤ p)
    (h2 : ∀ C : Config V, 2 * p ≤ mass C → Delivers G r 2 C)
    (h3 : HasOddTPP G r p 3) (h4 : HasOddTPP G r p 4) :
    ∀ t : ℕ, 3 ≤ t → HasOddTPP G r p t := by
  intro t ht
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases h3' : t = 3
    · subst h3'; exact h3
    · by_cases h4' : t = 4
      · subst h4'; exact h4
      · have hge5 : 5 ≤ t := by omega
        exact odd_peeling_step hcard (by omega) h2 (ih (t - 2) (by omega) (by omega))

lemma odd_2pp_implies_all_even {G : SimpleGraph V} {r : V} {p : ℕ}
    (hcard : Fintype.card V ≤ p)
    (h2 : ∀ C : Config V, 2 * p ≤ mass C → Delivers G r 2 C)
    (h2pp : HasOdd2PP G r p) :
    ∀ j : ℕ, 1 ≤ j → HasOddTPP G r p (2 * j) := by
  intro j hj
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; dsimp [HasOddTPP]; exact h2pp
    · have hk1 : 1 ≤ k := by omega
      have := odd_peeling_step hcard (t := 2 * (k + 1)) (by omega) h2 (by
        have hprev := ih hk1
        have heq : 2 * (k + 1) - 2 = 2 * k := by omega
        rwa [heq])
      exact this

lemma strongOdd2PP_of_odd2PP_and_odd3PP {G : SimpleGraph V} {r : V} {p : ℕ}
    (hcard : Fintype.card V ≤ p)
    (h2 : ∀ C : Config V, 2 * p ≤ mass C → Delivers G r 2 C)
    (h2pp : HasOdd2PP G r p) (h3pp : HasOddTPP G r p 3) :
    StrongOdd2PP G r p := by
  intro s hs
  by_cases h1 : s = 1
  · subst h1; exact h2pp
  · have hge3 : 3 ≤ s + 1 := by omega
    have h4pp : HasOddTPP G r p 4 := odd_peeling_step hcard (t := 4) (by omega) h2 h2pp
    exact odd_34_implies_all_ge_3 hcard h2 h3pp h4pp (s + 1) hge3

end Pebbling

section CartProd

variable {V W : Type*}

def cartProd (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q := (p.2 = q.2 ∧ G.Adj p.1 q.1) ∨ (p.1 = q.1 ∧ H.Adj p.2 q.2)
  symm := ⟨by
    rintro ⟨u1, v1⟩ ⟨u2, v2⟩ (⟨heq, ha⟩ | ⟨heq, ha⟩)
    · exact Or.inl ⟨heq.symm, ha.symm⟩
    · exact Or.inr ⟨heq.symm, ha.symm⟩⟩
  loopless := ⟨by
    rintro ⟨u, v⟩ (⟨_, ha⟩ | ⟨_, ha⟩) <;> exact ha.ne rfl⟩

def K2 : SimpleGraph (Fin 2) := ⊤

lemma cartProd_mono {G G' : SimpleGraph V} {H H' : SimpleGraph W}
    (hG : G ≤ G') (hH : H ≤ H') : cartProd G H ≤ cartProd G' H' := by
  rintro p q (⟨h, ha⟩ | ⟨h, ha⟩)
  · exact Or.inl ⟨h, hG ha⟩
  · exact Or.inr ⟨h, hH ha⟩

def slice0 (C : Config (V × Fin 2)) : Config V := fun u => C (u, 0)

def slice1 (C : Config (V × Fin 2)) : Config V := fun u => C (u, 1)

def pairCfg (A B : Config V) : Config (V × Fin 2) :=
  fun p => if p.2 = 0 then A p.1 else B p.1

@[simp] lemma slice0_pairCfg (A B : Config V) : slice0 (pairCfg A B) = A := by
  funext u; simp [slice0, pairCfg]

@[simp] lemma slice1_pairCfg (A B : Config V) : slice1 (pairCfg A B) = B := by
  funext u; simp [slice1, pairCfg]

lemma pairCfg_slices (C : Config (V × Fin 2)) : pairCfg (slice0 C) (slice1 C) = C := by
  funext ⟨u, i⟩; fin_cases i <;> simp [pairCfg, slice0, slice1]

lemma pairCfg_add (A1 A2 B1 B2 : Config V) :
    pairCfg (addCfg A1 A2) (addCfg B1 B2) = addCfg (pairCfg A1 B1) (pairCfg A2 B2) := by
  funext ⟨u, i⟩; fin_cases i <;> simp [pairCfg, addCfg]

lemma pairCfg_le {A1 A2 B1 B2 : Config V} (hA : leCfg A1 A2) (hB : leCfg B1 B2) :
    leCfg (pairCfg A1 B1) (pairCfg A2 B2) := by
  rintro ⟨u, i⟩; fin_cases i <;> simp [pairCfg, hA u, hB u]

variable [Fintype V] [Fintype W]

lemma sum_fin2 (f : Fin 2 → ℕ) : ∑ i : Fin 2, f i = f 0 + f 1 := by
  have h : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide)]

lemma mass_pairCfg (A B : Config V) : mass (pairCfg A B) = mass A + mass B := by
  simp only [mass, pairCfg, Fintype.sum_prod_type]
  have hstep : ∀ u : V, ∑ i : Fin 2, (if i = 0 then A u else B u) = A u + B u := by
    intro u; rw [sum_fin2]; simp
  simp only [hstep, Finset.sum_add_distrib]

lemma ceilHalfMass_pairCfg (A B : Config V) :
    ceilHalfMass (pairCfg A B) = ceilHalfMass A + ceilHalfMass B := by
  simp only [ceilHalfMass, pairCfg, Fintype.sum_prod_type]
  have hstep : ∀ u : V, ∑ i : Fin 2, (((if i = 0 then A u else B u) + 1) / 2) =
      (A u + 1) / 2 + (B u + 1) / 2 := by
    intro u; rw [sum_fin2]; simp
  simp only [hstep, Finset.sum_add_distrib]

lemma oddCount_pairCfg (A B : Config V) :
    oddCount (pairCfg A B) = oddCount A + oddCount B := by
  simp only [oddCount, pairCfg, Fintype.sum_prod_type]
  have hstep : ∀ u : V, ∑ i : Fin 2, ((if i = 0 then A u else B u) % 2) =
      A u % 2 + B u % 2 := by
    intro u; rw [sum_fin2]; simp
  simp only [hstep, Finset.sum_add_distrib]

lemma oddScore_pairCfg (A B : Config V) :
    oddScore (pairCfg A B) = oddScore A + oddScore B := by
  dsimp [oddScore]; rw [mass_pairCfg, oddCount_pairCfg]; omega

variable [DecidableEq V] [DecidableEq W]

def embedRowCfg (w : W) (A : Config V) : Config (V × W) :=
  fun p => if p.2 = w then A p.1 else 0

lemma embedRowCfg_add (w : W) (A B : Config V) :
    embedRowCfg w (addCfg A B) = addCfg (embedRowCfg w A) (embedRowCfg w B) := by
  funext ⟨u, y⟩; dsimp [embedRowCfg, addCfg]; split_ifs <;> omega

lemma mass_embedRowCfg (w : W) (A : Config V) :
    mass (embedRowCfg w A) = mass A := by
  simp only [mass, embedRowCfg, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp

lemma moves_embedRow (G : SimpleGraph V) (H : SimpleGraph W) (w : W)
    {A A' : Config V} (hm : Moves G A A') :
    Moves (cartProd G H) (embedRowCfg w A) (embedRowCfg w A') := by
  induction hm with
  | refl _ => exact Moves.refl _
  | @step C D E hs _ ih =>
    cases hs with
    | @move u v hadj C h2 =>
      have hadj' : (cartProd G H).Adj (u, w) (v, w) := Or.inl ⟨rfl, hadj⟩
      have hfire : fire (u, w) (v, w) (embedRowCfg w C) = embedRowCfg w (fire u v C) := by
        funext ⟨x, y⟩
        dsimp [fire, embedRowCfg]
        by_cases hy : y = w
        · subst hy
          by_cases hxu : x = u
          · subst hxu; simp [hadj.ne]
          · by_cases hxv : x = v
            · subst hxv; simp [hadj.ne.symm]
            · simp [hxu, hxv]
        · have h1 : (x, y) ≠ (u, w) := fun h => hy (congrArg Prod.snd h)
          have h2' : (x, y) ≠ (v, w) := fun h => hy (congrArg Prod.snd h)
          simp [hy, h1, h2']
      have hst : Step (cartProd G H) (embedRowCfg w C) (embedRowCfg w (fire u v C)) := by
        rw [← hfire]
        exact Step.move hadj' (by dsimp [embedRowCfg]; simp [h2])
      exact Moves.step hst ih

lemma delivers_embedRow {G : SimpleGraph V} {H : SimpleGraph W} {r : V} {w : W} {t : ℕ}
    {A : Config V} (hd : Delivers G r t A) :
    Delivers (cartProd G H) (r, w) t (embedRowCfg w A) := by
  obtain ⟨A', hm, hr⟩ := hd
  exact ⟨embedRowCfg w A', moves_embedRow G H w hm, by dsimp [embedRowCfg]; simp [hr]⟩

lemma moves_pairCfg_left {G : SimpleGraph V} {A A' : Config V} (B : Config V)
    (hm : Moves G A A') :
    Moves (cartProd G K2) (pairCfg A B) (pairCfg A' B) := by
  have heq : ∀ X : Config V, pairCfg X B = addCfg (embedRowCfg 0 X) (embedRowCfg 1 B) := by
    intro X; funext ⟨u, i⟩; fin_cases i <;> simp [pairCfg, addCfg, embedRowCfg]
  rw [heq A, heq A']
  exact moves_add_right (moves_embedRow G K2 0 hm)

lemma moves_pairCfg_right {G : SimpleGraph V} (A : Config V) {B B' : Config V}
    (hm : Moves G B B') :
    Moves (cartProd G K2) (pairCfg A B) (pairCfg A B') := by
  have heq : ∀ Y : Config V, pairCfg A Y = addCfg (embedRowCfg 0 A) (embedRowCfg 1 Y) := by
    intro Y; funext ⟨u, i⟩; fin_cases i <;> simp [pairCfg, addCfg, embedRowCfg]
  rw [heq B, heq B']
  exact moves_add_left (moves_embedRow G K2 1 hm)

lemma moves_cross_one (G : SimpleGraph V) (u : V) {A B : Config V} (h2 : 2 ≤ B u) :
    Moves (cartProd G K2) (pairCfg A B)
      (pairCfg (addCfg A (singleCfg u 1)) (subCfg B (singleCfg u 2))) := by
  have hadj : (cartProd G K2).Adj (u, 1) (u, 0) :=
    Or.inr ⟨rfl, show (1 : Fin 2) ≠ 0 by decide⟩
  have hfire : fire (u, 1) (u, 0) (pairCfg A B) =
      pairCfg (addCfg A (singleCfg u 1)) (subCfg B (singleCfg u 2)) := by
    funext ⟨x, i⟩
    fin_cases i
    · dsimp [fire, pairCfg, addCfg, singleCfg, subCfg]
      by_cases hxu : x = u
      · subst hxu; simp
      · simp [hxu]
    · dsimp [fire, pairCfg, addCfg, singleCfg, subCfg]
      by_cases hxu : x = u
      · subst hxu; simp
      · simp [hxu]
  rw [← hfire]
  exact Moves.step (Step.move hadj (by simp [pairCfg, h2])) (Moves.refl _)

lemma moves_cross_even_sub (G : SimpleGraph V) (A B E : Config V)
    (hEle : leCfg E B) (heven : ∀ v, E v % 2 = 0) :
    Moves (cartProd G K2) (pairCfg A B) (pairCfg (addCfg A (floorHalf E)) (subCfg B E)) := by
  have hsingle : ∀ (u : V) (n : ℕ) (A B : Config V), 2 * n ≤ B u →
      Moves (cartProd G K2) (pairCfg A B)
        (pairCfg (addCfg A (singleCfg u n)) (subCfg B (singleCfg u (2 * n)))) := by
    intro u n
    induction n with
    | zero =>
      intro A B _
      have heq : pairCfg (addCfg A (singleCfg u 0)) (subCfg B (singleCfg u (2 * 0))) = pairCfg A B := by
        funext ⟨x, i⟩; fin_cases i <;> simp [pairCfg, addCfg, singleCfg, subCfg]
      rw [heq]; exact Moves.refl _
    | succ k ihk =>
      intro A B h2
      have hm1 := moves_cross_one G u (A := A) (B := B) (by omega)
      have hm2 := ihk (addCfg A (singleCfg u 1)) (subCfg B (singleCfg u 2))
        (by dsimp [subCfg, singleCfg]; simp; omega)
      have heq : pairCfg (addCfg (addCfg A (singleCfg u 1)) (singleCfg u k))
          (subCfg (subCfg B (singleCfg u 2)) (singleCfg u (2 * k))) =
          pairCfg (addCfg A (singleCfg u (k + 1))) (subCfg B (singleCfg u (2 * (k + 1)))) := by
        funext ⟨x, i⟩
        fin_cases i <;> dsimp [pairCfg, addCfg, singleCfg, subCfg] <;> split_ifs <;> omega
      rw [← heq]
      exact moves_trans hm1 hm2
  have haux : ∀ (s : Finset V) (A B : Config V) (e : V → ℕ),
      (∀ v ∈ s, 2 * e v ≤ B v) →
      Moves (cartProd G K2) (pairCfg A B)
        (pairCfg (fun v => A v + if v ∈ s then e v else 0)
                 (fun v => B v - if v ∈ s then 2 * e v else 0)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro A B e _
      have heq : pairCfg (fun v => A v + if v ∈ (∅ : Finset V) then e v else 0)
          (fun v => B v - if v ∈ (∅ : Finset V) then 2 * e v else 0) = pairCfg A B := by
        funext ⟨x, i⟩; fin_cases i <;> simp [pairCfg]
      rw [heq]; exact Moves.refl _
    | @insert u s hu ih =>
      intro A B e hle
      have hm1 := hsingle u (e u) A B (hle u (Finset.mem_insert_self u s))
      have hm2 := ih (addCfg A (singleCfg u (e u))) (subCfg B (singleCfg u (2 * e u))) e (by
        intro v hv
        have hvu : v ≠ u := fun h => hu (h ▸ hv)
        have := hle v (Finset.mem_insert_of_mem hv)
        dsimp [subCfg, singleCfg]; simp [hvu]; omega)
      have heq : pairCfg (fun v => addCfg A (singleCfg u (e u)) v + if v ∈ s then e v else 0)
          (fun v => subCfg B (singleCfg u (2 * e u)) v - if v ∈ s then 2 * e v else 0) =
          pairCfg (fun v => A v + if v ∈ insert u s then e v else 0)
                  (fun v => B v - if v ∈ insert u s then 2 * e v else 0) := by
        funext ⟨x, i⟩
        fin_cases i <;> dsimp [pairCfg, addCfg, singleCfg, subCfg]
        · by_cases hxu : x = u
          · subst hxu; simp [hu]
          · by_cases hxs : x ∈ s <;> simp [hxu, hxs]
        · by_cases hxu : x = u
          · subst hxu; simp [hu]
          · by_cases hxs : x ∈ s <;> simp [hxu, hxs]
      rw [← heq]
      exact moves_trans hm1 hm2
  have h := haux Finset.univ A B (floorHalf E) (fun v _ => by
    have := hEle v; have := heven v; dsimp [floorHalf]; omega)
  have heq : pairCfg (fun v => A v + if v ∈ Finset.univ then floorHalf E v else 0)
      (fun v => B v - if v ∈ Finset.univ then 2 * floorHalf E v else 0) =
      pairCfg (addCfg A (floorHalf E)) (subCfg B E) := by
    funext ⟨x, i⟩
    fin_cases i <;> dsimp [pairCfg, addCfg, floorHalf, subCfg]
    · simp
    · simp; have := heven x; omega
  rw [← heq]; exact h

lemma delivers_cross_k2 {G : SimpleGraph V} {r : V} {t : ℕ} {A B : Config V}
    (hB : Delivers G r (2 * t) B) :
    Delivers (cartProd G K2) (r, 0) t (pairCfg A B) := by
  obtain ⟨B', hm, hr⟩ := hB
  have h1 := moves_pairCfg_right A hm
  have hE : leCfg (singleCfg r (2 * t)) B' := fun v => by
    dsimp [singleCfg]; split_ifs with h
    · subst h; exact hr
    · omega
  have h2 := moves_cross_even_sub G A B' (singleCfg r (2 * t)) hE
    (fun v => by dsimp [singleCfg]; split_ifs <;> omega)
  refine ⟨_, moves_trans h1 h2, ?_⟩
  dsimp [pairCfg, addCfg, floorHalf, singleCfg]
  simp

lemma delivers_cart_pair_both {G : SimpleGraph V} {r : V} {t1 t2 : ℕ} {A B : Config V}
    (hA : Delivers G r t1 A) (hB : Delivers G r (2 * t2) B) :
    Delivers (cartProd G K2) (r, 0) (t1 + t2) (pairCfg A B) := by
  have heq : pairCfg A B = addCfg (pairCfg A zeroCfg) (pairCfg zeroCfg B) := by
    funext ⟨u, i⟩; fin_cases i <;> simp [pairCfg, addCfg, zeroCfg]
  rw [heq]
  have h1 : Delivers (cartProd G K2) (r, 0) t1 (pairCfg A zeroCfg) := by
    obtain ⟨A', hm, hr⟩ := hA
    exact ⟨pairCfg A' zeroCfg, moves_pairCfg_left zeroCfg hm, by simp [pairCfg, hr]⟩
  have h2 : Delivers (cartProd G K2) (r, 0) t2 (pairCfg zeroCfg B) :=
    delivers_cross_k2 hB
  exact delivers_add h1 h2

lemma oddize_pairCfg (A B : Config V) :
    oddize (pairCfg A B) = pairCfg (oddize A) (oddize B) := by
  funext ⟨u, i⟩; fin_cases i <;> simp [oddize, pairCfg]

end CartProd

end PaperS
