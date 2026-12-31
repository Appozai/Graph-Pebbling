import PebblingCore
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset BigOperators

namespace PaperT.FibreExact

/-- A matrix of pebbles with `s` rows (`Fin s`) and columns indexed by `V`. -/
abbrev Mat (s : ℕ) (V : Type*) := Fin s → V → ℕ

/-- Column mass of a matrix at column `v`. -/
def colMass {s : ℕ} (A : Mat s V) (v : V) : ℕ := ∑ x : Fin s, A x v

/-- Total mass of a matrix. -/
def matMass {s : ℕ} [Fintype V] (A : Mat s V) : ℕ := ∑ v : V, colMass A v

/-- Number of full `p`-batches across all columns. -/
def batchCount {s : ℕ} [Fintype V] (A : Mat s V) (p : ℕ) : ℕ :=
  ∑ v : V, colMass A v / p

/-- Number of pairs available in column `v`. -/
def colPairs {s : ℕ} (A : Mat s V) (v : V) : ℕ := ∑ x : Fin s, A x v / 2

/-- One legal row move along edge `u - v` in row `x`. -/
def rowMove {s : ℕ} [DecidableEq V] (A : Mat s V) (x : Fin s) (u v : V) : Mat s V :=
  fun x' w => if x' = x then move (A x) u v w else A x' w

inductive RowStep {s : ℕ} [DecidableEq V] (H : SimpleGraph V) : Mat s V → Mat s V → Prop
  | fire {A : Mat s V} {x : Fin s} {u v : V} (hadj : H.Adj u v) (hge : 2 ≤ A x u) :
      RowStep H A (rowMove A x u v)

def RowReach {s : ℕ} [DecidableEq V] (H : SimpleGraph V) : Mat s V → Mat s V → Prop :=
  Relation.ReflTransGen (RowStep H)

lemma sum_update_fin {s : ℕ} (f : Fin s → ℕ) (x : Fin s) (val : ℕ) :
    ∑ x' : Fin s, (if x' = x then val else f x') =
      val + ∑ x' ∈ univ.erase x, f x' := by
  rw [← Finset.add_sum_erase univ (fun x' => if x' = x then val else f x') (mem_univ x)]
  simp only [↓reduceIte]
  congr 1
  exact Finset.sum_congr rfl fun x' hx' => ite_eq_right (mem_erase.mp hx').1

lemma rowStep_mono {s : ℕ} [DecidableEq V] {H : SimpleGraph V} {A B A' : Mat s V}
    (hs : RowStep H A B) (hle : ∀ x v, A x v ≤ A' x v) :
    ∃ B', RowStep H A' B' ∧ ∀ x v, B x v ≤ B' x v := by
  cases hs with
  | @fire x u v hadj hge =>
    refine ⟨rowMove A' x u v, RowStep.fire hadj (le_trans hge (hle x u)), ?_⟩
    intro x' w; unfold rowMove
    by_cases hx : x' = x
    · subst hx; simp only [↓reduceIte]; exact move_mono (hle x') u v w
    · simp only [hx, ↓reduceIte]; exact hle x' w

lemma rowReach_mono {s : ℕ} [DecidableEq V] {H : SimpleGraph V} {A B A' : Mat s V}
    (hr : RowReach H A B) (hle : ∀ x v, A x v ≤ A' x v) :
    ∃ B', RowReach H A' B' ∧ ∀ x v, B x v ≤ B' x v := by
  induction hr generalizing A' with
  | refl => exact ⟨A', Relation.ReflTransGen.refl, hle⟩
  | tail _ hs ih =>
    obtain ⟨B₁, hr₁, hle₁⟩ := ih hle
    obtain ⟨B₂, hs', hle₂⟩ := rowStep_mono hs hle₁
    exact ⟨B₂, Relation.ReflTransGen.tail hr₁ hs', hle₂⟩

lemma rowMove_colMass_src {s : ℕ} [DecidableEq V] (A : Mat s V) (x : Fin s) {u v : V}
    (hge : 2 ≤ A x u) :
    colMass (rowMove A x u v) u + 2 = colMass A u := by
  unfold colMass rowMove
  rw [sum_update_fin (fun x' => A x' u) x (move (A x) u v u),
      ← Finset.add_sum_erase univ (fun x' => A x' u) (mem_univ x),
      move_src]
  omega

lemma rowMove_colMass_dst {s : ℕ} [DecidableEq V] (A : Mat s V) (x : Fin s) {u v : V}
    (hne : v ≠ u) :
    colMass (rowMove A x u v) v = colMass A v + 1 := by
  unfold colMass rowMove
  rw [sum_update_fin (fun x' => A x' v) x (move (A x) u v v),
      ← Finset.add_sum_erase univ (fun x' => A x' v) (mem_univ x),
      move_dst _ hne]
  omega

lemma rowMove_colPairs_src {s : ℕ} [DecidableEq V] (A : Mat s V) (x : Fin s) {u v : V}
    (hge : 2 ≤ A x u) :
    colPairs (rowMove A x u v) u + 1 = colPairs A u := by
  unfold colPairs rowMove
  have hrew : (fun x' : Fin s => (if x' = x then move (A x) u v u else A x' u) / 2) =
      fun x' : Fin s => if x' = x then move (A x) u v u / 2 else A x' u / 2 := by
    funext x'; split_ifs <;> rfl
  rw [hrew, sum_update_fin (fun x' => A x' u / 2) x (move (A x) u v u / 2),
      ← Finset.add_sum_erase univ (fun x' => A x' u / 2) (mem_univ x),
      move_src]
  omega

lemma exists_col_substock_mass {s : ℕ} (f : Fin s → ℕ) (m : ℕ) (hm : m ≤ ∑ x, f x) :
    ∃ g : Fin s → ℕ, (∀ x, g x ≤ f x) ∧ ∑ x, g x = m := by
  induction m with
  | zero => exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩
  | succ k ih =>
    obtain ⟨g, hle, hsum⟩ := ih (by omega)
    have hex : ∃ x : Fin s, g x < f x := by
      by_contra hall; push Not at hall
      have : ∑ x, f x ≤ ∑ x, g x := Finset.sum_le_sum fun x _ => hall x
      omega
    obtain ⟨x₀, hx₀⟩ := hex
    refine ⟨fun x => if x = x₀ then g x₀ + 1 else g x, ?_, ?_⟩
    · intro x; dsimp only; split_ifs with hx
      · subst hx; omega
      · exact hle x
    · rw [← Finset.add_sum_erase univ g (mem_univ x₀)] at hsum
      rw [sum_update_fin g x₀ (g x₀ + 1)]
      omega

lemma exists_col_substock_pairs {s : ℕ} (f : Fin s → ℕ) (k m : ℕ)
    (hm : m ≤ ∑ x, f x) (hk_pairs : k ≤ ∑ x, f x / 2) (h2k : 2 * k ≤ m) :
    ∃ g : Fin s → ℕ, (∀ x, g x ≤ f x) ∧ ∑ x, g x = m ∧ k ≤ ∑ x, g x / 2 := by
  obtain ⟨h, hh_le, hh_sum⟩ := exists_col_substock_mass (fun x => f x / 2) k hk_pairs
  let g0 : Fin s → ℕ := fun x => 2 * h x
  have hg0_le : ∀ x, g0 x ≤ f x := fun x => by have := hh_le x; dsimp [g0]; omega
  have hg0_sum : ∑ x, g0 x = 2 * k := by dsimp [g0]; rw [← Finset.mul_sum, hh_sum]
  have hrem_sum : m - 2 * k ≤ ∑ x, (f x - g0 x) := by
    have : ∑ x, (f x - g0 x) + ∑ x, g0 x = ∑ x, f x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => Nat.sub_add_cancel (hg0_le x)
    omega
  obtain ⟨pad, hpad_le, hpad_sum⟩ := exists_col_substock_mass (fun x => f x - g0 x) (m - 2 * k) hrem_sum
  refine ⟨fun x => g0 x + pad x, ?_, ?_, ?_⟩
  · intro x; dsimp only; have := hpad_le x; have := hg0_le x; omega
  · rw [Finset.sum_add_distrib, hg0_sum, hpad_sum]; omega
  · calc k = ∑ x, h x := hh_sum.symm
      _ ≤ ∑ x, (g0 x + pad x) / 2 := Finset.sum_le_sum fun x _ => by dsimp [g0]; omega

lemma col_pairs_pigeonhole {s : ℕ} (f : Fin s → ℕ) :
    ∑ x : Fin s, f x ≤ 2 * (∑ x : Fin s, f x / 2) + s := by
  calc ∑ x : Fin s, f x
      = ∑ x : Fin s, (2 * (f x / 2) + f x % 2) :=
          Finset.sum_congr rfl fun x _ => by omega
    _ = 2 * (∑ x : Fin s, f x / 2) + ∑ x : Fin s, f x % 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2 * (∑ x : Fin s, f x / 2) + ∑ _x : Fin s, 1 := by
          gcongr with x _; omega
    _ = 2 * (∑ x : Fin s, f x / 2) + s := by simp

lemma ship_pairs_from_col {s : ℕ} [DecidableEq V] (H : SimpleGraph V)
    (A : Mat s V) {w v : V} (hadj : H.Adj w v) (t : ℕ) (ht : t ≤ colPairs A w) :
    ∃ A', RowReach H A A' ∧
      colMass A' v = colMass A v + t ∧
      (∀ z, z ≠ w → z ≠ v → ∀ x, A' x z = A x z) ∧
      (∀ x, A x v ≤ A' x v) := by
  induction t generalizing A with
  | zero => exact ⟨A, Relation.ReflTransGen.refl, by simp, fun _ _ _ _ => rfl, fun _ => le_rfl⟩
  | succ k ih =>
    have hex : ∃ x : Fin s, 2 ≤ A x w := by
      by_contra hall; push Not at hall
      have : colPairs A w = 0 := Finset.sum_eq_zero fun x _ => by have := hall x; omega
      omega
    obtain ⟨x₀, hx₀⟩ := hex
    let A1 := rowMove A x₀ w v
    have hstep : RowStep H A A1 := RowStep.fire hadj hx₀
    have hpairs : k ≤ colPairs A1 w := by
      have hsrc : colPairs A1 w + 1 = colPairs A w := rowMove_colPairs_src A x₀ (v := v) hx₀
      omega
    obtain ⟨A', hr', hdst, hother, hvge⟩ := ih A1 hpairs
    refine ⟨A', Relation.ReflTransGen.head hstep hr', ?_, ?_, ?_⟩
    · rw [hdst, rowMove_colMass_dst A x₀ hadj.ne.symm]; omega
    · intro z hzw hzv x
      rw [hother z hzw hzv x]; dsimp [A1, rowMove]
      split_ifs with hx
      · subst hx; exact move_ne _ hzw hzv
      · rfl
    · intro x
      have h1 : A x v ≤ A1 x v := by
        dsimp [A1, rowMove]; split_ifs with hx
        · subst hx; rw [move_dst _ hadj.ne.symm]; omega
        · exact le_rfl
      exact le_trans h1 (hvge x)

lemma ship_pairs_from_set {s : ℕ} [DecidableEq V] (H : SimpleGraph V)
    (W : Finset V) (A : Mat s V) (v : V) (hv_not : v ∉ W)
    (hadj : ∀ w ∈ W, H.Adj w v) (t : V → ℕ) (ht : ∀ w ∈ W, t w ≤ colPairs A w) :
    ∃ A', RowReach H A A' ∧
      colMass A' v = colMass A v + ∑ w ∈ W, t w := by
  induction W using Finset.induction_on generalizing A with
  | empty => exact ⟨A, Relation.ReflTransGen.refl, by simp⟩
  | @insert w W' hw ih =>
    have htw : t w ≤ colPairs A w := ht w (mem_insert_self w W')
    obtain ⟨A1, hr1, hdst1, hother1, _⟩ :=
      ship_pairs_from_col H A (hadj w (mem_insert_self w W')) (t w) htw
    have hv_not' : v ∉ W' := fun h => hv_not (mem_insert_of_mem h)
    have ht' : ∀ w' ∈ W', t w' ≤ colPairs A1 w' := by
      intro w' hw'
      have hne_w : w' ≠ w := fun h => hw (h ▸ hw')
      have hne_v : w' ≠ v := fun h => hv_not' (h ▸ hw')
      have heq : colPairs A1 w' = colPairs A w' :=
        Finset.sum_congr rfl fun x _ => by rw [hother1 w' hne_w hne_v x]
      rw [heq]; exact ht w' (mem_insert_of_mem hw')
    obtain ⟨A', hr2, hdst2⟩ :=
      ih A1 hv_not' (fun w' hw' => hadj w' (mem_insert_of_mem hw')) ht'
    refine ⟨A', Relation.ReflTransGen.trans hr1 hr2, ?_⟩
    rw [hdst2, hdst1, Finset.sum_insert hw]; omega

lemma relay_walk_in_row {s : ℕ} [DecidableEq V] (H : SimpleGraph V)
    (A : Mat s V) (x : Fin s) (u : V) (l : List V)
    (hchain : (u :: l).IsChain H.Adj)
    (hstart : 2 ≤ A x u)
    (hmid : ∀ z ∈ l.dropLast, 1 ≤ A x z)
    (hnodup : (u :: l).Nodup)
    (hne : l ≠ []) :
    ∃ A', RowReach H A A' ∧ A x (l.getLast hne) + 1 ≤ A' x (l.getLast hne) ∧
      (∀ x' ≠ x, ∀ z, A' x' z = A x' z) := by
  induction l generalizing A u with
  | nil => exact absurd rfl hne
  | cons v rest ih =>
    have hadj : H.Adj u v := (List.isChain_cons_cons.mp hchain).1
    let A1 := rowMove A x u v
    have hstep : RowStep H A A1 := RowStep.fire hadj hstart
    have hA1v : A1 x v = A x v + 1 := by
      dsimp [A1, rowMove]; simp only [↓reduceIte, move_dst _ hadj.ne.symm]
    cases rest with
    | nil =>
      refine ⟨A1, Relation.ReflTransGen.single hstep, ?_, ?_⟩
      · simp [hA1v]
      · intro x' hx' z; dsimp [A1, rowMove]; simp [hx']
    | cons w rest' =>
      have hv_mid : 1 ≤ A x v := hmid v (by simp)
      have hA1v2 : 2 ≤ A1 x v := by omega
      have hchain' : (v :: w :: rest').IsChain H.Adj := (List.isChain_cons_cons.mp hchain).2
      have hnodup' : (v :: w :: rest').Nodup := (List.nodup_cons.mp hnodup).2
      have hu_not : u ∉ v :: w :: rest' := (List.nodup_cons.mp hnodup).1
      have hmid' : ∀ z ∈ (w :: rest').dropLast, 1 ≤ A1 x z := by
        intro z hz
        have hz_mem : z ∈ (v :: w :: rest').dropLast := by
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil w rest')]
          exact List.mem_cons_of_mem v hz
        have h1 := hmid z hz_mem
        have hzu : z ≠ u := fun h => hu_not (h ▸ List.mem_cons_of_mem v (List.dropLast_subset _ hz))
        have hzv : z ≠ v := fun h => (List.nodup_cons.mp hnodup').1 (h ▸ List.dropLast_subset _ hz)
        dsimp [A1, rowMove]; simp only [↓reduceIte, move_ne _ hzu hzv]; exact h1
      obtain ⟨A', hr', hlast, hrows⟩ :=
        ih A1 v hchain' hA1v2 hmid' hnodup' (List.cons_ne_nil w rest')
      have hgl_mem : (w :: rest').getLast (List.cons_ne_nil w rest') ∈ w :: rest' :=
        List.getLast_mem (List.cons_ne_nil w rest')
      have hlast_ne_u : (w :: rest').getLast (List.cons_ne_nil w rest') ≠ u :=
        fun h => hu_not (List.mem_cons_of_mem v (h ▸ hgl_mem))
      have hlast_ne_v : (w :: rest').getLast (List.cons_ne_nil w rest') ≠ v :=
        fun h => (List.nodup_cons.mp hnodup').1 (h ▸ hgl_mem)
      have hA1_last : A1 x ((w :: rest').getLast (List.cons_ne_nil w rest')) =
          A x ((w :: rest').getLast (List.cons_ne_nil w rest')) := by
        dsimp [A1, rowMove]; simp only [↓reduceIte, move_ne _ hlast_ne_u hlast_ne_v]
      refine ⟨A', Relation.ReflTransGen.head hstep hr', ?_, ?_⟩
      · simp only [List.getLast_cons (List.cons_ne_nil w rest')]
        rwa [← hA1_last]
      · intro x' hx' z
        rw [hrows x' hx' z]; dsimp [A1, rowMove]; simp [hx']

/-- **Fibre Delivery Alternative** (Theorem 13):
    Let `H` be a finite connected simple graph with minimum degree at least `2`.
    For any `p ≥ 2`, `1 ≤ s ≤ p - 1`, `j ≥ 1`, and matrix `A : Mat s V` with
    `matMass A ≥ |V| * (p - 1) + (j - 1) * p + 2`, either:
    1. some row-move-reachable matrix has `batchCount A' p ≥ j + 1`, OR
    2. for every target column `b : V`, some row-move-reachable matrix has `colMass A' b ≥ p`! -/
theorem fibre_delivery_alternative {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hconn : H.Connected)
    (hmindeg : ∀ v : V, 2 ≤ (H.neighborFinset v).card)
    {s p j : ℕ} (hs1 : 1 ≤ s) (hsp : s ≤ p - 1) (hp : 2 ≤ p) (hj : 1 ≤ j)
    (A : Mat s V)
    (hmass : Fintype.card V * (p - 1) + (j - 1) * p + 2 ≤ matMass A) :
    (∃ A', RowReach H A A' ∧ j + 1 ≤ batchCount A' p) ∨
    (∀ b : V, ∃ A', RowReach H A A' ∧ p ≤ colMass A' b) := by
  by_contra hboth
  push Not at hboth
  obtain ⟨hno_batch, b, hb_fail⟩ := hboth
  let T := Fintype.card V * (p - 1) + (j - 1) * p + 2
  have hex_trim : ∀ (m : ℕ) (M : Mat s V), m ≤ matMass M →
      ∃ M0 : Mat s V, (∀ x v, M0 x v ≤ M x v) ∧ matMass M0 = m := by
    intro m; induction m with
    | zero => intro _ _; exact ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _, by simp [matMass, colMass]⟩
    | succ k ih =>
      intro M hm
      have hpos : ∃ (x : Fin s) (v : V), 0 < M x v := by
        by_contra hall; push Not at hall
        have : matMass M = 0 := Finset.sum_eq_zero fun v _ =>
          Finset.sum_eq_zero fun x _ => by have := hall x v; omega
        omega
      obtain ⟨x₀, v₀, hx₀⟩ := hpos
      let M' : Mat s V := fun x v => if x = x₀ ∧ v = v₀ then M x₀ v₀ - 1 else M x v
      have hcol_M' : ∀ v, colMass M' v = if v = v₀ then colMass M v₀ - 1 else colMass M v := by
        intro v; unfold colMass M'
        by_cases hv : v = v₀
        · subst hv; simp only [and_true, ↓reduceIte]
          rw [sum_update_fin (fun x => M x v) x₀ (M x₀ v - 1),
              ← Finset.add_sum_erase univ (fun x => M x v) (mem_univ x₀)]; omega
        · simp only [hv, and_false, ↓reduceIte]
      have hmass' : matMass M' + 1 = matMass M := by
        unfold matMass
        have hrew : (fun v => colMass M' v) = fun v => if v = v₀ then colMass M v₀ - 1 else colMass M v :=
          funext hcol_M'
        rw [hrew, ← Finset.add_sum_erase univ (fun v => if v = v₀ then colMass M v₀ - 1 else colMass M v) (mem_univ v₀),
            ← Finset.add_sum_erase univ (colMass M) (mem_univ v₀)]
        simp only [↓reduceIte]
        have hrest : ∑ v ∈ univ.erase v₀, (if v = v₀ then colMass M v₀ - 1 else colMass M v) =
                     ∑ v ∈ univ.erase v₀, colMass M v :=
          Finset.sum_congr rfl fun v hv => ite_eq_right (mem_erase.mp hv).1
        rw [hrest]
        have hpos_c : 1 ≤ colMass M v₀ :=
          le_trans hx₀ (Finset.single_le_sum (f := fun x => M x v₀) (fun _ _ => Nat.zero_le _) (mem_univ x₀))
        omega
      obtain ⟨M0', hle', hM0'⟩ := ih M' (by omega)
      refine ⟨fun x v => if x = x₀ ∧ v = v₀ then M0' x₀ v₀ + 1 else M0' x v, ?_, ?_⟩
      · intro x v; dsimp only
        by_cases h : x = x₀ ∧ v = v₀
        · rcases h with ⟨rfl, rfl⟩
          have := hle' x v; simp only [M', and_self, ↓reduceIte] at this ⊢; omega
        · have := hle' x v; simp only [M', h, ↓reduceIte] at this ⊢; exact this
      · unfold matMass colMass
        have hcol_M0 : ∀ v, (∑ x : Fin s, if x = x₀ ∧ v = v₀ then M0' x₀ v₀ + 1 else M0' x v) =
            if v = v₀ then colMass M0' v₀ + 1 else colMass M0' v := by
          intro v; by_cases hv : v = v₀
          · subst hv; simp only [and_true, ↓reduceIte]
            rw [sum_update_fin (fun x => M0' x v) x₀ (M0' x₀ v + 1)]
            unfold colMass
            rw [← Finset.add_sum_erase univ (fun x => M0' x v) (mem_univ x₀)]; omega
          · simp only [hv, and_false, ↓reduceIte]; rfl
        have hrew : (fun v => ∑ x : Fin s, if x = x₀ ∧ v = v₀ then M0' x₀ v₀ + 1 else M0' x v) =
            fun v => if v = v₀ then colMass M0' v₀ + 1 else colMass M0' v := funext hcol_M0
        rw [hrew, ← Finset.add_sum_erase univ (fun v => if v = v₀ then colMass M0' v₀ + 1 else colMass M0' v) (mem_univ v₀)]
        simp only [↓reduceIte]
        have hrest : ∑ v ∈ univ.erase v₀, (if v = v₀ then colMass M0' v₀ + 1 else colMass M0' v) =
                     ∑ v ∈ univ.erase v₀, colMass M0' v :=
          Finset.sum_congr rfl fun v hv => ite_eq_right (mem_erase.mp hv).1
        rw [hrest]
        have hsplit := (Finset.add_sum_erase univ (colMass M0') (mem_univ v₀)).symm
        unfold matMass at hM0'
        omega
  obtain ⟨A0, hA0_le, hA0_mass⟩ := hex_trim T A hmass
  have hA0_no_batch : ∀ A', RowReach H A0 A' → batchCount A' p ≤ j := by
    intro A' hr'
    obtain ⟨B', hrB', hleB'⟩ := rowReach_mono hr' hA0_le
    have hlt := hno_batch B' hrB'
    have hbc_le : batchCount A' p ≤ batchCount B' p :=
      Finset.sum_le_sum fun v _ => Nat.div_le_div_right (Finset.sum_le_sum fun x _ => hleB' x v)
    omega
  have hA0_bfail : ∀ A', RowReach H A0 A' → colMass A' b < p := by
    intro A' hr'
    obtain ⟨B', hrB', hleB'⟩ := rowReach_mono hr' hA0_le
    have hlt := hb_fail B' hrB'
    have : colMass A' b ≤ colMass B' b := Finset.sum_le_sum fun x _ => hleB' x b
    omega
  let jv : V → ℕ := fun v => colMass A0 v / p
  let rv : V → ℕ := fun v => colMass A0 v % p
  let dv : V → ℕ := fun v => p - 1 - rv v
  have hrv_lt : ∀ v : V, rv v < p := fun v => Nat.mod_lt _ (by omega : 0 < p)
  have hjv_sum : ∑ v : V, jv v = j := by
    have hle : ∑ v : V, jv v ≤ j := hA0_no_batch A0 Relation.ReflTransGen.refl
    have hdecomp : matMass A0 = p * (∑ v : V, jv v) + ∑ v : V, rv v := by
      unfold matMass
      calc ∑ v : V, colMass A0 v
          = ∑ v : V, (p * jv v + rv v) := Finset.sum_congr rfl fun v _ => by
              dsimp [jv, rv]; exact (Nat.div_add_mod (colMass A0 v) p).symm
        _ = p * (∑ v : V, jv v) + ∑ v : V, rv v := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hrv_le : ∑ v : V, rv v ≤ Fintype.card V * (p - 1) := by
      calc ∑ v : V, rv v ≤ ∑ _v : V, (p - 1) := Finset.sum_le_sum fun v _ => by
              have := hrv_lt v; omega
        _ = Fintype.card V * (p - 1) := by simp
    have hge : j ≤ ∑ v : V, jv v := by
      by_contra hlt; push Not at hlt
      have h1 : p * (∑ v : V, jv v) ≤ (j - 1) * p := by
        calc p * (∑ v : V, jv v) ≤ p * (j - 1) := Nat.mul_le_mul_left p (by omega)
          _ = (j - 1) * p := Nat.mul_comm _ _
      dsimp [T] at hA0_mass; omega
    omega
  have hdv_sum : ∑ v : V, dv v = p - 2 := by
    have hsum_add : (∑ v : V, dv v) + (∑ v : V, rv v) = Fintype.card V * (p - 1) := by
      rw [← Finset.sum_add_distrib]
      calc ∑ v : V, (dv v + rv v) = ∑ _v : V, (p - 1) :=
              Finset.sum_congr rfl fun v _ => by dsimp [dv]; have := hrv_lt v; omega
        _ = Fintype.card V * (p - 1) := by simp
    have hdecomp : matMass A0 = p * j + ∑ v : V, rv v := by
      rw [← hjv_sum]; unfold matMass
      calc ∑ v : V, colMass A0 v
          = ∑ v : V, (p * jv v + rv v) := Finset.sum_congr rfl fun v _ => by
              dsimp [jv, rv]; exact (Nat.div_add_mod (colMass A0 v) p).symm
        _ = p * (∑ v : V, jv v) + ∑ v : V, rv v := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hjp : p * j = (j - 1) * p + p := by
      have := Nat.sub_add_cancel hj; nlinarith
    dsimp [T] at hA0_mass; omega
  have hres_bound : ∀ (R : Mat s V),
      (∀ x v, R x v ≤ A0 x v) →
      (∀ v, colMass R v = rv v) →
      ∀ v : V, ∑ w ∈ H.neighborFinset v, colPairs R w ≤ dv v := by
    intro R hR_le hR_mass v
    by_contra hgt; push Not at hgt
    have hneed : p - rv v ≤ ∑ w ∈ H.neighborFinset v, colPairs R w := by
      have := hrv_lt v; dsimp [dv] at hgt; omega
    have hex_t : ∀ (W : Finset V) (m : ℕ), m ≤ ∑ w ∈ W, colPairs R w →
        ∃ t : V → ℕ, (∀ w ∈ W, t w ≤ colPairs R w) ∧ ∑ w ∈ W, t w = m := by
      intro W; induction W using Finset.induction_on with
      | empty => intro m hm; simp at hm; exact ⟨fun _ => 0, fun _ h => absurd h (notMem_empty _), by simp [hm]⟩
      | @insert w W' hw ih =>
        intro m hm
        rw [Finset.sum_insert hw] at hm
        let tw := min m (colPairs R w)
        obtain ⟨t', ht', hsum'⟩ := ih (m - tw) (by omega)
        refine ⟨fun z => if z = w then tw else t' z, ?_, ?_⟩
        · intro z hz
          rcases mem_insert.mp hz with rfl | hz'
          · simp only [tw, ↓reduceIte, min_le_right]
          · have hzw : z ≠ w := fun h => hw (by rwa [← h])
            dsimp only
            rw [ite_eq_right hzw]
            exact ht' z hz'
        · rw [Finset.sum_insert hw]; simp only [↓reduceIte]
          have hrest : ∑ z ∈ W', (if z = w then tw else t' z) = ∑ z ∈ W', t' z :=
            Finset.sum_congr rfl fun z hz => ite_eq_right (fun h => hw (by rwa [← h]))
          rw [hrest, hsum']; omega
    obtain ⟨t, ht_le, ht_sum⟩ := hex_t (H.neighborFinset v) (p - rv v) hneed
    have hv_not : v ∉ H.neighborFinset v := by simp [SimpleGraph.mem_neighborFinset]
    obtain ⟨R', hrR', hR'v⟩ :=
      ship_pairs_from_set H (H.neighborFinset v) R v hv_not
        (fun w hw => ((SimpleGraph.mem_neighborFinset H v w).mp hw).symm) t ht_le
    let rem : Mat s V := fun x z => A0 x z - R x z
    have hA0_split : ∀ x z, A0 x z = R x z + rem x z := fun x z => by
      dsimp [rem]; have := hR_le x z; omega
    have hlift : ∀ {X Y : Mat s V}, RowReach H X Y →
        RowReach H (fun x z => X x z + rem x z) (fun x z => Y x z + rem x z) := by
      intro X Y hXY; induction hXY with
      | refl => exact Relation.ReflTransGen.refl
      | @tail M _ _ hs ih =>
        cases hs with
        | @fire x a c hadj hge =>
          have hstep := RowStep.fire (A := fun x' z => M x' z + rem x' z) (x := x) hadj
            (by omega : 2 ≤ M x a + rem x a)
          have heq : rowMove (fun x' z => M x' z + rem x' z) x a c =
                     fun x' z => rowMove M x a c x' z + rem x' z := by
            funext x' z; unfold rowMove
            by_cases hx : x' = x
            · subst hx; simp only [↓reduceIte]; exact congrFun (move_add_right (M x') (rem x') hge) z
            · simp only [hx, ↓reduceIte]
          rw [heq] at hstep
          exact Relation.ReflTransGen.tail ih hstep
    have hreach := hlift hrR'
    have hA0_eq : (fun x z => R x z + rem x z) = A0 := funext fun x => funext fun z => (hA0_split x z).symm
    rw [hA0_eq] at hreach
    have hcol_rem : ∀ z, colMass rem z = p * jv z := fun z => by
      have hadd : colMass R z + colMass rem z = colMass A0 z := by
        unfold colMass; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => (hA0_split x z).symm
      have := hR_mass z
      have hqr : colMass A0 z = p * jv z + rv z := (Nat.div_add_mod (colMass A0 z) p).symm
      omega
    have hdiv_ge : ∀ z, jv z ≤ colMass (fun x w => R' x w + rem x w) z / p := fun z => by
      have hsum_c : colMass (fun x w => R' x w + rem x w) z = colMass R' z + colMass rem z :=
        Finset.sum_add_distrib
      rw [hsum_c, hcol_rem z]
      have h := Nat.div_le_div_right (c := p) (Nat.le_add_left (p * jv z) (colMass R' z))
      rwa [Nat.mul_div_cancel_left _ (by omega : 0 < p)] at h
    have hdiv_v : jv v + 1 ≤ colMass (fun x w => R' x w + rem x w) v / p := by
      have hsum_c : colMass (fun x w => R' x w + rem x w) v = colMass R' v + colMass rem v :=
        Finset.sum_add_distrib
      rw [hsum_c, hcol_rem v, hR'v, hR_mass v, ht_sum]
      have heq_p : rv v + (p - rv v) + p * jv v = p * (jv v + 1) := by
        have hlt := hrv_lt v
        have hadd : rv v + (p - rv v) = p := Nat.add_sub_of_le (le_of_lt hlt)
        rw [hadd]; ring
      rw [heq_p, Nat.mul_div_cancel_left _ (by omega : 0 < p)]
    have hsum_gt : (∑ z : V, jv z) + 1 ≤ batchCount (fun x w => R' x w + rem x w) p := by
      unfold batchCount
      rw [← Finset.add_sum_erase univ (fun z => colMass (fun x w => R' x w + rem x w) z / p) (mem_univ v),
          ← Finset.add_sum_erase univ jv (mem_univ v)]
      have hrest : ∑ z ∈ univ.erase v, jv z ≤
                   ∑ z ∈ univ.erase v, colMass (fun x w => R' x w + rem x w) z / p :=
        Finset.sum_le_sum fun z _ => hdiv_ge z
      omega
    have hbc_le := hA0_no_batch _ hreach
    omega
  -- Pick `u` with `jv u ≥ 1`
  have hex_u : ∃ u : V, 1 ≤ jv u := by
    by_contra hall; push Not at hall
    have : ∑ v : V, jv v = 0 := Finset.sum_eq_zero fun v _ => by have := hall v; omega
    omega
  obtain ⟨u, hu_j⟩ := hex_u
  have hu_mass : p + rv u ≤ colMass A0 u := by
    have hqr : colMass A0 u = p * jv u + rv u := (Nat.div_add_mod (colMass A0 u) p).symm
    have hmul : p ≤ p * jv u := Nat.le_mul_of_pos_right p hu_j
    omega
  have hu_pairs : rv u / 2 + 1 ≤ colPairs A0 u := by
    have hpig := col_pairs_pigeonhole (fun x => A0 x u)
    change colMass A0 u ≤ 2 * colPairs A0 u + s at hpig
    omega
  obtain ⟨Ru, hRu_le, hRu_sum, hRu_pairs⟩ :=
    exists_col_substock_pairs (fun x => A0 x u) (rv u / 2) (rv u)
      (by change rv u ≤ colMass A0 u; omega)
      (by change rv u / 2 ≤ colPairs A0 u; omega)
      (by omega)
  have hother_col : ∀ v : V, ∃ g : Fin s → ℕ, (∀ x, g x ≤ A0 x v) ∧ ∑ x, g x = rv v :=
    fun v => exists_col_substock_mass (fun x => A0 x v) (rv v)
      (by change rv v ≤ colMass A0 v; dsimp [rv]; exact Nat.mod_le _ _)
  choose g hg_le hg_sum using hother_col
  let R0 : Mat s V := fun x v => if v = u then Ru x else g v x
  have hR0_le : ∀ x v, R0 x v ≤ A0 x v := fun x v => by
    dsimp [R0]; split_ifs with hv
    · subst hv; exact hRu_le x
    · exact hg_le v x
  have hR0_mass : ∀ v, colMass R0 v = rv v := fun v => by
    unfold colMass R0; split_ifs with hv
    · subst hv; exact hRu_sum
    · exact hg_sum v
  have hR0_u_pairs : rv u / 2 ≤ colPairs R0 u := by
    unfold colPairs R0; simpa using hRu_pairs
  have hd_nbr : ∀ v ∈ H.neighborFinset u, rv u / 2 ≤ dv v := by
    intro v hv
    have hu_mem : u ∈ H.neighborFinset v :=
      (SimpleGraph.mem_neighborFinset H v u).mpr ((SimpleGraph.mem_neighborFinset H u v).mp hv).symm
    have hbd := hres_bound R0 hR0_le hR0_mass v
    have hsingle : colPairs R0 u ≤ ∑ w ∈ H.neighborFinset v, colPairs R0 w :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hu_mem
    omega
  have hsum_erase_u : ∑ v ∈ univ.erase u, dv v + dv u = p - 2 := by
    rw [add_comm, Finset.add_sum_erase univ dv (mem_univ u), hdv_sum]
  have hsum_other : ∑ v ∈ univ.erase u, dv v = rv u - 1 := by
    have hru_lt := hrv_lt u
    have hdu_val : dv u = p - 1 - rv u := rfl
    have hpos : 1 ≤ rv u := by
      by_contra h0; push Not at h0
      have hru0 : rv u = 0 := by omega
      omega
    omega
  have hrv_odd : rv u % 2 = 1 := by
    have hdeg_ge : 2 ≤ (H.neighborFinset u).card := hmindeg u
    have hsub : H.neighborFinset u ⊆ univ.erase u := fun v hv =>
      mem_erase.mpr ⟨((SimpleGraph.mem_neighborFinset H u v).mp hv).ne.symm, mem_univ v⟩
    have hle_sum : (H.neighborFinset u).card * (rv u / 2) ≤ ∑ v ∈ H.neighborFinset u, dv v := by
      calc (H.neighborFinset u).card * (rv u / 2)
          = ∑ _v ∈ H.neighborFinset u, (rv u / 2) := by simp
        _ ≤ ∑ v ∈ H.neighborFinset u, dv v := Finset.sum_le_sum hd_nbr
    have hle_other : ∑ v ∈ H.neighborFinset u, dv v ≤ ∑ v ∈ univ.erase u, dv v :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    have hmul : 2 * (rv u / 2) ≤ (H.neighborFinset u).card * (rv u / 2) :=
      Nat.mul_le_mul_right _ hdeg_ge
    have hrv_pos : 1 ≤ rv u := by
      by_contra h0; push Not at h0
      have hru0 : rv u = 0 := by omega
      dsimp [dv] at hsum_erase_u; omega
    omega
  let k := rv u / 2
  have hsub_u : H.neighborFinset u ⊆ univ.erase u := fun v hv =>
    mem_erase.mpr ⟨((SimpleGraph.mem_neighborFinset H u v).mp hv).ne.symm, mem_univ v⟩
  have hsum_nbr_eq : ∑ v ∈ H.neighborFinset u, dv v = 2 * k := by
    have hle_other : ∑ v ∈ H.neighborFinset u, dv v ≤ 2 * k := by
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := dv) hsub_u fun _ _ _ => Nat.zero_le _
      omega
    have hge_other : 2 * k ≤ ∑ v ∈ H.neighborFinset u, dv v := by
      calc 2 * k ≤ (H.neighborFinset u).card * k := Nat.mul_le_mul_right k (hmindeg u)
        _ = ∑ _v ∈ H.neighborFinset u, k := by simp
        _ ≤ ∑ v ∈ H.neighborFinset u, dv v := Finset.sum_le_sum hd_nbr
    omega
  have hdv_nbr_eq : ∀ v ∈ H.neighborFinset u, dv v = k := by
    intro v hv
    have hge_v : k ≤ dv v := hd_nbr v hv
    have hrest : ((H.neighborFinset u).erase v).card * k ≤ ∑ w ∈ (H.neighborFinset u).erase v, dv w := by
      calc ((H.neighborFinset u).erase v).card * k
          = ∑ _w ∈ (H.neighborFinset u).erase v, k := by simp
        _ ≤ ∑ w ∈ (H.neighborFinset u).erase v, dv w :=
            Finset.sum_le_sum fun w hw => hd_nbr w (mem_erase.mp hw).2
    have hcard_er : 1 ≤ ((H.neighborFinset u).erase v).card := by
      rw [Finset.card_erase_of_mem hv]; have := hmindeg u; omega
    have hmul : k ≤ ((H.neighborFinset u).erase v).card * k := Nat.le_mul_of_pos_left k hcard_er
    have hsplit := (Finset.add_sum_erase (H.neighborFinset u) dv hv).symm
    omega
  have hdv_far_zero : ∀ w : V, w ≠ u → w ∉ H.neighborFinset u → dv w = 0 := by
    intro w hwu hw_far
    have hw_in_diff : w ∈ (univ.erase u) \ H.neighborFinset u :=
      mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwu, mem_univ w⟩, hw_far⟩
    have hsplit : ∑ v ∈ univ.erase u, dv v =
        ∑ v ∈ H.neighborFinset u, dv v + ∑ v ∈ (univ.erase u) \ H.neighborFinset u, dv v := by
      rw [add_comm, Finset.sum_sdiff hsub_u]
    have hle_w : dv w ≤ ∑ v ∈ (univ.erase u) \ H.neighborFinset u, dv v :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hw_in_diff
    omega
  have hR0_singletons : ∀ w : V, w ≠ u → ∀ x : Fin s, R0 x w ≤ 1 := by
    intro w hwu
    have hex_z : ∃ z ∈ H.neighborFinset w, z ≠ u := by
      have hcard := hmindeg w
      have : 1 ≤ ((H.neighborFinset w).erase u).card := by
        by_cases hmem : u ∈ H.neighborFinset w
        · rw [Finset.card_erase_of_mem hmem]; omega
        · rw [Finset.erase_eq_of_notMem hmem]; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp this
      exact ⟨z, (mem_erase.mp hz).2, (mem_erase.mp hz).1⟩
    obtain ⟨z, hzw, hzu⟩ := hex_z
    have hw_in_z : w ∈ H.neighborFinset z :=
      (SimpleGraph.mem_neighborFinset H z w).mpr ((SimpleGraph.mem_neighborFinset H w z).mp hzw).symm
    have hbd := hres_bound R0 hR0_le hR0_mass z
    have hpw0 : colPairs R0 w = 0 := by
      by_cases hz_nbr : z ∈ H.neighborFinset u
      · have hu_in_z : u ∈ H.neighborFinset z :=
          (SimpleGraph.mem_neighborFinset H z u).mpr ((SimpleGraph.mem_neighborFinset H u z).mp hz_nbr).symm
        have hsub2 : ({u, w} : Finset V) ⊆ H.neighborFinset z := by
          intro y hy; rcases mem_insert.mp hy with rfl | h
          · exact hu_in_z
          · exact (mem_singleton.mp h) ▸ hw_in_z
        have hsum2 : colPairs R0 u + colPairs R0 w ≤ ∑ y ∈ H.neighborFinset z, colPairs R0 y := by
          calc colPairs R0 u + colPairs R0 w
              = ∑ y ∈ ({u, w} : Finset V), colPairs R0 y := (Finset.sum_pair hwu.symm).symm
            _ ≤ ∑ y ∈ H.neighborFinset z, colPairs R0 y :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => Nat.zero_le _
        have hdz := hdv_nbr_eq z hz_nbr
        omega
      · have hdz := hdv_far_zero z hzu hz_nbr
        have hle := Finset.single_le_sum (f := colPairs R0) (fun _ _ => Nat.zero_le _) hw_in_z
        omega
    intro x
    have : R0 x w / 2 ≤ colPairs R0 w :=
      Finset.single_le_sum (f := fun x' => R0 x' w / 2) (fun _ _ => Nat.zero_le _) (mem_univ x)
    omega
  have hfar_all_pos : ∀ w : V, w ≠ u → w ∉ H.neighborFinset u → ∀ x : Fin s, 1 ≤ A0 x w := by
    intro w hwu hw_far x
    have hdz := hdv_far_zero w hwu hw_far
    have hrw : rv w = p - 1 := by have := hrv_lt w; dsimp [dv] at hdz; omega
    have hsum_R0 : ∑ y : Fin s, R0 y w = p - 1 := by
      change colMass R0 w = p - 1; rw [hR0_mass, hrw]
    have hle1 : ∀ y : Fin s, R0 y w ≤ 1 := hR0_singletons w hwu
    have hge1 : 1 ≤ R0 x w := by
      by_contra h0; push Not at h0
      have hRx0 : R0 x w = 0 := by omega
      have hrest : ∑ y ∈ univ.erase x, R0 y w ≤ (univ.erase x).card := by
        calc ∑ y ∈ univ.erase x, R0 y w ≤ ∑ _y ∈ univ.erase x, 1 := Finset.sum_le_sum fun y _ => hle1 y
          _ = (univ.erase x).card := by simp
      have hsplit := (Finset.add_sum_erase univ (fun y => R0 y w) (mem_univ x)).symm
      rw [hsplit, hRx0, zero_add] at hsum_R0
      have hcard : (univ.erase x).card = s - 1 := by
        rw [Finset.card_erase_of_mem (mem_univ x), Finset.card_univ, Fintype.card_fin]
      omega
    exact le_trans hge1 (hR0_le x w)
  have hnbr_empty_le : ∀ w ∈ H.neighborFinset u,
      (Finset.univ.filter fun x : Fin s => A0 x w = 0).card ≤ k := by
    intro w hw
    have hwu : w ≠ u := ((SimpleGraph.mem_neighborFinset H u w).mp hw).ne.symm
    have hdw := hdv_nbr_eq w hw
    have hrw : rv w = p - 1 - k := by have := hrv_lt w; dsimp [dv] at hdw; omega
    have hsum_R0 : ∑ y : Fin s, R0 y w = p - 1 - k := by
      change colMass R0 w = p - 1 - k; rw [hR0_mass, hrw]
    let posSet := Finset.univ.filter fun x : Fin s => 0 < R0 x w
    have hpos_ge : p - 1 - k ≤ posSet.card := by
      have hsum_eq : ∑ y : Fin s, R0 y w = ∑ y ∈ posSet, R0 y w := by
        symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy => by
          simp only [posSet, mem_filter, mem_univ, true_and, not_lt, Nat.le_zero] at hy; exact hy
      have hsum_le : ∑ y ∈ posSet, R0 y w ≤ posSet.card := by
        calc ∑ y ∈ posSet, R0 y w ≤ ∑ _y ∈ posSet, 1 := Finset.sum_le_sum fun y _ => hR0_singletons w hwu y
          _ = posSet.card := by simp
      omega
    have hdisj : Disjoint (Finset.univ.filter fun x : Fin s => A0 x w = 0) posSet := by
      rw [Finset.disjoint_left]; intro x hx0 hxp
      simp only [posSet, mem_filter, mem_univ, true_and] at hx0 hxp
      have := hR0_le x w; omega
    have hcard_sum : (Finset.univ.filter fun x : Fin s => A0 x w = 0).card + posSet.card ≤ s := by
      have hle := Finset.card_le_univ ((Finset.univ.filter fun x : Fin s => A0 x w = 0) ∪ posSet)
      rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hle
      exact hle
    have hdk : dv w = k := hdw
    have hk_le_p : k ≤ p - 1 := by
      have := hrv_lt w; dsimp [dv] at hdk; omega
    have hpos_ge' : p - 1 - k ≤ posSet.card := by
      have := hsum_R0; omega
    omega
  -- Contradict `hA0_bfail` by filling `b` to mass `≥ p`
  by_cases hbu : b = u
  · subst hbu
    have := hA0_bfail A0 Relation.ReflTransGen.refl
    omega
  · by_cases hbnbr : b ∈ H.neighborFinset u
    · have hadj : H.Adj u b := (SimpleGraph.mem_neighborFinset H u b).mp hbnbr
      have hdb := hdv_nbr_eq b hbnbr
      have hrb : rv b = p - 1 - k := by have := hrv_lt b; dsimp [dv] at hdb; omega
      obtain ⟨A', hr', hdst, _, _⟩ := ship_pairs_from_col H A0 hadj (k + 1) hu_pairs
      have hlt := hA0_bfail A' hr'
      have hcolb : rv b ≤ colMass A0 b := Nat.mod_le _ _
      omega
    · -- `b ∉ N[u]`: shortest walk `u - v₁ - ... - b`
      have hreach_ub : H.Reachable u b := hconn.preconnected u b
      obtain ⟨walk, hwalk_len⟩ := hreach_ub.exists_walk_length_eq_dist
      have hpath : walk.IsPath := walk.isPath_of_length_eq_dist hwalk_len
      have hfull_nodup : walk.support.Nodup := hpath.support_nodup
      have hdist_ge2 : 2 ≤ H.dist u b := by
        have hne0 : H.dist u b ≠ 0 := fun h0 =>
          hbu ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right (not_not.mpr hreach_ub)).symm
        have hne1 : H.dist u b ≠ 1 := fun h1 =>
          hbnbr ((SimpleGraph.mem_neighborFinset H u b).mpr (SimpleGraph.dist_eq_one_iff_adj.mp h1))
        omega
      have hlen_ge3 : 3 ≤ walk.support.length := by
        rw [walk.length_support]; omega
      cases walk with
      | nil => simp at hlen_ge3
      | @cons _ v₁ _ hadj_uv1 wtail =>
        simp only [SimpleGraph.Walk.support_cons, List.length_cons] at hlen_ge3
        cases wtail with
        | nil => simp at hlen_ge3
        | @cons _ v₂ _ hadj_v1v2 wtail2 =>
          let rest := v₂ :: wtail2.support.tail
          have hsup_eq : (SimpleGraph.Walk.cons hadj_uv1 (SimpleGraph.Walk.cons hadj_v1v2 wtail2)).support =
              u :: v₁ :: rest := by
            cases wtail2 <;> simp [rest, SimpleGraph.Walk.support_cons]
          have hrest_ne : rest ≠ [] := List.cons_ne_nil _ _
          have hchain : (u :: v₁ :: rest).IsChain H.Adj := by
            rw [← hsup_eq]
            have hwalk_chain : ∀ {a c : V} (p : H.Walk a c), p.support.IsChain H.Adj := by
              intro a c p
              induction p with
              | nil => simp
              | @cons x y z hxy q ih =>
                rw [SimpleGraph.Walk.support_cons]
                cases q with
                | nil => simpa using hxy
                | @cons _ w _ hyw q' =>
                  rw [SimpleGraph.Walk.support_cons] at ih ⊢
                  exact List.isChain_cons_cons.mpr ⟨hxy, ih⟩
            exact hwalk_chain _
          have hnodup : (u :: v₁ :: rest).Nodup := by rwa [← hsup_eq]
          have hv1_nbr : v₁ ∈ H.neighborFinset u :=
            (SimpleGraph.mem_neighborFinset H u v₁).mpr hadj_uv1
          have hex_row : ∃ x₀ : Fin s, (2 ≤ A0 x₀ u ∧ 1 ≤ A0 x₀ v₁) ∨ 4 ≤ A0 x₀ u := by
            by_contra hall; push Not at hall
            have hpair_zero : ∀ x : Fin s, 1 ≤ A0 x v₁ → A0 x u / 2 = 0 := fun x hx => by
              have := (hall x).1; omega
            have hpair_le1 : ∀ x : Fin s, A0 x u / 2 ≤ 1 := fun x => by
              have := (hall x).2; omega
            let emp := Finset.univ.filter fun x : Fin s => A0 x v₁ = 0
            have hsum_le : colPairs A0 u ≤ emp.card := by
              unfold colPairs
              calc ∑ x : Fin s, A0 x u / 2
                  = ∑ x ∈ emp, A0 x u / 2 := by
                      symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => by
                        have hne : A0 x v₁ ≠ 0 := by
                          intro h0; exact hx (mem_filter.mpr ⟨mem_univ x, h0⟩)
                        exact hpair_zero x (Nat.pos_of_ne_zero hne)
                _ ≤ ∑ _x ∈ emp, 1 := Finset.sum_le_sum fun x _ => hpair_le1 x
                _ = emp.card := by simp
            have hemp_le : emp.card ≤ k := hnbr_empty_le v₁ hv1_nbr
            omega
          obtain ⟨x₀, hx₀⟩ := hex_row
          let fullWalk := SimpleGraph.Walk.cons hadj_uv1 (SimpleGraph.Walk.cons hadj_v1v2 wtail2)
          have hrest_far : ∀ z ∈ rest, z ≠ u ∧ z ∉ H.neighborFinset u := by
            intro z hz
            have hzu : z ≠ u := fun h => (List.nodup_cons.mp hnodup).1 (h ▸ List.mem_cons_of_mem v₁ hz)
            have hzv1 : z ≠ v₁ := fun h =>
              (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1 (h ▸ hz)
            refine ⟨hzu, fun hznbr => ?_⟩
            have hz_sup : z ∈ fullWalk.support := by
              rw [hsup_eq]; exact List.mem_cons_of_mem u (List.mem_cons_of_mem v₁ hz)
            let p1 := fullWalk.takeUntil z hz_sup
            let p2 := fullWalk.dropUntil z hz_sup
            have hsplit_len : p1.length + p2.length = fullWalk.length := by
              have hspec := fullWalk.take_spec hz_sup
              have hl : (p1.append p2).length = fullWalk.length := congrArg SimpleGraph.Walk.length hspec
              rwa [SimpleGraph.Walk.length_append] at hl
            have hp1_ge2 : 2 ≤ p1.length := by
              have hne0 : p1.length ≠ 0 := fun h0 => hzu (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm
              have hne1 : p1.length ≠ 1 := by
                intro h1'
                have hmem_z : z ∈ p1.support := p1.end_mem_support
                have hspec := congrArg SimpleGraph.Walk.support (fullWalk.take_spec hz_sup)
                have happ : p1.support ++ p2.support.tail = fullWalk.support := by
                  rwa [SimpleGraph.Walk.support_append] at hspec
                have htake : p1.support = fullWalk.support.take (p1.length + 1) := by
                  rw [← happ, List.take_append]
                  have hlen_p1 : p1.support.length = p1.length + 1 := p1.length_support
                  simp [hlen_p1]
                rw [htake, hsup_eq, h1'] at hmem_z
                simp only [List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hmem_z
                rcases hmem_z with rfl | rfl
                · exact hzu rfl
                · exact hzv1 rfl
              omega
            have hadj_uz : H.Adj u z := (SimpleGraph.mem_neighborFinset H u z).mp hznbr
            have htri : H.dist u b ≤ p2.length + 1 := by
              let short := SimpleGraph.Walk.cons hadj_uz p2
              simpa [short] using SimpleGraph.dist_le short
            have hfl : fullWalk.length = H.dist u b := hwalk_len
            omega
          have hex_v1_ready : ∃ A1 : Mat s V, RowReach H A0 A1 ∧ 2 ≤ A1 x₀ v₁ ∧
              (∀ z ∈ rest, A1 x₀ z = A0 x₀ z) ∧ (∀ x' ≠ x₀, ∀ z, A1 x' z = A0 x' z) := by
            rcases hx₀ with ⟨hu2, hv1_1⟩ | hu4
            · let A1 := rowMove A0 x₀ u v₁
              refine ⟨A1, Relation.ReflTransGen.single (RowStep.fire hadj_uv1 hu2), ?_, ?_, ?_⟩
              · dsimp [A1, rowMove]; simp [move_dst _ hadj_uv1.ne.symm]; omega
              · intro z hz; dsimp [A1, rowMove]
                have hzu := (hrest_far z hz).1
                have hzv1 : z ≠ v₁ := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1 (h ▸ hz)
                simp [move_ne _ hzu hzv1]
              · intro x' hx' z; dsimp [A1, rowMove]; simp [hx']
            · let A1 := rowMove A0 x₀ u v₁
              have hA1u : 2 ≤ A1 x₀ u := by dsimp [A1, rowMove]; simp [move_src]; omega
              let A2 := rowMove A1 x₀ u v₁
              have hr12 : RowReach H A0 A2 :=
                Relation.ReflTransGen.tail (Relation.ReflTransGen.single (RowStep.fire hadj_uv1 (by omega)))
                  (RowStep.fire hadj_uv1 hA1u)
              refine ⟨A2, hr12, ?_, ?_, ?_⟩
              · have h1v : A1 x₀ v₁ = A0 x₀ v₁ + 1 := by
                  dsimp [A1, rowMove]; simp only [↓reduceIte, move_dst _ hadj_uv1.ne.symm]
                have h2v : A2 x₀ v₁ = A1 x₀ v₁ + 1 := by
                  dsimp [A2, rowMove]; simp only [↓reduceIte, move_dst _ hadj_uv1.ne.symm]
                omega
              · intro z hz
                have hzu := (hrest_far z hz).1
                have hzv1 : z ≠ v₁ := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1 (h ▸ hz)
                have h1z : A1 x₀ z = A0 x₀ z := by
                  dsimp [A1, rowMove]; simp only [↓reduceIte]; exact move_ne _ hzu hzv1
                have h2z : A2 x₀ z = A1 x₀ z := by
                  dsimp [A2, rowMove]; simp only [↓reduceIte]; exact move_ne _ hzu hzv1
                exact h2z.trans h1z
              · intro x' hx' z; dsimp [A2, A1, rowMove]; simp [hx']
          obtain ⟨A1, hr1, hA1_v1, hA1_rest, hA1_other⟩ := hex_v1_ready
          have hmid : ∀ z ∈ rest.dropLast, 1 ≤ A1 x₀ z := fun z hz => by
            have hz_r := List.dropLast_subset _ hz
            rw [hA1_rest z hz_r]
            exact hfar_all_pos z (hrest_far z hz_r).1 (hrest_far z hz_r).2 x₀
          obtain ⟨A2, hr2, hlast_inc, hrows_other⟩ :=
            relay_walk_in_row H A1 x₀ v₁ rest
              (List.isChain_cons_cons.mp hchain).2 hA1_v1 hmid
              (List.nodup_cons.mp hnodup).2 hrest_ne
          have hlast_eq_b : rest.getLast hrest_ne = b := by
            have hgl : fullWalk.support.getLast (SimpleGraph.Walk.support_ne_nil _) = b :=
              fullWalk.getLast_support
            have hgl_aux : ∀ (l₁ l₂ : List V) (h1 : l₁ ≠ []) (h2 : l₂ ≠ []), l₁ = l₂ →
                l₁.getLast h1 = l₂.getLast h2 := fun _ _ _ _ heq => by subst heq; rfl
            have hgl2 : (u :: v₁ :: rest).getLast (List.cons_ne_nil _ _) = b :=
              (hgl_aux _ _ _ _ hsup_eq.symm).trans hgl
            have hgl3 : (u :: v₁ :: rest).getLast (List.cons_ne_nil _ _) = rest.getLast hrest_ne := by
              rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hrest_ne]
            exact hgl3.symm.trans hgl2
          rw [hlast_eq_b] at hlast_inc
          have hb_mem : b ∈ rest := hlast_eq_b ▸ List.getLast_mem hrest_ne
          have hA1b_eq : A1 x₀ b = A0 x₀ b := hA1_rest b hb_mem
          have hcolb_ge : colMass A0 b + 1 ≤ colMass A2 b := by
            unfold colMass
            rw [← Finset.add_sum_erase univ (fun x' => A2 x' b) (mem_univ x₀),
                ← Finset.add_sum_erase univ (fun x' => A0 x' b) (mem_univ x₀)]
            have hrest_eq : ∑ x' ∈ univ.erase x₀, A2 x' b = ∑ x' ∈ univ.erase x₀, A0 x' b :=
              Finset.sum_congr rfl fun x' hx' => by
                have hne := (mem_erase.mp hx').1
                rw [hrows_other x' hne b, hA1_other x' hne b]
            rw [hrest_eq]; omega
          have hrb : rv b = p - 1 := by
            have hdb0 := hdv_far_zero b hbu hbnbr
            have hblt := hrv_lt b
            have hdb_val : dv b = p - 1 - rv b := rfl
            omega
          have hA0b : p - 1 ≤ colMass A0 b := by
            have hmod : rv b ≤ colMass A0 b := Nat.mod_le _ _
            omega
          have hlt := hA0_bfail A2 (Relation.ReflTransGen.trans hr1 hr2)
          omega

end PaperT.FibreExact
