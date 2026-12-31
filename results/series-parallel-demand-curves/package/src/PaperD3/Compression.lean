import PaperD3.Network
import Mathlib.Data.List.Sort
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Discrete convexity and sharp finite compression of pebbling demand curves
on directed two-terminal series-parallel networks.

Every valid network `N` with fixed internal stock `C` has marginal sequence
  `0^z, b_1, ..., b_E, λ, λ, ...`
with `0 < b_1 ≤ ... ≤ b_E < λ`, `E ≤ N.seriesCount`, `z ≤ N.totalInternalStock C`,
and `λ = N.minPathCost`. Both parallel merge and series composition operate
directly on the compressed representation in linear time in the child descriptions
(using monotone cursors and direct multiplication/division on the tails). -/

namespace PaperD3

/-- Finite compressed representation `(z, [b_1, ..., b_E], λ)` of an eventually
linear, discrete-convex pebbling demand curve with marginal sequence
`0^z, b_1, ..., b_E, λ, λ, ...`. -/
structure CompressedCurve where
  zeros : ℕ
  mid : List ℕ
  tail : ℕ
  deriving DecidableEq, Repr

namespace CompressedCurve

/-- Structural invariant of a canonical compressed demand curve. -/
def WellFormed (c : CompressedCurve) : Prop :=
  2 ≤ c.tail ∧
  c.mid.Pairwise (· ≤ ·) ∧
  ∀ b ∈ c.mid, 0 < b ∧ b < c.tail

/-- Zero-indexed marginal cost `ΔF(i+1) = F(i+1) - F(i)`. -/
def marginal (c : CompressedCurve) (i : ℕ) : ℕ :=
  if i < c.zeros then 0
  else match c.mid[i - c.zeros]? with
    | some b => b
    | none => c.tail

/-- Prefix sum of the first `n` elements of a list. -/
def sumTake : List ℕ → ℕ → ℕ
  | [], _ => 0
  | _, 0 => 0
  | x :: xs, n + 1 => x + sumTake xs n

/-- Cumulative demand `F(q) = ∑_{i < q} marginal c i`. -/
def eval (c : CompressedCurve) (q : ℕ) : ℕ :=
  (Finset.range q).sum c.marginal

/-- Direct compressed evaluator using list prefix sums and tail multiplication. -/
def evalFast (c : CompressedCurve) (q : ℕ) : ℕ :=
  if q ≤ c.zeros then 0
  else
    let r := q - c.zeros
    if r ≤ c.mid.length then sumTake c.mid r
    else c.mid.sum + (r - c.mid.length) * c.tail

lemma sumTake_eq_sum_range (xs : List ℕ) (n : ℕ) (hn : n ≤ xs.length) :
    sumTake xs n = (Finset.range n).sum (fun i => xs[i]?.getD 0) := by
  induction xs generalizing n with
  | nil =>
    cases n with
    | zero => simp [sumTake]
    | succ k => simp at hn
  | cons x xs ih =>
    cases n with
    | zero => simp [sumTake]
    | succ k =>
      simp only [sumTake, Finset.sum_range_succ']
      simp only [List.length_cons] at hn
      rw [ih k (by omega)]
      simp [Nat.add_comm]

lemma sumTake_self (xs : List ℕ) : sumTake xs xs.length = xs.sum := by
  induction xs with
  | nil => simp [sumTake]
  | cons x xs ih => simp [sumTake, ih]

lemma eval_eq_zero_of_le (c : CompressedCurve) {q : ℕ} (hq : q ≤ c.zeros) :
    c.eval q = 0 := by
  simp only [eval]
  apply Finset.sum_eq_zero
  intro i hi
  have : i < c.zeros := by have := Finset.mem_range.mp hi; omega
  simp [marginal, this]

lemma eval_succ (c : CompressedCurve) (q : ℕ) :
    c.eval (q + 1) = c.eval q + c.marginal q := by
  simp [eval, Finset.sum_range_succ]

lemma eval_zero (c : CompressedCurve) : c.eval 0 = 0 := by
  simp [eval]

lemma eval_shift_tail (c : CompressedCurve) (q : ℕ) :
    c.eval (c.zeros + q) =
      if q ≤ c.mid.length then sumTake c.mid q
      else c.mid.sum + (q - c.mid.length) * c.tail := by
  unfold eval
  rw [Finset.sum_range_add]
  have hz : (Finset.range c.zeros).sum c.marginal = 0 := by
    apply Finset.sum_eq_zero
    intro i hi; simp [marginal, Finset.mem_range.mp hi]
  rw [hz, Nat.zero_add]
  have hm : ∀ j, c.marginal (c.zeros + j) = (c.mid[j]?).getD c.tail := by
    intro j; simp [marginal]; cases c.mid[j]? <;> rfl
  simp_rw [hm]
  by_cases hr : q ≤ c.mid.length
  · simp only [hr, ↓reduceIte]
    rw [sumTake_eq_sum_range c.mid q hr]
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : j < c.mid.length := lt_of_lt_of_le (Finset.mem_range.mp hj) hr
    simp [hjlt]
  · simp only [hr, ↓reduceIte]
    have split2 := Finset.sum_range_add (fun j => (c.mid[j]?).getD c.tail)
      c.mid.length (q - c.mid.length)
    rw [show c.mid.length + (q - c.mid.length) = q by omega] at split2
    rw [split2]
    have hleft : (Finset.range c.mid.length).sum (fun j => (c.mid[j]?).getD c.tail) = c.mid.sum := by
      rw [← sumTake_self c.mid, sumTake_eq_sum_range c.mid c.mid.length le_rfl]
      apply Finset.sum_congr rfl
      intro j hj; simp [Finset.mem_range.mp hj]
    have hright : (Finset.range (q - c.mid.length)).sum
        (fun j => (c.mid[c.mid.length + j]?).getD c.tail) =
        (q - c.mid.length) * c.tail := by
      have : ∀ j, (c.mid[c.mid.length + j]?).getD c.tail = c.tail := by
        intro j
        have hnone : c.mid[c.mid.length + j]? = none := List.getElem?_eq_none (by omega)
        simp
      simp_rw [this]
      simp [Finset.sum_const]
    rw [hleft, hright]

lemma evalFast_eq_eval (c : CompressedCurve) (q : ℕ) :
    c.evalFast q = c.eval q := by
  unfold evalFast
  by_cases hq : q ≤ c.zeros
  · simp only [hq, ↓reduceIte]
    exact (eval_eq_zero_of_le c hq).symm
  · simp only [hq, ↓reduceIte]
    have heq := eval_shift_tail c (q - c.zeros)
    rw [show c.zeros + (q - c.zeros) = q by omega] at heq
    exact heq.symm

lemma eval_mono (c : CompressedCurve) : Monotone c.eval := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => rw [eval_succ]; omega

lemma marginal_mono {c : CompressedCurve} (hw : c.WellFormed) : Monotone c.marginal := by
  rcases hw with ⟨_, hsorted, hbdd⟩
  intro i j hij
  simp only [marginal]
  split_ifs with h1 h2
  · exact le_rfl
  · cases c.mid[j - c.zeros]? <;> omega
  · omega
  · match hm1 : c.mid[i - c.zeros]?, hm2 : c.mid[j - c.zeros]? with
    | some a, some b =>
      have hi : i - c.zeros < c.mid.length := (List.getElem?_eq_some_iff.mp hm1).1
      have hj : j - c.zeros < c.mid.length := (List.getElem?_eq_some_iff.mp hm2).1
      rw [List.getElem?_eq_getElem hi] at hm1
      rw [List.getElem?_eq_getElem hj] at hm2
      injection hm1 with ha; injection hm2 with hb
      subst ha; subst hb
      by_cases heq : i - c.zeros = j - c.zeros
      · simp [heq]
      · exact List.pairwise_iff_getElem.mp hsorted (i - c.zeros) (j - c.zeros) hi hj (by omega)
    | some a, none =>
      exact le_of_lt (hbdd a (List.mem_of_getElem? hm1)).2
    | none, some b =>
      have hge : c.mid.length ≤ i - c.zeros := List.getElem?_eq_none_iff.mp hm1
      have hlt : j - c.zeros < c.mid.length := (List.getElem?_eq_some_iff.mp hm2).1
      omega
    | none, none => exact le_rfl

lemma marginal_le_tail {c : CompressedCurve} (hw : c.WellFormed) (i : ℕ) :
    c.marginal i ≤ c.tail := by
  simp only [marginal]
  split_ifs
  · omega
  · match hm : c.mid[i - c.zeros]? with
    | some b => exact le_of_lt (hw.2.2 b (List.mem_of_getElem? hm)).2
    | none => exact le_rfl

lemma marginal_pos_iff {c : CompressedCurve} (hw : c.WellFormed) (i : ℕ) :
    0 < c.marginal i ↔ c.zeros ≤ i := by
  simp only [marginal]
  split_ifs with h
  · constructor
    · intro h0; exact absurd h0 (Nat.lt_irrefl 0)
    · intro hle; omega
  · constructor
    · intro _; omega
    · intro _
      match hm : c.mid[i - c.zeros]? with
      | some b => exact (hw.2.2 b (List.mem_of_getElem? hm)).1
      | none => exact lt_of_lt_of_le (by omega : 0 < 2) hw.1

lemma marginal_lt_tail_iff {c : CompressedCurve} (hw : c.WellFormed) (i : ℕ) :
    c.marginal i < c.tail ↔ i < c.zeros + c.mid.length := by
  simp only [marginal]
  split_ifs with h
  · have := hw.1; exact ⟨fun _ => by omega, fun _ => by omega⟩
  · match hm : c.mid[i - c.zeros]? with
    | some b =>
      have hlt : i - c.zeros < c.mid.length := (List.getElem?_eq_some_iff.mp hm).1
      have hb := (hw.2.2 b (List.mem_of_getElem? hm)).2
      exact ⟨fun _ => by omega, fun _ => hb⟩
    | none =>
      have hge : c.mid.length ≤ i - c.zeros := List.getElem?_eq_none_iff.mp hm
      exact ⟨fun h0 => absurd h0 (Nat.lt_irrefl _), fun hlt => by omega⟩

lemma eval_le_mul_tail {c : CompressedCurve} (hw : c.WellFormed) (q : ℕ) :
    c.eval q ≤ q * c.tail := by
  unfold eval
  calc (Finset.range q).sum c.marginal
      ≤ (Finset.range q).sum (fun _ => c.tail) :=
        Finset.sum_le_sum (fun i _ => marginal_le_tail hw i)
    _ = q * c.tail := by simp [Finset.sum_const]

lemma eval_eq_zero_iff {c : CompressedCurve} (hw : c.WellFormed) (q : ℕ) :
    c.eval q = 0 ↔ q ≤ c.zeros := by
  constructor
  · intro h
    by_contra hgt
    have hpos : 0 < c.marginal c.zeros := (marginal_pos_iff hw c.zeros).mpr le_rfl
    have hle : c.eval (c.zeros + 1) ≤ c.eval q := eval_mono c (by omega)
    rw [eval_succ] at hle
    omega
  · exact eval_eq_zero_of_le c

/-! ### Edge curve -/

/-- Compressed demand curve for a single directed arc of cost `a ≥ 2`. -/
def edgeCurve (a : ℕ) : CompressedCurve := ⟨0, [], a⟩

lemma edgeCurve_wellFormed {a : ℕ} (ha : 2 ≤ a) : (edgeCurve a).WellFormed :=
  ⟨ha, List.Pairwise.nil, fun _ h => by cases h⟩

lemma edgeCurve_eval (a q : ℕ) : (edgeCurve a).eval q = a * q := by
  have : ∀ i, (edgeCurve a).marginal i = a := fun i => by simp [marginal, edgeCurve]
  simp [eval, this, Nat.mul_comm]

/-! ### Two-cursor merge theorem for nondecreasing sequences -/

/-- Merge two sequences starting at cursors `(i, j)`, returning the `n`-th element
(0-indexed) of the nondecreasing merge. -/
def mergeSeq (f g : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | i, j, 0 => min (f i) (g j)
  | i, j, n + 1 =>
    if f i ≤ g j then mergeSeq f g (i + 1) j n
    else mergeSeq f g i (j + 1) n

/-- Final cursor pair after taking `n` elements from the greedy merge of `f, g`. -/
def mergeCursors (f g : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | i, j, 0 => (i, j)
  | i, j, n + 1 =>
    if f i ≤ g j then mergeCursors f g (i + 1) j n
    else mergeCursors f g i (j + 1) n

lemma mergeCursors_spec {f g : ℕ → ℕ} (hf : Monotone f) (hg : Monotone g) :
    ∀ n i j,
      let (i', j') := mergeCursors f g i j n
      i ≤ i' ∧ j ≤ j' ∧ i' + j' = i + j + n ∧
      (∀ a, i ≤ a → a < i' → f a ≤ g j') ∧
      (∀ b, j ≤ b → b < j' → g b ≤ f i') ∧
      ((Finset.range n).sum (mergeSeq f g i j) +
        (Finset.range i).sum f + (Finset.range j).sum g =
        (Finset.range i').sum f + (Finset.range j').sum g) := by
  intro n
  induction n with
  | zero =>
    intro i j
    refine ⟨le_rfl, le_rfl, by simp, fun a h1 h2 => by omega, fun b h1 h2 => by omega, by simp⟩
  | succ n ih =>
    intro i j
    by_cases hle : f i ≤ g j
    · simp only [mergeCursors, hle, ↓reduceIte]
      have hih := ih (i + 1) j
      rcases hcur : mergeCursors f g (i + 1) j n with ⟨i', j'⟩
      simp only [hcur] at hih ⊢
      rcases hih with ⟨hi, hj, hsum, hfa, hgb, hcost⟩
      refine ⟨by omega, hj, by omega, ?_, hgb, ?_⟩
      · intro a ha1 ha2
        by_cases heq : a = i
        · subst heq; exact le_trans hle (hg hj)
        · exact hfa a (by omega) ha2
      · rw [Finset.sum_range_succ']
        simp only [mergeSeq, hle, ↓reduceIte, Nat.min_eq_left hle]
        rw [Finset.sum_range_succ] at hcost
        have heq_s : (Finset.range n).sum (fun k => mergeSeq f g (i + 1) j k) =
            (Finset.range n).sum (mergeSeq f g (i + 1) j) := rfl
        have heq_f : (Finset.range i).sum f = ∑ x ∈ Finset.range i, f x := rfl
        rw [heq_s, heq_f]
        omega
    · simp only [mergeCursors, hle, ↓reduceIte]
      have hlt : g j < f i := lt_of_not_ge hle
      have hih := ih i (j + 1)
      rcases hcur : mergeCursors f g i (j + 1) n with ⟨i', j'⟩
      simp only [hcur] at hih ⊢
      rcases hih with ⟨hi, hj, hsum, hfa, hgb, hcost⟩
      refine ⟨hi, by omega, by omega, hfa, ?_, ?_⟩
      · intro b hb1 hb2
        by_cases heq : b = j
        · subst heq; exact le_trans (le_of_lt hlt) (hf hi)
        · exact hgb b (by omega) hb2
      · rw [Finset.sum_range_succ']
        simp only [mergeSeq, hle, ↓reduceIte, Nat.min_eq_right (le_of_lt hlt)]
        rw [Finset.sum_range_succ] at hcost
        have heq_s : (Finset.range n).sum (fun k => mergeSeq f g i (j + 1) k) =
            (Finset.range n).sum (mergeSeq f g i (j + 1)) := rfl
        have heq_g : (Finset.range j).sum g = ∑ x ∈ Finset.range j, g x := rfl
        rw [heq_s, heq_g]
        omega

lemma sum_Ico_le_of_bound {f : ℕ → ℕ} {a b B : ℕ} (h : ∀ x, a ≤ x → x < b → f x ≤ B) :
    (Finset.range b).sum f ≤ (Finset.range a).sum f + (b - a) * B := by
  by_cases hab : a ≤ b
  · have hsplit := Finset.sum_range_add f a (b - a)
    rw [show a + (b - a) = b by omega] at hsplit
    rw [hsplit]
    have hb : (Finset.range (b - a)).sum (fun k => f (a + k)) ≤ (b - a) * B :=
      calc (Finset.range (b - a)).sum (fun k => f (a + k))
          ≤ (Finset.range (b - a)).sum (fun _ => B) :=
            Finset.sum_le_sum (fun k hk => h (a + k) (by omega) (by have := Finset.mem_range.mp hk; omega))
        _ = (b - a) * B := by simp [Finset.sum_const]
    exact Nat.add_le_add_left hb _
  · calc (Finset.range b).sum f
        ≤ (Finset.range a).sum f := by
          apply Finset.sum_le_sum_of_subset
          intro x hx; simp only [Finset.mem_range] at hx ⊢; omega
      _ ≤ (Finset.range a).sum f + (b - a) * B := Nat.le_add_right _ _

lemma sum_Ico_ge_of_bound {f : ℕ → ℕ} {a b B : ℕ} (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x < b → B ≤ f x) :
    (Finset.range a).sum f + (b - a) * B ≤ (Finset.range b).sum f := by
  have hsplit := Finset.sum_range_add f a (b - a)
  rw [show a + (b - a) = b by omega] at hsplit
  rw [hsplit]
  have hb : (b - a) * B ≤ (Finset.range (b - a)).sum (fun k => f (a + k)) :=
    calc (b - a) * B
        = (Finset.range (b - a)).sum (fun _ => B) := by simp [Finset.sum_const]
      _ ≤ (Finset.range (b - a)).sum (fun k => f (a + k)) :=
          Finset.sum_le_sum (fun k hk => h (a + k) (by omega) (by have := Finset.mem_range.mp hk; omega))
  exact Nat.add_le_add_left hb _

/-- The prefix sum of `mergeSeq` attains the exact min-plus convolution of any two
nondecreasing sequences. -/
theorem sum_mergeSeq_eq_inf {f g : ℕ → ℕ} (hf : Monotone f) (hg : Monotone g) (q : ℕ) :
    (Finset.range q).sum (mergeSeq f g 0 0) =
      (Finset.range (q + 1)).inf' (by simp)
        (fun i => (Finset.range i).sum f + (Finset.range (q - i)).sum g) := by
  have hspec := mergeCursors_spec hf hg q 0 0
  rcases hcur : mergeCursors f g 0 0 q with ⟨i0, j0⟩
  simp only [hcur, Finset.range_zero, Finset.sum_empty, Nat.add_zero, Nat.zero_le, true_and] at hspec
  rcases hspec with ⟨hsum, hfa, hgb, hcost⟩
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro i hi
    have hiq : i ≤ q := by have := Finset.mem_range.mp hi; omega
    let j := q - i
    change (Finset.range q).sum (mergeSeq f g 0 0) ≤ (Finset.range i).sum f + (Finset.range j).sum g
    rw [hcost]
    by_cases hle : i ≤ i0
    · have hj : j0 ≤ j := by omega
      have h1 := sum_Ico_le_of_bound (f := f) (a := i) (b := i0) (B := g j0) (fun x _ hx2 => hfa x trivial hx2)
      have h2 := sum_Ico_ge_of_bound (f := g) (a := j0) (b := j) (B := g j0) hj (fun x hx1 _ => hg hx1)
      have heq : i0 - i = j - j0 := by omega
      rw [heq] at h1
      calc (Finset.range i0).sum f + (Finset.range j0).sum g
          ≤ ((Finset.range i).sum f + (j - j0) * g j0) + (Finset.range j0).sum g :=
            Nat.add_le_add_right h1 _
        _ = (Finset.range i).sum f + ((Finset.range j0).sum g + (j - j0) * g j0) := by omega
        _ ≤ (Finset.range i).sum f + (Finset.range j).sum g := Nat.add_le_add_left h2 _
    · have hi' : i0 ≤ i := by omega
      have hj : j ≤ j0 := by omega
      have h1 := sum_Ico_ge_of_bound (f := f) (a := i0) (b := i) (B := f i0) hi' (fun x hx1 _ => hf hx1)
      have h2 := sum_Ico_le_of_bound (f := g) (a := j) (b := j0) (B := f i0) (fun x _ hx2 => hgb x trivial hx2)
      have heq : i - i0 = j0 - j := by omega
      rw [heq] at h1
      calc (Finset.range i0).sum f + (Finset.range j0).sum g
          ≤ (Finset.range i0).sum f + ((Finset.range j).sum g + (j0 - j) * f i0) :=
            Nat.add_le_add_left h2 _
        _ = ((Finset.range i0).sum f + (j0 - j) * f i0) + (Finset.range j).sum g := by omega
        _ ≤ (Finset.range i).sum f + (Finset.range j).sum g := Nat.add_le_add_right h1 _
  · have hi0 : i0 ∈ Finset.range (q + 1) := by simp; omega
    have hj0 : q - i0 = j0 := by omega
    calc (Finset.range (q + 1)).inf' (by simp)
            (fun i => (Finset.range i).sum f + (Finset.range (q - i)).sum g)
        ≤ (Finset.range i0).sum f + (Finset.range (q - i0)).sum g := Finset.inf'_le _ hi0
      _ = (Finset.range q).sum (mergeSeq f g 0 0) := by rw [hj0, hcost]

lemma mergeSeq_ge_right {f g : ℕ → ℕ} {t : ℕ} (hg_mono : Monotone g)
    (hg : ∀ j, g j ≤ t) :
    ∀ n i j, (∀ x, i ≤ x → t ≤ f x) → mergeSeq f g i j n = g (j + n) := by
  intro n; induction n with
  | zero =>
    intro i j hfi; simp only [mergeSeq, Nat.add_zero]
    exact min_eq_right (le_trans (hg j) (hfi i le_rfl))
  | succ n ih =>
    intro i j hfi; simp only [mergeSeq]
    by_cases hle : f i ≤ g j
    · simp only [hle, ↓reduceIte]
      have hgj : g j = t := le_antisymm (hg j) (le_trans (hfi i le_rfl) hle)
      have hnext : g (j + n) = t := le_antisymm (hg _) (hgj ▸ hg_mono (Nat.le_add_right j n))
      have hsucc : g (j + (n + 1)) = t := le_antisymm (hg _) (hgj ▸ hg_mono (Nat.le_add_right j (n + 1)))
      rw [ih (i + 1) j (fun x hx => hfi x (by omega)), hnext, hsucc]
    · simp only [hle, ↓reduceIte]
      rw [ih i (j + 1) hfi]
      congr 1; omega

lemma mergeSeq_ge_left {f g : ℕ → ℕ} {t : ℕ} (hf_mono : Monotone f)
    (hf : ∀ i, f i ≤ t) :
    ∀ n i j, (∀ y, j ≤ y → t ≤ g y) → mergeSeq f g i j n = f (i + n) := by
  intro n; induction n with
  | zero =>
    intro i j hgj; simp only [mergeSeq, Nat.add_zero]
    exact min_eq_left (le_trans (hf i) (hgj j le_rfl))
  | succ n ih =>
    intro i j hgj; simp only [mergeSeq]
    by_cases hle : f i ≤ g j
    · simp only [hle, ↓reduceIte]
      rw [ih (i + 1) j hgj]
      congr 1; omega
    · simp only [hle, ↓reduceIte]
      have hfi : f i = t := le_antisymm (hf i) (le_trans (hgj j le_rfl) (le_of_not_ge hle))
      have hnext : f (i + n) = t := le_antisymm (hf _) (hfi ▸ hf_mono (Nat.le_add_right i n))
      have hsucc : f (i + (n + 1)) = t := le_antisymm (hf _) (hfi ▸ hf_mono (Nat.le_add_right i (n + 1)))
      rw [ih i (j + 1) (fun y hy => hgj y (by omega)), hnext, hsucc]

lemma mergeSeq_min_cap_right {f g : ℕ → ℕ} {t : ℕ} (hf : Monotone f) (hg_mono : Monotone g)
    (hg : ∀ j, g j ≤ t) :
    ∀ n i j, mergeSeq f g i j n = mergeSeq (fun x => min (f x) t) g i j n := by
  intro n; induction n with
  | zero =>
    intro i j; simp only [mergeSeq]
    exact le_antisymm (le_min (le_min (min_le_left _ _) (le_trans (min_le_right _ _) (hg j))) (min_le_right _ _))
      (le_min (le_trans (min_le_left _ _) (min_le_left _ _)) (min_le_right _ _))
  | succ n ih =>
    intro i j; simp only [mergeSeq]
    by_cases hft : f i < t
    · have hm : min (f i) t = f i := min_eq_left (le_of_lt hft)
      simp only [hm]
      split_ifs <;> [exact ih (i + 1) j; exact ih i (j + 1)]
    · have hge : ∀ x, i ≤ x → t ≤ f x := fun x hx => le_trans (by omega : t ≤ f i) (hf hx)
      have hge' : ∀ x, i ≤ x → t ≤ min (f x) t := fun x hx => le_min (hge x hx) le_rfl
      have hl : mergeSeq f g i j (n + 1) = g (j + (n + 1)) := mergeSeq_ge_right hg_mono hg (n + 1) i j hge
      have hr : mergeSeq (fun x => min (f x) t) g i j (n + 1) = g (j + (n + 1)) :=
        mergeSeq_ge_right hg_mono hg (n + 1) i j hge'
      simp only [mergeSeq] at hl hr
      rw [hl, hr]

lemma mergeSeq_min_cap_left {f g : ℕ → ℕ} {t : ℕ} (hg : Monotone g) (hf_mono : Monotone f)
    (hf : ∀ i, f i ≤ t) :
    ∀ n i j, mergeSeq f g i j n = mergeSeq f (fun y => min (g y) t) i j n := by
  intro n; induction n with
  | zero =>
    intro i j; simp only [mergeSeq]
    exact le_antisymm
      (le_min (min_le_left _ _) (le_min (min_le_right _ _) (le_trans (min_le_left _ _) (hf i))))
      (le_min (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  | succ n ih =>
    intro i j; simp only [mergeSeq]
    by_cases hgt : g j < t
    · have hm : min (g j) t = g j := min_eq_left (le_of_lt hgt)
      simp only [hm]
      split_ifs <;> [exact ih (i + 1) j; exact ih i (j + 1)]
    · have hge : ∀ y, j ≤ y → t ≤ g y := fun y hy => le_trans (by omega : t ≤ g j) (hg hy)
      have hge' : ∀ y, j ≤ y → t ≤ min (g y) t := fun y hy => le_min (hge y hy) le_rfl
      have hl : mergeSeq f g i j (n + 1) = f (i + (n + 1)) := mergeSeq_ge_left hf_mono hf (n + 1) i j hge
      have hr : mergeSeq f (fun y => min (g y) t) i j (n + 1) = f (i + (n + 1)) :=
        mergeSeq_ge_left hf_mono hf (n + 1) i j hge'
      simp only [mergeSeq] at hl hr
      rw [hl, hr]

lemma mergeSeq_shift_zeros (f g : ℕ → ℕ) (zA zB : ℕ)
    (hf0 : ∀ i < zA, f i = 0) (hg0 : ∀ j < zB, g j = 0)
    (hfpos : ∀ i, zA ≤ i → 0 < f i) (hgpos : ∀ j, zB ≤ j → 0 < g j) (n : ℕ) :
    mergeSeq f g 0 0 n =
      if n < zA + zB then 0
      else mergeSeq (fun i => f (zA + i)) (fun j => g (zB + j)) 0 0 (n - (zA + zB)) := by
  have hgen : ∀ (k ka kb i j m : ℕ), ka + kb = k →
      (∀ x, i ≤ x → x < i + ka → f x = 0) →
      (∀ y, j ≤ y → y < j + kb → g y = 0) →
      (∀ x, i + ka ≤ x → 0 < f x) →
      (∀ y, j + kb ≤ y → 0 < g y) →
      mergeSeq f g i j m =
        if m < ka + kb then 0
        else mergeSeq f g (i + ka) (j + kb) (m - (ka + kb)) := by
    intro k; induction k with
    | zero =>
      intro ka kb i j m hk _ _ _ _
      have ha : ka = 0 := by omega
      have hb : kb = 0 := by omega
      subst ha; subst hb; simp
    | succ k ih =>
      intro ka kb i j m hk hfi hgj hfp hgp
      cases m with
      | zero =>
        simp only [mergeSeq, show 0 < ka + kb by omega, ↓reduceIte]
        cases ka with
        | zero =>
          have h0 : g j = 0 := hgj j le_rfl (by omega)
          omega
        | succ ka' =>
          have h0 : f i = 0 := hfi i le_rfl (by omega)
          omega
      | succ m' =>
        cases ka with
        | zero =>
          have hfp' : 0 < f i := hfp i (by omega)
          have h0 : g j = 0 := hgj j le_rfl (by omega)
          have hnot : ¬(f i ≤ g j) := by omega
          simp only [mergeSeq, hnot, ↓reduceIte]
          have hrec := ih 0 (kb - 1) i (j + 1) m' (by omega)
            (fun x hx1 hx2 => by omega)
            (fun y hy1 hy2 => hgj y (by omega) (by omega))
            (by simpa using hfp)
            (fun y hy => hgp y (by omega))
          rw [hrec]
          simp only [show m' < 0 + (kb - 1) ↔ m' + 1 < 0 + kb by omega,
            show j + 1 + (kb - 1) = j + kb by omega,
            show m' - (0 + (kb - 1)) = m' + 1 - (0 + kb) by omega, Nat.add_zero]
        | succ ka' =>
          have h0 : f i = 0 := hfi i le_rfl (by omega)
          have hle : f i ≤ g j := by omega
          simp only [mergeSeq, hle, ↓reduceIte]
          have hrec := ih ka' kb (i + 1) j m' (by omega)
            (fun x hx1 hx2 => hfi x (by omega) (by omega))
            hgj
            (fun x hx => hfp x (by omega))
            hgp
          rw [hrec]
          simp only [show m' < ka' + kb ↔ m' + 1 < ka' + 1 + kb by omega,
            show i + 1 + ka' = i + (ka' + 1) by omega,
            show m' - (ka' + kb) = m' + 1 - (ka' + 1 + kb) by omega]
  rw [hgen (zA + zB) zA zB 0 0 n rfl (by simpa using hf0) (by simpa using hg0)
    (by simpa using hfpos) (by simpa using hgpos)]
  split_ifs
  · rfl
  · have hshift : ∀ r i j, mergeSeq f g (zA + i) (zB + j) r =
        mergeSeq (fun x => f (zA + x)) (fun y => g (zB + y)) i j r := by
      intro r; induction r with
      | zero => intro i j; simp [mergeSeq]
      | succ r ihr =>
        intro i j; simp only [mergeSeq]
        split_ifs
        · simpa [Nat.add_assoc] using ihr (i + 1) j
        · simpa [Nat.add_assoc] using ihr i (j + 1)
    simpa using hshift (n - (zA + zB)) 0 0

/-! ### Parallel merge directly on compressed curves -/

/-- Sorted merge of two nondecreasing lists, retaining only entries strictly below `t`. -/
def mergeLt (t : ℕ) : List ℕ → List ℕ → List ℕ
  | [], ys => ys.takeWhile (· < t)
  | xs, [] => xs.takeWhile (· < t)
  | x :: xs, y :: ys =>
    if x ≤ y then
      if x < t then x :: mergeLt t xs (y :: ys) else []
    else
      if y < t then y :: mergeLt t (x :: xs) ys else []

lemma takeWhile_lt_mem_lt (t : ℕ) (xs : List ℕ) {b : ℕ} (hb : b ∈ xs.takeWhile (· < t)) : b < t := by
  induction xs with
  | nil => cases hb
  | cons x xs ih =>
    simp only [List.takeWhile_cons] at hb
    by_cases hxt : x < t
    · simp only [hxt, decide_true, ↓reduceIte, List.mem_cons] at hb
      rcases hb with rfl | h'; exact hxt; exact ih h'
    · simp only [hxt, decide_false, Bool.false_eq_true, ↓reduceIte] at hb; cases hb

lemma mergeLt_length_le (t : ℕ) (xs ys : List ℕ) :
    (mergeLt t xs ys).length ≤ xs.length + ys.length := by
  induction xs generalizing ys with
  | nil =>
    simp only [mergeLt, List.length_nil, Nat.zero_add]
    exact (List.takeWhile_sublist _).length_le
  | cons x xs ihx =>
    induction ys with
    | nil =>
      simp only [mergeLt, List.length_nil, Nat.add_zero]
      exact (List.takeWhile_sublist _).length_le
    | cons y ys ihy =>
      simp only [mergeLt]
      split_ifs
      · simp only [List.length_cons]
        have := ihx (y :: ys); simp only [List.length_cons] at this; omega
      · simp
      · simp only [List.length_cons]
        simp only [List.length_cons] at ihy; omega
      · simp

lemma mergeLt_mem_lt (t : ℕ) (xs ys : List ℕ) {b : ℕ} (hb : b ∈ mergeLt t xs ys) : b < t := by
  induction xs generalizing ys with
  | nil =>
    simp only [mergeLt] at hb
    exact takeWhile_lt_mem_lt t ys hb
  | cons x xs ihx =>
    induction ys with
    | nil =>
      simp only [mergeLt] at hb
      exact takeWhile_lt_mem_lt t (x :: xs) hb
    | cons y ys ihy =>
      simp only [mergeLt] at hb
      split_ifs at hb with hxy hx hy
      · simp only [List.mem_cons] at hb
        rcases hb with rfl | h; exact hx; exact ihx (y :: ys) h
      · cases hb
      · simp only [List.mem_cons] at hb
        rcases hb with rfl | h; exact hy; exact ihy h
      · cases hb

lemma mergeLt_mem_orig (t : ℕ) (xs ys : List ℕ) {b : ℕ} (hb : b ∈ mergeLt t xs ys) :
    b ∈ xs ∨ b ∈ ys := by
  induction xs generalizing ys with
  | nil =>
    simp only [mergeLt] at hb
    exact Or.inr ((List.takeWhile_sublist _).subset hb)
  | cons x xs ihx =>
    induction ys with
    | nil =>
      simp only [mergeLt] at hb
      exact Or.inl ((List.takeWhile_sublist _).subset hb)
    | cons y ys ihy =>
      simp only [mergeLt] at hb
      split_ifs at hb with hxy hx hy
      · simp only [List.mem_cons] at hb
        rcases hb with rfl | h
        · exact Or.inl (by simp)
        · rcases ihx (y :: ys) h with h1 | h2
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr h2
      · cases hb
      · simp only [List.mem_cons] at hb
        rcases hb with rfl | h
        · exact Or.inr (by simp)
        · rcases ihy h with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_of_mem _ h2)
      · cases hb

lemma mergeLt_pairwise (t : ℕ) {xs ys : List ℕ}
    (hx : xs.Pairwise (· ≤ ·)) (hy : ys.Pairwise (· ≤ ·)) :
    (mergeLt t xs ys).Pairwise (· ≤ ·) := by
  induction xs generalizing ys with
  | nil =>
    simp only [mergeLt]
    exact hy.sublist (List.takeWhile_sublist _)
  | cons x xs ihx =>
    induction ys with
    | nil =>
      simp only [mergeLt]
      exact hx.sublist (List.takeWhile_sublist _)
    | cons y ys ihy =>
      simp only [mergeLt]
      rw [List.pairwise_cons] at hx hy
      split_ifs with hxy hxt hyt
      · rw [List.pairwise_cons]
        refine ⟨fun b hb => ?_, ihx hx.2 (List.pairwise_cons.mpr hy)⟩
        rcases mergeLt_mem_orig t xs (y :: ys) hb with h1 | h2
        · exact hx.1 b h1
        · simp only [List.mem_cons] at h2
          rcases h2 with rfl | h2'
          · exact hxy
          · exact le_trans hxy (hy.1 b h2')
      · exact List.Pairwise.nil
      · rw [List.pairwise_cons]
        refine ⟨fun b hb => ?_, ihy hy.2⟩
        rcases mergeLt_mem_orig t (x :: xs) ys hb with h1 | h2
        · simp only [List.mem_cons] at h1
          rcases h1 with rfl | h1'
          · omega
          · exact le_trans (by omega) (hx.1 b h1')
        · exact hy.1 b h2
      · exact List.Pairwise.nil

lemma getElem_mergeLt_eq_mergeSeq (t : ℕ) :
    ∀ (xs ys : List ℕ) (n : ℕ),
      xs.Pairwise (· ≤ ·) → ys.Pairwise (· ≤ ·) →
      ((mergeLt t xs ys)[n]?).getD t =
        mergeSeq (fun i => min ((xs[i]?).getD t) t) (fun j => min ((ys[j]?).getD t) t) 0 0 n := by
  have const_t : ∀ {f g : ℕ → ℕ}, (∀ i, f i = t) → (∀ j, g j = t) →
      ∀ m i j, mergeSeq f g i j m = t := by
    intro f g hf hg m; induction m with
    | zero => intro i j; simp [mergeSeq, hf, hg]
    | succ m ihm => intro i j; simp [mergeSeq, ihm]
  intro xs ys n
  induction n generalizing xs ys with
  | zero =>
    intro hx hy
    cases xs with
    | nil =>
      cases ys with
      | nil => simp [mergeLt, mergeSeq]
      | cons y ys =>
    · simp only [mergeLt, List.takeWhile_cons, mergeSeq, List.getElem?_nil,
          Option.getD_none, List.getElem?_cons_zero, Option.getD_some]
      by_cases hyt : y < t
      · simp [hyt, le_of_lt hyt]
      · simp [hyt]
        omega
    | cons x xs =>
      cases ys with
      | nil =>
        simp only [mergeLt, List.takeWhile_cons, mergeSeq, List.getElem?_nil,
          Option.getD_none, List.getElem?_cons_zero, Option.getD_some]
        by_cases hxt : x < t
        · simp [hxt]; omega
        · simp [hxt]; omega
      | cons y ys =>
        simp only [mergeLt, mergeSeq, List.getElem?_cons_zero, Option.getD_some]
        split_ifs <;> simp <;> omega
  | succ n ih =>
    intro hx hy
    have shift_l : ∀ (x : ℕ) (xs ys : List ℕ),
        mergeSeq (fun i => min (((x :: xs)[i]?).getD t) t) (fun j => min ((ys[j]?).getD t) t) 1 0 n =
        mergeSeq (fun i => min ((xs[i]?).getD t) t) (fun j => min ((ys[j]?).getD t) t) 0 0 n := by
      intro x xs ys
      have : ∀ m i j,
          mergeSeq (fun i => min (((x :: xs)[i]?).getD t) t) (fun j => min ((ys[j]?).getD t) t) (i + 1) j m =
          mergeSeq (fun i => min ((xs[i]?).getD t) t) (fun j => min ((ys[j]?).getD t) t) i j m := by
        intro m; induction m with
        | zero => intro i j; simp [mergeSeq]
        | succ m ihm =>
          intro i j; simp only [mergeSeq, List.getElem?_cons_succ]
          by_cases h : min ((xs[i]?).getD t) t ≤ min ((ys[j]?).getD t) t
          · simp only [h, ↓reduceIte]; exact ihm (i + 1) j
          · simp only [h, ↓reduceIte]; exact ihm i (j + 1)
      exact this n 0 0
    have shift_r : ∀ (xs : List ℕ) (y : ℕ) (ys : List ℕ),
        mergeSeq (fun i => min ((xs[i]?).getD t) t) (fun j => min (((y :: ys)[j]?).getD t) t) 0 1 n =
        mergeSeq (fun i => min ((xs[i]?).getD t) t) (fun j => min ((ys[j]?).getD t) t) 0 0 n := by
      intro xs y ys
      have : ∀ m i j,
          mergeSeq (fun i => min ((xs[i]?).getD t) t) (fun j => min (((y :: ys)[j]?).getD t) t) i (j + 1) m =
          mergeSeq (fun i => min ((xs[i]?).getD t) t) (fun j => min ((ys[j]?).getD t) t) i j m := by
        intro m; induction m with
        | zero => intro i j; simp [mergeSeq]
        | succ m ihm =>
          intro i j; simp only [mergeSeq, List.getElem?_cons_succ]
          by_cases h : min ((xs[i]?).getD t) t ≤ min ((ys[j]?).getD t) t
          · simp only [h, ↓reduceIte]; exact ihm (i + 1) j
          · simp only [h, ↓reduceIte]; exact ihm i (j + 1)
      exact this n 0 0
    cases xs with
    | nil =>
      cases ys with
      | nil =>
        simp only [mergeLt, List.takeWhile_nil, List.getElem?_nil, Option.getD_none]
        exact (const_t (fun _ => by simp) (fun _ => by simp) _ _ _).symm
      | cons y ys =>
        rw [List.pairwise_cons] at hy
        simp only [mergeLt, List.takeWhile_cons]
        by_cases hyt : y < t
        · simp only [hyt, decide_true, ↓reduceIte, List.getElem?_cons_succ]
          have heq := ih [] ys hx hy.2
          simp only [mergeLt] at heq
          rw [heq]
          simp only [mergeSeq, List.getElem?_nil, Option.getD_none, List.getElem?_cons_zero,
            Option.getD_some, min_self, show ¬(t ≤ min y t) by omega, ↓reduceIte]
          simpa using (shift_r [] y ys).symm
        · simp only [hyt, decide_false, Bool.false_eq_true, ↓reduceIte, List.getElem?_nil, Option.getD_none]
          have hally : ∀ (j : ℕ), min (((y :: ys)[j]?).getD t) t = t := by
            intro j; cases j with
            | zero => simp; omega
            | succ j =>
              match hm : (ys : List ℕ)[j]? with
              | some b => simp; have := hy.1 b (List.mem_of_getElem? hm); omega
              | none => simp
          exact (const_t (fun _ => by simp) hally _ _ _).symm
    | cons x xs =>
      cases ys with
      | nil =>
        rw [List.pairwise_cons] at hx
        simp only [mergeLt, List.takeWhile_cons]
        by_cases hxt : x < t
        · simp only [hxt, decide_true, ↓reduceIte, List.getElem?_cons_succ]
          have heq := ih xs [] hx.2 hy
          have hnil : mergeLt t xs [] = xs.takeWhile (· < t) := by cases xs <;> simp [mergeLt]
          rw [hnil] at heq
          rw [heq]
          simp only [mergeSeq, List.getElem?_cons_zero, Option.getD_some,
            List.getElem?_nil, Option.getD_none, min_self, show min x t ≤ t by omega, ↓reduceIte]
          simpa using (shift_l x xs []).symm
        · simp only [hxt, decide_false, Bool.false_eq_true, ↓reduceIte, List.getElem?_nil, Option.getD_none]
          have hallx : ∀ (i : ℕ), min (((x :: xs)[i]?).getD t) t = t := by
            intro i; cases i with
            | zero => simp; omega
            | succ i =>
              match hm : (xs : List ℕ)[i]? with
              | some b => simp; have := hx.1 b (List.mem_of_getElem? hm); omega
              | none => simp
          exact (const_t hallx (fun _ => by simp) _ _ _).symm
      | cons y ys =>
        have hxp := List.pairwise_cons.mp hx
        have hyp := List.pairwise_cons.mp hy
        simp only [mergeLt]
        by_cases hxy : x ≤ y
        · simp only [hxy, ↓reduceIte]
          by_cases hxt : x < t
          · simp only [hxt, ↓reduceIte, List.getElem?_cons_succ, mergeSeq,
              List.getElem?_cons_zero, Option.getD_some,
              show min x t ≤ min y t by omega]
            rw [ih xs (y :: ys) hxp.2 hy, shift_l x xs (y :: ys)]
          · simp only [hxt, ↓reduceIte, List.getElem?_nil, Option.getD_none]
            have hallx : ∀ (i : ℕ), min (((x :: xs)[i]?).getD t) t = t := by
              intro i; cases i with
              | zero => simp; omega
              | succ i =>
                match hm : (xs : List ℕ)[i]? with
                | some b => simp; have := hxp.1 b (List.mem_of_getElem? hm); omega
                | none => simp
            have hally : ∀ (j : ℕ), min (((y :: ys)[j]?).getD t) t = t := by
              intro j; cases j with
              | zero => simp; omega
              | succ j =>
                match hm : (ys : List ℕ)[j]? with
                | some b => simp; have := hyp.1 b (List.mem_of_getElem? hm); omega
                | none => simp
            exact (const_t hallx hally (n + 1) 0 0).symm
        · simp only [hxy, ↓reduceIte]
          by_cases hyt : y < t
          · simp only [hyt, ↓reduceIte, List.getElem?_cons_succ, mergeSeq,
              List.getElem?_cons_zero, Option.getD_some,
              show ¬(min x t ≤ min y t) by omega]
            rw [ih (x :: xs) ys hx hyp.2, shift_r (x :: xs) y ys]
          · simp only [hyt, ↓reduceIte, List.getElem?_nil, Option.getD_none]
            have hallx : ∀ (i : ℕ), min (((x :: xs)[i]?).getD t) t = t := by
              intro i; cases i with
              | zero => simp; omega
              | succ i =>
                match hm : (xs : List ℕ)[i]? with
                | some b => simp; have := hxp.1 b (List.mem_of_getElem? hm); omega
                | none => simp
            have hally : ∀ (j : ℕ), min (((y :: ys)[j]?).getD t) t = t := by
              intro j; cases j with
              | zero => simp; omega
              | succ j =>
                match hm : (ys : List ℕ)[j]? with
                | some b => simp; have := hyp.1 b (List.mem_of_getElem? hm); omega
                | none => simp
            exact (const_t hallx hally (n + 1) 0 0).symm

/-- Parallel composition directly on compressed demand curves. -/
def mergeCurve (cA cB : CompressedCurve) : CompressedCurve :=
  let t := min cA.tail cB.tail
  ⟨cA.zeros + cB.zeros, mergeLt t cA.mid cB.mid, t⟩

lemma mergeCurve_tail (cA cB : CompressedCurve) :
    (mergeCurve cA cB).tail = min cA.tail cB.tail := rfl

lemma mergeCurve_zeros (cA cB : CompressedCurve) :
    (mergeCurve cA cB).zeros = cA.zeros + cB.zeros := rfl

lemma mergeCurve_mid_length_le (cA cB : CompressedCurve) :
    (mergeCurve cA cB).mid.length ≤ cA.mid.length + cB.mid.length :=
  mergeLt_length_le _ _ _

lemma mergeCurve_wellFormed {cA cB : CompressedCurve} (hA : cA.WellFormed) (hB : cB.WellFormed) :
    (mergeCurve cA cB).WellFormed := by
  refine ⟨le_min hA.1 hB.1, mergeLt_pairwise _ hA.2.1 hB.2.1, ?_⟩
  intro b hb
  refine ⟨?_, mergeLt_mem_lt _ _ _ hb⟩
  rcases mergeLt_mem_orig _ _ _ hb with h1 | h2
  · exact (hA.2.2 b h1).1
  · exact (hB.2.2 b h2).1

lemma mergeCurve_marginal_eq {cA cB : CompressedCurve} (hA : cA.WellFormed) (hB : cB.WellFormed)
    (n : ℕ) :
    (mergeCurve cA cB).marginal n = mergeSeq cA.marginal cB.marginal 0 0 n := by
  rw [mergeSeq_shift_zeros cA.marginal cB.marginal cA.zeros cB.zeros
    (fun i hi => by simp [marginal, hi])
    (fun j hj => by simp [marginal, hj])
    (fun i hi => (marginal_pos_iff hA i).mpr hi)
    (fun j hj => (marginal_pos_iff hB j).mpr hj)]
  simp only [mergeCurve, marginal]
  split_ifs with hlt
  · simp [hlt]
  · let t := min cA.tail cB.tail
    let k := n - (cA.zeros + cB.zeros)
    have hmA : ∀ i, cA.marginal (cA.zeros + i) = (cA.mid[i]?).getD cA.tail := by
      intro i; simp [marginal]; cases cA.mid[i]? <;> rfl
    have hmB : ∀ j, cB.marginal (cB.zeros + j) = (cB.mid[j]?).getD cB.tail := by
      intro j; simp [marginal]; cases cB.mid[j]? <;> rfl
    have hmA_mono : Monotone (fun (i : ℕ) => (cA.mid[i]?).getD cA.tail) := by
      intro i j hij; dsimp only; rw [← hmA i, ← hmA j]; exact marginal_mono hA (by omega)
    have hmB_mono : Monotone (fun (j : ℕ) => (cB.mid[j]?).getD cB.tail) := by
      intro i j hij; dsimp only; rw [← hmB i, ← hmB j]; exact marginal_mono hB (Nat.add_le_add_left hij _)
    have hminA : ∀ (i : ℕ), min ((cA.mid[i]?).getD cA.tail) t = min ((cA.mid[i]?).getD t) t := by
      intro i; cases hm : cA.mid[i]? <;> simp [t]
    have hminB : ∀ (j : ℕ), min ((cB.mid[j]?).getD cB.tail) t = min ((cB.mid[j]?).getD t) t := by
      intro j; cases hm : cB.mid[j]? <;> simp [t]
    have hhead : (match (mergeLt t cA.mid cB.mid)[k]? with | some b => b | none => t) =
        ((mergeLt t cA.mid cB.mid)[k]?).getD t := by
      cases (mergeLt t cA.mid cB.mid)[k]? <;> rfl
    simp only [hlt, ↓reduceIte]
    have hstep_eq : (match (mergeLt t cA.mid cB.mid)[k]? with | some b => b | none => t) =
        mergeSeq (fun i => cA.marginal (cA.zeros + i)) (fun j => cB.marginal (cB.zeros + j)) 0 0 k := by
      rw [hhead, getElem_mergeLt_eq_mergeSeq t cA.mid cB.mid k hA.2.1 hB.2.1]
      simp_rw [hmA, hmB]
      rcases le_total cA.tail cB.tail with hAB | hBA
      · have ht : t = cA.tail := Nat.min_eq_left hAB
        have hcapA : ∀ (i : ℕ), (cA.mid[i]?).getD cA.tail ≤ t := by
          intro i; rw [← hmA i, ht]; exact marginal_le_tail hA _
        rw [mergeSeq_min_cap_left hmB_mono hmA_mono hcapA k 0 0]
        congr 1
        · funext i; rw [ht]; exact min_eq_left (by
            cases hm : cA.mid[i]? with
            | none => simp
            | some v => simp; exact le_of_lt (hA.2.2 v (List.mem_of_getElem? hm)).2)
        · funext j; exact (hminB j).symm
      · have ht : t = cB.tail := Nat.min_eq_right hBA
        have hcapB : ∀ (j : ℕ), (cB.mid[j]?).getD cB.tail ≤ t := by
          intro j; rw [← hmB j, ht]; exact marginal_le_tail hB _
        rw [mergeSeq_min_cap_right hmA_mono hmB_mono hcapB k 0 0]
        congr 1
        · funext i; exact (hminA i).symm
        · funext j; rw [ht]; exact min_eq_left (by
            cases hm : cB.mid[j]? with
            | none => simp
            | some v => simp; exact le_of_lt (hB.2.2 v (List.mem_of_getElem? hm)).2)
    simpa [t, k, marginal] using hstep_eq

theorem eval_mergeCurve_exact {cA cB : CompressedCurve} (hA : cA.WellFormed) (hB : cB.WellFormed)
    (q : ℕ) :
    (mergeCurve cA cB).eval q =
      (Finset.range (q + 1)).inf' (by simp) (fun i => cA.eval i + cB.eval (q - i)) := by
  unfold eval
  have hcongr : (Finset.range q).sum (mergeCurve cA cB).marginal =
      (Finset.range q).sum (mergeSeq cA.marginal cB.marginal 0 0) :=
    Finset.sum_congr rfl (fun i _ => mergeCurve_marginal_eq hA hB i)
  rw [hcongr]
  exact sum_mergeSeq_eq_inf (marginal_mono hA) (marginal_mono hB) q

/-! ### Series composition directly on compressed curves (linear-time cursors) -/

/-- Scan a sorted list of positive intermediate marginals to count entries fitting in `target`. -/
def countLEScan (tail target : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], acc, cnt => cnt + (target - acc) / tail
  | b :: bs, acc, cnt =>
    if acc + b ≤ target then countLEScan tail target bs (acc + b) (cnt + 1) else cnt

/-- Largest affordable quota `q` with `c.eval q ≤ target` (equivalently, the number of positive `q` with `c.eval q ≤ target`). -/
def countLE (c : CompressedCurve) (target : ℕ) : ℕ :=
  countLEScan c.tail target c.mid 0 c.zeros

/-- Consume `k` entries from a sorted intermediate list (then `tail`), accumulating sum. -/
def takeSumGo (tail : ℕ) : List ℕ → ℕ → ℕ → ℕ × List ℕ
  | [], k, acc => (acc + k * tail, [])
  | xs, 0, acc => (acc, xs)
  | x :: xs, k + 1, acc => takeSumGo tail xs k (acc + x)

/-- Consume `n` entries from a shifted cursor curve `c`, returning `(sum, nextCurve)`. -/
def takeSum (c : CompressedCurve) (n : ℕ) : ℕ × CompressedCurve :=
  if n ≤ c.zeros then
    (0, ⟨c.zeros - n, c.mid, c.tail⟩)
  else
    let res := takeSumGo c.tail c.mid (n - c.zeros) 0
    (res.1, ⟨0, res.2, c.tail⟩)

/-- Tail-phase emission once `bMid` is exhausted (each step consumes `tB` entries from `curA`). -/
def emitSeriesTail (tB targetTail : ℕ) : ℕ → CompressedCurve → List ℕ
  | 0, _ => []
  | fuel + 1, cA =>
    let res := takeSum cA tB
    if res.1 < targetTail then res.1 :: emitSeriesTail tB targetTail fuel res.2 else []

/-- Emit consecutive intermediate marginals of `series A B` until the tail `tA * tB` is reached. -/
def emitSeriesMid (curA : CompressedCurve) (bMid : List ℕ) (tB targetTail : ℕ) : List ℕ :=
  match bMid with
  | [] => emitSeriesTail tB targetTail (curA.zeros + curA.mid.length + 1) curA
  | b :: bs =>
    let res := takeSum curA b
    if res.1 < targetTail then res.1 :: emitSeriesMid res.2 bs tB targetTail else []

/-- Linear-time series composition directly on compressed curves.
Takes `O(E_A + E_B + 1)` arithmetic operations with direct division/multiplication on tails. -/
def seriesCurve (cA cB : CompressedCurve) (joinStock : ℕ) : CompressedCurve :=
  let threshold := joinStock + cA.zeros
  let z := countLE cB threshold
  let bStart := cB.evalFast z
  let initialSkip := threshold - bStart
  let curA0 : CompressedCurve := ⟨initialSkip, cA.mid, cA.tail⟩
  let remB := cB.mid.drop (z - cB.zeros)
  let targetTail := cA.tail * cB.tail
  ⟨z, emitSeriesMid curA0 remB cB.tail targetTail, targetTail⟩

/-- Exact marginal sequence of the composed curve `q ↦ cA.eval (cB.eval q - c)`. -/
def seriesMarginal (cA cB : CompressedCurve) (c q : ℕ) : ℕ :=
  cA.eval (cB.eval (q + 1) - c) - cA.eval (cB.eval q - c)

/-- Extension of `cA.marginal` to `ℤ` by `0` on negative indices. -/
def marginalZ (cA : CompressedCurve) (x : ℤ) : ℕ :=
  if x < 0 then 0 else cA.marginal x.toNat

lemma marginalZ_mono {cA : CompressedCurve} (hA : cA.WellFormed) : Monotone (marginalZ cA) := by
  intro x y hxy
  simp only [marginalZ]
  split_ifs with h1 h2
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · exact marginal_mono hA (by omega)

lemma sum_Ico_marginalZ (cA : CompressedCurve) (lo hi : ℤ) (hle : lo ≤ hi) :
    (Finset.Ico lo hi).sum (marginalZ cA) = cA.eval hi.toNat - cA.eval lo.toNat := by
  have step : ∀ n : ℕ, (Finset.Ico lo (lo + n)).sum (marginalZ cA) =
      cA.eval (lo + n).toNat - cA.eval lo.toNat := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hsub : Finset.Ico lo (lo + (n + 1 : ℕ)) =
          insert (lo + n) (Finset.Ico lo (lo + n)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp), ih]
      simp only [marginalZ]
      by_cases hneg : lo + (n : ℤ) < 0
      · simp only [hneg, ↓reduceIte, Nat.zero_add]
        have h1 : (lo + (n + 1 : ℕ)).toNat = 0 := by omega
        have h2 : (lo + (n : ℤ)).toNat = 0 := by omega
        rw [h1, h2]
      · have hsucc : (lo + (n + 1 : ℕ)).toNat = (lo + (n : ℤ)).toNat + 1 := by omega
        simp only [hneg, ↓reduceIte, hsucc, eval_succ]
        have hmono : cA.eval lo.toNat ≤ cA.eval (lo + (n : ℤ)).toNat :=
          eval_mono cA (by omega)
        omega
  have := step (hi - lo).toNat
  rwa [show lo + ((hi - lo).toNat : ℤ) = hi by omega] at this

lemma seriesMarginal_eq_block_sum (cA cB : CompressedCurve) (c q : ℕ) :
    seriesMarginal cA cB c q =
      (Finset.Ico ((cB.eval q : ℤ) - c) ((cB.eval (q + 1) : ℤ) - c)).sum (marginalZ cA) := by
  have hle_q : cB.eval q ≤ cB.eval (q + 1) := eval_mono cB (Nat.le_succ q)
  rw [sum_Ico_marginalZ cA _ _ (by omega)]
  simp only [seriesMarginal]
  have h1 : (((cB.eval (q + 1) : ℤ) - c).toNat) = cB.eval (q + 1) - c := by omega
  have h2 : (((cB.eval q : ℤ) - c).toNat) = cB.eval q - c := by omega
  rw [h1, h2]

lemma seriesMarginal_mono {cA cB : CompressedCurve} (hA : cA.WellFormed) (hB : cB.WellFormed) (c : ℕ) :
    Monotone (seriesMarginal cA cB c) := by
  intro q1 q2 hq
  rw [seriesMarginal_eq_block_sum, seriesMarginal_eq_block_sum]
  let lo1 : ℤ := (cB.eval q1 : ℤ) - c
  let len1 := cB.marginal q1
  let lo2 : ℤ := (cB.eval q2 : ℤ) - c
  let len2 := cB.marginal q2
  have hlo : lo1 ≤ lo2 := by have := eval_mono cB hq; omega
  have hlen : len1 ≤ len2 := marginal_mono hB hq
  have hrw1 : (Finset.Ico ((cB.eval q1 : ℤ) - c) ((cB.eval (q1 + 1) : ℤ) - c)).sum (marginalZ cA) =
      (Finset.range len1).sum (fun k => marginalZ cA (lo1 + k)) := by
    have heq_t : cB.eval (q1 + 1) = cB.eval q1 + cB.marginal q1 := eval_succ cB q1
    have hlo_eq : (cB.eval (q1 + 1) : ℤ) - c = lo1 + len1 := by
      change (cB.eval (q1 + 1) : ℤ) - c = ((cB.eval q1 : ℤ) - c) + (cB.marginal q1 : ℤ)
      rw [heq_t]; omega
    rw [hlo_eq]
    apply Finset.sum_bij (fun x _ => (x - lo1).toNat)
    · intro x hx; simp only [Finset.mem_Ico] at hx; simp only [Finset.mem_range]; omega
    · intro x1 hx1 x2 hx2 heq; simp only [Finset.mem_Ico] at hx1 hx2; omega
    · intro k hk; simp only [Finset.mem_range] at hk
      exact ⟨lo1 + k, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro x hx; simp only [Finset.mem_Ico] at hx; congr 1; omega
  have hrw2 : (Finset.Ico ((cB.eval q2 : ℤ) - c) ((cB.eval (q2 + 1) : ℤ) - c)).sum (marginalZ cA) =
      (Finset.range len2).sum (fun k => marginalZ cA (lo2 + k)) := by
    have heq_t : cB.eval (q2 + 1) = cB.eval q2 + cB.marginal q2 := eval_succ cB q2
    have hlo_eq : (cB.eval (q2 + 1) : ℤ) - c = lo2 + len2 := by
      change (cB.eval (q2 + 1) : ℤ) - c = ((cB.eval q2 : ℤ) - c) + (cB.marginal q2 : ℤ)
      rw [heq_t]; omega
    rw [hlo_eq]
    apply Finset.sum_bij (fun x _ => (x - lo2).toNat)
    · intro x hx; simp only [Finset.mem_Ico] at hx; simp only [Finset.mem_range]; omega
    · intro x1 hx1 x2 hx2 heq; simp only [Finset.mem_Ico] at hx1 hx2; omega
    · intro k hk; simp only [Finset.mem_range] at hk
      exact ⟨lo2 + k, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro x hx; simp only [Finset.mem_Ico] at hx; congr 1; omega
  rw [hrw1, hrw2]
  calc (Finset.range len1).sum (fun k => marginalZ cA (lo1 + k))
      ≤ (Finset.range len1).sum (fun k => marginalZ cA (lo2 + k)) :=
        Finset.sum_le_sum (fun k _ => marginalZ_mono hA (by omega))
    _ ≤ (Finset.range len2).sum (fun k => marginalZ cA (lo2 + k)) := by
        apply Finset.sum_le_sum_of_subset
        intro x hx; simp only [Finset.mem_range] at hx ⊢; omega

lemma sum_seriesMarginal (cA cB : CompressedCurve) (c q : ℕ) :
    (Finset.range q).sum (seriesMarginal cA cB c) = cA.eval (cB.eval q - c) := by
  induction q with
  | zero => simp [eval_zero]
  | succ q ih =>
    rw [Finset.sum_range_succ, ih, seriesMarginal]
    have hmono : cA.eval (cB.eval q - c) ≤ cA.eval (cB.eval (q + 1) - c) :=
      eval_mono cA (Nat.sub_le_sub_right (eval_mono cB (Nat.le_succ q)) c)
    omega

/-- **Disjoint-block bound (Lemma 5):** in the series composition of `cA` and `cB`
with arbitrary join stock `c`, at most `E_A + E_B + 1` marginals lie strictly between
`0` and `cA.tail * cB.tail`. -/
theorem series_intermediate_count_le {cA cB : CompressedCurve}
    (hA : cA.WellFormed) (hB : cB.WellFormed) (c : ℕ) (S : Finset ℕ)
    (hS : ∀ q ∈ S, 0 < seriesMarginal cA cB c q ∧ seriesMarginal cA cB c q < cA.tail * cB.tail) :
    S.card ≤ cA.mid.length + cB.mid.length + 1 := by
  let block (q : ℕ) : Finset ℤ := Finset.Ico ((cB.eval q : ℤ) - c) ((cB.eval (q + 1) : ℤ) - c)
  have hdisj : ∀ q1 q2, q1 ≠ q2 → Disjoint (block q1) (block q2) := by
    intro q1 q2 hne
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [block, Finset.mem_Ico] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : cB.eval (q1 + 1) ≤ cB.eval q2 := eval_mono cB hlt; omega
    · have : cB.eval (q2 + 1) ≤ cB.eval q1 := eval_mono cB hgt; omega
  let SB := S.filter (fun q => cB.marginal q < cB.tail)
  let amid : Finset ℤ := Finset.Ico (cA.zeros : ℤ) ((cA.zeros + cA.mid.length : ℕ) : ℤ)
  let SA := S.filter (fun q => (block q ∩ amid).Nonempty)
  let S0 := S.filter (fun q => (cB.eval q : ℤ) - c < cA.zeros ∧ (cA.zeros : ℤ) < (cB.eval (q + 1) : ℤ) - c)
  have hcov : S ⊆ SB ∪ SA ∪ S0 := by
    intro q hq
    rcases hS q hq with ⟨hpos, hlt⟩
    rw [seriesMarginal_eq_block_sum] at hpos hlt
    by_cases hmb : cB.marginal q < cB.tail
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hmb⟩))
    · have hmb_eq : cB.marginal q = cB.tail := le_antisymm (marginal_le_tail hB q) (by omega)
      have hcard : (block q).card = cB.tail := by
        simp only [block, Int.card_Ico, ← hmb_eq, eval_succ]; omega
      by_cases hinter : (block q ∩ amid).Nonempty
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hinter⟩))
      · apply Finset.mem_union_right
        rw [Finset.mem_filter]
        refine ⟨hq, ?_, ?_⟩
        · by_contra hge
          have hall : ∀ x ∈ block q, cA.tail ≤ marginalZ cA x := by
            intro x hx
            have hx_ge : (cA.zeros : ℤ) ≤ x := by simp only [block, Finset.mem_Ico] at hx; omega
            have hx_not_mid : x ∉ amid := fun hm => hinter ⟨x, Finset.mem_inter.mpr ⟨hx, hm⟩⟩
            have hx_tail : (cA.zeros + cA.mid.length : ℤ) ≤ x := by
              simp only [amid, Finset.mem_Ico] at hx_not_mid; omega
            have hnot_lt : ¬(cA.marginal x.toNat < cA.tail) := by
              rw [marginal_lt_tail_iff hA]; omega
            simp only [marginalZ, show ¬(x < 0) by omega, ↓reduceIte]; omega
          have hge_sum : cA.tail * cB.tail ≤ (block q).sum (marginalZ cA) := by
            calc cA.tail * cB.tail
                = (block q).card * cA.tail := by rw [hcard, Nat.mul_comm]
              _ = (block q).sum (fun _ => cA.tail) := by simp [Finset.sum_const]
              _ ≤ (block q).sum (marginalZ cA) := Finset.sum_le_sum hall
          exact absurd (lt_of_lt_of_le hlt hge_sum) (Nat.lt_irrefl _)
        · by_contra hle
          have hzero : (block q).sum (marginalZ cA) = 0 := by
            apply Finset.sum_eq_zero
            intro x hx
            simp only [block, Finset.mem_Ico] at hx
            have hx_lt : x < cA.zeros := by omega
            simp only [marginalZ]
            split_ifs
            · rfl
            · have : ¬(cA.zeros ≤ x.toNat) := by omega
              have := mt (marginal_pos_iff hA x.toNat).mp this
              omega
          exact absurd (hzero ▸ hpos) (Nat.lt_irrefl 0)
  have hcB : SB.card ≤ cB.mid.length := by
    let bmid : Finset ℕ := (Finset.range cB.mid.length).image (fun k => cB.zeros + k)
    have hsub : SB ⊆ bmid := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqS, hlt⟩
      have hpos := (hS q hqS).1
      have hmb_pos : 0 < cB.marginal q := by
        by_contra h0
        have heq : cB.eval (q + 1) = cB.eval q := by rw [eval_succ]; omega
        simp [seriesMarginal, heq] at hpos
      have h1 := (marginal_pos_iff hB q).mp hmb_pos
      have h2 := (marginal_lt_tail_iff hB q).mp hlt
      exact Finset.mem_image.mpr ⟨q - cB.zeros, Finset.mem_range.mpr (by omega), by omega⟩
    calc SB.card ≤ bmid.card := Finset.card_le_card hsub
      _ ≤ (Finset.range cB.mid.length).card := Finset.card_image_le
      _ = cB.mid.length := Finset.card_range _
  have hcA : SA.card ≤ cA.mid.length := by
    have hchoose : ∀ q ∈ SA, ∃ x ∈ amid, x ∈ block q := by
      intro q hq
      rcases (Finset.mem_filter.mp hq).2 with ⟨x, hx⟩
      exact ⟨x, (Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hx).1⟩
    let pick (q : ℕ) : ℤ :=
      if h : q ∈ SA then Classical.choose (hchoose q h) else 0
    have hmaps : Set.MapsTo pick (SA : Set ℕ) (amid : Set ℤ) := by
      intro q hq
      have hq' : q ∈ SA := hq
      simp only [pick, dite_eq_left hq']
      exact (Classical.choose_spec (hchoose q hq')).1
    have hinj : Set.InjOn pick (SA : Set ℕ) := by
      intro q1 hq1 q2 hq2 heq
      by_contra hne
      have h1 : pick q1 ∈ block q1 := by
        simp only [pick, dite_eq_left (show q1 ∈ SA from hq1)]
        exact (Classical.choose_spec (hchoose q1 hq1)).2
      have h2 : pick q2 ∈ block q2 := by
        simp only [pick, dite_eq_left (show q2 ∈ SA from hq2)]
        exact (Classical.choose_spec (hchoose q2 hq2)).2
      rw [heq] at h1
      exact Finset.disjoint_left.mp (hdisj q1 q2 hne) h1 h2
    calc SA.card ≤ amid.card := Finset.card_le_card_of_injOn pick hmaps hinj
      _ = cA.mid.length := by simp [amid, Int.card_Ico]
  have hc0 : S0.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro q1 h1 q2 h2
    rcases Finset.mem_filter.mp h1 with ⟨_, h1l, h1r⟩
    rcases Finset.mem_filter.mp h2 with ⟨_, h2l, h2r⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : cB.eval (q1 + 1) ≤ cB.eval q2 := eval_mono cB hlt; omega
    · have : cB.eval (q2 + 1) ≤ cB.eval q1 := eval_mono cB hgt; omega
  calc S.card ≤ (SB ∪ SA ∪ S0).card := Finset.card_le_card hcov
    _ ≤ (SB ∪ SA).card + S0.card := Finset.card_union_le _ _
    _ ≤ SB.card + SA.card + S0.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ cA.mid.length + cB.mid.length + 1 := by omega

/-! ### Proofs for `countLE`, `takeSum`, and `seriesCurve` -/

lemma countLEScan_ge (tail target : ℕ) (xs : List ℕ) (acc cnt : ℕ) :
    cnt ≤ countLEScan tail target xs acc cnt := by
  induction xs generalizing acc cnt with
  | nil => simp [countLEScan]
  | cons b bs ih =>
    simp only [countLEScan]
    split_ifs
    · exact le_trans (Nat.le_succ cnt) (ih (acc + b) (cnt + 1))
    · exact le_rfl

lemma countLEScan_spec (tail target : ℕ) (htail : 0 < tail) (xs : List ℕ) :
    ∀ acc cnt, (∀ b ∈ xs, 0 < b) → acc ≤ target →
      ∀ r, r ≤ countLEScan tail target xs acc cnt - cnt ↔
        (if r ≤ xs.length then sumTake xs r else xs.sum + (r - xs.length) * tail) + acc ≤ target := by
  induction xs with
  | nil =>
    intro acc cnt _ hacc r
    simp only [countLEScan, List.length_nil, Nat.add_sub_cancel_left]
    cases r with
    | zero => simp [sumTake, hacc]
    | succ r' =>
      simp only [show ¬(r' + 1 ≤ 0) by omega, ↓reduceIte, List.sum_nil, Nat.zero_add, Nat.sub_zero]
      constructor
      · intro h
        have hmul := Nat.mul_le_mul_right tail h
        have hdiv := Nat.div_mul_le_self (target - acc) tail
        omega
      · intro h
        exact (Nat.le_div_iff_mul_le htail).mpr (by omega)
  | cons b bs ih =>
    intro acc cnt hpos hacc r
    have hbpos : 0 < b := hpos b (by simp)
    simp only [countLEScan]
    by_cases hle : acc + b ≤ target
    · simp only [hle, ↓reduceIte]
      have hge := countLEScan_ge tail target bs (acc + b) (cnt + 1)
      have ih' := ih (acc + b) (cnt + 1) (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) hle
      cases r with
      | zero => simp [sumTake, hacc]
      | succ r' =>
        have h1 : r' + 1 ≤ countLEScan tail target bs (acc + b) (cnt + 1) - cnt ↔
            r' ≤ countLEScan tail target bs (acc + b) (cnt + 1) - (cnt + 1) := by omega
        rw [h1, ih' r']
        simp only [List.length_cons, Nat.succ_le_succ_iff, List.sum_cons, sumTake,
          Nat.succ_sub_succ_eq_sub]
        split_ifs <;> omega
    · simp only [hle, ↓reduceIte, Nat.sub_self]
      cases r with
      | zero => simp [sumTake, hacc]
      | succ r' =>
        simp only [List.length_cons, Nat.succ_le_succ_iff]
        split_ifs with hr
        · simp only [sumTake]; omega
        · simp only [List.sum_cons]; omega

lemma countLE_spec {c : CompressedCurve} (hw : c.WellFormed) (target : ℕ) :
    ∀ q, q ≤ countLE c target ↔ c.eval q ≤ target := by
  intro q
  have hge := countLEScan_ge c.tail target c.mid 0 c.zeros
  have hsp := countLEScan_spec c.tail target (by have := hw.1; omega) c.mid 0 c.zeros
    (fun b hb => (hw.2.2 b hb).1) (Nat.zero_le _)
  unfold countLE
  by_cases hq : q ≤ c.zeros
  · constructor
    · intro _; rw [eval_eq_zero_of_le c hq]; exact Nat.zero_le _
    · intro _; omega
  · have hr := hsp (q - c.zeros)
    have hev := eval_shift_tail c (q - c.zeros)
    rw [show c.zeros + (q - c.zeros) = q by omega] at hev
    rw [hev]
    omega

lemma takeSumGo_spec (tail : ℕ) (xs : List ℕ) (k acc : ℕ) :
    let res := takeSumGo tail xs k acc
    res.1 = acc + (if k ≤ xs.length then sumTake xs k else xs.sum + (k - xs.length) * tail) ∧
    res.2 = xs.drop k := by
  induction xs generalizing k acc with
  | nil =>
    cases k with
    | zero => simp [takeSumGo, sumTake]
    | succ k' => simp [takeSumGo]
  | cons x xs ih =>
    cases k with
    | zero => simp [takeSumGo, sumTake]
    | succ k' =>
      simp only [takeSumGo, List.length_cons, Nat.succ_le_succ_iff, List.drop_succ_cons,
        List.sum_cons, sumTake, Nat.succ_sub_succ_eq_sub]
      have hih := ih k' (acc + x)
      rcases hres : takeSumGo tail xs k' (acc + x) with ⟨s, rem⟩
      simp only [hres] at hih ⊢
      refine ⟨?_, hih.2⟩
      split_ifs with h
      · simp only [h, ↓reduceIte] at hih; rw [hih.1]; omega
      · simp only [h, ↓reduceIte] at hih; rw [hih.1]; omega

lemma takeSum_spec (c : CompressedCurve) (n : ℕ) :
    let res := takeSum c n
    res.1 = c.eval n ∧
    res.2.tail = c.tail ∧
    (∀ k, res.2.marginal k = c.marginal (n + k)) ∧
    (∀ k, res.2.eval k = c.eval (n + k) - c.eval n) := by
  have heq_shift : ∀ (c' : CompressedCurve),
      (∀ k, c'.marginal k = c.marginal (n + k)) →
      ∀ k, c'.eval k = c.eval (n + k) - c.eval n := by
    intro c' hm k
    have hsplit := Finset.sum_range_add c.marginal n k
    simp only [eval] at hsplit ⊢
    have hs : (Finset.range k).sum c'.marginal =
        (Finset.range k).sum (fun j => c.marginal (n + j)) :=
      Finset.sum_congr rfl (fun j _ => hm j)
    rw [hs, hsplit, Nat.add_sub_cancel_left]
  unfold takeSum
  by_cases hn : n ≤ c.zeros
  · simp only [hn, ↓reduceIte]
    have hm : ∀ k, (⟨c.zeros - n, c.mid, c.tail⟩ : CompressedCurve).marginal k = c.marginal (n + k) := by
      intro k; simp only [marginal]
      by_cases h1 : k < c.zeros - n
      · simp [h1, show n + k < c.zeros by omega]
      · simp only [h1, ↓reduceIte, show ¬(n + k < c.zeros) by omega]
        congr 2; omega
    exact ⟨(eval_eq_zero_of_le c hn).symm, trivial, hm, heq_shift _ hm⟩
  · simp only [hn, ↓reduceIte]
    have hgo := takeSumGo_spec c.tail c.mid (n - c.zeros) 0
    rcases hres : takeSumGo c.tail c.mid (n - c.zeros) 0 with ⟨s, rem⟩
    simp only [hres, Nat.zero_add] at hgo
    have hev : s = c.eval n := by
      have he := eval_shift_tail c (n - c.zeros)
      rw [show c.zeros + (n - c.zeros) = n by omega] at he
      rw [hgo.1, ← he]
    have hm : ∀ k, (⟨0, rem, c.tail⟩ : CompressedCurve).marginal k = c.marginal (n + k) := by
      intro k; simp only [marginal, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero,
        show ¬(n + k < c.zeros) by omega, hgo.2, List.getElem?_drop]
      have heq_idx : n - c.zeros + k = n + k - c.zeros := by omega
      rw [heq_idx]
    exact ⟨hev, trivial, hm, heq_shift _ hm⟩

lemma takeSum_wellFormed {c : CompressedCurve} (hw : c.WellFormed) (n : ℕ) :
    (takeSum c n).2.WellFormed := by
  unfold takeSum
  by_cases hn : n ≤ c.zeros
  · simp only [hn, ↓reduceIte]; exact hw
  · simp only [hn, ↓reduceIte]
    have hdrop := (takeSumGo_spec c.tail c.mid (n - c.zeros) 0).2
    refine ⟨hw.1, ?_, ?_⟩
    · rw [hdrop]; exact hw.2.1.sublist (List.drop_sublist _ _)
    · intro b hb; rw [hdrop] at hb; exact hw.2.2 b (List.mem_of_mem_drop hb)

lemma emitSeriesTail_spec (tB : ℕ) (htB : 0 < tB) (fuel : ℕ) (cA : CompressedCurve)
    (hA : cA.WellFormed) (hfuel : cA.zeros + cA.mid.length < fuel) :
    let targetTail := cA.tail * tB
    let mid := emitSeriesTail tB targetTail fuel cA
    (∀ k, (mid[k]?).getD targetTail = cA.eval ((k + 1) * tB) - cA.eval (k * tB)) ∧
    mid.Pairwise (· ≤ ·) ∧
    (∀ b ∈ mid, b < targetTail) := by
  induction fuel generalizing cA with
  | zero => omega
  | succ fuel ih =>
    simp only [emitSeriesTail]
    have hts := takeSum_spec cA tB
    rcases hres : takeSum cA tB with ⟨d, cA'⟩
    simp only [hres] at hts
    rcases hts with ⟨hd, htail', hmarg', heval'⟩
    have hA' : cA'.WellFormed := by
      have := takeSum_wellFormed hA tB; rwa [hres] at this
    have hbound : ∀ n, cA.eval (n + tB) - cA.eval n ≤ cA.tail * tB := by
      intro n
      have hsp := Finset.sum_range_add cA.marginal n tB
      simp only [eval] at hsp ⊢
      rw [hsp, Nat.add_sub_cancel_left]
      calc (Finset.range tB).sum (fun j => cA.marginal (n + j))
          ≤ (Finset.range tB).sum (fun _ => cA.tail) :=
            Finset.sum_le_sum (fun j _ => marginal_le_tail hA _)
        _ = cA.tail * tB := by simp [Finset.sum_const, Nat.mul_comm]
    have hmono_diff : ∀ n1 n2, n1 ≤ n2 →
        cA.eval (n1 + tB) - cA.eval n1 ≤ cA.eval (n2 + tB) - cA.eval n2 := by
      intro n1 n2 h12
      have hsp1 := Finset.sum_range_add cA.marginal n1 tB
      have hsp2 := Finset.sum_range_add cA.marginal n2 tB
      simp only [eval] at hsp1 hsp2 ⊢
      rw [hsp1, hsp2, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
      exact Finset.sum_le_sum (fun j _ => marginal_mono hA (by omega))
    by_cases hlt : d < cA.tail * tB
    · simp only [hlt, ↓reduceIte]
      have hdec : cA'.zeros + cA'.mid.length < fuel := by
        unfold takeSum at hres
        by_cases hle : tB ≤ cA.zeros
        · simp only [hle, ↓reduceIte] at hres
          injection hres with _ hc; subst hc; simp; omega
        · simp only [hle, ↓reduceIte] at hres
          have hdrop := (takeSumGo_spec cA.tail cA.mid (tB - cA.zeros) 0).2
          rcases hgo : takeSumGo cA.tail cA.mid (tB - cA.zeros) 0 with ⟨s, rem⟩
          simp only [hgo] at hres hdrop
          injection hres with _ hc; subst hc
          have hlen_rem : rem.length = cA.mid.length - (tB - cA.zeros) := by simp [hdrop]
          change 0 + rem.length < fuel
          by_cases hz : 0 < cA.zeros
          · have : cA.mid.length - (tB - cA.zeros) ≤ cA.mid.length := Nat.sub_le _ _
            omega
          · have hz0 : cA.zeros = 0 := by omega
            have hpos_m : 0 < cA.mid.length := by
              by_contra hm0
              have hnil : cA.mid = [] := List.eq_nil_of_length_eq_zero (by omega)
              have hmarg_t : ∀ i, cA.marginal i = cA.tail := by
                intro i; simp [marginal, hz0, hnil]
              have hd_eq : d = cA.tail * tB := by
                rw [hd]; unfold eval
                simp [hmarg_t, Finset.sum_const, Nat.mul_comm]
              omega
            omega
      have hih := ih cA' hA' hdec
      simp only [htail'] at hih
      rcases hih with ⟨hget, hpair, hbdd⟩
      refine ⟨?_, ?_, ?_⟩
      · intro k; cases k with
        | zero => simp [hd, eval_zero]
        | succ k' =>
          simp only [List.getElem?_cons_succ, hget k', heval']
          have h1 : tB + (k' + 1) * tB = (k' + 2) * tB := by
            rw [Nat.succ_mul (k' + 1) tB, Nat.succ_mul k' tB]; omega
          have h2 : tB + k' * tB = (k' + 1) * tB := by rw [Nat.succ_mul]; omega
          have hm1 : cA.eval tB ≤ cA.eval ((k' + 1) * tB) := eval_mono cA (by rw [← h2]; exact Nat.le_add_right _ _)
          have hm2 : cA.eval ((k' + 1) * tB) ≤ cA.eval ((k' + 2) * tB) :=
            eval_mono cA (Nat.mul_le_mul_right _ (by omega))
          rw [h1, h2]
          exact Nat.sub_sub_sub_cancel_right hm1
      · rw [List.pairwise_cons]
        refine ⟨fun b hb => ?_, hpair⟩
        rcases List.mem_iff_getElem.mp hb with ⟨k, hk, rfl⟩
        have hg := hget k
        rw [List.getElem?_eq_getElem hk, Option.getD_some] at hg
        rw [hg, hd, heval']
        have hmd := hmono_diff 0 (tB + k * tB) (Nat.zero_le _)
        have hm1 : cA.eval tB ≤ cA.eval (tB + k * tB) := eval_mono cA (Nat.le_add_right _ _)
        have hm2 : cA.eval (tB + k * tB) ≤ cA.eval (tB + (k + 1) * tB) :=
          eval_mono cA (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _)
        have heq_t : tB + k * tB + tB = tB + (k + 1) * tB := by rw [Nat.succ_mul]; omega
        rw [heq_t, Nat.zero_add, eval_zero, Nat.sub_zero] at hmd
        rw [heval', Nat.sub_sub_sub_cancel_right hm1]
        exact hmd
      · intro b hb; simp only [List.mem_cons] at hb
        rcases hb with rfl | hb'; exact hlt; exact hbdd b hb'
    · simp only [hlt, ↓reduceIte]
      have hdeq : d = cA.tail * tB := le_antisymm (by rw [hd]; simpa [eval_zero] using hbound 0) (by omega)
      refine ⟨?_, List.Pairwise.nil, fun _ h => by cases h⟩
      intro k
      simp only [List.getElem?_nil, Option.getD_none]
      symm
      apply le_antisymm
      · have := hbound (k * tB)
        rwa [show k * tB + tB = (k + 1) * tB by rw [Nat.succ_mul]] at this
      · have := hmono_diff 0 (k * tB) (Nat.zero_le _)
        rw [show 0 + tB = tB by omega, eval_zero, Nat.sub_zero, ← hd, hdeq] at this
        rwa [show k * tB + tB = (k + 1) * tB by rw [Nat.succ_mul]] at this

lemma emitSeriesMid_spec (curA : CompressedCurve) (hA : curA.WellFormed)
    (bMid : List ℕ) (hbp : bMid.Pairwise (· ≤ ·)) (tB : ℕ) (htB : 0 < tB)
    (hbb : ∀ b ∈ bMid, 0 < b ∧ b ≤ tB) :
    let targetTail := curA.tail * tB
    let mid := emitSeriesMid curA bMid tB targetTail
    let bCurve : CompressedCurve := ⟨0, bMid, tB⟩
    (∀ k, (mid[k]?).getD targetTail = seriesMarginal curA bCurve 0 k) ∧
    mid.Pairwise (· ≤ ·) ∧
    (∀ b ∈ mid, b < targetTail) := by
  induction bMid generalizing curA with
  | nil =>
    have htail := emitSeriesTail_spec tB htB (curA.zeros + curA.mid.length + 1) curA hA (by omega)
    rcases htail with ⟨hget, hpair, hbdd⟩
    refine ⟨?_, hpair, hbdd⟩
    intro k
    change ((emitSeriesTail tB (curA.tail * tB) (curA.zeros + curA.mid.length + 1) curA)[k]?).getD (curA.tail * tB) = _
    rw [hget k]
    simp only [seriesMarginal, Nat.sub_zero]
    have hb : ∀ n, (⟨0, [], tB⟩ : CompressedCurve).eval n = n * tB := by
      intro n; have hm : ∀ i, (⟨0, [], tB⟩ : CompressedCurve).marginal i = tB := fun i => by simp [marginal]
      simp [eval, hm]
    rw [hb, hb]
  | cons b bs ih =>
    have hbpos : 0 < b := (hbb b (by simp)).1
    have hble : b ≤ tB := (hbb b (by simp)).2
    have hbp' := List.pairwise_cons.mp hbp
    have hts := takeSum_spec curA b
    rcases hres : takeSum curA b with ⟨d, curA'⟩
    simp only [hres] at hts
    rcases hts with ⟨hd, htail', hmarg', heval'⟩
    have hA' : curA'.WellFormed := by
      have := takeSum_wellFormed hA b; rwa [hres] at this
    have hdiff_le : ∀ n m, m ≤ tB → curA.eval (n + m) - curA.eval n ≤ curA.tail * tB := by
      intro n m hm
      have hsp := Finset.sum_range_add curA.marginal n m
      calc curA.eval (n + m) - curA.eval n
          = (Finset.range m).sum (fun j => curA.marginal (n + j)) := by
              change (Finset.range (n + m)).sum curA.marginal - (Finset.range n).sum curA.marginal = _
              rw [hsp, Nat.add_sub_cancel_left]
        _ ≤ (Finset.range m).sum (fun _ => curA.tail) :=
            Finset.sum_le_sum (fun j _ => marginal_le_tail hA _)
        _ = m * curA.tail := by simp [Finset.sum_const]
        _ ≤ tB * curA.tail := Nat.mul_le_mul_right _ hm
        _ = curA.tail * tB := Nat.mul_comm _ _
    have hbc_eval0 : (⟨0, b :: bs, tB⟩ : CompressedCurve).eval 0 = 0 := eval_zero _
    have hbc_eval1 : (⟨0, b :: bs, tB⟩ : CompressedCurve).eval 1 = b := by
      simp [eval_succ, eval_zero, marginal]
    have hbc_shift : ∀ k, (⟨0, b :: bs, tB⟩ : CompressedCurve).eval (k + 1) =
        b + (⟨0, bs, tB⟩ : CompressedCurve).eval k := by
      intro k; induction k with
      | zero => simp [hbc_eval1, eval_zero]
      | succ k' ihk =>
        rw [eval_succ (⟨0, b :: bs, tB⟩) (k' + 1), eval_succ (⟨0, bs, tB⟩) k', ihk, Nat.add_assoc]
        congr 1
    have hbc_le : ∀ x, (⟨0, b :: bs, tB⟩ : CompressedCurve).marginal x ≤ tB := by
      intro x; simp only [marginal, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
      match hm : (b :: bs)[x]? with
      | some v => exact (hbb v (List.mem_of_getElem? hm)).2
      | none => exact le_rfl
    have hbc_mono : Monotone (⟨0, b :: bs, tB⟩ : CompressedCurve).marginal := by
      intro i j hij; simp only [marginal, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
      match hm1 : (b :: bs)[i]?, hm2 : (b :: bs)[j]? with
      | some u, some v =>
        have hi := (List.getElem?_eq_some_iff.mp hm1).1
        have hj := (List.getElem?_eq_some_iff.mp hm2).1
        rw [List.getElem?_eq_getElem hi] at hm1
        rw [List.getElem?_eq_getElem hj] at hm2
        injection hm1 with hu; injection hm2 with hv; subst hu; subst hv
        by_cases heq : i = j
        · simp [heq]
        · exact List.pairwise_iff_getElem.mp hbp i j hi hj (by omega)
      | some u, none => exact (hbb u (List.mem_of_getElem? hm1)).2
      | none, some v =>
        have := List.getElem?_eq_none_iff.mp hm1
        have := (List.getElem?_eq_some_iff.mp hm2).1
        omega
      | none, none => exact le_rfl
    have hsm_mono : Monotone (seriesMarginal curA ⟨0, b :: bs, tB⟩ 0) := by
      intro q1 q2 hq
      have hlen : (⟨0, b :: bs, tB⟩ : CompressedCurve).marginal q1 ≤
          (⟨0, b :: bs, tB⟩ : CompressedCurve).marginal q2 := hbc_mono hq
      have hev : (⟨0, b :: bs, tB⟩ : CompressedCurve).eval q1 ≤
          (⟨0, b :: bs, tB⟩ : CompressedCurve).eval q2 := eval_mono _ hq
      have hs1 : seriesMarginal curA ⟨0, b :: bs, tB⟩ 0 q1 =
          (Finset.range ((⟨0, b :: bs, tB⟩ : CompressedCurve).marginal q1)).sum
            (fun j => curA.marginal ((⟨0, b :: bs, tB⟩ : CompressedCurve).eval q1 + j)) := by
        simp only [seriesMarginal, Nat.sub_zero]
        rw [eval_succ (⟨0, b :: bs, tB⟩) q1]
        have hsp := Finset.sum_range_add curA.marginal
          ((⟨0, b :: bs, tB⟩ : CompressedCurve).eval q1)
          ((⟨0, b :: bs, tB⟩ : CompressedCurve).marginal q1)
        change (Finset.range ((⟨0, b :: bs, tB⟩ : CompressedCurve).eval q1 +
            (⟨0, b :: bs, tB⟩ : CompressedCurve).marginal q1)).sum curA.marginal -
          (Finset.range ((⟨0, b :: bs, tB⟩ : CompressedCurve).eval q1)).sum curA.marginal = _
        rw [hsp, Nat.add_sub_cancel_left]
      have hs2 : seriesMarginal curA ⟨0, b :: bs, tB⟩ 0 q2 =
          (Finset.range ((⟨0, b :: bs, tB⟩ : CompressedCurve).marginal q2)).sum
            (fun j => curA.marginal ((⟨0, b :: bs, tB⟩ : CompressedCurve).eval q2 + j)) := by
        simp only [seriesMarginal, Nat.sub_zero]
        rw [eval_succ (⟨0, b :: bs, tB⟩) q2]
        have hsp := Finset.sum_range_add curA.marginal
          ((⟨0, b :: bs, tB⟩ : CompressedCurve).eval q2)
          ((⟨0, b :: bs, tB⟩ : CompressedCurve).marginal q2)
        change (Finset.range ((⟨0, b :: bs, tB⟩ : CompressedCurve).eval q2 +
            (⟨0, b :: bs, tB⟩ : CompressedCurve).marginal q2)).sum curA.marginal -
          (Finset.range ((⟨0, b :: bs, tB⟩ : CompressedCurve).eval q2)).sum curA.marginal = _
        rw [hsp, Nat.add_sub_cancel_left]
      rw [hs1, hs2]
      calc (Finset.range _).sum (fun j => curA.marginal (_ + j))
          ≤ (Finset.range _).sum (fun j => curA.marginal ((⟨0, b :: bs, tB⟩ : CompressedCurve).eval q2 + j)) :=
            Finset.sum_le_sum (fun j _ => marginal_mono hA (by omega))
        _ ≤ _ := by
            apply Finset.sum_le_sum_of_subset
            intro x hx; simp only [Finset.mem_range] at hx ⊢; omega
    simp only [emitSeriesMid, hres]
    by_cases hlt : d < curA.tail * tB
    · simp only [hlt, ↓reduceIte]
      have hih := ih curA' hA' hbp'.2 (fun x hx => hbb x (List.mem_cons_of_mem _ hx))
      simp only [htail'] at hih
      rcases hih with ⟨hget, hpair, hbdd⟩
      have hstep : ∀ k, seriesMarginal curA' ⟨0, bs, tB⟩ 0 k =
          seriesMarginal curA ⟨0, b :: bs, tB⟩ 0 (k + 1) := by
        intro k
        simp only [seriesMarginal, Nat.sub_zero, heval', hbc_shift]
        have hm1 : curA.eval b ≤ curA.eval (b + (⟨0, bs, tB⟩ : CompressedCurve).eval k) :=
          eval_mono curA (by omega)
        have hm2 : curA.eval (b + (⟨0, bs, tB⟩ : CompressedCurve).eval k) ≤
            curA.eval (b + (⟨0, bs, tB⟩ : CompressedCurve).eval (k + 1)) :=
          eval_mono curA (Nat.add_le_add_left (eval_mono (⟨0, bs, tB⟩ : CompressedCurve) (Nat.le_succ k)) b)
        omega
      refine ⟨?_, ?_, ?_⟩
      · intro k; cases k with
        | zero => simp [hd, seriesMarginal, hbc_eval0, hbc_eval1, eval_zero]
        | succ k' => simp [hget k', hstep k']
      · rw [List.pairwise_cons]
        refine ⟨fun v hv => ?_, hpair⟩
        rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
        have hg := hget k
        rw [List.getElem?_eq_getElem hk, Option.getD_some, hstep k] at hg
        rw [hg, hd]
        have := hsm_mono (Nat.zero_le (k + 1))
        simpa [seriesMarginal, hbc_eval0, hbc_eval1, eval_zero] using this
      · intro v hv; simp only [List.mem_cons] at hv
        rcases hv with rfl | hv'; exact hlt; exact hbdd v hv'
    · simp only [hlt, ↓reduceIte]
      have hdeq : d = curA.tail * tB := by
        have := hdiff_le 0 b hble
        rw [Nat.zero_add, eval_zero, Nat.sub_zero, ← hd] at this
        omega
      refine ⟨?_, List.Pairwise.nil, fun _ h => by cases h⟩
      intro k
      simp only [List.getElem?_nil, Option.getD_none]
      symm
      apply le_antisymm
      have hmk : (⟨0, b :: bs, tB⟩ : CompressedCurve).marginal k ≤ tB := hbc_le k
      simp only [seriesMarginal, Nat.sub_zero, eval_succ]
      exact hdiff_le _ _ hmk
      · have := hsm_mono (Nat.zero_le k)
        simpa [seriesMarginal, hbc_eval0, hbc_eval1, eval_zero, ← hd, hdeq] using this

lemma seriesCurve_core {cA cB : CompressedCurve} (hA : cA.WellFormed) (hB : cB.WellFormed) (c : ℕ) :
    (seriesCurve cA cB c).WellFormed ∧
    (∀ q, (seriesCurve cA cB c).eval q = cA.eval (cB.eval q - c)) ∧
    (seriesCurve cA cB c).mid.length ≤ cA.mid.length + cB.mid.length + 1 := by
  let threshold := c + cA.zeros
  let z := countLE cB threshold
  let bStart := cB.evalFast z
  let initialSkip := threshold - bStart
  let curA0 : CompressedCurve := ⟨initialSkip, cA.mid, cA.tail⟩
  let remB := cB.mid.drop (z - cB.zeros)
  let targetTail := cA.tail * cB.tail
  have hcurA0_wf : curA0.WellFormed := hA
  have hremB_pair : remB.Pairwise (· ≤ ·) := hB.2.1.sublist (List.drop_sublist _ _)
  have hremB_bb : ∀ b ∈ remB, 0 < b ∧ b ≤ cB.tail := fun b hb =>
    let h := hB.2.2 b (List.mem_of_mem_drop hb); ⟨h.1, le_of_lt h.2⟩
  have htB_pos : 0 < cB.tail := by have := hB.1; omega
  have hz_le : cB.eval z ≤ threshold := (countLE_spec hB threshold z).mp le_rfl
  have hz_next : threshold < cB.eval (z + 1) := by
    by_contra hle; have := (countLE_spec hB threshold (z + 1)).mpr (by omega); omega
  have hbStart_eq : bStart = cB.eval z := evalFast_eq_eval cB z
  have hz_ge : cB.zeros ≤ z := (countLE_spec hB threshold cB.zeros).mpr
    (by rw [eval_eq_zero_of_le cB le_rfl]; exact Nat.zero_le _)
  have hcurA0_eval : ∀ d, curA0.eval d = cA.eval (bStart + d - c) := by
    intro d
    by_cases hle : bStart + d ≤ threshold
    · have hd_le : d ≤ initialSkip := by simp [initialSkip]; omega
      rw [eval_eq_zero_of_le curA0 hd_le, eval_eq_zero_of_le cA (by simp [threshold] at hle; omega)]
    · have hd_gt : initialSkip < d := by simp [initialSkip]; omega
      have h1 := eval_shift_tail curA0 (d - initialSkip)
      have h2 := eval_shift_tail cA (bStart + d - c - cA.zeros)
      have hcur_eq : curA0.zeros + (d - initialSkip) = d := by simp [curA0]; omega
      have hcA_eq : cA.zeros + (bStart + d - c - cA.zeros) = bStart + d - c := by
        simp [threshold] at hle; omega
      have hidx : d - initialSkip = bStart + d - c - cA.zeros := by
        simp [initialSkip, threshold] at hle ⊢; omega
      rw [hcur_eq] at h1; rw [hcA_eq] at h2
      rw [h1, h2, hidx]
  have hremB_eval : ∀ k, (⟨0, remB, cB.tail⟩ : CompressedCurve).eval k = cB.eval (z + k) - bStart := by
    intro k
    have hsplit := Finset.sum_range_add cB.marginal z k
    simp only [eval, hbStart_eq] at hsplit ⊢
    have hcongr : (Finset.range k).sum (⟨0, remB, cB.tail⟩ : CompressedCurve).marginal =
        (Finset.range k).sum (fun j => cB.marginal (z + j)) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [marginal, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero,
        show ¬(z + j < cB.zeros) by omega, remB, List.getElem?_drop]
      have heq_idx : z - cB.zeros + j = z + j - cB.zeros := by omega
      rw [heq_idx]
    rw [hcongr, hsplit, Nat.add_sub_cancel_left]
  have hemit := emitSeriesMid_spec curA0 hcurA0_wf remB hremB_pair cB.tail htB_pos hremB_bb
  rcases hemit with ⟨hget, hpair, hbdd⟩
  have hmarg_eq : ∀ q, (seriesCurve cA cB c).marginal q = seriesMarginal cA cB c q := by
    intro q
    change (⟨z, emitSeriesMid curA0 remB cB.tail targetTail, targetTail⟩ : CompressedCurve).marginal q = _
    simp only [marginal]
    by_cases hq : q < z
    · simp only [hq, ↓reduceIte]
      have h1 : cB.eval q ≤ threshold := le_trans (eval_mono cB (le_of_lt hq)) hz_le
      have h2 : cB.eval (q + 1) ≤ threshold := le_trans (eval_mono cB hq) hz_le
      simp only [seriesMarginal]
      rw [eval_eq_zero_of_le cA (by omega), eval_eq_zero_of_le cA (by omega)]
    · simp only [hq, ↓reduceIte]
      have hg := hget (q - z)
      have hhead : (match (emitSeriesMid curA0 remB cB.tail targetTail)[q - z]? with
          | some b => b | none => targetTail) =
          ((emitSeriesMid curA0 remB cB.tail targetTail)[q - z]?).getD targetTail := by
        cases (emitSeriesMid curA0 remB cB.tail targetTail)[q - z]? <;> rfl
      rw [hhead, hg]
      simp only [seriesMarginal, Nat.sub_zero, hremB_eval, hcurA0_eval]
      have hq1 : z + (q - z + 1) = q + 1 := by omega
      have hq0 : z + (q - z) = q := by omega
      have hle1 : bStart ≤ cB.eval (q + 1) := by rw [hbStart_eq]; exact eval_mono cB (by omega)
      have hle0 : bStart ≤ cB.eval q := by rw [hbStart_eq]; exact eval_mono cB (by omega)
      rw [hq1, hq0, Nat.add_sub_cancel' hle1, Nat.add_sub_cancel' hle0]
  have hpos_mid : ∀ b ∈ (seriesCurve cA cB c).mid, 0 < b := by
    intro b hb
    rcases List.mem_iff_getElem.mp hb with ⟨k, hk, rfl⟩
    have hme := hmarg_eq (z + k)
    have hme' : ((seriesCurve cA cB c).mid[k]?).getD targetTail = seriesMarginal cA cB c (z + k) := by
      change (⟨z, emitSeriesMid curA0 remB cB.tail targetTail, targetTail⟩ : CompressedCurve).marginal (z + k) = _ at hme
      simp only [marginal, show ¬(z + k < z) by omega, ↓reduceIte, Nat.add_sub_cancel_left] at hme
      rw [← hme]
      change ((emitSeriesMid curA0 remB cB.tail targetTail)[k]?).getD targetTail = _
      cases (emitSeriesMid curA0 remB cB.tail targetTail)[k]? <;> rfl
    rw [List.getElem?_eq_getElem hk, Option.getD_some] at hme'
    have hsm_pos : 0 < seriesMarginal cA cB c z := by
      simp only [seriesMarginal]
      have h1 : cA.eval (cB.eval z - c) = 0 := eval_eq_zero_of_le cA (by omega)
      have h2 : 0 < cA.eval (cB.eval (z + 1) - c) := by
        by_contra h0
        have hz0 : cB.eval (z + 1) - c ≤ cA.zeros := (eval_eq_zero_iff hA _).mp (by omega)
        have hlt_th : threshold < cB.eval (z + 1) := hz_next
        simp only [threshold] at hlt_th
        omega
      omega
    have hsm_mono := seriesMarginal_mono hA hB c (Nat.le_add_right z k)
    rw [hme']; exact lt_of_lt_of_le hsm_pos hsm_mono
  have ht_ge : 2 ≤ targetTail := by
    calc 2 = 2 * 1 := by simp
      _ ≤ cA.tail * cB.tail := Nat.mul_le_mul hA.1 (le_trans (by omega : 1 ≤ 2) hB.1)
  have hwf : (seriesCurve cA cB c).WellFormed :=
    ⟨ht_ge, hpair, fun b hb => ⟨hpos_mid b hb, hbdd b hb⟩⟩
  have hev : ∀ q, (seriesCurve cA cB c).eval q = cA.eval (cB.eval q - c) := by
    intro q; unfold eval
    rw [Finset.sum_congr rfl (fun i _ => hmarg_eq i)]
    exact sum_seriesMarginal cA cB c q
  have hlen : (seriesCurve cA cB c).mid.length ≤ cA.mid.length + cB.mid.length + 1 := by
    let S := (Finset.range (seriesCurve cA cB c).mid.length).image (fun k => z + k)
    have hS : ∀ q ∈ S, 0 < seriesMarginal cA cB c q ∧ seriesMarginal cA cB c q < cA.tail * cB.tail := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
      have hklt := Finset.mem_range.mp hk
      rw [← hmarg_eq (z + k)]
      exact ⟨(marginal_pos_iff hwf (z + k)).mpr (by change z ≤ z + k; omega),
             (marginal_lt_tail_iff hwf (z + k)).mpr (by change z + k < z + _; omega)⟩
    have hcard := series_intermediate_count_le hA hB c S hS
    have hScard : S.card = (seriesCurve cA cB c).mid.length := by
      rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
    omega
  exact ⟨hwf, hev, hlen⟩

lemma seriesCurve_wellFormed {cA cB : CompressedCurve} (hA : cA.WellFormed) (hB : cB.WellFormed)
    (c : ℕ) : (seriesCurve cA cB c).WellFormed :=
  (seriesCurve_core hA hB c).1

lemma seriesCurve_eval {cA cB : CompressedCurve} (hA : cA.WellFormed) (hB : cB.WellFormed)
    (c q : ℕ) : (seriesCurve cA cB c).eval q = cA.eval (cB.eval q - c) :=
  (seriesCurve_core hA hB c).2.1 q

lemma seriesCurve_mid_length_le {cA cB : CompressedCurve} (hA : cA.WellFormed) (hB : cB.WellFormed)
    (c : ℕ) : (seriesCurve cA cB c).mid.length ≤ cA.mid.length + cB.mid.length + 1 :=
  (seriesCurve_core hA hB c).2.2

lemma seriesCurve_zeros_le {cA cB : CompressedCurve} (_hA : cA.WellFormed) (hB : cB.WellFormed)
    (c : ℕ) : (seriesCurve cA cB c).zeros ≤ cA.zeros + cB.zeros + c := by
  have hz_le : cB.eval (seriesCurve cA cB c).zeros ≤ c + cA.zeros :=
    (countLE_spec hB (c + cA.zeros) _).mp le_rfl
  by_cases hle : (seriesCurve cA cB c).zeros ≤ cB.zeros
  · omega
  · have hpos : ∀ j, cB.zeros ≤ j → 1 ≤ cB.marginal j := fun j hj =>
      (marginal_pos_iff hB j).mpr hj
    have hdiff : (seriesCurve cA cB c).zeros - cB.zeros ≤ cB.eval (seriesCurve cA cB c).zeros := by
      have hsplit := Finset.sum_range_add cB.marginal cB.zeros ((seriesCurve cA cB c).zeros - cB.zeros)
      rw [show cB.zeros + ((seriesCurve cA cB c).zeros - cB.zeros) = (seriesCurve cA cB c).zeros by omega] at hsplit
      rw [eval, hsplit]
      have hge := Finset.sum_le_sum (s := Finset.range ((seriesCurve cA cB c).zeros - cB.zeros))
        (f := fun _ => 1) (g := fun k => cB.marginal (cB.zeros + k))
        (fun k _ => hpos _ (by omega))
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_id] at hge
      omega
    omega

/-! ### Full network compression theorem -/

/-- Canonical compressed curve for a directed SP network `N` and internal stock `C`. -/
def compressNet {V : Type*} (N : SPNet V) (C : V → ℕ) : CompressedCurve :=
  match N with
  | .edge _ _ _ a => edgeCurve a
  | .parallel A B => mergeCurve (compressNet A C) (compressNet B C)
  | .series A B => seriesCurve (compressNet A C) (compressNet B C) (C A.sink)

theorem compressNet_wellFormed {V : Type*} [DecidableEq V] {N : SPNet V} (h : N.Valid) (C : V → ℕ) :
    (compressNet N C).WellFormed := by
  induction h with
  | edge ha _ => exact edgeCurve_wellFormed ha
  | parallel _ _ _ _ _ _ ihA ihB => exact mergeCurve_wellFormed ihA ihB
  | series _ _ _ _ _ _ _ _ ihA ihB => exact seriesCurve_wellFormed ihA ihB _

theorem compressNet_eval {V : Type*} [DecidableEq V] {N : SPNet V} (h : N.Valid) (C : V → ℕ) (q : ℕ) :
    (compressNet N C).eval q = SPNet.demand N C q := by
  induction h generalizing q with
  | edge _ _ => simp [compressNet, edgeCurve_eval, SPNet.demand_edge]
  | parallel hA hB _ _ _ _ ihA ihB =>
    rw [compressNet, eval_mergeCurve_exact (compressNet_wellFormed hA C) (compressNet_wellFormed hB C),
      SPNet.demand_parallel]
    congr 1; funext i; rw [ihA, ihB]
  | series hA hB _ _ _ _ _ _ ihA ihB =>
    rw [compressNet, seriesCurve_eval (compressNet_wellFormed hA C) (compressNet_wellFormed hB C),
      SPNet.demand_series, ihA, ihB]

theorem compressNet_evalFast {V : Type*} [DecidableEq V] {N : SPNet V} (h : N.Valid) (C : V → ℕ) (q : ℕ) :
    (compressNet N C).evalFast q = SPNet.demand N C q := by
  rw [evalFast_eq_eval, compressNet_eval h C q]

/-- **Headline compression bound (Theorem 6):**
The number of intermediate marginals `E` is at most the number of series joins `s`,
completely independent of internal stock values. -/
theorem compressNet_mid_length_le_seriesCount {V : Type*} [DecidableEq V]
    {N : SPNet V} (h : N.Valid) (C : V → ℕ) :
    (compressNet N C).mid.length ≤ N.seriesCount := by
  induction h with
  | edge _ _ => simp [compressNet, edgeCurve, SPNet.seriesCount]
  | parallel _ _ _ _ _ _ ihA ihB =>
    simp only [compressNet, SPNet.seriesCount]
    exact le_trans (mergeCurve_mid_length_le _ _) (Nat.add_le_add ihA ihB)
  | @series A B hA hB _ _ _ _ _ _ ihA ihB =>
    simp only [compressNet, SPNet.seriesCount]
    have hstep := seriesCurve_mid_length_le (compressNet_wellFormed hA C) (compressNet_wellFormed hB C) (C A.sink)
    omega

theorem compressNet_tail_eq_minPathCost {V : Type*} [DecidableEq V]
    {N : SPNet V} (h : N.Valid) (C : V → ℕ) :
    (compressNet N C).tail = N.minPathCost := by
  induction h with
  | edge _ _ => rfl
  | parallel _ _ _ _ _ _ ihA ihB => simp [compressNet, mergeCurve, SPNet.minPathCost, ihA, ihB]
  | series _ _ _ _ _ _ _ _ ihA ihB => simp [compressNet, seriesCurve, SPNet.minPathCost, ihA, ihB]

theorem compressNet_zeros_le_totalInternalStock {V : Type*} [DecidableEq V]
    {N : SPNet V} (h : N.Valid) (C : V → ℕ) :
    (compressNet N C).zeros ≤ N.totalInternalStock C := by
  induction h with
  | edge _ _ => simp [compressNet, edgeCurve, SPNet.totalInternalStock, SPNet.interiors]
  | parallel hA hB hsrc hsink hint harc ihA ihB =>
    have hpar : (SPNet.parallel _ _).Valid := SPNet.Valid.parallel hA hB hsrc hsink hint harc
    rw [SPNet.parallel_interiors_sum hpar C]
    simp only [compressNet, mergeCurve]
    exact Nat.add_le_add ihA ihB
  | @series A B hA hB hjoin hst hsB htA hint harc ihA ihB =>
    have hser : (SPNet.series A B).Valid := SPNet.Valid.series hA hB hjoin hst hsB htA hint harc
    rw [SPNet.series_interiors_sum hser C]
    simp only [compressNet]
    have hstep := seriesCurve_zeros_le (compressNet_wellFormed hA C) (compressNet_wellFormed hB C) (C A.sink)
    omega

/-- Discrete convexity of the exact operational demand function `F_N(q)`. -/
theorem demand_convex {V : Type*} [DecidableEq V] {N : SPNet V} (h : N.Valid) (C : V → ℕ)
    {q : ℕ} (hq : 1 ≤ q) :
    SPNet.demand N C q - SPNet.demand N C (q - 1) ≤
      SPNet.demand N C (q + 1) - SPNet.demand N C q := by
  have h1 := compressNet_eval h C (q - 1)
  have h2 := compressNet_eval h C q
  have h3 := compressNet_eval h C (q + 1)
  rw [← h1, ← h2, ← h3]
  have hw := compressNet_wellFormed h C
  cases q with
  | zero => omega
  | succ k =>
    simp only [Nat.succ_sub_one, eval_succ, Nat.add_sub_cancel_left]
    exact marginal_mono hw (Nat.le_succ k)

/-- Exact polynomial-bit bound `F_N(q) ≤ q * λ`. -/
theorem demand_le_mul_minPathCost {V : Type*} [DecidableEq V] {N : SPNet V} (h : N.Valid)
    (C : V → ℕ) (q : ℕ) :
    SPNet.demand N C q ≤ q * N.minPathCost := by
  rw [← compressNet_eval h C q, ← compressNet_tail_eq_minPathCost h C]
  exact eval_le_mul_tail (compressNet_wellFormed h C) q

/-- Exact operational equivalence with the compressed fast evaluator. -/
theorem delivers_iff_compressNet {V : Type*} [DecidableEq V] {N : SPNet V} (h : N.Valid)
    (C : V → ℕ) (p q : ℕ) :
    SPNet.Delivers N C p q ↔ (compressNet N C).evalFast q ≤ p := by
  rw [SPNet.delivers_iff_demand_le h C p q, ← compressNet_evalFast h C q]

end CompressedCurve

end PaperD3
