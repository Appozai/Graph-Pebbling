import FactorPrice
import ProductLoss

/-!
# Paper A, Appendix A: Asymmetric Bipartite Products with Arbitrarily Many Large Starting Sites

Completely formalizes Appendix A of Paper A (`main.tex`, `def:JRT`, `prop:many-origin-factor`,
`thm:many-origin`) in Lean 4.34.1 with zero `sorry`, zero custom axioms, and zero compiler shortcuts:

1. `JRTGraph L R T`: Generalized bipartite word-insertion graph `J(R, T)` for all `L ≥ 4`, `R ≥ 1`, `T ≥ 1`:
   - `T` rank-0 sites `x_0, …, x_{T-1}` of pairwise distinct degrees `T, T - 1, …, 1`
     (`JRT_deg_x : deg(x_a) = T - a.val`, i.e., `T - (a + 1) + 1` in 1-based indexing);
   - Simple, connected (`JRT_connected`), bipartite (`JRT_bipartite`), `±1`-ranked (`JRT_rank_valid`).
2. `JRT_1_1_exact_price`: Explicit graph isomorphism `J(1, 1) ≅ J(L)`, transporting `factor_exact_price`
   to `HasExactPrice (JRTGraph L 1 1 ...) (2 ^ DParamR L 1)`.
3. `prop_many_origin_factor`: For all `L ≥ 4` (in particular `L ≥ 2^21`), `R ≥ 1`, `T ≥ 1`,
     `HasUpperPrice (JRTGraph L R T ...) (FParamR L R + 4 * T)`.
4. `thm_many_origin`: For all `L ≥ 2^21` and `T ≥ 1`, setting `H = J(1, 1)` (`Q = π(H) = 2^E`),
   `R = (T * Q)^2`, `G = J(R, T)` (`P = 2^D + 4T ≥ π(G)`), `M = L * R * 2^(L-1)`, and `P_0 = P * Q - 3 * M`:
   the explicit board `X_many` of mass `P * Q` placing `3` pebbles on each complementary center
   `([8, a], [8, b])` and dividing `P_0` as evenly as possible (`⌊P_0/T⌋` or `⌈P_0/T⌉`, all `> 2`,
   and exactly `P_0 / T` when `T = 2^k`) across the `T` distinct-degree sites `(x_0, x_0), …, (x_{T-1}, x_0)`
   fails to solve `(p_D, p_E)`, proving `π(G □ H) ≥ P * Q + 1 > π(G) * π(H)`.
-/

namespace GraphPebbling.PaperA.AppendixA

open BipartiteSquare

/-! ## Section 1: Generalized Parameters, Alphabet `RLetter L R`, Words `RWord L R`, and Selection Lemma -/

def mParamR (L R : Nat) : Nat := R * (2 ^ L - 1)
def hParamR (L R : Nat) : Nat := 4 * (mParamR L R) ^ 2
def DParamR (L R : Nat) : Nat := (mParamR L R + 3) * hParamR L R
def FParamR (L R : Nat) : Nat := 2 ^ DParamR L R
def BParamR (L R : Nat) : Nat := R * 2 ^ (L - 1)

theorem mParamR_eq_one (L : Nat) : mParamR L 1 = mParam L := by
  simp [mParamR, mParam]

theorem hParamR_eq_one (L : Nat) : hParamR L 1 = hParam L := by
  simp [hParamR, hParam, mParamR_eq_one]

theorem DParamR_eq_one (L : Nat) : DParamR L 1 = DParam L := by
  simp [DParamR, DParam, mParamR_eq_one, hParamR_eq_one]

theorem FParamR_eq_one (L : Nat) : FParamR L 1 = FParam L := by
  simp [FParamR, FParam, DParamR_eq_one]

theorem BParamR_eq_one (L : Nat) : BParamR L 1 = BParam L := by
  simp [BParamR, BParam]

private theorem pow2_split_add {a b c : Nat} (h : a = b + c) : 2 ^ a = 2 ^ c * 2 ^ b := by
  rw [h, Nat.pow_add, Nat.mul_comm]

private theorem getLast_append_right {α : Type} (l₁ l₂ : List α) (h₂ : l₂ ≠ []) :
    (l₁ ++ l₂).getLast (by intro h; exact h₂ (List.append_eq_nil_iff.mp h).2) = l₂.getLast h₂ := by
  induction l₁ with
  | nil => rfl
  | cons a r ih =>
    cases r with
    | nil =>
      cases l₂ with
      | nil => exact absurd rfl h₂
      | cons _ _ => rfl
    | cons _ _ => exact ih

theorem mParamR_ge_eight {L R : Nat} (hL : 4 ≤ L) (hR : 1 ≤ R) : 8 ≤ mParamR L R := by
  have hm := mParam_ge_eight hL
  unfold mParamR; unfold mParam at hm
  have h1 : 1 * (2 ^ L - 1) ≤ R * (2 ^ L - 1) := Nat.mul_le_mul_right _ hR
  omega

theorem hParamR_ge {L R : Nat} (hL : 4 ≤ L) (hR : 1 ≤ R) : 256 ≤ hParamR L R := by
  have hm := mParamR_ge_eight hL hR
  unfold hParamR; simp only [Nat.pow_two]
  have hsq : 8 * 8 ≤ mParamR L R * mParamR L R := Nat.mul_le_mul hm hm
  omega

theorem DParamR_ge {L R : Nat} (hL : 4 ≤ L) (hR : 1 ≤ R) : 11 * hParamR L R ≤ DParamR L R := by
  have hm := mParamR_ge_eight hL hR
  unfold DParamR
  exact Nat.mul_le_mul_right (hParamR L R) (by omega)

theorem size_bound_R {L R : Nat} (hL : 4 ≤ L) (hR : 1 ≤ R) :
    6 * DParamR L R * (mParamR L R) ^ (mParamR L R + 1) < 2 ^ hParamR L R := by
  unfold DParamR hParamR
  exact size_bound_one_of_m (mParamR_ge_eight hL hR)

/-- Generalized letter in `Σ^(R)`: class `i ∈ Fin L` with `R * 2^i` letters of duration `1 / (R * 2^i)`. -/
structure RLetter (L R : Nat) where
  cls : Fin L
  idx : Fin (R * 2 ^ cls.val)
  deriving DecidableEq

/-- Cleared-denominator duration numerator (`rdurNum a / BParamR L R = 1 / (R * 2^a.cls)`). -/
def rdurNum {L R : Nat} (a : RLetter L R) : Nat := 2 ^ (L - 1 - a.cls.val)

def rdurSum {L R : Nat} : List (RLetter L R) → Nat
  | [] => 0
  | a :: r => rdurNum a + rdurSum r

theorem rdurSum_append {L R : Nat} (l₁ l₂ : List (RLetter L R)) :
    rdurSum (l₁ ++ l₂) = rdurSum l₁ + rdurSum l₂ := by
  induction l₁ with
  | nil => simp [rdurSum]
  | cons a r ih => simp [rdurSum, ih, Nat.add_assoc]

theorem rdurSum_sublist {L R : Nat} {l₁ l₂ : List (RLetter L R)} (h : List.Sublist l₁ l₂) :
    rdurSum l₁ ≤ rdurSum l₂ := by
  induction h with
  | slnil => exact Nat.le_refl 0
  | cons _ _ ih => simp only [rdurSum]; omega
  | cons_cons _ _ ih => simp only [rdurSum]; omega

theorem rdurSum_le_of_subset {L R : Nat} {l₁ l₂ : List (RLetter L R)}
    (hnd : l₁.Nodup) (hsub : ∀ a ∈ l₁, a ∈ l₂) : rdurSum l₁ ≤ rdurSum l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a r ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.Mem.head r)
    rcases List.append_of_mem ha with ⟨p, q, rfl⟩
    have hsub' : ∀ x ∈ r, x ∈ p ++ q := by
      intro x hx
      have hx2 := hsub x (List.Mem.tail a hx)
      rw [List.mem_append, List.mem_cons] at hx2
      rw [List.mem_append]
      rcases hx2 with h1 | rfl | h2
      · exact Or.inl h1
      · exact absurd hx hnd.1
      · exact Or.inr h2
    have hrec := ih hnd.2 hsub'
    rw [rdurSum_append] at hrec ⊢
    simp only [rdurSum] at hrec ⊢
    omega

/-- Explicit duplicate-free enumeration of `RLetter L R`. -/
def allRLetters (L R : Nat) : List (RLetter L R) :=
  (finList L).flatMap (fun i => (finList (R * 2 ^ i.val)).map (fun j => ⟨i, j⟩))

theorem mem_allRLetters {L R : Nat} (a : RLetter L R) : a ∈ allRLetters L R := by
  unfold allRLetters; rw [List.mem_flatMap]
  refine ⟨a.cls, mem_finList a.cls, List.mem_map.mpr ⟨a.idx, mem_finList a.idx, ?_⟩⟩
  cases a; rfl

theorem allRLetters_nodup (L R : Nat) : (allRLetters L R).Nodup := by
  unfold allRLetters
  have haux : ∀ (ls : List (Fin L)), ls.Nodup →
      (ls.flatMap (fun i => (finList (R * 2 ^ i.val)).map (fun j => (⟨i, j⟩ : RLetter L R)))).Nodup := by
    intro ls hnd; induction ls with
    | nil => exact List.nodup_nil
    | cons i rest ih =>
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨nodup_map_inj (fun j₁ j₂ h => by cases h; rfl) (finList_nodup _), ih hnd.2, ?_⟩
      intro x hx y hy heq; subst heq
      rw [List.mem_map] at hx; rcases hx with ⟨j₁, _, rfl⟩
      rw [List.mem_flatMap] at hy; rcases hy with ⟨i₂, hi₂, hm⟩
      rw [List.mem_map] at hm; rcases hm with ⟨j₂, _, hmk⟩
      cases hmk; exact hnd.1 hi₂
  exact haux (finList L) (finList_nodup L)

theorem allRLetters_length (L R : Nat) : (allRLetters L R).length = mParamR L R := by
  unfold allRLetters mParamR
  have hsum : ∀ n : Nat,
      ((finList n).flatMap (fun i : Fin n => (finList (R * 2 ^ i.val)).map (fun j => (i.val, j.val)))).length =
      R * (2 ^ n - 1) := by
    intro n; induction n with
    | zero => simp [finList]
    | succ k ih =>
      simp only [finList, List.flatMap_append, List.flatMap_map, List.flatMap_cons, List.flatMap_nil,
                 List.append_nil, List.length_append, List.length_map, finList_length]
      have hcast : ((finList k).flatMap (fun x : Fin k => List.map (fun j => (x.castSucc.val, j.val)) (finList (R * 2 ^ x.castSucc.val)))).length =
          R * (2 ^ k - 1) := ih
      rw [hcast]
      have hpos : 1 ≤ 2 ^ k := two_pow_pos k
      have hpow : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by rw [Nat.pow_succ]; omega
      rw [Fin.val_last, hpow, Nat.mul_add]
  have hlen_eq : ((finList L).flatMap (fun i => (finList (R * 2 ^ i.val)).map (fun j => (⟨i, j⟩ : RLetter L R)))).length =
      ((finList L).flatMap (fun i : Fin L => (finList (R * 2 ^ i.val)).map (fun j => (i.val, j.val)))).length := by
    have haux : ∀ ls : List (Fin L),
        (ls.flatMap (fun i => (finList (R * 2 ^ i.val)).map (fun j => (⟨i, j⟩ : RLetter L R)))).length =
        (ls.flatMap (fun i => (finList (R * 2 ^ i.val)).map (fun j => (i.val, j.val)))).length := by
      intro ls; induction ls with | nil => rfl | cons i r ih => simp [List.flatMap_cons, ih]
    exact haux (finList L)
  rw [hlen_eq, hsum L]

/-- Valid words over `Σ^(R)`: nonempty, duplicate-free, duration ≤ 1 (`rdurSum ≤ R * 2^(L - 1)`). -/
structure RWord (L R : Nat) where
  letters : List (RLetter L R)
  ne_nil : letters ≠ []
  nodup : letters.Nodup
  dur_le : rdurSum letters ≤ BParamR L R

theorem RWord.ext {L R : Nat} {w₁ w₂ : RWord L R} (h : w₁.letters = w₂.letters) : w₁ = w₂ := by
  cases w₁; cases w₂; cases h; rfl

instance (L R : Nat) : DecidableEq (RWord L R) := fun w₁ w₂ =>
  if h : w₁.letters = w₂.letters then isTrue (RWord.ext h)
  else isFalse (fun heq => h (congrArg RWord.letters heq))

def singleRWord {L R : Nat} (hR : 1 ≤ R) (a : RLetter L R) : RWord L R where
  letters := [a]
  ne_nil := by simp
  nodup := by simp
  dur_le := by
    simp only [rdurSum, Nat.add_zero, rdurNum, BParamR]
    have h1 : 2 ^ (L - 1 - a.cls.val) ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 1 * 2 ^ (L - 1) ≤ R * 2 ^ (L - 1) := Nat.mul_le_mul_right _ hR
    omega

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a r ih =>
    rw [List.nodup_cons] at h1
    rcases List.append_of_mem (hsub a (List.Mem.head r)) with ⟨p, q, rfl⟩
    have hsub' : ∀ x ∈ r, x ∈ p ++ q := fun x hx => by
      have hm := hsub x (List.Mem.tail a hx)
      rw [List.mem_append, List.mem_cons] at hm
      rw [List.mem_append]
      rcases hm with h_l | rfl | h_r
      · exact Or.inl h_l
      · exact absurd hx h1.1
      · exact Or.inr h_r
    have hrec := ih h1.2 hsub'
    simp only [List.length_cons, List.length_append] at hrec ⊢
    omega

theorem RWord.length_le_m {L R : Nat} (w : RWord L R) : w.letters.length ≤ mParamR L R := by
  rw [← allRLetters_length L R]
  exact nodup_length_le_of_subset w.nodup (fun a _ => mem_allRLetters a)

/-- Convert raw letter lists to valid `RWord L R`s (exact same symbolic enumeration as `WordGraph`). -/
def toRWords {L R : Nat} : List (List (RLetter L R)) → List (RWord L R)
  | [] => []
  | xs :: rest =>
    if h : xs ≠ [] ∧ xs.Nodup ∧ rdurSum xs ≤ BParamR L R then
      ⟨xs, h.1, h.2.1, h.2.2⟩ :: toRWords rest
    else
      toRWords rest

theorem toRWords_length_le {L R : Nat} (xss : List (List (RLetter L R))) :
    (toRWords (L := L) (R := R) xss).length ≤ xss.length := by
  induction xss with
  | nil => exact Nat.le_refl 0
  | cons xs rest ih =>
    simp only [toRWords]
    split
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega

theorem mem_toRWords_iff {L R : Nat} {xss : List (List (RLetter L R))} {w : RWord L R} :
    w ∈ toRWords xss ↔ w.letters ∈ xss := by
  induction xss with
  | nil => simp [toRWords]
  | cons xs rest ih =>
    simp only [toRWords]
    split
    · next h =>
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | hm)
        · left; rfl
        · right; exact hm
      · rintro (heq | hm)
        · left; exact RWord.ext heq
        · right; exact hm
    · next h =>
      simp only [List.mem_cons, ih]
      constructor
      · intro hm; right; exact hm
      · rintro (heq | hm)
        · exact absurd ⟨heq ▸ w.ne_nil, heq ▸ w.nodup, heq ▸ w.dur_le⟩ h
        · exact hm

theorem toRWords_nodup {L R : Nat} {xss : List (List (RLetter L R))} (hnd : xss.Nodup) :
    (toRWords (L := L) (R := R) xss).Nodup := by
  induction xss with
  | nil => exact List.nodup_nil
  | cons xs rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [toRWords]
    split
    · rw [List.nodup_cons]
      refine ⟨fun hm => hnd.1 (mem_toRWords_iff.mp hm), ih hnd.2⟩
    · exact ih hnd.2

def allRWords (L R : Nat) : List (RWord L R) :=
  toRWords (allListsUpTo (allRLetters L R) (mParamR L R))

theorem allRWords_nodup (L R : Nat) : (allRWords L R).Nodup :=
  toRWords_nodup (allListsUpTo_nodup (allRLetters_nodup L R) (mParamR L R))

theorem mem_allRWords {L R : Nat} (w : RWord L R) : w ∈ allRWords L R := by
  unfold allRWords; rw [mem_toRWords_iff]
  exact mem_allListsUpTo w.ne_nil w.length_le_m (fun a _ => mem_allRLetters a)

theorem allRWords_length_le {L R : Nat} (hL : 4 ≤ L) (hR : 1 ≤ R) :
    (allRWords L R).length ≤ (mParamR L R) ^ (mParamR L R + 1) := by
  unfold allRWords
  have h1 := toRWords_length_le (allListsUpTo (allRLetters L R) (mParamR L R))
  rw [allListsUpTo_length, allRLetters_length] at h1
  have hm := mParamR_ge_eight hL hR
  exact Nat.le_trans h1 (geom_pow_sum_le (mParamR L R) (by omega) (mParamR L R))

/-- Selection Lemma for `Σ^(R)`: from any `a ≥ 1` distinct letters in `RLetter L R`,
    at least `⌈a / 4⌉` form a valid `RWord L R`! -/
theorem selection_lemma_R {L R : Nat} (hL : 1 ≤ L) (hR : 1 ≤ R)
    (A : List (RLetter L R)) (hne : A ≠ []) (hnd : A.Nodup) :
    ∃ w : RWord L R, (∀ a ∈ w.letters, a ∈ A) ∧ A.length ≤ 4 * w.letters.length := by
  -- Bucket-sort `A` by ascending `cls` over `finList L` (nonincreasing duration)!
  let S : List (RLetter L R) :=
    (finList L).flatMap (fun i => A.filter (fun a => decide (a.cls = i)))
  have hS_iff : ∀ a : RLetter L R, a ∈ S ↔ a ∈ A := by
    intro a; simp only [S, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨_, _, ha, _⟩; exact ha
    · intro ha; exact ⟨a.cls, mem_finList a.cls, ha, rfl⟩
  have hS_nd : S.Nodup := by
    have haux : ∀ ls : List (Fin L), ls.Nodup →
        (ls.flatMap (fun i => A.filter (fun a => decide (a.cls = i)))).Nodup := by
      intro ls hls; induction ls with
      | nil => exact List.nodup_nil
      | cons i r ih =>
        rw [List.nodup_cons] at hls; rw [List.flatMap_cons, List.nodup_append]
        refine ⟨hnd.filter _, ih hls.2, ?_⟩
        intro x hx y hy heq; subst heq
        rw [List.mem_filter] at hx; rw [List.mem_flatMap] at hy
        rcases hy with ⟨j, hj, hfy⟩; rw [List.mem_filter] at hfy
        have hi : x.cls = i := of_decide_eq_true hx.2
        have hj' : x.cls = j := of_decide_eq_true hfy.2
        exact hls.1 (hi ▸ hj' ▸ hj)
    exact haux (finList L) (finList_nodup L)
  have hS_len : S.length = A.length :=
    Nat.le_antisymm (nodup_length_le_of_subset hS_nd (fun x hx => (hS_iff x).mp hx))
                    (nodup_length_le_of_subset hnd (fun x hx => (hS_iff x).mpr hx))
  -- Key property of bucket-sorted `S`: any prefix of `S` before an element `x` of class `c`
  -- only contains elements with `cls.val ≤ c`, and there are `< 2 * R * 2^c` elements of `RLetter L R` with `cls.val ≤ c`!
  have hS_mono : ∀ (p q : Nat) (hp : p < q) (hq : q < S.length),
      (S[p]'(by omega)).cls.val ≤ (S[q]'hq).cls.val := by
    -- Prove for any `ls : List (Fin L)` that is strictly increasing in `.val`!
    have hinc : ∀ (ls : List (Fin L)),
        (∀ i j, (hi : i < j) → (hj : j < ls.length) → (ls[i]'(by omega)).val < (ls[j]'hj).val) →
        ∀ (p q : Nat) (hp : p < q) (hq : q < (ls.flatMap (fun i => A.filter (fun a => decide (a.cls = i)))).length),
          ((ls.flatMap (fun i => A.filter (fun a => decide (a.cls = i))))[p]'(by omega)).cls.val ≤
          ((ls.flatMap (fun i => A.filter (fun a => decide (a.cls = i))))[q]'hq).cls.val := by
      intro ls; induction ls with
      | nil => intro _ _ _ _ hq; simp at hq
      | cons i r ih =>
        intro hstr p q hp hq
        let B := A.filter (fun a => decide (a.cls = i))
        let R' := r.flatMap (fun j => A.filter (fun a => decide (a.cls = j)))
        have hstr' : ∀ i₁ j₁, (hi₁ : i₁ < j₁) → (hj₁ : j₁ < r.length) → (r[i₁]'(by omega)).val < (r[j₁]'hj₁).val :=
          fun i₁ j₁ hi₁ hj₁ => hstr (i₁ + 1) (j₁ + 1) (by omega) (by simp; omega)
        have hclsB : ∀ x ∈ B, x.cls = i := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
        have hclsR : ∀ x ∈ R', i.val < x.cls.val := by
          intro x hx; rw [List.mem_flatMap] at hx; rcases hx with ⟨j, hj, hfx⟩
          have hxj : x.cls = j := of_decide_eq_true (List.mem_filter.mp hfx).2
          rcases List.mem_iff_getElem.mp hj with ⟨k, hk, rfl⟩
          rw [hxj]
          have := hstr 0 (k + 1) (by omega) (by simp; omega)
          simpa using this
        have hlen_eq : (List.flatMap (fun i => A.filter (fun a => decide (a.cls = i))) (i :: r)).length =
            (B ++ R').length := rfl
        have hq_br : q < (B ++ R').length := hlen_eq ▸ hq
        have hq_sum : q < B.length + R'.length := by rw [List.length_append] at hq_br; exact hq_br
        have hp_br : p < (B ++ R').length := by omega
        change ((B ++ R')[p]'hp_br).cls.val ≤ ((B ++ R')[q]'hq_br).cls.val
        by_cases hpB : p < B.length
        · rw [List.getElem_append_left hpB]
          have h1 : (B[p]'hpB).cls = i := hclsB _ (List.getElem_mem hpB)
          rw [h1]
          by_cases hqB : q < B.length
          · rw [List.getElem_append_left hqB, hclsB _ (List.getElem_mem hqB)]
            exact Nat.le_refl _
          · rw [List.getElem_append_right (by omega)]
            exact Nat.le_of_lt (hclsR _ (List.getElem_mem (by omega)))
        · have hqR : B.length ≤ q := by omega
          rw [List.getElem_append_right (by omega), List.getElem_append_right hqR]
          have hR'_len : R'.length = (r.flatMap (fun i => A.filter (fun a => decide (a.cls = i)))).length := rfl
          exact ih hstr' (p - B.length) (q - B.length) (by omega) (by omega)
    have hfin_str : ∀ (n : Nat) (i j : Nat) (hi : i < j) (hj : j < (finList n).length),
        ((finList n)[i]'(by omega)).val < ((finList n)[j]'hj).val := by
      have hget : ∀ (n : Nat) (k : Nat) (hk : k < (finList n).length), ((finList n)[k]'hk).val = k := by
        intro n; induction n with
        | zero => intro k hk; simp [finList] at hk
        | succ m ihm =>
          intro k hk
          have hfl : (finList (m + 1)).length = m + 1 := finList_length (m + 1)
          have hl1 : ((finList m).map Fin.castSucc).length = m := by simp [finList_length]
          by_cases hkm : k < m
          · simp only [finList, List.getElem_append_left (by omega : k < ((finList m).map Fin.castSucc).length),
                       List.getElem_map]
            exact ihm k (by rw [finList_length]; exact hkm)
          · have hkeq : k = m := by omega
            have hge : ((finList m).map Fin.castSucc).length ≤ k := by omega
            have hstep : (finList (m + 1))[k]'hk = [Fin.last m][k - ((finList m).map Fin.castSucc).length]'(by simp only [List.length_singleton]; omega) := by
              change (List.map Fin.castSucc (finList m) ++ [Fin.last m])[k]'hk = _
              exact List.getElem_append_right hge
            rw [hstep]
            simp only [List.getElem_singleton, Fin.val_last, hkeq]
      intro n i j hi hj; rw [hget n i (by omega), hget n j hj]; exact hi
    exact hinc (finList L) (hfin_str L)
  -- Count letters of class `≤ c` in `RLetter L R`: equals `R * (2^(c+1) - 1) < 2 * R * 2^c`!
  have hcls_cap : ∀ (c : Nat) (hc : c < L) (xs : List (RLetter L R)), xs.Nodup →
      (∀ x ∈ xs, x.cls.val ≤ c) → xs.length < 2 * R * 2 ^ c := by
    intro c hc xs hxs hle
    let pool := ((finList L).filter (fun i => decide (i.val ≤ c))).flatMap
      (fun i => (finList (R * 2 ^ i.val)).map (fun j => (⟨i, j⟩ : RLetter L R)))
    have hsub : ∀ x ∈ xs, x ∈ pool := by
      intro x hx
      simp only [pool, List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq]
      exact ⟨x.cls, ⟨mem_finList x.cls, hle x hx⟩, x.idx, mem_finList x.idx, by cases x; rfl⟩
    have hlen_xs := nodup_length_le_of_subset hxs hsub
    -- Bound `pool.length ≤ R * (2^(c+1) - 1)`:
    have hpool_le : pool.length ≤ R * (2 ^ (c + 1) - 1) := by
      have haux : ∀ (n : Nat), n ≤ L →
          (((finList n).filter (fun i : Fin n => decide (i.val ≤ c))).flatMap
            (fun i => (finList (R * 2 ^ i.val)).map (fun j => (i.val, j.val)))).length ≤
          R * (2 ^ (min n (c + 1)) - 1) := by
        intro n; induction n with
        | zero => intro _; simp [finList]
        | succ m ihm =>
          intro hml
          simp only [finList, List.filter_append, List.filter_cons, List.filter_nil,
                     List.flatMap_append, List.length_append]
          have h1 : (((finList m).map Fin.castSucc).filter (fun i : Fin (m + 1) => decide (i.val ≤ c))).flatMap
              (fun i => (finList (R * 2 ^ i.val)).map (fun j => (i.val, j.val))) =
              (((finList m).filter (fun i : Fin m => decide (i.val ≤ c))).flatMap
                (fun i => (finList (R * 2 ^ i.val)).map (fun j => (i.val, j.val)))) := by
            clear ihm
            induction (finList m) with
            | nil => rfl
            | cons a r ihr =>
              simp only [List.map_cons, List.filter_cons]
              by_cases h : a.val ≤ c
              · simp [h, List.flatMap_cons, ihr]
              · simp [h, ihr]
          rw [h1]
          have hrec := ihm (by omega)
          by_cases hmc : m ≤ c
          · simp only [Fin.val_last, hmc, decide_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
                       List.append_nil, List.length_map, finList_length]
            have hmin1 : min m (c + 1) = m := by omega
            have hmin2 : min (m + 1) (c + 1) = m + 1 := by omega
            rw [hmin1] at hrec; rw [hmin2]
            have hpos : 1 ≤ 2 ^ m := two_pow_pos m
            have hpow : 2 ^ (m + 1) - 1 = (2 ^ m - 1) + 2 ^ m := by rw [Nat.pow_succ]; omega
            rw [hpow, Nat.mul_add]; omega
          · simp only [Fin.val_last, hmc, decide_false, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil,
                       List.length_nil, Nat.add_zero]
            have hmin1 : min m (c + 1) = c + 1 := by omega
            have hmin2 : min (m + 1) (c + 1) = c + 1 := by omega
            rw [hmin1] at hrec; rw [hmin2]; exact hrec
      have hlen_eq : pool.length =
          (((finList L).filter (fun i : Fin L => decide (i.val ≤ c))).flatMap
            (fun i => (finList (R * 2 ^ i.val)).map (fun j => (i.val, j.val)))).length := by
        have haux2 : ∀ ls : List (Fin L),
            (ls.flatMap (fun i => (finList (R * 2 ^ i.val)).map (fun j => (⟨i, j⟩ : RLetter L R)))).length =
            (ls.flatMap (fun i => (finList (R * 2 ^ i.val)).map (fun j => (i.val, j.val)))).length := by
          intro ls; induction ls with | nil => rfl | cons i r ih => simp [List.flatMap_cons, ih]
        exact haux2 _
      rw [hlen_eq]
      have h := haux L (Nat.le_refl L)
      have hmin : min L (c + 1) = c + 1 := by omega
      rw [hmin] at h; exact h
    have hpos : 1 ≤ 2 ^ c := two_pow_pos c
    have hpow : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [Nat.pow_succ, Nat.mul_comm]
    have hlt : R * (2 ^ (c + 1) - 1) < 2 * R * 2 ^ c := by
      have h1 : 2 ^ (c + 1) - 1 < 2 * 2 ^ c := by omega
      have h2 : R * (2 ^ (c + 1) - 1) < R * (2 * 2 ^ c) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      have h3 : R * (2 * 2 ^ c) = 2 * R * 2 ^ c := by rw [← Nat.mul_assoc, Nat.mul_comm R 2]
      omega
    omega
  -- Now split `A.length ≤ 4` (take 1 letter!) vs `A.length ≥ 5` (take last `k = (A.length + 3) / 4` of `S`!)
  by_cases hsmall : A.length ≤ 4
  · cases hA : A with
    | nil => exact absurd hA hne
    | cons a _ =>
      refine ⟨singleRWord hR a, ?_, ?_⟩
      · intro x hx; simp only [singleRWord, List.mem_singleton] at hx; subst hx; exact List.Mem.head _
      · rw [hA] at hsmall; simp only [singleRWord, List.length_singleton]; omega
  · let k := (A.length + 3) / 4
    have hk_pos : 1 ≤ k := by omega
    have hk_le : k ≤ S.length := by omega
    let T_sub := S.drop (S.length - k)
    have hT_len : T_sub.length = k := by simp [T_sub]; omega
    have hT_ne : T_sub ≠ [] := by intro h; rw [h] at hT_len; simp at hT_len; omega
    have hT_nd : T_sub.Nodup := hS_nd.sublist (List.drop_sublist _ _)
    -- Every `x ∈ T_sub` has `S.length - k + 1` elements in `S` with `cls.val ≤ x.cls.val`, so `rdurNum x * k ≤ BParamR L R`!
    have hT_each : ∀ x ∈ T_sub, k * rdurNum x ≤ BParamR L R := by
      intro x hx
      rcases List.mem_iff_getElem.mp hx with ⟨idx, hidx, rfl⟩
      let pos := (S.length - k) + idx
      have hpos_lt : pos < S.length := by simp [T_sub] at hidx; omega
      have hx_eq : T_sub[idx]'hidx = S[pos]'hpos_lt := by simp [T_sub, pos]
      rw [hx_eq]
      let pref := S.take (pos + 1)
      have hpref_nd : pref.Nodup := hS_nd.sublist (List.take_sublist _ _)
      have hpref_len : pref.length = pos + 1 := by simp [pref]; omega
      have hpref_le : ∀ y ∈ pref, y.cls.val ≤ (S[pos]'hpos_lt).cls.val := by
        intro y hy
        rcases List.mem_iff_getElem.mp hy with ⟨j, hj, rfl⟩
        have hj_lt : j < pos + 1 := by omega
        have hy_eq : pref[j]'hj = S[j]'(by omega) := by simp [pref]
        rw [hy_eq]
        by_cases hjeq : j = pos
        · subst hjeq; exact Nat.le_refl _
        · exact hS_mono j pos (by omega) hpos_lt
      have hcap := hcls_cap (S[pos]'hpos_lt).cls.val (S[pos]'hpos_lt).cls.isLt pref hpref_nd hpref_le
      rw [hpref_len] at hcap
      -- Since `A.length ≥ 5`, `2 * k ≤ S.length - k + 1 ≤ pos + 1 < 2 * R * 2^(x.cls)`, so `k < R * 2^(x.cls)`!
      have h2k : 2 * k ≤ pos + 1 := by omega
      have h2R : 2 * R * 2 ^ (S[pos]'hpos_lt).cls.val = 2 * (R * 2 ^ (S[pos]'hpos_lt).cls.val) := Nat.mul_assoc 2 R _
      have hk_lt : k ≤ R * 2 ^ (S[pos]'hpos_lt).cls.val := by omega
      have hmul := Nat.mul_le_mul_right (rdurNum (S[pos]'hpos_lt)) hk_lt
      have hprod : R * 2 ^ (S[pos]'hpos_lt).cls.val * rdurNum (S[pos]'hpos_lt) = BParamR L R := by
        unfold rdurNum BParamR
        rw [Nat.mul_assoc, ← Nat.pow_add]
        have hlt := (S[pos]'hpos_lt).cls.isLt
        congr 2; omega
      omega
    have hT_dur : rdurSum T_sub ≤ BParamR L R := by
      have hsum_le : ∀ (xs : List (RLetter L R)), (∀ x ∈ xs, k * rdurNum x ≤ BParamR L R) →
          k * rdurSum xs ≤ xs.length * BParamR L R := by
        intro xs; induction xs with
        | nil => intro _; simp [rdurSum]
        | cons x r ih =>
          intro hall; simp only [rdurSum, List.length_cons, Nat.mul_add, Nat.add_mul, Nat.one_mul]
          have h1 := hall x (List.Mem.head r)
          have h2 := ih (fun y hy => hall y (List.Mem.tail x hy))
          omega
      have h1 := hsum_le T_sub hT_each
      rw [hT_len] at h1
      have h2 : k * rdurSum T_sub ≤ k * BParamR L R := h1
      exact Nat.le_of_mul_le_mul_left h2 (by omega)
    refine ⟨⟨T_sub, hT_ne, hT_nd, hT_dur⟩, ?_, ?_⟩
    · intro a ha; exact (hS_iff a).mp (List.mem_of_mem_drop ha)
    · dsimp only; rw [hT_len]; omega

/-! ## Section 2: Generalized Word-Insertion Graph `J(R, T)` (`def:JRT`) -/

/-- Vertices of `J(R, T)`:
    - `x a` (`a : Fin T`, rank 0, degree `T - a.val`)
    - `u b` (`b : Fin T`, rank 1)
    - `spine i` (`2 ≤ i ≤ D`, rank `i`)
    - `word j w` (`7 ≤ j ≤ D - 1`, `|w| ≤ max 1 (j / h)`, rank `j`). -/
inductive JRTVert (L R T : Nat) where
  | x (a : Fin T) : JRTVert L R T
  | u (b : Fin T) : JRTVert L R T
  | spine (i : Nat) (hi2 : 2 ≤ i) (hiD : i ≤ DParamR L R) : JRTVert L R T
  | word (j : Nat) (hj7 : 7 ≤ j) (hjD : j ≤ DParamR L R - 1)
      (w : RWord L R) (hlen : w.letters.length ≤ max 1 (j / hParamR L R)) : JRTVert L R T
  deriving DecidableEq

def JRTVert.rank {L R T : Nat} : JRTVert L R T → Nat
  | .x _ => 0
  | .u _ => 1
  | .spine i _ _ => i
  | .word j _ _ _ _ => j

theorem JRTVert.word_eq_cast {L R T : Nat}
    {j₁ j₂ : Nat} {hj7₁ : 7 ≤ j₁} {hjD₁ : j₁ ≤ DParamR L R - 1} {w₁ : RWord L R}
    {hlen₁ : w₁.letters.length ≤ max 1 (j₁ / hParamR L R)}
    {hj7₂ : 7 ≤ j₂} {hjD₂ : j₂ ≤ DParamR L R - 1} {w₂ : RWord L R}
    {hlen₂ : w₂.letters.length ≤ max 1 (j₂ / hParamR L R)}
    (hj : j₁ = j₂) (hw : w₁ = w₂) :
    JRTVert.word (T := T) j₁ hj7₁ hjD₁ w₁ hlen₁ = JRTVert.word j₂ hj7₂ hjD₂ w₂ hlen₂ := by
  subst hj; subst hw; rfl

theorem JRTVert.spine_eq_cast {L R T : Nat} {i₁ i₂ : Nat}
    {h1a : 2 ≤ i₁} {h1b : i₁ ≤ DParamR L R} {h2a : 2 ≤ i₂} {h2b : i₂ ≤ DParamR L R}
    (hi : i₁ = i₂) :
    JRTVert.spine (L := L) (R := R) (T := T) i₁ h1a h1b = JRTVert.spine i₂ h2a h2b := by
  subst hi; rfl

def p2R (L R T : Nat) (hL : 4 ≤ L) (hR : 1 ≤ R) : JRTVert L R T :=
  .spine 2 (Nat.le_refl 2) (by have := DParamR_ge hL hR; have := hParamR_ge hL hR; omega)

def pDR (L R T : Nat) (hL : 4 ≤ L) (hR : 1 ≤ R) : JRTVert L R T :=
  .spine (DParamR L R) (by have := DParamR_ge hL hR; have := hParamR_ge hL hR; omega) (Nat.le_refl _)

/-- Strictly rank-increasing edges of `J(R, T)`. -/
inductive JRTUp (L R T : Nat) : JRTVert L R T → JRTVert L R T → Prop where
  | x_to_u (a b : Fin T) (hab : a.val ≤ b.val) :
      JRTUp L R T (.x a) (.u b)
  | u_to_p2 (b : Fin T) (h2D : 2 ≤ DParamR L R) :
      JRTUp L R T (.u b) (.spine 2 (Nat.le_refl 2) h2D)
  | spine_step (i : Nat) (hi2 : 2 ≤ i) (hiD : i + 1 ≤ DParamR L R) :
      JRTUp L R T (.spine i hi2 (by omega)) (.spine (i + 1) (by omega) hiD)
  | spine_to_word (j : Nat) (hj7 : 7 ≤ j) (hjD : j ≤ DParamR L R - 1) (hj8 : j ≠ 8)
      (w : RWord L R) (hlen : w.letters.length ≤ max 1 (j / hParamR L R)) :
      JRTUp L R T (.spine (j - 1) (by omega) (by omega)) (.word j hj7 hjD w hlen)
  | word_to_top (h2D : 2 ≤ DParamR L R) (hj7 : 7 ≤ DParamR L R - 1) (hjD : DParamR L R - 1 ≤ DParamR L R - 1)
      (w : RWord L R) (hlen : w.letters.length ≤ max 1 ((DParamR L R - 1) / hParamR L R)) :
      JRTUp L R T (.word (DParamR L R - 1) hj7 hjD w hlen) (.spine (DParamR L R) h2D (Nat.le_refl _))
  | word_repeat (j : Nat) (hj7 : 7 ≤ j) (hjD : j + 1 ≤ DParamR L R - 1)
      (w : RWord L R) (hlen₁ : w.letters.length ≤ max 1 (j / hParamR L R))
      (hlen₂ : w.letters.length ≤ max 1 ((j + 1) / hParamR L R)) :
      JRTUp L R T (.word j hj7 (by omega) w hlen₁) (.word (j + 1) (by omega) hjD w hlen₂)
  | word_insert (j : Nat) (hj7 : 7 ≤ j) (hjD : j + 1 ≤ DParamR L R - 1)
      (w₁ w₂ : RWord L R) (hlen₁ : w₁.letters.length ≤ max 1 (j / hParamR L R))
      (hlen₂ : w₂.letters.length ≤ max 1 ((j + 1) / hParamR L R))
      (hins : IsInsert w₁.letters w₂.letters) :
      JRTUp L R T (.word j hj7 (by omega) w₁ hlen₁) (.word (j + 1) (by omega) hjD w₂ hlen₂)

def JRTAdj (L R T : Nat) (u v : JRTVert L R T) : Prop :=
  JRTUp L R T u v ∨ JRTUp L R T v u

theorem JRTUp.rank_succ {L R T : Nat} {hL : 4 ≤ L} {hR : 1 ≤ R} {u v : JRTVert L R T}
    (h : JRTUp L R T u v) : v.rank = u.rank + 1 := by
  have hD := DParamR_ge hL hR
  have hh := hParamR_ge hL hR
  cases h <;> simp only [JRTVert.rank] <;> omega

def rwordsAtRank {L R T : Nat} (j : Nat) (hj7 : 7 ≤ j) (hjD : j ≤ DParamR L R - 1) :
    List (RWord L R) → List (JRTVert L R T)
  | [] => []
  | w :: rest =>
    if hlen : w.letters.length ≤ max 1 (j / hParamR L R) then
      JRTVert.word j hj7 hjD w hlen :: rwordsAtRank j hj7 hjD rest
    else
      rwordsAtRank j hj7 hjD rest

theorem rwordsAtRank_length_le {L R T : Nat} (j : Nat) (hj7 : 7 ≤ j) (hjD : j ≤ DParamR L R - 1)
    (ws : List (RWord L R)) : (rwordsAtRank (T := T) j hj7 hjD ws).length ≤ ws.length := by
  induction ws with
  | nil => exact Nat.le_refl 0
  | cons _ _ ih =>
    simp only [rwordsAtRank]
    split
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega

theorem mem_rwordsAtRank_iff {L R T : Nat} (j : Nat) (hj7 : 7 ≤ j) (hjD : j ≤ DParamR L R - 1)
    (ws : List (RWord L R)) (v : JRTVert L R T) :
    v ∈ rwordsAtRank j hj7 hjD ws ↔
      ∃ (w : RWord L R) (hlen : w.letters.length ≤ max 1 (j / hParamR L R)),
        w ∈ ws ∧ v = JRTVert.word j hj7 hjD w hlen := by
  induction ws with
  | nil => simp [rwordsAtRank]
  | cons w rest ih =>
    simp only [rwordsAtRank]
    split
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨w', hlen', hw', rfl⟩)
        · exact ⟨w, ‹_›, Or.inl rfl, rfl⟩
        · exact ⟨w', hlen', Or.inr hw', rfl⟩
      · rintro ⟨w', hlen', rfl | hw', rfl⟩
        · left; rfl
        · right; exact ⟨w', hlen', hw', rfl⟩
    · rw [ih]
      constructor
      · rintro ⟨w', hlen', hw', rfl⟩; exact ⟨w', hlen', List.Mem.tail w hw', rfl⟩
      · rintro ⟨w', hlen', hw', rfl⟩
        cases hw' with
        | head => exact absurd hlen' ‹_›
        | tail _ hm => exact ⟨w', hlen', hm, rfl⟩

theorem rwordsAtRank_nodup {L R T : Nat} (j : Nat) (hj7 : 7 ≤ j) (hjD : j ≤ DParamR L R - 1)
    {ws : List (RWord L R)} (h : ws.Nodup) : (rwordsAtRank (T := T) j hj7 hjD ws).Nodup := by
  induction ws with
  | nil => exact List.nodup_nil
  | cons w rest ih =>
    rw [List.nodup_cons] at h
    simp only [rwordsAtRank]
    split
    · rw [List.nodup_cons]
      refine ⟨fun hm => ?_, ih h.2⟩
      rw [mem_rwordsAtRank_iff] at hm
      rcases hm with ⟨w', _, hw', heq⟩; cases heq; exact h.1 hw'
    · exact ih h.2

def allXVerts (L R T : Nat) : List (JRTVert L R T) := (finList T).map JRTVert.x
def allUVerts (L R T : Nat) : List (JRTVert L R T) := (finList T).map JRTVert.u

def allRSpineVerts (L R T : Nat) : List (JRTVert L R T) :=
  (finList (DParamR L R - 1)).map (fun k => JRTVert.spine (k.val + 2) (by omega) (by have := k.isLt; omega))

def allRWordVerts (L R T : Nat) : List (JRTVert L R T) :=
  (finList (DParamR L R)).flatMap (fun j =>
    if hj7 : 7 ≤ j.val then rwordsAtRank j.val hj7 (by have := j.isLt; omega) (allRWords L R) else [])

def allJRTVerts (L R T : Nat) : List (JRTVert L R T) :=
  allXVerts L R T ++ allUVerts L R T ++ allRSpineVerts L R T ++ allRWordVerts L R T

theorem allXVerts_nodup (L R T : Nat) : (allXVerts L R T).Nodup :=
  nodup_map_inj (fun _ _ h => by cases h; rfl) (finList_nodup T)

theorem allUVerts_nodup (L R T : Nat) : (allUVerts L R T).Nodup :=
  nodup_map_inj (fun _ _ h => by cases h; rfl) (finList_nodup T)

theorem allRSpineVerts_nodup (L R T : Nat) : (allRSpineVerts L R T).Nodup :=
  nodup_map_inj (fun a b h => by
    have hr := congrArg JRTVert.rank h; simp only [JRTVert.rank] at hr; exact Fin.ext (by omega))
    (finList_nodup _)

theorem allRWordVerts_nodup (L R T : Nat) : (allRWordVerts L R T).Nodup := by
  unfold allRWordVerts
  have haux : ∀ js : List (Fin (DParamR L R)), js.Nodup →
      (js.flatMap (fun j => if hj7 : 7 ≤ j.val then
        rwordsAtRank (T := T) j.val hj7 (by have := j.isLt; omega) (allRWords L R) else [])).Nodup := by
    intro js hjs; induction js with
    | nil => exact List.nodup_nil
    | cons j rest ih =>
      rw [List.nodup_cons] at hjs; rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih hjs.2, ?_⟩
      · split
        · exact rwordsAtRank_nodup _ _ _ (allRWords_nodup L R)
        · exact List.nodup_nil
      · intro x hx y hy heq; subst heq
        split at hx
        · rw [mem_rwordsAtRank_iff] at hx; rcases hx with ⟨_, _, _, rfl⟩
          rw [List.mem_flatMap] at hy; rcases hy with ⟨j', hj', hmy⟩
          split at hmy
          · rw [mem_rwordsAtRank_iff] at hmy; rcases hmy with ⟨_, _, _, hveq⟩
            have hjeq : j = j' := Fin.ext (by have hr := congrArg JRTVert.rank hveq; simpa [JRTVert.rank] using hr)
            exact hjs.1 (hjeq ▸ hj')
          · cases hmy
        · cases hx
  exact haux (finList (DParamR L R)) (finList_nodup _)

theorem allRWordVerts_length_le {L R T : Nat} (hL : 4 ≤ L) (hR : 1 ≤ R) :
    (allRWordVerts L R T).length ≤ DParamR L R * (mParamR L R) ^ (mParamR L R + 1) := by
  unfold allRWordVerts
  have haux : ∀ js : List (Fin (DParamR L R)),
      (js.flatMap (fun j => if hj7 : 7 ≤ j.val then
        rwordsAtRank (T := T) j.val hj7 (by have := j.isLt; omega) (allRWords L R) else [])).length ≤
      js.length * (allRWords L R).length := by
    intro js; induction js with
    | nil => simp
    | cons j r ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 : (if hj7 : 7 ≤ j.val then
          rwordsAtRank (T := T) j.val hj7 (by have := j.isLt; omega) (allRWords L R) else []).length ≤
          (allRWords L R).length := by
        split
        · exact rwordsAtRank_length_le _ _ _ _
        · exact Nat.zero_le _
      omega
  have h1 := haux (finList (DParamR L R))
  rw [finList_length] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (allRWords_length_le hL hR))

/-- The finite simple graph `J(R, T)` (`def:JRT`). -/
def JRTGraph (L R T : Nat) (hL : 4 ≤ L) (hR : 1 ≤ R) : Graph (JRTVert L R T) where
  verts := allJRTVerts L R T
  nodup := by
    unfold allJRTVerts
    have h12 : (allXVerts L R T ++ allUVerts L R T).Nodup := by
      rw [List.nodup_append]; refine ⟨allXVerts_nodup L R T, allUVerts_nodup L R T, ?_⟩
      intro x hx y hy heq; subst heq
      simp only [allXVerts, allUVerts, List.mem_map] at hx hy
      rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, h⟩; cases h
    have h123 : (allXVerts L R T ++ allUVerts L R T ++ allRSpineVerts L R T).Nodup := by
      rw [List.nodup_append]; refine ⟨h12, allRSpineVerts_nodup L R T, ?_⟩
      intro x hx y hy heq; subst heq
      simp only [allXVerts, allUVerts, allRSpineVerts, List.mem_append, List.mem_map] at hx hy
      rcases hy with ⟨_, _, rfl⟩
      rcases hx with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    rw [List.nodup_append]; refine ⟨h123, allRWordVerts_nodup L R T, ?_⟩
    intro x hx y hy heq; subst heq
    unfold allRWordVerts at hy; rw [List.mem_flatMap] at hy
    rcases hy with ⟨j, _, hm⟩; split at hm
    · rw [mem_rwordsAtRank_iff] at hm; rcases hm with ⟨_, _, _, rfl⟩
      simp only [allXVerts, allUVerts, allRSpineVerts, List.mem_append, List.mem_map] at hx
      rcases hx with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> cases h
    · cases hm
  complete := by
    intro v; unfold allJRTVerts; simp only [List.mem_append]
    cases v with
    | x a => left; left; left; exact List.mem_map.mpr ⟨a, mem_finList a, rfl⟩
    | u b => left; left; right; exact List.mem_map.mpr ⟨b, mem_finList b, rfl⟩
    | spine i hi2 hiD =>
      left; right
      have hD := DParamR_ge hL hR; have hh := hParamR_ge hL hR
      have hi2' : i - 2 < DParamR L R - 1 := by omega
      exact List.mem_map.mpr ⟨⟨i - 2, hi2'⟩, mem_finList _, JRTVert.spine_eq_cast (by dsimp only; omega)⟩
    | word j hj7 hjD w hlen =>
      right; unfold allRWordVerts; rw [List.mem_flatMap]
      have hD := DParamR_ge hL hR; have hh := hParamR_ge hL hR
      refine ⟨⟨j, by omega⟩, mem_finList _, ?_⟩
      simp only [hj7, ↓reduceDIte, mem_rwordsAtRank_iff]
      exact ⟨w, hlen, mem_allRWords w, rfl⟩
  adj := JRTAdj L R T
  irrefl := by
    intro v h
    rcases h with h1 | h1 <;> have hr := JRTUp.rank_succ (hL := hL) (hR := hR) h1 <;> omega
  symm := by
    intro u v h; rcases h with h1 | h1; exact Or.inr h1; exact Or.inl h1

theorem JRT_rank_valid {L R T : Nat} (hL : 4 ≤ L) (hR : 1 ≤ R) :
    ValidRank (JRTGraph L R T hL hR) JRTVert.rank := by
  intro u v h
  rcases h with h1 | h1
  · left; exact JRTUp.rank_succ (hL := hL) (hR := hR) h1
  · right; exact JRTUp.rank_succ (hL := hL) (hR := hR) h1

theorem JRT_bipartite {L R T : Nat} (hL : 4 ≤ L) (hR : 1 ≤ R) :
    Bipartite (JRTGraph L R T hL hR) := by
  refine ⟨fun v => decide (v.rank % 2 = 1), fun u v hadj heq => ?_⟩
  dsimp only at heq
  have h1 : u.rank % 2 = 1 ↔ v.rank % 2 = 1 := by
    constructor
    · intro hm; exact of_decide_eq_true (heq ▸ decide_eq_true hm)
    · intro hm; exact of_decide_eq_true (heq.symm ▸ decide_eq_true hm)
  rcases JRT_rank_valid hL hR u v hadj with h | h <;> omega

/-- Exact degree of rank-0 site `x_a`: equals `T - a.val` (pairwise distinct `T, T - 1, …, 1`!). -/
theorem JRT_deg_x {L R T : Nat} (hL : 4 ≤ L) (hR : 1 ≤ R) (a : Fin T) :
    ((JRTGraph L R T hL hR).verts.filter (fun v => @decide ((JRTGraph L R T hL hR).adj (.x a) v) (Classical.propDecidable _))).length =
    T - a.val := by
  let nbrs := (finList T).filter (fun b => decide (a.val ≤ b.val))
  let nbrVerts : List (JRTVert L R T) := nbrs.map JRTVert.u
  have heq_len : ((JRTGraph L R T hL hR).verts.filter
      (fun v => @decide ((JRTGraph L R T hL hR).adj (.x a) v) (Classical.propDecidable _))).length =
      nbrVerts.length := by
    have hnd1 : ((JRTGraph L R T hL hR).verts.filter
        (fun v => @decide ((JRTGraph L R T hL hR).adj (.x a) v) (Classical.propDecidable _))).Nodup :=
      (JRTGraph L R T hL hR).nodup.filter _
    have hnd2 : nbrVerts.Nodup := nodup_map_inj (fun _ _ h => by cases h; rfl) ((finList_nodup T).filter _)
    have hiff : ∀ v, v ∈ (JRTGraph L R T hL hR).verts.filter
        (fun v => @decide ((JRTGraph L R T hL hR).adj (.x a) v) (Classical.propDecidable _)) ↔
        v ∈ nbrVerts := by
      intro v; simp only [List.mem_filter, List.mem_map, nbrVerts, nbrs, decide_eq_true_eq]
      constructor
      · rintro ⟨_, hadj⟩
        rcases hadj with h1 | h2
        · cases h1 with | x_to_u _ b hab => exact ⟨b, ⟨mem_finList b, hab⟩, rfl⟩
        · cases h2
      · rintro ⟨b, ⟨_, hab⟩, rfl⟩
        exact ⟨(JRTGraph L R T hL hR).complete _, Or.inl (JRTUp.x_to_u a b hab)⟩
    exact Nat.le_antisymm (nodup_length_le_of_subset hnd1 (fun v hv => (hiff v).mp hv))
                          (nodup_length_le_of_subset hnd2 (fun v hv => (hiff v).mpr hv))
  rw [heq_len, List.length_map]
  -- Count `{b ∈ finList T | a.val ≤ b.val} = T - a.val`!
  have hcnt : ∀ (n m : Nat), ((finList n).filter (fun b : Fin n => decide (m ≤ b.val))).length = n - m := by
    intro n; induction n with
    | zero => intro _; simp [finList]
    | succ k ih =>
      intro m
      simp only [finList, List.filter_append, List.filter_cons, List.filter_nil, List.length_append]
      have hmap : (((finList k).map Fin.castSucc).filter (fun b : Fin (k + 1) => decide (m ≤ b.val))).length =
          ((finList k).filter (fun b : Fin k => decide (m ≤ b.val))).length := by
        clear ih
        induction (finList k) with
        | nil => rfl
        | cons x r ihr =>
          simp only [List.map_cons, List.filter_cons]
          by_cases h : m ≤ x.val <;> simp [h, ihr]
      rw [hmap, ih m]
      by_cases hmk : m ≤ k <;> simp [Fin.val_last, hmk] <;> omega
  exact hcnt T a.val

/-- Spine walk between any `2 ≤ i ≤ j ≤ D`. -/
theorem JRT_spine_walk {L R T : Nat} (hL : 4 ≤ L) (hR : 1 ≤ R) :
    ∀ (i j : Nat) (hi2 : 2 ≤ i) (hij : i ≤ j) (hjD : j ≤ DParamR L R),
      Walk (JRTGraph L R T hL hR) (.spine i hi2 (by omega)) (.spine j (by omega) hjD) := by
  intro i j hi2 hij hjD
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => exact Walk.refl _
  | succ k ih =>
    have hstep : (JRTGraph L R T hL hR).adj
        (.spine (i + k) (by omega) (by omega)) (.spine (i + k + 1) (by omega) hjD) :=
      Or.inl (JRTUp.spine_step (i + k) (by omega) hjD)
    exact (ih (by omega) (by omega)).trans (Walk.step hstep (Walk.refl _))

theorem JRT_connected {L R T : Nat} (hL : 4 ≤ L) (hR : 1 ≤ R) :
    Connected (JRTGraph L R T hL hR) := by
  have hD := DParamR_ge hL hR; have hh := hParamR_ge hL hR
  have h2p2 : ∀ v : JRTVert L R T, Walk (JRTGraph L R T hL hR) v (p2R L R T hL hR) := by
    intro v; cases v with
    | x a =>
      exact Walk.step (Or.inl (JRTUp.x_to_u a a (Nat.le_refl _)))
        (Walk.step (Or.inl (JRTUp.u_to_p2 a _)) (Walk.refl _))
    | u b => exact Walk.step (Or.inl (JRTUp.u_to_p2 b _)) (Walk.refl _)
    | spine i hi2 hiD => exact (JRT_spine_walk hL hR 2 i (Nat.le_refl 2) hi2 hiD).symm
    | word j hj7 hjD w hlen =>
      by_cases hj8 : j = 8
      · subst hj8
        have hlen7 : w.letters.length ≤ max 1 (7 / hParamR L R) := by
          have : 8 / hParamR L R = 0 := Nat.div_eq_of_lt (by omega)
          have : 7 / hParamR L R = 0 := Nat.div_eq_of_lt (by omega)
          omega
        have h1 : (JRTGraph L R T hL hR).adj (.word 8 hj7 hjD w hlen) (.word 7 (by omega) (by omega) w hlen7) :=
          Or.inr (JRTUp.word_repeat 7 (by omega) (by omega) w hlen7 hlen)
        have h2 : (JRTGraph L R T hL hR).adj (.word 7 (by omega) (by omega) w hlen7) (.spine 6 (by omega) (by omega)) :=
          Or.inr (JRTUp.spine_to_word 7 (by omega) (by omega) (by omega) w hlen7)
        exact Walk.step h1 (Walk.step h2 (JRT_spine_walk hL hR 2 6 (by omega) (by omega) (by omega)).symm)
      · have h1 : (JRTGraph L R T hL hR).adj (.word j hj7 hjD w hlen) (.spine (j - 1) (by omega) (by omega)) :=
          Or.inr (JRTUp.spine_to_word j hj7 hjD hj8 w hlen)
        exact Walk.step h1 (JRT_spine_walk hL hR 2 (j - 1) (by omega) (by omega) (by omega)).symm
  intro u v; exact (h2p2 u).trans (h2p2 v).symm

/-! ## Section 3: Exact Isomorphism `J(1, 1) ≅ J(L)` and Exact Price `π(J(1, 1)) = 2^E` -/

def rletterToLetter {L : Nat} (a : RLetter L 1) : Letter L :=
  ⟨a.cls, ⟨a.idx.val, by have := a.idx.isLt; simp at this; exact this⟩⟩

def letterToRLetter {L : Nat} (a : Letter L) : RLetter L 1 :=
  ⟨a.cls, ⟨a.idx.val, by have := a.idx.isLt; simp only [Nat.one_mul]; exact this⟩⟩

theorem rletter_roundtrip {L : Nat} (a : RLetter L 1) : letterToRLetter (rletterToLetter a) = a := by
  cases a with | mk c i => cases i; rfl

theorem letter_roundtrip {L : Nat} (a : Letter L) : rletterToLetter (letterToRLetter a) = a := by
  cases a with | mk c i => cases i; rfl

theorem rdurSum_eq_durSum {L : Nat} (xs : List (RLetter L 1)) :
    rdurSum xs = wordDurNum (xs.map rletterToLetter) := by
  induction xs with
  | nil => rfl
  | cons a r ih =>
    simp only [rdurSum, wordDurNum, List.map_cons, total_cons, rdurNum, durNum, rletterToLetter]
    unfold wordDurNum at ih; rw [ih]

def rwordToWord {L : Nat} (w : RWord L 1) : Word L where
  letters := w.letters.map rletterToLetter
  ne_nil := by cases h : w.letters with | nil => exact absurd h w.ne_nil | cons _ _ => simp
  nodup := nodup_map_inj (fun a b h => by
    have := congrArg letterToRLetter h; rwa [rletter_roundtrip, rletter_roundtrip] at this) w.nodup
  dur_le := by rw [← rdurSum_eq_durSum, ← BParamR_eq_one]; exact w.dur_le

def wordToRWord {L : Nat} (w : Word L) : RWord L 1 where
  letters := w.letters.map letterToRLetter
  ne_nil := by cases h : w.letters with | nil => exact absurd h w.ne_nil | cons _ _ => simp
  nodup := nodup_map_inj (fun a b h => by
    have := congrArg rletterToLetter h; rwa [letter_roundtrip, letter_roundtrip] at this) w.nodup
  dur_le := by
    rw [rdurSum_eq_durSum, BParamR_eq_one]
    have hmap : (w.letters.map letterToRLetter).map rletterToLetter = w.letters := by
      rw [List.map_map]
      have hcomp : (rletterToLetter (L := L)) ∘ (letterToRLetter (L := L)) = id := by
        funext a; exact letter_roundtrip a
      rw [hcomp, List.map_id]
    rw [hmap]; exact w.dur_le

theorem rword_roundtrip {L : Nat} (w : RWord L 1) : wordToRWord (rwordToWord w) = w := by
  apply RWord.ext; simp only [wordToRWord, rwordToWord, List.map_map]
  have hcomp : (letterToRLetter (L := L)) ∘ (rletterToLetter (L := L)) = id := by
    funext a; exact rletter_roundtrip a
  rw [hcomp, List.map_id]

theorem word_roundtrip {L : Nat} (w : Word L) : rwordToWord (wordToRWord w) = w := by
  apply Word.ext; simp only [rwordToWord, wordToRWord, List.map_map]
  have hcomp : (rletterToLetter (L := L)) ∘ (letterToRLetter (L := L)) = id := by
    funext a; exact letter_roundtrip a
  rw [hcomp, List.map_id]

def jrt11Fwd {L : Nat} (hL : 4 ≤ L) : JRTVert L 1 1 → JVert L
  | .x _ => .spine 0 (Nat.zero_le _)
  | .u _ => .spine 1 (by have := DParam_ge hL; have := hParam_ge hL; omega)
  | .spine i _ hiD => .spine i (by rwa [DParamR_eq_one] at hiD)
  | .word j hj7 hjD w hlen =>
    .word j hj7 (by rwa [DParamR_eq_one] at hjD) (rwordToWord w)
      (by simp only [rwordToWord, List.length_map]; rwa [hParamR_eq_one] at hlen)

def jrt11Bwd {L : Nat} (_hL : 4 ≤ L) : JVert L → JRTVert L 1 1
  | .spine i hiD =>
    if h0 : i = 0 then .x ⟨0, Nat.zero_lt_one⟩
    else if h1 : i = 1 then .u ⟨0, Nat.zero_lt_one⟩
    else .spine i (by omega) (by rwa [DParamR_eq_one])
  | .word j hj7 hjD w hlen =>
    .word j hj7 (by rwa [DParamR_eq_one]) (wordToRWord w)
      (by simp only [wordToRWord, List.length_map]; rwa [hParamR_eq_one])

theorem jrt11_bwd_fwd {L : Nat} (hL : 4 ≤ L) (v : JRTVert L 1 1) :
    jrt11Bwd hL (jrt11Fwd hL v) = v := by
  cases v with
  | x a =>
    have ha : a = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst ha; rfl
  | u b =>
    have hb : b = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hb; rfl
  | spine i hi2 hiD =>
    simp only [jrt11Fwd, jrt11Bwd]
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    simp only [h0, h1, ↓reduceDIte]
  | word j hj7 hjD w hlen =>
    simp only [jrt11Fwd, jrt11Bwd]
    exact JRTVert.word_eq_cast rfl (rword_roundtrip w)

theorem jrt11_fwd_bwd {L : Nat} (hL : 4 ≤ L) (v : JVert L) :
    jrt11Fwd hL (jrt11Bwd hL v) = v := by
  cases v with
  | spine i hiD =>
    simp only [jrt11Bwd]
    by_cases h0 : i = 0
    · subst h0; rfl
    · by_cases h1 : i = 1
      · subst h1; simp [jrt11Fwd]
      · simp [h0, h1, jrt11Fwd]
  | word j hj7 hjD w hlen =>
    simp only [jrt11Bwd, jrt11Fwd]
    exact JVert.word_eq_cast rfl (word_roundtrip w)

theorem isInsert_map_inj {α β : Type} (f : α → β) {xs ys : List α}
    (h : IsInsert xs ys) : IsInsert (xs.map f) (ys.map f) := by
  rcases h with ⟨pre, post, a, rfl, rfl⟩
  exact ⟨pre.map f, post.map f, f a, by simp, by simp⟩

theorem jrt11_adj_iff {L : Nat} (hL : 4 ≤ L) (u v : JRTVert L 1 1) :
    (JRTGraph L 1 1 hL (Nat.le_refl 1)).adj u v ↔ (JGraph L hL).adj (jrt11Fwd hL u) (jrt11Fwd hL v) := by
  have hup_fwd : ∀ {a b : JRTVert L 1 1}, JRTUp L 1 1 a b → JUp L (jrt11Fwd hL a) (jrt11Fwd hL b) := by
    intro a b h; cases h with
    | x_to_u _ _ _ => exact JUp.spine_step 0 (by have := DParam_ge hL; have := hParam_ge hL; omega)
    | u_to_p2 _ _ => exact JUp.spine_step 1 (by have := DParam_ge hL; have := hParam_ge hL; omega)
    | spine_step i _ hiD => exact JUp.spine_step i (by rwa [DParamR_eq_one] at hiD)
    | spine_to_word j hj7 hjD hj8 w hlen =>
      exact JUp.spine_to_word j hj7 (by rwa [DParamR_eq_one] at hjD) hj8 (rwordToWord w) _
    | word_to_top _ hj7 hjD w hlen =>
      have hDeq : DParamR L 1 = DParam L := DParamR_eq_one L
      have h1 : jrt11Fwd hL (.word (DParamR L 1 - 1) hj7 hjD w hlen) =
          .word (DParam L - 1) (by omega) (Nat.le_refl _) (rwordToWord w) (by
            simp only [rwordToWord, List.length_map]; rw [← hDeq, ← hParamR_eq_one]; exact hlen) :=
        JVert.word_eq_cast (by omega) rfl
      have h2 : jrt11Fwd hL (.spine (DParamR L 1) (by have := DParamR_ge hL (Nat.le_refl 1); have := hParamR_ge hL (Nat.le_refl 1); omega) (Nat.le_refl _)) = .spine (DParam L) (Nat.le_refl _) := by
        simp only [jrt11Fwd]; exact JVert.spine_eq_cast hDeq
      rw [h1, h2]
      exact JUp.word_to_top _ _ _ _
    | word_repeat j hj7 hjD w hlen₁ hlen₂ =>
      exact JUp.word_repeat j hj7 (by rwa [DParamR_eq_one] at hjD) (rwordToWord w) _ _
    | word_insert j hj7 hjD w₁ w₂ hlen₁ hlen₂ hins =>
      exact JUp.word_insert j hj7 (by rwa [DParamR_eq_one] at hjD) (rwordToWord w₁) (rwordToWord w₂) _ _
        (isInsert_map_inj rletterToLetter hins)
  have hup_bwd : ∀ {a b : JVert L}, JUp L a b → JRTUp L 1 1 (jrt11Bwd hL a) (jrt11Bwd hL b) := by
    intro a b h; cases h with
    | spine_step j hj =>
      by_cases hj0 : j = 0
      · subst hj0; simp only [jrt11Bwd, ↓reduceDIte, show (1 : Nat) ≠ 0 by omega]
        exact JRTUp.x_to_u ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ (Nat.le_refl 0)
      · by_cases hj1 : j = 1
        · subst hj1
          simp only [jrt11Bwd, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega,
                     show (2 : Nat) ≠ 1 by omega, ↓reduceDIte]
          exact JRTUp.u_to_p2 ⟨0, Nat.zero_lt_one⟩ _
        · simp only [jrt11Bwd, hj0, hj1, show j + 1 ≠ 0 by omega, show j + 1 ≠ 1 by omega, ↓reduceDIte]
          exact JRTUp.spine_step j (by omega) (by rwa [DParamR_eq_one])
    | spine_to_word j hj7 hjD hj8 w hlen =>
      simp only [jrt11Bwd, show j - 1 ≠ 0 by omega, show j - 1 ≠ 1 by omega, ↓reduceDIte]
      exact JRTUp.spine_to_word j hj7 (by rwa [DParamR_eq_one]) hj8 (wordToRWord w) _
    | word_to_top hj7 hjD w hlen =>
      have hDeq : DParam L = DParamR L 1 := (DParamR_eq_one L).symm
      have hD := DParamR_ge hL (Nat.le_refl 1); have hh := hParamR_ge hL (Nat.le_refl 1)
      have h1 : jrt11Bwd hL (.word (DParam L - 1) hj7 hjD w hlen) =
          .word (DParamR L 1 - 1) (by omega) (Nat.le_refl _) (wordToRWord w) (by
            simp only [wordToRWord, List.length_map]; rw [← hDeq, hParamR_eq_one]; exact hlen) :=
        JRTVert.word_eq_cast (by omega) rfl
      have h2 : jrt11Bwd hL (.spine (DParam L) (Nat.le_refl _)) =
          .spine (DParamR L 1) (by omega) (Nat.le_refl _) := by
        simp only [jrt11Bwd, show DParam L ≠ 0 by omega, show DParam L ≠ 1 by omega, ↓reduceDIte]
        exact JRTVert.spine_eq_cast hDeq
      rw [h1, h2]
      exact JRTUp.word_to_top _ _ _ _ _
    | word_repeat j hj7 hjD w hlen₁ hlen₂ =>
      exact JRTUp.word_repeat j hj7 (by rwa [DParamR_eq_one]) (wordToRWord w) _ _
    | word_insert j hj7 hjD w₁ w₂ hlen₁ hlen₂ hins =>
      exact JRTUp.word_insert j hj7 (by rwa [DParamR_eq_one]) (wordToRWord w₁) (wordToRWord w₂) _ _
        (isInsert_map_inj letterToRLetter hins)
  constructor
  · rintro (h | h); exact Or.inl (hup_fwd h); exact Or.inr (hup_fwd h)
  · rintro (h | h)
    · rw [← jrt11_bwd_fwd hL u, ← jrt11_bwd_fwd hL v]; exact Or.inl (hup_bwd h)
    · rw [← jrt11_bwd_fwd hL u, ← jrt11_bwd_fwd hL v]; exact Or.inr (hup_bwd h)

/-- Exact pebbling price `π(J(1, 1)) = 2^E` transported from `factor_exact_price` via isomorphism! -/
theorem JRT_1_1_exact_price {L : Nat} (hL : 4 ≤ L) :
    HasExactPrice (JRTGraph L 1 1 hL (Nat.le_refl 1)) (FParamR L 1) := by
  let G1 := JRTGraph L 1 1 hL (Nat.le_refl 1)
  let GJ := JGraph L hL
  -- Transport `Reach`, `Solves`, and `mass` across the bijection `(jrt11Fwd hL, jrt11Bwd hL)`!
  have hstep_fwd : ∀ {C₁ C₂ : Board (JRTVert L 1 1)}, Step G1 C₁ C₂ →
      Step GJ (fun v => C₁ (jrt11Bwd hL v)) (fun v => C₂ (jrt11Bwd hL v)) := by
    intro C₁ C₂ hs; cases hs with
    | move u v hadj hge hu hv hother =>
      refine Step.move (jrt11Fwd hL u) (jrt11Fwd hL v) ((jrt11_adj_iff hL u v).mp hadj) ?_ ?_ ?_ ?_
      · rw [jrt11_bwd_fwd]; exact hge
      · rw [jrt11_bwd_fwd]; exact hu
      · rw [jrt11_bwd_fwd]; exact hv
      · intro w hwu hwv
        apply hother
        · intro h; apply hwu; rw [← h, jrt11_fwd_bwd]
        · intro h; apply hwv; rw [← h, jrt11_fwd_bwd]
  have hstep_bwd : ∀ {C₁ C₂ : Board (JVert L)}, Step GJ C₁ C₂ →
      Step G1 (fun v => C₁ (jrt11Fwd hL v)) (fun v => C₂ (jrt11Fwd hL v)) := by
    intro C₁ C₂ hs; cases hs with
    | move u v hadj hge hu hv hother =>
      have hadj' : G1.adj (jrt11Bwd hL u) (jrt11Bwd hL v) := by
        rw [jrt11_adj_iff hL, jrt11_fwd_bwd, jrt11_fwd_bwd]; exact hadj
      refine Step.move (jrt11Bwd hL u) (jrt11Bwd hL v) hadj' ?_ ?_ ?_ ?_
      · rw [jrt11_fwd_bwd]; exact hge
      · rw [jrt11_fwd_bwd]; exact hu
      · rw [jrt11_fwd_bwd]; exact hv
      · intro w hwu hwv
        apply hother
        · intro h; apply hwu; rw [← h, jrt11_bwd_fwd]
        · intro h; apply hwv; rw [← h, jrt11_bwd_fwd]
  have hreach_fwd : ∀ {C₁ C₂ : Board (JRTVert L 1 1)}, Reach G1 C₁ C₂ →
      Reach GJ (fun v => C₁ (jrt11Bwd hL v)) (fun v => C₂ (jrt11Bwd hL v)) := by
    intro C₁ C₂ hr; induction hr with
    | refl _ => exact Reach.refl _
    | step hs _ ih => exact Reach.step (hstep_fwd hs) ih
  have hreach_bwd : ∀ {C₁ C₂ : Board (JVert L)}, Reach GJ C₁ C₂ →
      Reach G1 (fun v => C₁ (jrt11Fwd hL v)) (fun v => C₂ (jrt11Fwd hL v)) := by
    intro C₁ C₂ hr; induction hr with
    | refl _ => exact Reach.refl _
    | step hs _ ih => exact Reach.step (hstep_bwd hs) ih
  have hmass_eq : ∀ (C : Board (JRTVert L 1 1)), mass G1 C = mass GJ (fun v => C (jrt11Bwd hL v)) := by
    intro C; unfold mass
    have hperm : ∀ {α : Type} [DecidableEq α] (l₁ l₂ : List α) (f : α → Nat),
        l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → BipartiteBalance.total l₁ f = BipartiteBalance.total l₂ f := by
      intro α _ l₁ l₂ f h1 h2 hiff; induction l₁ generalizing l₂ with
      | nil => cases l₂ with | nil => rfl | cons b _ => exfalso; exact absurd ((hiff b).mpr (List.Mem.head _)) (by simp)
      | cons a t ih =>
        rw [List.nodup_cons] at h1
        rcases List.append_of_mem ((hiff a).mp (List.Mem.head t)) with ⟨p, q, rfl⟩
        have hpq_nd : (p ++ q).Nodup := by
          rw [List.nodup_append] at h2 ⊢; rw [List.nodup_cons] at h2
          exact ⟨h2.1, h2.2.1.2, fun x hx y hy => h2.2.2 x hx y (List.Mem.tail a hy)⟩
        have hiff' : ∀ x, x ∈ t ↔ x ∈ p ++ q := fun x => by
          constructor
          · intro hx
            have hx2 := (hiff x).mp (List.Mem.tail a hx)
            rw [List.mem_append, List.mem_cons] at hx2; rw [List.mem_append]
            rcases hx2 with h_l | rfl | h_r
            · exact Or.inl h_l
            · exact absurd hx h1.1
            · exact Or.inr h_r
          · intro hx
            have hxa : x ≠ a := by
              rw [List.nodup_append] at h2; rw [List.nodup_cons] at h2; rw [List.mem_append] at hx
              rintro rfl; rcases hx with h_l | h_r
              · exact h2.2.2 x h_l x (List.Mem.head q) rfl
              · exact h2.2.1.1 h_r
            have hx2 : x ∈ p ++ a :: q := by
              rw [List.mem_append] at hx ⊢
              rcases hx with h_l | h_r; exact Or.inl h_l; exact Or.inr (List.Mem.tail a h_r)
            rcases List.mem_cons.mp ((hiff x).mpr hx2) with rfl | hm
            · exact absurd rfl hxa
            · exact hm
        rw [total_cons, total_append, total_cons, ih (p ++ q) h1.2 hpq_nd hiff', total_append]; omega
    have hmap : BipartiteBalance.total G1.verts C = BipartiteBalance.total (G1.verts.map (jrt11Fwd hL)) (fun v => C (jrt11Bwd hL v)) := by
      rw [total_map]
      apply total_congr; intro x _; rw [jrt11_bwd_fwd]
    rw [hmap]
    apply hperm _ _ _ (nodup_map_inj (fun a b h => by have := congrArg (jrt11Bwd hL) h; rwa [jrt11_bwd_fwd, jrt11_bwd_fwd] at this) G1.nodup) GJ.nodup
    intro v; constructor
    · intro _; exact GJ.complete v
    · intro _; exact List.mem_map.mpr ⟨jrt11Bwd hL v, G1.complete _, jrt11_fwd_bwd hL v⟩
  rcases factor_exact_price hL with ⟨hFpos, hup, Cw, tw, hCwm, hCwfail⟩
  rw [FParamR_eq_one]
  refine ⟨hFpos, fun C t hm => ?_, fun v => Cw (jrt11Fwd hL v), jrt11Bwd hL tw, ?_, ?_⟩
  · have hm' : FParam L ≤ mass GJ (fun v => C (jrt11Bwd hL v)) := by rw [← hmass_eq C]; exact hm
    rcases hup (fun v => C (jrt11Bwd hL v)) (jrt11Fwd hL t) hm' with ⟨D', hr', hD't⟩
    have hD := hreach_bwd hr'
    have hCeq : (fun v => C (jrt11Bwd hL (jrt11Fwd hL v))) = C := by funext v; rw [jrt11_bwd_fwd]
    rw [hCeq] at hD
    exact ⟨fun v => D' (jrt11Fwd hL v), hD, hD't⟩
  · have hCeq : (fun v => Cw (jrt11Fwd hL (jrt11Bwd hL v))) = Cw := by funext v; rw [jrt11_fwd_bwd]
    rw [hmass_eq, hCeq]; exact hCwm
  · rintro ⟨D', hr', hD't⟩
    have hD := hreach_fwd hr'
    have hCeq : (fun v => Cw (jrt11Fwd hL (jrt11Bwd hL v))) = Cw := by funext v; rw [jrt11_fwd_bwd]
    rw [hCeq] at hD
    exact hCwfail ⟨fun v => D' (jrt11Bwd hL v), hD, hD't⟩

/-! ## Section 4: Many-Origin Factor Upper Bound `π(J(R, T)) ≤ 2^D + 4T` (`prop:many-origin-factor`) -/

section ManyOriginFactor

/-- Rank-preserving strictly increasing paths in `J(R, T)` (`JRTUpPath`). -/
inductive JRTUpPath (L R T : Nat) : JRTVert L R T → JRTVert L R T → Prop where
  | refl (v : JRTVert L R T) : JRTUpPath L R T v v
  | step {u v w : JRTVert L R T} : JRTUp L R T u v → JRTUpPath L R T v w → JRTUpPath L R T u w

theorem JRTUpPath.trans {L R T : Nat} {u v w : JRTVert L R T}
    (h1 : JRTUpPath L R T u v) (h2 : JRTUpPath L R T v w) : JRTUpPath L R T u w := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact JRTUpPath.step hs (ih h2)

theorem JRTUpPath.to_chain {L R T : Nat} (hL : 4 ≤ L) (hR : 1 ≤ R) {u v : JRTVert L R T}
    (hp : JRTUpPath L R T u v) :
    ∃ rest : List (JRTVert L R T), (u :: rest).Nodup ∧ AdjChain (JRTGraph L R T hL hR) (u :: rest) ∧
      rest.length + u.rank = v.rank ∧ (u :: rest).getLast (by simp) = v ∧
      (∀ x ∈ rest, u.rank < x.rank) ∧ (∀ x ∈ u :: rest, x.rank ≤ v.rank) := by
  induction hp with
  | refl a =>
    refine ⟨[], by simp, trivial, by simp, rfl, (fun _ h => by cases h), ?_⟩
    intro x hx; rw [List.mem_singleton] at hx; subst hx; exact Nat.le_refl _
  | @step a b c hab _ ih =>
    rcases ih with ⟨rest, hnd, hch, hlen, hlast, hgt, hle⟩
    have hrab : b.rank = a.rank + 1 := JRTUp.rank_succ (hL := hL) (hR := hR) hab
    refine ⟨b :: rest, List.nodup_cons.mpr ⟨?_, hnd⟩, ⟨Or.inl hab, hch⟩, by simp; omega, ?_, ?_, ?_⟩
    · intro hm; rcases List.mem_cons.mp hm with heq | hmr
      · have := congrArg JRTVert.rank heq; omega
      · have := hgt a hmr; omega
    · exact hlast
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hxr
      · omega
      · have := hgt x hxr; omega
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hxr
      · have := hle b (List.Mem.head rest); omega
      · exact hle x hxr

/-- Concatenate two `JRTUpPath`s `u → v → w` into a single `Nodup` `AdjChain` passing through `v` at index `v.rank - u.rank`! -/
theorem JRTUpPath.concat_through {L R T : Nat} (hL : 4 ≤ L) (hR : 1 ≤ R) {u v w : JRTVert L R T}
    (h1 : JRTUpPath L R T u v) (h2 : JRTUpPath L R T v w) :
    ∃ rest : List (JRTVert L R T),
      (u :: rest).Nodup ∧ AdjChain (JRTGraph L R T hL hR) (u :: rest) ∧
      rest.length + u.rank = w.rank ∧ (u :: rest).getLast (by simp) = w ∧
      ∃ hv : v.rank - u.rank < (u :: rest).length, (u :: rest)[v.rank - u.rank]'hv = v := by
  rcases h1.to_chain hL hR with ⟨r1, hnd1, hch1, hlen1, hlast1, _, hle1⟩
  rcases h2.to_chain hL hR with ⟨r2, hnd2, hch2, hlen2, hlast2, hgt2, _⟩
  refine ⟨r1 ++ r2, ?_, ?_, by simp; omega, ?_, ?_⟩
  · rw [← List.cons_append, List.nodup_append]
    refine ⟨hnd1, (List.nodup_cons.mp hnd2).2, fun x hx y hy heq => ?_⟩
    subst heq; have := hle1 x hx; have := hgt2 x hy; omega
  · cases r2 with
    | nil => simpa using hch1
    | cons b bs =>
      have hsplit_aux : ∀ (x : JRTVert L R T) (xs : List (JRTVert L R T)),
          ∃ pre, x :: xs = pre ++ [(x :: xs).getLast (by simp)] := by
        intro x xs; induction xs generalizing x with
        | nil => exact ⟨[], rfl⟩
        | cons y ys ih =>
          rcases ih y with ⟨pre, hpre⟩
          refine ⟨x :: pre, ?_⟩
          have hlast_eq : (x :: y :: ys).getLast (by simp) = (y :: ys).getLast (by simp) := rfl
          rw [hlast_eq, List.cons_append, ← hpre]
      rcases hsplit_aux u r1 with ⟨pre, hpre⟩
      rw [hlast1] at hpre
      have heq : u :: (r1 ++ b :: bs) = pre ++ [v] ++ b :: bs := by
        rw [← List.cons_append, hpre]
      rw [heq]; exact adjChain_append (hpre ▸ hch1) hch2.2 hch2.1
  · cases r2 with
    | nil =>
      simp only [List.append_nil]
      have hvw : v = w := by simpa using hlast2
      rw [hlast1, hvw]
    | cons b bs =>
      have hgl : (u :: (r1 ++ b :: bs)).getLast (by simp) = (b :: bs).getLast (by simp) := by
        change ((u :: r1) ++ (b :: bs)).getLast (by simp) = (b :: bs).getLast (by simp)
        exact getLast_append_right (u :: r1) (b :: bs) (by simp)
      rw [hgl]
      have h2 : (v :: b :: bs).getLast (by simp) = (b :: bs).getLast (by simp) := rfl
      rw [← h2]; exact hlast2
  · have hidx : v.rank - u.rank = r1.length := by omega
    refine ⟨by simp; omega, ?_⟩
    have h1 : (u :: (r1 ++ r2))[v.rank - u.rank]'(by simp; omega) =
        ((u :: r1) ++ r2)[v.rank - u.rank]'(by simp; omega) := rfl
    rw [h1, List.getElem_append_left (by simp; omega : v.rank - u.rank < (u :: r1).length)]
    have hlast_get : (u :: r1)[r1.length]'(by simp) = v := by
      have := hlast1; rw [List.getLast_eq_getElem] at this; simpa using this
    simpa only [hidx] using hlast_get

/-- Reverse concatenation: from `b → v → o`, produce a `Nodup` `AdjChain` from `o` to `b`
    passing through `v` at index `o.rank - v.rank`! -/
theorem JRTUpPath.concat_through_rev {L R T : Nat} (hL : 4 ≤ L) (hR : 1 ≤ R) {b v o : JRTVert L R T}
    (h1 : JRTUpPath L R T b v) (h2 : JRTUpPath L R T v o) :
    ∃ rest : List (JRTVert L R T),
      (o :: rest).Nodup ∧ AdjChain (JRTGraph L R T hL hR) (o :: rest) ∧
      rest.length + b.rank = o.rank ∧ (o :: rest).getLast (by simp) = b ∧
      ∃ hv : o.rank - v.rank < (o :: rest).length, (o :: rest)[o.rank - v.rank]'hv = v := by
  rcases h1.concat_through hL hR h2 with ⟨r, hnd, hch, hlen, hlast, hvlt, hvat⟩
  have hrev_nd : (b :: r).reverse.Nodup := by
    have haux : ∀ xs : List (JRTVert L R T), xs.Nodup → xs.reverse.Nodup := by
      intro xs; induction xs with
      | nil => intro _; exact List.nodup_nil
      | cons a s ih =>
        intro h; rw [List.nodup_cons] at h
        rw [List.reverse_cons, List.nodup_append]
        refine ⟨ih h.2, by simp, fun x hx y hy heq => ?_⟩
        rw [List.mem_singleton] at hy; subst hy; subst heq
        exact h.1 (List.mem_reverse.mp hx)
    exact haux _ hnd
  have hrev_ch : AdjChain (JRTGraph L R T hL hR) (b :: r).reverse := adjChain_reverse hch
  cases hrev : (b :: r).reverse with
  | nil => have := congrArg List.length hrev; simp at this
  | cons hd tl =>
    have hhd : hd = o := by
      have hne : (b :: r).reverse ≠ [] := by rw [hrev]; simp
      have h1 : (b :: r).reverse.head hne = (b :: r).getLast (by simp) := List.head_reverse hne
      rw [hlast] at h1; simpa [hrev] using h1
    rw [hhd] at hrev
    have htl_len : tl.length = r.length := by
      have := congrArg List.length hrev; simp at this; omega
    have hlast_rev : (o :: tl).getLast (by simp) = b := by
      have hne : (b :: r).reverse ≠ [] := by rw [hrev]; simp
      have h1 : (b :: r).reverse.getLast hne = (b :: r).head (by simp) := List.getLast_reverse hne
      simpa [hrev] using h1
    have hbo : b.rank ≤ v.rank ∧ v.rank ≤ o.rank := by
      rcases h1.to_chain hL hR with ⟨_, _, _, hl1, _, _, _⟩
      rcases h2.to_chain hL hR with ⟨_, _, _, hl2, _, _, _⟩
      omega
    refine ⟨tl, hrev ▸ hrev_nd, hrev ▸ hrev_ch, by omega, hlast_rev, by simp [htl_len]; omega, ?_⟩
    have hget : (o :: tl)[o.rank - v.rank]'(by simp [htl_len]; omega) =
        (b :: r).reverse[o.rank - v.rank]'(by rw [hrev]; simp [htl_len]; omega) := by
      simp [hrev]
    rw [hget, List.getElem_reverse]
    have hidx : (b :: r).length - 1 - (o.rank - v.rank) = v.rank - b.rank := by simp; omega
    simpa only [hidx] using hvat

/-- Spine `JRTUpPath` from `spine i` to `spine j` (`2 ≤ i ≤ j ≤ D`). -/
theorem JRT_spine_upPath {L R T : Nat} :
    ∀ (i j : Nat) (hi2 : 2 ≤ i) (hij : i ≤ j) (hjD : j ≤ DParamR L R),
      JRTUpPath L R T (.spine i hi2 (by omega)) (.spine j (by omega) hjD) := by
  intro i j hi2 hij hjD
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => exact JRTUpPath.refl _
  | succ k ih =>
    exact (ih (by omega) (by omega)).trans
      (JRTUpPath.step (JRTUp.spine_step (i + k) (by omega) hjD) (JRTUpPath.refl _))

/-- Word-repeat `JRTUpPath` from `[j₁, w]` to `[j₂, w]` (`7 ≤ j₁ ≤ j₂ ≤ D - 1`). -/
theorem JRT_word_repeat_upPath {L R T : Nat} {w : RWord L R} :
    ∀ (j₁ j₂ : Nat) (hj7 : 7 ≤ j₁) (h12 : j₁ ≤ j₂) (hjD : j₂ ≤ DParamR L R - 1)
      (hlen₁ : w.letters.length ≤ max 1 (j₁ / hParamR L R))
      (hlen₂ : w.letters.length ≤ max 1 (j₂ / hParamR L R)),
      JRTUpPath L R T (.word j₁ hj7 (by omega) w hlen₁) (.word j₂ (by omega) hjD w hlen₂) := by
  intro j₁ j₂ hj7 h12 hjD hlen₁ hlen₂
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction k with
  | zero => exact JRTUpPath.refl _
  | succ k ih =>
    have hlen_mid : w.letters.length ≤ max 1 ((j₁ + k) / hParamR L R) := by
      have hdiv : j₁ / hParamR L R ≤ (j₁ + k) / hParamR L R := Nat.div_le_div_right (by omega)
      omega
    exact (ih (by omega) (by omega) hlen_mid).trans
      (JRTUpPath.step (JRTUp.word_repeat (j₁ + k) (by omega) hjD w hlen_mid hlen₂) (JRTUpPath.refl _))

/-- Insertion `JRTUpPath` from `[m*h, [a]]` to `[m*h + (|w| - 1), w]` for any `a ∈ w.letters`! -/
theorem JRT_word_insert_upPath {L R T : Nat} (hL : 4 ≤ L) (hR : 1 ≤ R)
    (w : RWord L R) {a : RLetter L R} (ha : a ∈ w.letters) :
    ∃ (hj0 : 7 ≤ mParamR L R * hParamR L R) (hj0D : mParamR L R * hParamR L R ≤ DParamR L R - 1)
      (hl0 : (singleRWord hR a).letters.length ≤ max 1 ((mParamR L R * hParamR L R) / hParamR L R))
      (hjf : 7 ≤ mParamR L R * hParamR L R + (w.letters.length - 1))
      (hjfD : mParamR L R * hParamR L R + (w.letters.length - 1) ≤ DParamR L R - 1)
      (hlf : w.letters.length ≤ max 1 ((mParamR L R * hParamR L R + (w.letters.length - 1)) / hParamR L R)),
      JRTUpPath L R T
        (.word (mParamR L R * hParamR L R) hj0 hj0D (singleRWord hR a) hl0)
        (.word (mParamR L R * hParamR L R + (w.letters.length - 1)) hjf hjfD w hlf) := by
  have hm := mParamR_ge_eight hL hR
  have hh := hParamR_ge hL hR
  have hD := DParamR_ge hL hR
  have hwm := w.length_le_m
  have hmh_ge : 7 ≤ mParamR L R * hParamR L R := by
    have : 8 * 256 ≤ mParamR L R * hParamR L R := Nat.mul_le_mul hm hh; omega
  have hdiv_ge : ∀ j, mParamR L R * hParamR L R ≤ j → mParamR L R ≤ j / hParamR L R := fun j hj => by
    rw [Nat.le_div_iff_mul_le (by omega)]; exact hj
  have hD_sub : mParamR L R * hParamR L R + mParamR L R ≤ DParamR L R - 1 := by
    unfold DParamR
    have : mParamR L R * hParamR L R + 3 * hParamR L R = (mParamR L R + 3) * hParamR L R := by
      rw [Nat.add_mul]
    have hmh : mParamR L R ≤ hParamR L R := by
      unfold hParamR; rw [Nat.pow_two]; have := Nat.le_mul_self (mParamR L R); omega
    omega
  have mkSub : ∀ xs : List (RLetter L R), xs ≠ [] → xs.Nodup → (∀ x ∈ xs, x ∈ w.letters) →
      ∃ w' : RWord L R, w'.letters = xs := fun xs hne hnd hsub =>
    ⟨⟨xs, hne, hnd, Nat.le_trans (rdurSum_le_of_subset hnd hsub) w.dur_le⟩, rfl⟩
  -- Split `w.letters = pre ++ a :: post`, prepend `pre`, then append `post`!
  rcases List.append_of_mem ha with ⟨pre, post, hw_eq⟩
  have hprepend : ∀ (p cur : List (RLetter L R)) (w_cur : RWord L R),
      w_cur.letters = cur → (p ++ cur).Nodup → (∀ x ∈ p ++ cur, x ∈ w.letters) →
      ∀ (j : Nat) (hj0 : mParamR L R * hParamR L R ≤ j) (hjD : j + p.length ≤ DParamR L R - 1)
        (hlc : w_cur.letters.length ≤ max 1 (j / hParamR L R)),
      ∃ (w_res : RWord L R) (hlr : w_res.letters.length ≤ max 1 ((j + p.length) / hParamR L R)),
        w_res.letters = p ++ cur ∧
        JRTUpPath L R T (.word j (by omega) (by omega) w_cur hlc)
                        (.word (j + p.length) (by omega) hjD w_res hlr) := by
    intro p; induction p with
    | nil =>
      intro cur w_cur hcur _ _ j hj0 hjD hlc
      exact ⟨w_cur, hlc, hcur, JRTUpPath.refl _⟩
    | cons x rest ih =>
      intro cur w_cur hcur hnd hsub j hj0 hjD hlc
      rw [List.cons_append, List.nodup_cons] at hnd
      rcases ih cur w_cur hcur hnd.2 (fun y hy => hsub y (List.Mem.tail x hy)) j hj0 (by simp at hjD; omega) hlc with
        ⟨w_mid, hlm, hmid_eq, hp1⟩
      rcases mkSub (x :: (rest ++ cur)) (by simp) (List.nodup_cons.mpr hnd) hsub with ⟨w_res, hres_eq⟩
      have hlen_r : w_res.letters.length ≤ max 1 ((j + (x :: rest).length) / hParamR L R) := by
        have := w_res.length_le_m; have := hdiv_ge (j + (x :: rest).length) (by omega); omega
      have hins : IsInsert w_mid.letters w_res.letters :=
        ⟨[], rest ++ cur, x, by simpa using hmid_eq, by simpa using hres_eq⟩
      have hidx : (j + rest.length) + 1 = j + (x :: rest).length := by simp; omega
      have hstep0 : JRTUp L R T
          (.word (j + rest.length) (by omega) (by simp at hjD; omega) w_mid hlm)
          (.word ((j + rest.length) + 1) (by omega) (by omega) w_res (by rw [hidx]; exact hlen_r)) :=
        JRTUp.word_insert (j + rest.length) (by omega) (by omega) w_mid w_res hlm (by rw [hidx]; exact hlen_r) hins
      have heqV := JRTVert.word_eq_cast (T := T) (hj7₁ := by omega) (hjD₁ := by omega)
        (hlen₁ := by rw [hidx]; exact hlen_r) (hj7₂ := by omega) (hjD₂ := hjD) (hlen₂ := hlen_r) hidx rfl
      rw [heqV] at hstep0
      exact ⟨w_res, hlen_r, hres_eq, hp1.trans (JRTUpPath.step hstep0 (JRTUpPath.refl _))⟩
  have happend : ∀ (q cur : List (RLetter L R)) (w_cur : RWord L R),
      w_cur.letters = cur → (cur ++ q).Nodup → (∀ x ∈ cur ++ q, x ∈ w.letters) →
      ∀ (j : Nat) (hj0 : mParamR L R * hParamR L R ≤ j) (hjD : j + q.length ≤ DParamR L R - 1)
        (hlc : w_cur.letters.length ≤ max 1 (j / hParamR L R)),
      ∃ (w_res : RWord L R) (hlr : w_res.letters.length ≤ max 1 ((j + q.length) / hParamR L R)),
        w_res.letters = cur ++ q ∧
        JRTUpPath L R T (.word j (by omega) (by omega) w_cur hlc)
                        (.word (j + q.length) (by omega) hjD w_res hlr) := by
    intro q; induction q with
    | nil =>
      intro cur w_cur hcur _ _ j hj0 hjD hlc
      simp only [List.append_nil, List.length_nil, Nat.add_zero]
      exact ⟨w_cur, hlc, hcur, JRTUpPath.refl _⟩
    | cons x rest ih =>
      intro cur w_cur hcur hnd hsub j hj0 hjD hlc
      have hassoc : (cur ++ [x]) ++ rest = cur ++ x :: rest := by simp [List.append_assoc]
      have hnd1 : (cur ++ [x]).Nodup := (List.nodup_append.mp (hassoc ▸ hnd)).1
      have hsub1 : ∀ y ∈ cur ++ [x], y ∈ w.letters := fun y hy => hsub y (hassoc ▸ List.mem_append_left rest hy)
      rcases mkSub (cur ++ [x]) (by simp) hnd1 hsub1 with ⟨w_next, hnext_eq⟩
      have hln : w_next.letters.length ≤ max 1 ((j + 1) / hParamR L R) := by
        have := w_next.length_le_m; have := hdiv_ge (j + 1) (by omega); omega
      have hins : IsInsert w_cur.letters w_next.letters :=
        ⟨cur, [], x, by simpa using hcur, by simpa using hnext_eq⟩
      have hstep : JRTUp L R T (.word j (by omega) (by simp at hjD; omega) w_cur hlc)
          (.word (j + 1) (by omega) (by simp at hjD; omega) w_next hln) :=
        JRTUp.word_insert j (by omega) (by simp at hjD; omega) w_cur w_next hlc hln hins
      have hidx : (j + 1) + rest.length = j + (x :: rest).length := by simp; omega
      rcases ih (cur ++ [x]) w_next hnext_eq (hassoc ▸ hnd) (fun y hy => hsub y (hassoc ▸ hy))
          (j + 1) (by omega) (by omega) hln with ⟨w_res, hlr, hres_eq, hp2⟩
      have heqV := JRTVert.word_eq_cast (T := T) (hj7₁ := by omega) (hjD₁ := by omega)
        (hlen₁ := hlr) (hj7₂ := by omega) (hjD₂ := hjD) (hlen₂ := by rw [← hidx]; exact hlr) hidx rfl
      refine ⟨w_res, by rw [← hidx]; exact hlr, by rw [hres_eq, hassoc], ?_⟩
      rw [← heqV]; exact JRTUpPath.step hstep hp2
  have hpre_eq : (pre ++ [a]) ++ post = w.letters := by simp [hw_eq, List.append_assoc]
  have hpre_nd : (pre ++ [a]).Nodup := (List.nodup_append.mp (hpre_eq ▸ w.nodup)).1
  have hpre_sub : ∀ x ∈ pre ++ [a], x ∈ w.letters := fun x hx => hpre_eq ▸ List.mem_append_left post hx
  have hlen_tot : w.letters.length - 1 = pre.length + post.length := by
    rw [hw_eq, List.length_append, List.length_cons]; omega
  have hl0 : (singleRWord hR a).letters.length ≤ max 1 ((mParamR L R * hParamR L R) / hParamR L R) := by
    simp only [singleRWord, List.length_singleton]; exact Nat.le_max_left _ _
  rcases hprepend pre [a] (singleRWord hR a) rfl hpre_nd hpre_sub (mParamR L R * hParamR L R)
      (Nat.le_refl _) (by omega) hl0 with ⟨w_mid, hlm, hmid_eq, hp1⟩
  rcases happend post (pre ++ [a]) w_mid hmid_eq (hpre_eq ▸ w.nodup) (fun x hx => hpre_eq ▸ hx)
      (mParamR L R * hParamR L R + pre.length) (by omega) (by omega) hlm with ⟨w_res, hlr, hres_eq, hp2⟩
  have hweq : w_res = w := RWord.ext (by rw [hres_eq, hpre_eq])
  have hidx : mParamR L R * hParamR L R + pre.length + post.length =
      mParamR L R * hParamR L R + (w.letters.length - 1) := by omega
  have hlf : w.letters.length ≤ max 1 ((mParamR L R * hParamR L R + (w.letters.length - 1)) / hParamR L R) := by
    rw [← hidx, ← hweq]; exact hlr
  refine ⟨hmh_ge, by omega, hl0, by omega, by omega, hlf, ?_⟩
  have heqV := JRTVert.word_eq_cast (T := T) (hj7₁ := by omega) (hjD₁ := by omega) (hlen₁ := hlr)
    (hj7₂ := by omega) (hjD₂ := by omega) (hlen₂ := hlf) hidx hweq
  rw [← heqV]; exact hp1.trans hp2

/-- Reduction group size and target spine vertex for word vertices of `J(R, T)`. -/
def rRedGroup {L R T : Nat} : JRTVert L R T → Nat
  | .word j _ _ _ _ => if j = 8 then 4 else 2
  | _ => 1

def rRedSpineIdx {L R T : Nat} : JRTVert L R T → Nat
  | .word j _ _ _ _ => if j = 8 then 6 else j - 1
  | _ => 2

theorem reach_reduce_one_rword {L R T : Nat} (hL : 4 ≤ L) (hR : 1 ≤ R)
    (C : Board (JRTVert L R T)) (j : Nat) (hj7 : 7 ≤ j) (hjD : j ≤ DParamR L R - 1)
    (w : RWord L R) (hlen : w.letters.length ≤ max 1 (j / hParamR L R)) :
    let v : JRTVert L R T := .word j hj7 hjD w hlen
    let g := rRedGroup v
    let k := rRedSpineIdx v
    let s : JRTVert L R T := .spine k (by dsimp only [k, rRedSpineIdx, v]; split <;> omega)
      (by have := DParamR_ge hL hR; have := hParamR_ge hL hR; dsimp only [k, rRedSpineIdx, v]; split <;> omega)
    Reach (JRTGraph L R T hL hR) C (fun x =>
      if x = v then C v % g else if x = s then C s + C v / g else C x) := by
  have hD := DParamR_ge hL hR; have hh := hParamR_ge hL hR
  dsimp only
  by_cases hj8 : j = 8
  · subst hj8
    have hlen7 : w.letters.length ≤ max 1 (7 / hParamR L R) := by
      have : 8 / hParamR L R = 0 := Nat.div_eq_of_lt (by omega)
      have : 7 / hParamR L R = 0 := Nat.div_eq_of_lt (by omega)
      omega
    let v : JRTVert L R T := .word 8 hj7 hjD w hlen
    let v7 : JRTVert L R T := .word 7 (by omega) (by omega) w hlen7
    let s : JRTVert L R T := .spine 6 (by omega) (by omega)
    have hadj1 : (JRTGraph L R T hL hR).adj v v7 := Or.inr (JRTUp.word_repeat 7 (by omega) (by omega) w hlen7 hlen)
    have hadj2 : (JRTGraph L R T hL hR).adj v7 s := Or.inr (JRTUp.spine_to_word 7 (by omega) (by omega) (by omega) w hlen7)
    let q := C v / 4
    let C₁ := afterBatch C v v7 (2 * q)
    let C₂ := afterBatch C₁ v7 s q
    have hr1 : Reach (JRTGraph L R T hL hR) C C₁ := reach_batchMove hadj1 (2 * q) (by omega)
    have hv_ne_v7 : v ≠ v7 := fun h => by have hr := congrArg JRTVert.rank h; simp [v, v7, JRTVert.rank] at hr
    have hv_ne_s : v ≠ s := fun h => by have hr := congrArg JRTVert.rank h; simp [v, s, JRTVert.rank] at hr
    have hv7_ne_s : v7 ≠ s := fun h => by have hr := congrArg JRTVert.rank h; simp [v7, s, JRTVert.rank] at hr
    have hC1v7 : C₁ v7 = C v7 + 2 * q := by simp [C₁, afterBatch, hv_ne_v7.symm]
    have hr2 : Reach (JRTGraph L R T hL hR) C₁ C₂ := reach_batchMove hadj2 q (by omega)
    have heq : C₂ = (fun x => if x = v then C v % 4 else if x = s then C s + C v / 4 else C x) := by
      funext x; dsimp only [C₂, C₁, afterBatch, q]
      by_cases hxv : x = v
      · subst hxv; simp only [hv_ne_v7, hv_ne_s, ↓reduceIte]; omega
      · by_cases hxv7 : x = v7
        · subst hxv7; simp only [hv_ne_v7.symm, hv7_ne_s, ↓reduceIte]; omega
        · by_cases hxs : x = s
          · subst hxs; simp only [hv_ne_s.symm, hv7_ne_s.symm, ↓reduceIte]
          · simp only [hxv, hxv7, hxs, ↓reduceIte]
    have hgoal : Reach (JRTGraph L R T hL hR) C C₂ := hr1.trans hr2
    rw [heq] at hgoal
    simpa [rRedGroup, rRedSpineIdx, v, s] using hgoal
  · let v : JRTVert L R T := .word j hj7 hjD w hlen
    let s : JRTVert L R T := .spine (j - 1) (by omega) (by omega)
    have hadj : (JRTGraph L R T hL hR).adj v s := Or.inr (JRTUp.spine_to_word j hj7 hjD hj8 w hlen)
    have hr := reach_batchMove (C := C) hadj (C v / 2) (by omega)
    have heq : afterBatch C v s (C v / 2) =
        (fun x => if x = v then C v % 2 else if x = s then C s + C v / 2 else C x) := by
      funext x; dsimp only [afterBatch]
      by_cases hxv : x = v
      · subst hxv; simp only [↓reduceIte]; omega
      · by_cases hxs : x = s <;> simp [hxv, hxs]
    rw [heq] at hr
    simpa [rRedGroup, rRedSpineIdx, hj8, v, s] using hr

private theorem rSpine_sum_fwd {L R T : Nat} (hL : 4 ≤ L) (hR : 1 ≤ R)
    (C₃ : Board (JRTVert L R T)) (c : Nat) (hc2 : 2 ≤ c) (hcD : c ≤ DParamR L R) :
    ∃ rest : List (JRTVert L R T),
      (p2R L R T hL hR :: rest).Nodup ∧ AdjChain (JRTGraph L R T hL hR) (p2R L R T hL hR :: rest) ∧
      rest.length = c - 2 ∧ (p2R L R T hL hR :: rest).getLast (by simp) = .spine c hc2 hcD ∧
      BipartiteBalance.total (allRSpineVerts L R T) (fun v => if v.rank ≤ c then C₃ v * 2 ^ v.rank else 0) =
        4 * pathWeight C₃ (p2R L R T hL hR :: rest) := by
  let G := JRTGraph L R T hL hR
  let D := DParamR L R
  have hh256 : 256 ≤ hParamR L R := hParamR_ge hL hR
  have hDge : 11 * hParamR L R ≤ D := DParamR_ge hL hR
  have hbuild : ∀ (k : Nat) (hk : 2 + k ≤ D),
      ∃ rest : List (JRTVert L R T),
        (p2R L R T hL hR :: rest).Nodup ∧ AdjChain G (p2R L R T hL hR :: rest) ∧
        rest.length = k ∧ (p2R L R T hL hR :: rest).getLast (by simp) = .spine (2 + k) (by omega) hk ∧
        (∀ v ∈ p2R L R T hL hR :: rest, v.rank ≤ 2 + k) ∧
        4 * pathWeight C₃ (p2R L R T hL hR :: rest) =
          BipartiteBalance.total (finList (k + 1)) (fun i => C₃ (.spine (i.val + 2) (by omega) (by omega)) * 2 ^ (i.val + 2)) := by
    intro k; induction k with
    | zero =>
      intro hk
      refine ⟨[], by simp, trivial, rfl, JRTVert.spine_eq_cast rfl, ?_, ?_⟩
      · intro v hv; rcases List.mem_singleton.mp hv with rfl; exact Nat.le_refl 2
      · simp [pathWeight, p2R, finList]; omega
    | succ k' ih =>
      intro hk
      rcases ih (by omega) with ⟨rest, hnd, hch, hlen, hlast, hbd, hpw⟩
      let v_new : JRTVert L R T := .spine (2 + (k' + 1)) (by omega) hk
      have hnot : v_new ∉ p2R L R T hL hR :: rest := fun hm => by
        have := hbd v_new hm; dsimp only [v_new, JRTVert.rank] at this; omega
      have hsplit_aux : ∀ (x : JRTVert L R T) (xs : List (JRTVert L R T)),
          ∃ pre, x :: xs = pre ++ [(x :: xs).getLast (by simp)] := by
        intro x xs; induction xs generalizing x with
        | nil => exact ⟨[], rfl⟩
        | cons y ys ihs =>
          rcases ihs y with ⟨pre, hpre⟩
          refine ⟨x :: pre, ?_⟩
          have hle : (x :: y :: ys).getLast (by simp) = (y :: ys).getLast (by simp) := rfl
          rw [hle, List.cons_append, ← hpre]
      rcases hsplit_aux (p2R L R T hL hR) rest with ⟨pre, hpre⟩
      rw [hlast] at hpre
      have hch' : AdjChain G (p2R L R T hL hR :: (rest ++ [v_new])) := by
        have heq : p2R L R T hL hR :: (rest ++ [v_new]) =
            pre ++ [.spine (2 + k') (by omega) (by omega)] ++ [v_new] := by
          rw [← List.cons_append, hpre]
        rw [heq]
        exact adjChain_append (hpre ▸ hch) trivial (Or.inl (JRTUp.spine_step (2 + k') (by omega) hk))
      have hpw_app : ∀ (xs : List (JRTVert L R T)) (x : JRTVert L R T),
          pathWeight C₃ (xs ++ [x]) = pathWeight C₃ xs + C₃ x * 2 ^ xs.length := by
        intro xs x; induction xs with
        | nil => simp [pathWeight]
        | cons a r ihr =>
          cases r with
          | nil => simp [pathWeight]; omega
          | cons b bs =>
            simp only [List.cons_append, pathWeight]
            change C₃ a + 2 * pathWeight C₃ ((b :: bs) ++ [x]) = C₃ a + 2 * pathWeight C₃ (b :: bs) + C₃ x * 2 ^ (a :: b :: bs).length
            have h2 : 2 * (C₃ x * 2 ^ (b :: bs).length) = C₃ x * 2 ^ (a :: b :: bs).length := by
              have hlen_eq : (a :: b :: bs).length = (b :: bs).length + 1 := rfl
              have hp : 2 ^ (a :: b :: bs).length = 2 * 2 ^ (b :: bs).length := pow2_split_add hlen_eq
              calc 2 * (C₃ x * 2 ^ (b :: bs).length) = (2 * C₃ x) * 2 ^ (b :: bs).length := (Nat.mul_assoc _ _ _).symm
                _ = (C₃ x * 2) * 2 ^ (b :: bs).length := by rw [Nat.mul_comm 2 (C₃ x)]
                _ = C₃ x * (2 * 2 ^ (b :: bs).length) := Nat.mul_assoc _ _ _
                _ = C₃ x * 2 ^ (a :: b :: bs).length := by rw [hp]
            rw [ihr, Nat.mul_add, h2, Nat.add_assoc]
      refine ⟨rest ++ [v_new], ?_, hch', by simp [hlen], ?_, ?_, ?_⟩
      · rw [← List.cons_append, List.nodup_append]
        refine ⟨hnd, by simp, fun x hx y hy heq => ?_⟩
        rw [List.mem_singleton] at hy; subst hy; subst heq; exact hnot hx
      · change ((p2R L R T hL hR :: rest) ++ [v_new]).getLast (by simp) = v_new
        rw [getLast_append_right (p2R L R T hL hR :: rest) [v_new] (by simp)]; rfl
      · intro v hv; rw [← List.cons_append, List.mem_append, List.mem_singleton] at hv
        rcases hv with hm | rfl
        · have := hbd v hm; omega
        · exact Nat.le_refl _
      · rw [← List.cons_append, hpw_app, Nat.mul_add, hpw]
        simp only [List.length_cons, hlen, finList, total_append, total_map, total_cons, total_nil, Nat.add_zero, Fin.val_castSucc, Fin.val_last]
        have h4 : 4 * (C₃ v_new * 2 ^ (k' + 1)) = C₃ v_new * 2 ^ (k' + 1 + 2) := by
          have hp : 2 ^ (k' + 1 + 2) = 4 * 2 ^ (k' + 1) := pow2_split_add rfl
          rw [hp, ← Nat.mul_assoc, Nat.mul_comm 4 (C₃ v_new), Nat.mul_assoc]
        rw [h4]; congr 1; congr 1; congr 1
        exact JRTVert.spine_eq_cast (by omega)
  rcases hbuild (c - 2) (by omega) with ⟨rest, hnd, hch, hlen, hlast, _, hpw⟩
  refine ⟨rest, hnd, hch, hlen, ?_, ?_⟩
  · rw [hlast]; exact JRTVert.spine_eq_cast (by omega)
  · rw [hpw]; unfold allRSpineVerts; rw [total_map]
    have htrunc : ∀ (n k : Nat) (g : Nat → Nat), (∀ i, n ≤ i → g i = 0) →
        BipartiteBalance.total (finList (n + k)) (fun i => g i.val) = BipartiteBalance.total (finList n) (fun i => g i.val) := by
      intro n k g hg; induction k with
      | zero => rfl
      | succ r ih =>
        rw [total_finList_cast (by omega : n + (r + 1) = (n + r) + 1)]
        simp only [finList, total_append, total_map, total_cons, total_nil, Nat.add_zero, Fin.val_last, Fin.val_castSucc]
        rw [hg (n + r) (by omega), Nat.add_zero, ih]
    let g : Nat → Nat := fun i =>
      if hi : i + 2 ≤ D then
        if i + 2 ≤ c then C₃ (.spine (i + 2) (by omega) hi) * 2 ^ (i + 2) else 0
      else 0
    have hD_ge2 : 2 ≤ DParamR L R := by dsimp only [D] at hDge; omega
    have h1 : BipartiteBalance.total (finList (DParamR L R - 1)) (fun i =>
        if (JRTVert.spine (L := L) (R := R) (T := T) (i.val + 2) (by omega) (by have := i.isLt; omega)).rank ≤ c
        then C₃ (.spine (i.val + 2) (by omega) (by have := i.isLt; omega)) * 2 ^ (i.val + 2) else 0) =
        BipartiteBalance.total (finList (DParamR L R - 1)) (fun i => g i.val) := by
      apply total_congr; intro i _
      have hi : i.val + 2 ≤ D := by have := i.isLt; dsimp only [D]; omega
      simp only [g, hi, ↓reduceDIte, JRTVert.rank]
      rfl
    have h1' : BipartiteBalance.total (finList (DParamR L R - 1)) (fun i => g i.val) =
        BipartiteBalance.total (finList ((c - 2 + 1) + (D - 1 - (c - 2 + 1)))) (fun i => g i.val) :=
      total_finList_cast (by dsimp only [D]; omega : DParamR L R - 1 = (c - 2 + 1) + (D - 1 - (c - 2 + 1))) (fun i => g i)
    have h0 : BipartiteBalance.total (finList (DParamR L R - 1)) (fun k =>
        if (JRTVert.spine (L := L) (R := R) (T := T) (k.val + 2) (by omega) (by have := k.isLt; omega)).rank ≤ c
        then C₃ (.spine (k.val + 2) (by omega) (by have := k.isLt; omega)) * 2 ^ (JRTVert.spine (L := L) (R := R) (T := T) (k.val + 2) (by omega) (by have := k.isLt; omega)).rank
        else 0) =
        BipartiteBalance.total (finList (DParamR L R - 1)) (fun i => g i.val) := by
      simpa only [JRTVert.rank] using h1
    change BipartiteBalance.total (finList (DParamR L R - 1)) (fun k =>
        if (JRTVert.spine (L := L) (R := R) (T := T) (k.val + 2) (by omega) (by have := k.isLt; omega)).rank ≤ c
        then C₃ (.spine (k.val + 2) (by omega) (by have := k.isLt; omega)) * 2 ^ (JRTVert.spine (L := L) (R := R) (T := T) (k.val + 2) (by omega) (by have := k.isLt; omega)).rank
        else 0) = _
    rw [h0, h1', htrunc _ _ g (fun i hi => by
      simp only [g]
      split
      · simp [show ¬(i + 2 ≤ c) by omega]
      · rfl)]
    apply total_congr; intro i _
    have hi : i.val + 2 ≤ D := by have := i.isLt; omega
    have hic : i.val + 2 ≤ c := by have := i.isLt; omega
    simp only [g, hi, hic, ↓reduceDIte, ↓reduceIte]

private theorem rSpine_sum_rev {L R T : Nat} (hL : 4 ≤ L) (hR : 1 ≤ R)
    (C₃ : Board (JRTVert L R T)) (c : Nat) (hc2 : 2 ≤ c) (hcD : c ≤ DParamR L R) :
    ∃ rest : List (JRTVert L R T),
      (pDR L R T hL hR :: rest).Nodup ∧ AdjChain (JRTGraph L R T hL hR) (pDR L R T hL hR :: rest) ∧
      rest.length = DParamR L R - c ∧ (pDR L R T hL hR :: rest).getLast (by simp) = .spine c hc2 hcD ∧
      BipartiteBalance.total (allRSpineVerts L R T) (fun v => if c ≤ v.rank then C₃ v * 2 ^ (DParamR L R - v.rank) else 0) =
        pathWeight C₃ (pDR L R T hL hR :: rest) := by
  let G := JRTGraph L R T hL hR
  let D := DParamR L R
  have hh256 : 256 ≤ hParamR L R := hParamR_ge hL hR
  have hDge : 11 * hParamR L R ≤ D := DParamR_ge hL hR
  have hbuild : ∀ (k : Nat) (hk : 2 + k ≤ D),
      ∃ rest : List (JRTVert L R T),
        (pDR L R T hL hR :: rest).Nodup ∧ AdjChain G (pDR L R T hL hR :: rest) ∧
        rest.length = k ∧ (pDR L R T hL hR :: rest).getLast (by simp) = .spine (D - k) (by omega) (by omega) ∧
        (∀ v ∈ pDR L R T hL hR :: rest, D - k ≤ v.rank) ∧
        pathWeight C₃ (pDR L R T hL hR :: rest) =
          BipartiteBalance.total (finList (k + 1)) (fun i => C₃ (.spine (D - i.val) (by omega) (by omega)) * 2 ^ i.val) := by
    intro k; induction k with
    | zero =>
      intro hk
      refine ⟨[], by simp, trivial, rfl, JRTVert.spine_eq_cast (by omega), ?_, ?_⟩
      · intro v hv; rcases List.mem_singleton.mp hv with rfl; dsimp only [pDR, JRTVert.rank]; omega
      · simp only [pathWeight, pDR, finList, List.map_nil, List.nil_append, total_cons, total_nil, Nat.add_zero, Fin.val_last, Nat.sub_zero, Nat.pow_zero, Nat.mul_one]
        exact congrArg C₃ (JRTVert.spine_eq_cast rfl)
    | succ k' ih =>
      intro hk
      rcases ih (by omega) with ⟨rest, hnd, hch, hlen, hlast, hbd, hpw⟩
      let v_new : JRTVert L R T := .spine (D - (k' + 1)) (by omega) (by omega)
      have hnot : v_new ∉ pDR L R T hL hR :: rest := fun hm => by
        have := hbd v_new hm; dsimp only [v_new, JRTVert.rank] at this; omega
      have hsplit_aux : ∀ (x : JRTVert L R T) (xs : List (JRTVert L R T)),
          ∃ pre, x :: xs = pre ++ [(x :: xs).getLast (by simp)] := by
        intro x xs; induction xs generalizing x with
        | nil => exact ⟨[], rfl⟩
        | cons y ys ihs =>
          rcases ihs y with ⟨pre, hpre⟩
          refine ⟨x :: pre, ?_⟩
          have hle : (x :: y :: ys).getLast (by simp) = (y :: ys).getLast (by simp) := rfl
          rw [hle, List.cons_append, ← hpre]
      rcases hsplit_aux (pDR L R T hL hR) rest with ⟨pre, hpre⟩
      rw [hlast] at hpre
      have hadj_step : G.adj (.spine (D - k') (by omega) (by omega)) v_new := by
        have hup : JRTUp L R T v_new (.spine (D - k') (by omega) (by omega)) := by
          have := JRTUp.spine_step (L := L) (R := R) (T := T) (D - (k' + 1)) (by omega) (by omega)
          rwa [JRTVert.spine_eq_cast (show D - (k' + 1) + 1 = D - k' by omega)] at this
        exact Or.inr hup
      have hch' : AdjChain G (pDR L R T hL hR :: (rest ++ [v_new])) := by
        have heq : pDR L R T hL hR :: (rest ++ [v_new]) =
            pre ++ [.spine (D - k') (by omega) (by omega)] ++ [v_new] := by
          rw [← List.cons_append, hpre]
        rw [heq]; exact adjChain_append (hpre ▸ hch) trivial hadj_step
      have hpw_app : ∀ (xs : List (JRTVert L R T)) (x : JRTVert L R T),
          pathWeight C₃ (xs ++ [x]) = pathWeight C₃ xs + C₃ x * 2 ^ xs.length := by
        intro xs x; induction xs with
        | nil => simp [pathWeight]
        | cons a r ihr =>
          cases r with
          | nil => simp [pathWeight]; omega
          | cons b bs =>
            simp only [List.cons_append, pathWeight]
            change C₃ a + 2 * pathWeight C₃ ((b :: bs) ++ [x]) = C₃ a + 2 * pathWeight C₃ (b :: bs) + C₃ x * 2 ^ (a :: b :: bs).length
            have h2 : 2 * (C₃ x * 2 ^ (b :: bs).length) = C₃ x * 2 ^ (a :: b :: bs).length := by
              have hlen_eq : (a :: b :: bs).length = (b :: bs).length + 1 := rfl
              have hp : 2 ^ (a :: b :: bs).length = 2 * 2 ^ (b :: bs).length := pow2_split_add hlen_eq
              calc 2 * (C₃ x * 2 ^ (b :: bs).length) = (2 * C₃ x) * 2 ^ (b :: bs).length := (Nat.mul_assoc _ _ _).symm
                _ = (C₃ x * 2) * 2 ^ (b :: bs).length := by rw [Nat.mul_comm 2 (C₃ x)]
                _ = C₃ x * (2 * 2 ^ (b :: bs).length) := Nat.mul_assoc _ _ _
                _ = C₃ x * 2 ^ (a :: b :: bs).length := by rw [hp]
            rw [ihr, Nat.mul_add, h2, Nat.add_assoc]
      refine ⟨rest ++ [v_new], ?_, hch', by simp [hlen], ?_, ?_, ?_⟩
      · rw [← List.cons_append, List.nodup_append]
        refine ⟨hnd, by simp, fun x hx y hy heq => ?_⟩
        rw [List.mem_singleton] at hy; subst hy; subst heq; exact hnot hx
      · change ((pDR L R T hL hR :: rest) ++ [v_new]).getLast (by simp) = v_new
        rw [getLast_append_right (pDR L R T hL hR :: rest) [v_new] (by simp)]; rfl
      · intro v hv; rw [← List.cons_append, List.mem_append, List.mem_singleton] at hv
        rcases hv with hm | rfl
        · have := hbd v hm; omega
        · exact Nat.le_refl _
      · rw [← List.cons_append, hpw_app, hpw]
        simp only [List.length_cons, hlen, finList, total_append, total_map, total_cons, total_nil, Nat.add_zero, Fin.val_last, Fin.val_castSucc, v_new]
  rcases hbuild (D - c) (by omega) with ⟨rest, hnd, hch, hlen, hlast, _, hpw⟩
  refine ⟨rest, hnd, hch, hlen, ?_, ?_⟩
  · rw [hlast]; exact JRTVert.spine_eq_cast (by omega)
  · rw [hpw]; unfold allRSpineVerts; rw [total_map]
    have hperm : ∀ (n : Nat) (f : Nat → Nat),
        BipartiteBalance.total (finList n) (fun i => f i.val) =
        BipartiteBalance.total (finList n) (fun i => f (n - 1 - i.val)) := by
      intro n f
      let rev : Fin n → Fin n := fun i => ⟨n - 1 - i.val, by have := i.isLt; omega⟩
      have hbij : ∀ (l₁ l₂ : List (Fin n)), l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) →
          BipartiteBalance.total l₁ (fun i => f i.val) = BipartiteBalance.total l₂ (fun i => f i.val) := by
        intro l₁ l₂ h1 h2 hiff; induction l₁ generalizing l₂ with
        | nil => cases l₂ with | nil => rfl | cons b _ => exfalso; exact absurd ((hiff b).mpr (List.Mem.head _)) (by simp)
        | cons a t ih =>
          rw [List.nodup_cons] at h1
          rcases List.append_of_mem ((hiff a).mp (List.Mem.head t)) with ⟨p, q, rfl⟩
          have hpq_nd : (p ++ q).Nodup := by
            rw [List.nodup_append] at h2 ⊢; rw [List.nodup_cons] at h2
            exact ⟨h2.1, h2.2.1.2, fun x hx y hy => h2.2.2 x hx y (List.Mem.tail a hy)⟩
          have hiff' : ∀ x, x ∈ t ↔ x ∈ p ++ q := fun x => by
            constructor
            · intro hx
              have hx2 := (hiff x).mp (List.Mem.tail a hx)
              rw [List.mem_append, List.mem_cons] at hx2; rw [List.mem_append]
              rcases hx2 with h_l | rfl | h_r
              · exact Or.inl h_l
              · exact absurd hx h1.1
              · exact Or.inr h_r
            · intro hx
              have hxa : x ≠ a := by
                rw [List.nodup_append] at h2; rw [List.nodup_cons] at h2; rw [List.mem_append] at hx
                rintro rfl; rcases hx with h_l | h_r
                · exact h2.2.2 x h_l x (List.Mem.head q) rfl
                · exact h2.2.1.1 h_r
              have hx2 : x ∈ p ++ a :: q := by
                rw [List.mem_append] at hx ⊢
                rcases hx with h_l | h_r; exact Or.inl h_l; exact Or.inr (List.Mem.tail a h_r)
              rcases List.mem_cons.mp ((hiff x).mpr hx2) with rfl | hm
              · exact absurd rfl hxa
              · exact hm
          rw [total_cons, total_append, total_cons, ih (p ++ q) h1.2 hpq_nd hiff', total_append]; omega
      rw [← total_map (finList n) rev (fun i => f i.val)]
      apply hbij (finList n) ((finList n).map rev) (finList_nodup n)
        (nodup_map_inj (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp only [rev] at this; have := a.isLt; have := b.isLt; omega)) (finList_nodup n))
      intro x; constructor
      · intro _; exact List.mem_map.mpr ⟨rev x, mem_finList _, Fin.ext (by dsimp only [rev]; have := x.isLt; omega)⟩
      · intro _; exact mem_finList x
    let g : Nat → Nat := fun k =>
      if hk : k ≤ D - 2 then
        if c ≤ D - k then C₃ (.spine (D - k) (by omega) (by omega)) * 2 ^ k else 0
      else 0
    have hD_ge2 : 2 ≤ DParamR L R := by dsimp only [D] at hDge; omega
    have h1 : BipartiteBalance.total (finList (DParamR L R - 1)) (fun i =>
        if c ≤ (JRTVert.spine (L := L) (R := R) (T := T) (i.val + 2) (by omega) (by have := i.isLt; omega)).rank
        then C₃ (.spine (i.val + 2) (by omega) (by have := i.isLt; omega)) * 2 ^ (DParamR L R - (JRTVert.spine (L := L) (R := R) (T := T) (i.val + 2) (by omega) (by have := i.isLt; omega)).rank) else 0) =
        BipartiteBalance.total (finList (DParamR L R - 1)) (fun i => g (D - 2 - i.val)) := by
      apply total_congr; intro i _
      have hi : i.val < D - 1 := i.isLt
      have hk : D - 2 - i.val ≤ D - 2 := by omega
      have heq1 : D - (D - 2 - i.val) = i.val + 2 := by omega
      have heq2 : DParamR L R - (i.val + 2) = D - 2 - i.val := by dsimp only [D]; omega
      simp only [g, hk, ↓reduceDIte, heq1, heq2, JRTVert.rank]
    change BipartiteBalance.total (finList (DParamR L R - 1)) (fun i =>
        if c ≤ (JRTVert.spine (L := L) (R := R) (T := T) (i.val + 2) (by omega) (by have := i.isLt; omega)).rank
        then C₃ (.spine (i.val + 2) (by omega) (by have := i.isLt; omega)) * 2 ^ (DParamR L R - (JRTVert.spine (L := L) (R := R) (T := T) (i.val + 2) (by omega) (by have := i.isLt; omega)).rank) else 0) = _
    rw [h1]
    have hrev_eq : BipartiteBalance.total (finList (D - 1)) (fun i => g (D - 2 - i.val)) =
        BipartiteBalance.total (finList (D - 1)) (fun i => g i.val) := by
      have := hperm (D - 1) g
      simpa only [show D - 1 - 1 = D - 2 by omega] using this.symm
    rw [hrev_eq]
    have htrunc : ∀ (n k : Nat) (fn : Nat → Nat), (∀ i, n ≤ i → fn i = 0) →
        BipartiteBalance.total (finList (n + k)) (fun i => fn i.val) = BipartiteBalance.total (finList n) (fun i => fn i.val) := by
      intro n k fn hfn; induction k with
      | zero => rfl
      | succ r ih =>
        rw [total_finList_cast (by omega : n + (r + 1) = (n + r) + 1)]
        simp only [finList, total_append, total_map, total_cons, total_nil, Nat.add_zero, Fin.val_last, Fin.val_castSucc]
        rw [hfn (n + r) (by omega), Nat.add_zero, ih]
    rw [total_finList_cast (by omega : D - 1 = (D - c + 1) + (D - 1 - (D - c + 1)))]
    rw [htrunc _ _ g (fun i hi => by
      simp only [g]
      split
      · simp [show ¬(c ≤ D - i) by omega]
      · rfl)]
    apply total_congr; intro i _
    have hi1 : i.val ≤ D - 2 := by have := i.isLt; omega
    have hi2 : c ≤ D - i.val := by have := i.isLt; omega
    simp only [g, hi1, hi2, ↓reduceDIte, ↓reduceIte]

private theorem prop_many_origin_word_target {L R T : Nat} (hL : 4 ≤ L) (hR : 1 ≤ R)
    (C₃ : Board (JRTVert L R T)) (r : Nat) (h2r_lt : 2 * r < 2 ^ hParamR L R)
    (hcut_ge : ∀ (c : Nat), 1 ≤ c → c ≤ DParamR L R - 1 →
      FParamR L R ≤ BipartiteBalance.total (allRSpineVerts L R T)
        (fun v => C₃ v * (if v.rank ≤ c then 2 ^ v.rank else 2 ^ (DParamR L R - v.rank))) + r)
    (j : Nat) (hj7 : 7 ≤ j) (hjD : j ≤ DParamR L R - 1) (w : RWord L R)
    (hlen : w.letters.length ≤ max 1 (j / hParamR L R)) :
    Solves (JRTGraph L R T hL hR) C₃ (.word j hj7 hjD w hlen) := by
  let G := JRTGraph L R T hL hR
  let D := DParamR L R
  let h := hParamR L R
  let F := FParamR L R
  have hh256 : 256 ≤ h := hParamR_ge hL hR
  have hDge : 11 * h ≤ D := DParamR_ge hL hR
  have hFdef : F = 2 ^ D := rfl
  have hsp_sum_fwd : ∀ (c : Nat) (hc2 : 2 ≤ c) (hcD : c ≤ D),
      ∃ rest : List (JRTVert L R T),
        (p2R L R T hL hR :: rest).Nodup ∧ AdjChain G (p2R L R T hL hR :: rest) ∧
        rest.length = c - 2 ∧ (p2R L R T hL hR :: rest).getLast (by simp) = .spine c hc2 hcD ∧
        BipartiteBalance.total (allRSpineVerts L R T) (fun v => if v.rank ≤ c then C₃ v * 2 ^ v.rank else 0) =
          4 * pathWeight C₃ (p2R L R T hL hR :: rest) := rSpine_sum_fwd hL hR C₃
  have hsp_sum_rev : ∀ (c : Nat) (hc2 : 2 ≤ c) (hcD : c ≤ D),
      ∃ rest : List (JRTVert L R T),
        (pDR L R T hL hR :: rest).Nodup ∧ AdjChain G (pDR L R T hL hR :: rest) ∧
        rest.length = D - c ∧ (pDR L R T hL hR :: rest).getLast (by simp) = .spine c hc2 hcD ∧
        BipartiteBalance.total (allRSpineVerts L R T) (fun v => if c ≤ v.rank then C₃ v * 2 ^ (D - v.rank) else 0) =
          pathWeight C₃ (pDR L R T hL hR :: rest) := rSpine_sum_rev hL hR C₃
  have hcut_ge : ∀ (c : Nat), 1 ≤ c → c ≤ D - 1 →
      F ≤ BipartiteBalance.total (allRSpineVerts L R T)
        (fun v => C₃ v * (if v.rank ≤ c then 2 ^ v.rank else 2 ^ (D - v.rank))) + r := hcut_ge
  have h2r_lt : 2 * r < 2 ^ h := h2r_lt
  by_cases hj8 : j = 8
  · subst hj8
    have hcut := hcut_ge 6 (by omega) (by omega)
    rcases hsp_sum_fwd 6 (by omega) (by omega) with ⟨rL, hndL, hchL, hlenL, hlastL, hsumL⟩
    rcases hsp_sum_rev 6 (by omega) (by omega) with ⟨rR, hndR, hchR, hlenR, hlastR, hsumR⟩
    have hsplit_cut : BipartiteBalance.total (allRSpineVerts L R T) (fun v => C₃ v * (if v.rank ≤ 6 then 2 ^ v.rank else 2 ^ (D - v.rank))) ≤
        4 * pathWeight C₃ (p2R L R T hL hR :: rL) + pathWeight C₃ (pDR L R T hL hR :: rR) := by
      rw [← hsumL, ← hsumR, ← total_add_fn]
      apply total_le_total; intro v _
      by_cases hvc : v.rank ≤ 6 <;> simp only [hvc, ↓reduceIte]
      · omega
      · have hge : 6 ≤ v.rank := by omega
        simp only [hge, ↓reduceIte]; omega
    have hreach_p6 : ∃ C₄, Reach G C₃ C₄ ∧ 4 ≤ C₄ (.spine 6 (by omega) (by omega)) := by
      by_cases hLwin : 2 ^ 8 ≤ 4 * pathWeight C₃ (p2R L R T hL hR :: rL)
      · rcases path_push rL (p2R L R T hL hR) C₃ hndL hchL with ⟨C₄, hr4, _, hdel⟩
        rw [hlastL, hlenL] at hdel
        have hdiv : 4 ≤ pathWeight C₃ (p2R L R T hL hR :: rL) / 2 ^ (6 - 2) := by
          rw [Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 4)]; omega
        exact ⟨C₄, hr4, Nat.le_trans hdiv hdel⟩
      · rcases path_push rR (pDR L R T hL hR) C₃ hndR hchR with ⟨C₄, hr4, _, hdel⟩
        rw [hlastR, hlenR] at hdel
        have hRwin : 4 * 2 ^ (D - 6) ≤ pathWeight C₃ (pDR L R T hL hR :: rR) := by
          have h4p : 4 * 2 ^ (D - 6) = 2 ^ (D - 4) :=
            (pow2_split_add (by omega : D - 4 = (D - 6) + 2)).symm
          have hF16 : F = 16 * 2 ^ (D - 4) := by
            rw [hFdef]; exact pow2_split_add (by omega : D = (D - 4) + 4)
          have h28 : 2 ^ 8 ≤ 2 ^ (D - 4) := Nat.pow_le_pow_right (by omega) (by omega)
          have hr_lt : r < 2 ^ (D - 4) := by
            have : 2 ^ h ≤ 2 ^ (D - 4) := Nat.pow_le_pow_right (by omega) (by omega); omega
          omega
        have hdiv : 4 ≤ pathWeight C₃ (pDR L R T hL hR :: rR) / 2 ^ (D - 6) := by
          rw [Nat.le_div_iff_mul_le (two_pow_pos _)]; exact hRwin
        exact ⟨C₄, hr4, Nat.le_trans hdiv hdel⟩
    rcases hreach_p6 with ⟨C₄, hr4, hp6⟩
    have hlen7 : w.letters.length ≤ max 1 (7 / hParamR L R) := by
      have h80 : 8 / hParamR L R = 0 := Nat.div_eq_of_lt (by omega)
      have h70 : 7 / hParamR L R = 0 := Nat.div_eq_of_lt (by omega)
      rw [h80] at hlen; rw [h70]; exact hlen
    let v7 : JRTVert L R T := .word 7 (by omega) (by omega) w hlen7
    let C₅ := afterBatch C₄ (.spine 6 (by omega) (by omega)) v7 2
    have hr5 : Reach G C₄ C₅ := reach_batchMove (Or.inl (JRTUp.spine_to_word 7 (by omega) (by omega) (by omega) w hlen7)) 2 (by omega)
    have hv7_ne_p6 : v7 ≠ .spine 6 (by omega) (by omega) := fun h => by
      have hr := congrArg JRTVert.rank h; dsimp [v7, JRTVert.rank] at hr; omega
    have hC5v7 : 2 ≤ C₅ v7 := by simp [C₅, afterBatch, hv7_ne_p6]
    let C₆ := afterBatch C₅ v7 (.word 8 hj7 hjD w hlen) 1
    have hr6 : Reach G C₅ C₆ := reach_batchMove (Or.inl (JRTUp.word_repeat 7 (by omega) (by omega) w hlen7 hlen)) 1 (by omega)
    have hv8_ne_v7 : JRTVert.word (T := T) 8 hj7 hjD w hlen ≠ v7 := fun h => by
      have hr := congrArg JRTVert.rank h; dsimp [v7, JRTVert.rank] at hr; omega
    exact ⟨C₆, (hr4.trans hr5).trans hr6, by simp [C₆, afterBatch, hv8_ne_v7]⟩
  · by_cases hjTop : j = D - 1
    · have hcut := hcut_ge (D - 2) (by omega) (by omega)
      rcases hsp_sum_fwd (D - 2) (by omega) (by omega) with ⟨rL, hndL, hchL, hlenL, hlastL, hsumL⟩
      rcases hsp_sum_rev (D - 1) (by omega) (by omega) with ⟨rR, hndR, hchR, hlenR, hlastR, hsumR⟩
      have hsplit_cut : BipartiteBalance.total (allRSpineVerts L R T) (fun v => C₃ v * (if v.rank ≤ D - 2 then 2 ^ v.rank else 2 ^ (D - v.rank))) ≤
          4 * pathWeight C₃ (p2R L R T hL hR :: rL) + pathWeight C₃ (pDR L R T hL hR :: rR) := by
        rw [← hsumL, ← hsumR, ← total_add_fn]
        apply total_le_total; intro v _
        by_cases hvc : v.rank ≤ D - 2 <;> simp only [hvc, ↓reduceIte]
        · omega
        · have hge : D - 1 ≤ v.rank := by omega
          simp only [hge, ↓reduceIte]; omega
      by_cases hLwin : 2 ^ (D - 1) ≤ 4 * pathWeight C₃ (p2R L R T hL hR :: rL)
      · rcases path_push rL (p2R L R T hL hR) C₃ hndL hchL with ⟨C₄, hr4, _, hdel⟩
        rw [hlastL, hlenL] at hdel
        have h2eq : 2 ^ (D - 1) = 4 * (2 * 2 ^ (D - 2 - 2)) := by
          have hp : 2 ^ (D - 1) = 8 * 2 ^ (D - 2 - 2) := pow2_split_add (by omega : D - 1 = (D - 2 - 2) + 3)
          omega
        have hge2 : 2 ≤ C₄ (.spine (D - 2) (by omega) (by omega)) := by
          have hdiv : 2 ≤ pathWeight C₃ (p2R L R T hL hR :: rL) / 2 ^ (D - 2 - 2) := by
            rw [Nat.le_div_iff_mul_le (two_pow_pos _)]; omega
          exact Nat.le_trans hdiv hdel
        have hadj : G.adj (.spine (D - 2) (by omega) (by omega)) (.word j hj7 hjD w hlen) := by
          have h1 := JRTUp.spine_to_word (T := T) j hj7 hjD hj8 w hlen
          have heq : JRTVert.spine (L := L) (R := R) (T := T) (j - 1) (by omega) (by omega) =
              JRTVert.spine (D - 2) (by omega) (by omega) := JRTVert.spine_eq_cast (by omega)
          rw [heq] at h1
          exact Or.inl h1
        let C₅ := afterBatch C₄ (.spine (D - 2) (by omega) (by omega)) (.word j hj7 hjD w hlen) 1
        have hr5 : Reach G C₄ C₅ := reach_batchMove hadj 1 (by omega)
        exact ⟨C₅, hr4.trans hr5, by simp [C₅, afterBatch, show JRTVert.word j hj7 hjD w hlen ≠ .spine (D - 2) (by omega) (by omega) from fun h => by cases h]⟩
      · have hRge : 8 ≤ pathWeight C₃ (pDR L R T hL hR :: rR) := by
          have hF2 : F = 2 ^ (D - 1) + 2 ^ (D - 1) := by
            have hp : F = 2 * 2 ^ (D - 1) := by rw [hFdef]; exact pow2_split_add (by omega : D = (D - 1) + 1)
            omega
          have hF4 : 2 ^ (D - 1) = 2 ^ (D - 2) + 2 ^ (D - 2) := by
            have hp : 2 ^ (D - 1) = 2 * 2 ^ (D - 2) := pow2_split_add (by omega : D - 1 = (D - 2) + 1)
            omega
          have hr_lt : r < 2 ^ (D - 2) := by
            have : 2 ^ h ≤ 2 ^ (D - 2) := Nat.pow_le_pow_right (by omega) (by omega); omega
          have h8 : 8 ≤ 2 ^ (D - 2) := Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
          omega
        by_cases hpD2 : 2 ≤ C₃ (pDR L R T hL hR)
        · have hadj : G.adj (pDR L R T hL hR) (.word j hj7 hjD w hlen) := by
            have hup := JRTUp.word_to_top (T := T) (by omega) (by omega) (Nat.le_refl _) w (by rw [← hjTop]; exact hlen)
            have heq := JRTVert.word_eq_cast (T := T) (hj7₁ := by omega) (hjD₁ := Nat.le_refl _)
              (hlen₁ := by rw [← hjTop]; exact hlen) (hj7₂ := hj7) (hjD₂ := hjD) (hlen₂ := hlen) hjTop.symm rfl
            rw [heq] at hup; exact Or.inr hup
          let C₄ := afterBatch C₃ (pDR L R T hL hR) (.word j hj7 hjD w hlen) 1
          have hr4 : Reach G C₃ C₄ := reach_batchMove hadj 1 (by omega)
          exact ⟨C₄, hr4, by simp [C₄, afterBatch, show JRTVert.word j hj7 hjD w hlen ≠ pDR L R T hL hR from fun h => by cases h]⟩
        · have hC3_D1 : 4 ≤ C₃ (.spine (D - 1) (by omega) (by omega)) := by
            have hrR_len : rR.length = 1 := by omega
            cases hrR_eq : rR with
            | nil => rw [hrR_eq] at hrR_len; simp at hrR_len
            | cons u us =>
              cases us with
              | cons _ _ => rw [hrR_eq] at hrR_len; simp at hrR_len
              | nil =>
                have hu : u = .spine (D - 1) (by omega) (by omega) := by simpa [hrR_eq] using hlastR
                subst hu; rw [hrR_eq] at hRge; simp only [pathWeight] at hRge; omega
          let C₄ := afterBatch C₃ (.spine (D - 1) (by omega) (by omega)) (.spine (D - 2) (by omega) (by omega)) 2
          have hadj1 : G.adj (.spine (D - 1) (by omega) (by omega)) (.spine (D - 2) (by omega) (by omega)) := by
            have hup := JRTUp.spine_step (L := L) (R := R) (T := T) (D - 2) (by omega) (by omega)
            have heq : JRTVert.spine (L := L) (R := R) (T := T) (D - 2 + 1) (by omega) (by omega) =
                JRTVert.spine (D - 1) (by omega) (by omega) := JRTVert.spine_eq_cast (by omega)
            rw [heq] at hup
            exact Or.inr hup
          have hr4 : Reach G C₃ C₄ := reach_batchMove hadj1 2 (by omega)
          have hne_D2_D1 : JRTVert.spine (L := L) (R := R) (T := T) (D - 2) (by omega) (by omega) ≠
              JRTVert.spine (D - 1) (by omega) (by omega) := fun h => by
            have := congrArg JRTVert.rank h; dsimp [JRTVert.rank] at this; omega
          have hC4_D2 : 2 ≤ C₄ (.spine (D - 2) (by omega) (by omega)) := by
            simp [C₄, afterBatch, hne_D2_D1]
          have hadj2 : G.adj (.spine (D - 2) (by omega) (by omega)) (.word j hj7 hjD w hlen) := by
            have h1 := JRTUp.spine_to_word (T := T) j hj7 hjD hj8 w hlen
            have heq : JRTVert.spine (L := L) (R := R) (T := T) (j - 1) (by omega) (by omega) =
                JRTVert.spine (D - 2) (by omega) (by omega) := JRTVert.spine_eq_cast (by omega)
            rw [heq] at h1
            exact Or.inl h1
          let C₅ := afterBatch C₄ (.spine (D - 2) (by omega) (by omega)) (.word j hj7 hjD w hlen) 1
          have hr5 : Reach G C₄ C₅ := reach_batchMove hadj2 1 (by omega)
          exact ⟨C₅, hr4.trans hr5, by simp [C₅, afterBatch, show JRTVert.word j hj7 hjD w hlen ≠ .spine (D - 2) (by omega) (by omega) from fun h => by cases h]⟩
    · have hcut := hcut_ge (j - 1) (by omega) (by omega)
      rcases hsp_sum_fwd (j - 1) (by omega) (by omega) with ⟨rL, hndL, hchL, hlenL, hlastL, hsumL⟩
      rcases hsp_sum_rev (j - 1) (by omega) (by omega) with ⟨rR, hndR, hchR, hlenR, hlastR, hsumR⟩
      have hsplit_cut : BipartiteBalance.total (allRSpineVerts L R T) (fun v => C₃ v * (if v.rank ≤ j - 1 then 2 ^ v.rank else 2 ^ (D - v.rank))) ≤
          4 * pathWeight C₃ (p2R L R T hL hR :: rL) + pathWeight C₃ (pDR L R T hL hR :: rR) := by
        rw [← hsumL, ← hsumR, ← total_add_fn]
        apply total_le_total; intro v _
        by_cases hvc : v.rank ≤ j - 1 <;> simp only [hvc, ↓reduceIte]
        · omega
        · have hge : j - 1 ≤ v.rank := by omega
          simp only [hge, ↓reduceIte]; omega
      have hreach_pj : ∃ C₄, Reach G C₃ C₄ ∧ 2 ≤ C₄ (.spine (j - 1) (by omega) (by omega)) := by
        by_cases hLwin : 2 ^ j ≤ 4 * pathWeight C₃ (p2R L R T hL hR :: rL)
        · rcases path_push rL (p2R L R T hL hR) C₃ hndL hchL with ⟨C₄, hr4, _, hdel⟩
          rw [hlastL, hlenL] at hdel
          have h2j : 2 ^ j = 4 * (2 * 2 ^ (j - 1 - 2)) := by
            have hp : 2 ^ j = 8 * 2 ^ (j - 1 - 2) := pow2_split_add (by omega : j = (j - 1 - 2) + 3)
            omega
          have hdiv : 2 ≤ pathWeight C₃ (p2R L R T hL hR :: rL) / 2 ^ (j - 1 - 2) := by
            rw [Nat.le_div_iff_mul_le (two_pow_pos _)]; omega
          exact ⟨C₄, hr4, Nat.le_trans hdiv hdel⟩
        · rcases path_push rR (pDR L R T hL hR) C₃ hndR hchR with ⟨C₄, hr4, _, hdel⟩
          rw [hlastR, hlenR] at hdel
          have hRwin : 2 * 2 ^ (D - (j - 1)) ≤ pathWeight C₃ (pDR L R T hL hR :: rR) := by
            have h2r' : 2 * 2 ^ (D - (j - 1)) = 2 ^ (D - j + 2) :=
              (pow2_split_add (by omega : D - j + 2 = (D - (j - 1)) + 1)).symm
            have h1 : 2 ^ j ≤ 2 ^ (D - 2) := Nat.pow_le_pow_right (by omega) (by omega)
            have h2 : 2 ^ (D - j + 2) ≤ 2 ^ (D - 5) := Nat.pow_le_pow_right (by omega) (by omega)
            have h3 : 2 ^ (D - 5) ≤ 2 ^ (D - 2) := Nat.pow_le_pow_right (by omega) (by omega)
            have h4 : r < 2 ^ (D - 2) := by
              have : 2 ^ h ≤ 2 ^ (D - 2) := Nat.pow_le_pow_right (by omega) (by omega); omega
            have hF4 : F = 4 * 2 ^ (D - 2) := by
              rw [hFdef]; exact pow2_split_add (by omega : D = (D - 2) + 2)
            omega
          have hdiv : 2 ≤ pathWeight C₃ (pDR L R T hL hR :: rR) / 2 ^ (D - (j - 1)) := by
            rw [Nat.le_div_iff_mul_le (two_pow_pos _)]; exact hRwin
          exact ⟨C₄, hr4, Nat.le_trans hdiv hdel⟩
      rcases hreach_pj with ⟨C₄, hr4, hge2⟩
      let C₅ := afterBatch C₄ (.spine (j - 1) (by omega) (by omega)) (.word j hj7 hjD w hlen) 1
      have hr5 : Reach G C₄ C₅ := reach_batchMove (Or.inl (JRTUp.spine_to_word j hj7 hjD hj8 w hlen)) 1 (by omega)
      exact ⟨C₅, hr4.trans hr5, by simp [C₅, afterBatch, show JRTVert.word j hj7 hjD w hlen ≠ .spine (j - 1) (by omega) (by omega) from fun h => by cases h]⟩

/-- **Proposition `prop:many-origin-factor`** (Appendix A of `main.tex`):
    For all `L ≥ 4` (in particular `L ≥ 2^21`) and `R, T ≥ 1`,
      `π(J(R, T)) ≤ 2^D + 4T`. -/
theorem prop_many_origin_factor {L R T : Nat} (hL : 4 ≤ L) (hR : 1 ≤ R) (hT : 1 ≤ T) :
    HasUpperPrice (JRTGraph L R T hL hR) (FParamR L R + 4 * T) := by
  let G := JRTGraph L R T hL hR
  let D := DParamR L R
  let h := hParamR L R
  let m := mParamR L R
  let F := FParamR L R
  have hm8 : 8 ≤ m := mParamR_ge_eight hL hR
  have hh256 : 256 ≤ h := hParamR_ge hL hR
  have hDge : 11 * h ≤ D := DParamR_ge hL hR
  have hFdef : F = 2 ^ D := rfl
  intro C t hmass
  -- If `C t ≥ 1`, solved immediately!
  by_cases hCt : 1 ≤ C t
  · exact ⟨C, Reach.refl C, hCt⟩
  -- Step 1: Project rank 0 (`x_i → u_i`) then rank 1 (`u_i → p_2`), winning early if `t = u_i` gets a pebble!
  have hproj_x : ∀ (xs : List (Fin T)) (B : Board (JRTVert L R T)), xs.Nodup →
      ∃ B₁, Reach G B B₁ ∧
        (∀ i ∈ xs, B₁ (.x i) = B (.x i) % 2 ∧ B₁ (.u i) = B (.u i) + B (.x i) / 2) ∧
        (∀ i, i ∉ xs → B₁ (.x i) = B (.x i) ∧ B₁ (.u i) = B (.u i)) ∧
        (∀ v, (∀ i, v ≠ .x i ∧ v ≠ .u i) → B₁ v = B v) := by
    intro xs; induction xs with
    | nil => intro B _; exact ⟨B, Reach.refl B, (fun _ h => by cases h), (fun _ _ => ⟨rfl, rfl⟩), (fun _ _ => rfl)⟩
    | cons a rest ih =>
      intro B hnd; rw [List.nodup_cons] at hnd
      rcases ih B hnd.2 with ⟨B₁, hr1, hin1, hout1, hoth1⟩
      have hBa := hout1 a hnd.1
      have hadj : G.adj (.x a) (.u a) := Or.inl (JRTUp.x_to_u a a (Nat.le_refl _))
      let B₂ := afterBatch B₁ (.x a) (.u a) (B₁ (.x a) / 2)
      have hr2 : Reach G B₁ B₂ := reach_batchMove hadj (B₁ (.x a) / 2) (by omega)
      refine ⟨B₂, hr1.trans hr2, ?_, ?_, ?_⟩
      · intro i hi; rcases List.mem_cons.mp hi with rfl | hir
        · have hux : JRTVert.u (L := L) (R := R) i ≠ JRTVert.x i := fun h => by cases h
          simp only [B₂, afterBatch, hux, ↓reduceIte]
          rw [hBa.1, hBa.2]
          constructor <;> omega
        · have hia : i ≠ a := fun h => hnd.1 (h ▸ hir)
          have h1 := hin1 i hir
          have hxx : JRTVert.x (L := L) (R := R) i ≠ JRTVert.x a := fun h => by cases h; exact hia rfl
          have hxu : JRTVert.x (L := L) (R := R) i ≠ JRTVert.u a := fun h => by cases h
          have hux : JRTVert.u (L := L) (R := R) i ≠ JRTVert.x a := fun h => by cases h
          have huu : JRTVert.u (L := L) (R := R) i ≠ JRTVert.u a := fun h => by cases h; exact hia rfl
          simp only [B₂, afterBatch, hxx, hxu, hux, huu, ↓reduceIte]
          exact h1
      · intro i hni
        have hia : i ≠ a := fun h => hni (h ▸ List.Mem.head rest)
        have hnr : i ∉ rest := fun h => hni (List.Mem.tail a h)
        have h1 := hout1 i hnr
        have hxx : JRTVert.x (L := L) (R := R) i ≠ JRTVert.x a := fun h => by cases h; exact hia rfl
        have hxu : JRTVert.x (L := L) (R := R) i ≠ JRTVert.u a := fun h => by cases h
        have hux : JRTVert.u (L := L) (R := R) i ≠ JRTVert.x a := fun h => by cases h
        have huu : JRTVert.u (L := L) (R := R) i ≠ JRTVert.u a := fun h => by cases h; exact hia rfl
        simp only [B₂, afterBatch, hxx, hxu, hux, huu, ↓reduceIte]
        exact h1
      · intro v hv
        simp only [B₂, afterBatch, (hv a).1, (hv a).2, ↓reduceIte]
        exact hoth1 v hv
  rcases hproj_x (finList T) C (finList_nodup T) with ⟨C₁, hrC1, hin1, _, hoth1⟩
  by_cases hC1t : 1 ≤ C₁ t
  · exact ⟨C₁, hrC1, hC1t⟩
  have hproj_u : ∀ (us : List (Fin T)) (B : Board (JRTVert L R T)), us.Nodup →
      ∃ B₂, Reach G B B₂ ∧
        B₂ (p2R L R T hL hR) = B (p2R L R T hL hR) + BipartiteBalance.total us (fun i => B (.u i) / 2) ∧
        (∀ v, v ≠ p2R L R T hL hR → (∀ i ∈ us, v ≠ .u i) → B₂ v = B v) := by
    intro us; induction us with
    | nil => intro B _; exact ⟨B, Reach.refl B, by simp, fun _ _ _ => rfl⟩
    | cons a rest ih =>
      intro B hnd; rw [List.nodup_cons] at hnd
      rcases ih B hnd.2 with ⟨B₁, hr1, hp2_1, hoth1⟩
      have hBa : B₁ (.u a) = B (.u a) := hoth1 (.u a) (by intro h; cases h) (fun i hi h => hnd.1 (by cases h; exact hi))
      have hadj : G.adj (.u a) (p2R L R T hL hR) := Or.inl (JRTUp.u_to_p2 a _)
      let B₂ := afterBatch B₁ (.u a) (p2R L R T hL hR) (B₁ (.u a) / 2)
      have hr2 : Reach G B₁ B₂ := reach_batchMove hadj (B₁ (.u a) / 2) (by omega)
      refine ⟨B₂, hr1.trans hr2, ?_, ?_⟩
      · have hne : p2R L R T hL hR ≠ .u a := fun h => by cases h
        simp only [B₂, afterBatch, hne, ↓reduceIte, hp2_1, hBa, total_cons]; omega
      · intro v hvp2 hvus
        have hva : v ≠ .u a := hvus a (List.Mem.head rest)
        simp only [B₂, afterBatch, hva, hvp2, ↓reduceIte]
        exact hoth1 v hvp2 (fun i hi => hvus i (List.Mem.tail a hi))
  rcases hproj_u (finList T) C₁ (finList_nodup T) with ⟨C₂_raw, hrC2, hC2_p2, hC2_oth⟩
  -- Define clean board `C₂` zeroing out ranks 0 and 1 (`boardLe C₂ C₂_raw`)!
  let qTot := BipartiteBalance.total (finList T) (fun i => C₁ (.u i) / 2)
  let C₂ : Board (JRTVert L R T) := fun v =>
    match v with
    | .x _ => 0
    | .u _ => 0
    | _ => C₂_raw v
  have hC2_le : boardLe C₂ C₂_raw := fun v => by cases v <;> simp [C₂]
  have hC2_p2_eq : C₂ (p2R L R T hL hR) = C (p2R L R T hL hR) + qTot := by
    have h1 : C₁ (p2R L R T hL hR) = C (p2R L R T hL hR) := hoth1 _ (fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)
    change C₂_raw (p2R L R T hL hR) = C (p2R L R T hL hR) + qTot
    rw [hC2_p2, h1]
  have hC2_gt2 : ∀ v, v ≠ p2R L R T hL hR → (∀ i, v ≠ .x i ∧ v ≠ .u i) → C₂ v = C v := fun v hvp2 hnot => by
    have h1 : C₂ v = C₂_raw v := by cases v with
      | x i => exact absurd rfl (hnot i).1
      | u i => exact absurd rfl (hnot i).2
      | spine _ _ _ => rfl
      | word _ _ _ _ _ => rfl
    rw [h1, hC2_oth v hvp2 (fun i _ => (hnot i).2), hoth1 v hnot]
  -- Bookkeeping bound: `4 * qTot + 3 * T ≥ total x C + total u C`!
  have hbk_xu : BipartiteBalance.total (allXVerts L R T) C + BipartiteBalance.total (allUVerts L R T) C ≤ 4 * qTot + 3 * T := by
    unfold allXVerts allUVerts qTot
    rw [total_map, total_map, ← total_add_fn]
    have h1 : ∀ i ∈ finList T, C (.x i) + C (.u i) ≤ 4 * (C₁ (.u i) / 2) + 3 * 1 := by
      intro i hi; have := (hin1 i hi).2; omega
    have h2 : BipartiteBalance.total (finList T) (fun i => C (.x i) + C (.u i)) ≤
        BipartiteBalance.total (finList T) (fun i => 4 * (C₁ (.u i) / 2) + 3 * 1) :=
      total_le_total (finList T) _ _ h1
    have h3 : BipartiteBalance.total (finList T) (fun i => 4 * (C₁ (.u i) / 2) + 3 * 1) =
        4 * BipartiteBalance.total (finList T) (fun i => C₁ (.u i) / 2) + 3 * T := by
      rw [total_add_fn, total_scale_left, total_scale_left, total_const_one, finList_length]
    omega
  -- Define bookkeeping mass `M_bk = C p_2 + 4 * qTot + total (spine ≥ 3) C + total (word) C`!
  -- Wait: `mass G C = total x C + total u C + total spine C + total word C`!
  have hmass_split : ∀ B : Board (JRTVert L R T),
      mass G B = BipartiteBalance.total (allXVerts L R T) B + BipartiteBalance.total (allUVerts L R T) B +
        BipartiteBalance.total (allRSpineVerts L R T) B + BipartiteBalance.total (allRWordVerts L R T) B := by
    intro B; unfold mass; change BipartiteBalance.total (allJRTVerts L R T) B = _
    unfold allJRTVerts; rw [total_append, total_append, total_append]
  have hC2_word : BipartiteBalance.total (allRWordVerts L R T) C₂ = BipartiteBalance.total (allRWordVerts L R T) C := by
    apply total_congr; intro v hv
    unfold allRWordVerts at hv; rw [List.mem_flatMap] at hv
    rcases hv with ⟨j, _, hm⟩; split at hm
    · rw [mem_rwordsAtRank_iff] at hm; rcases hm with ⟨w, hlen, _, hv_eq⟩
      subst hv_eq
      exact hC2_gt2 (.word j.val ‹_› (by have := j.isLt; omega) w hlen)
        (fun h => by dsimp only [p2R] at h; cases h)
        (fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)
    · cases hm
  have hC2_spine_bk : F ≤ BipartiteBalance.total (allRSpineVerts L R T) C₂ + 3 * qTot + BipartiteBalance.total (allRWordVerts L R T) C₂ := by
    have hsp_diff : BipartiteBalance.total (allRSpineVerts L R T) C₂ = BipartiteBalance.total (allRSpineVerts L R T) C + qTot := by
      have h1 : BipartiteBalance.total (allRSpineVerts L R T) C₂ =
          BipartiteBalance.total (allRSpineVerts L R T) (fun v => C v + if v = p2R L R T hL hR then qTot else 0) := by
        apply total_congr; intro v hv
        by_cases hvp : v = p2R L R T hL hR
        · subst hvp; simp [hC2_p2_eq]
        · have hnot : ∀ i, v ≠ .x i ∧ v ≠ .u i := by
            unfold allRSpineVerts at hv; rw [List.mem_map] at hv; rcases hv with ⟨_, _, rfl⟩
            exact fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩
          simp [hvp, hC2_gt2 v hvp hnot]
      have hp2_in : p2R L R T hL hR ∈ allRSpineVerts L R T := by
        unfold allRSpineVerts; rw [List.mem_map]
        exact ⟨⟨0, by omega⟩, mem_finList _, JRTVert.spine_eq_cast rfl⟩
      rw [h1, total_add_fn, total_ite_eq (allRSpineVerts_nodup L R T) hp2_in]
    have hms := hmass_split C; dsimp only [F, G] at *; rw [hC2_word, hsp_diff]; omega
  -- Hence it suffices to solve `t` from `C₂` (then `solves_mono hC2_le` + `hrC1.trans hrC2` solves `C`)!
  suffices hsol2 : Solves G C₂ t by
    rcases solves_mono hC2_le hsol2 with ⟨D', hr', hD't⟩
    exact ⟨D', (hrC1.trans hrC2).trans hr', hD't⟩
  -- Step 2: Word reduction on `C₂` onto `allRSpineVerts` (leaving `≤ 3` per word vertex, `p_2` and `p_D` untouched)!
  have hall_rword : ∀ v ∈ allRWordVerts L R T,
      ∃ (j : Nat) (hj7 : 7 ≤ j) (hjD : j ≤ D - 1) (w : RWord L R)
        (hlen : w.letters.length ≤ max 1 (j / h)), v = .word j hj7 hjD w hlen := by
    intro v hv; unfold allRWordVerts at hv; rw [List.mem_flatMap] at hv
    rcases hv with ⟨j, _, hm⟩; split at hm
    · rw [mem_rwordsAtRank_iff] at hm; rcases hm with ⟨w, hlen, _, rfl⟩
      exact ⟨j.val, ‹_›, by have := j.isLt; omega, w, hlen, rfl⟩
    · cases hm
  have hred_list : ∀ (ws : List (JRTVert L R T)) (_hnd : ws.Nodup)
      (hws : ∀ v ∈ ws, ∃ j hj7 hjD w hlen, v = .word j hj7 hjD w hlen),
      ∃ C₃, Reach G C₂ C₃ ∧
        (∀ v ∈ ws, C₃ v < rRedGroup v) ∧
        (∀ v, (∃ j hj7 hjD w hlen, v = .word j hj7 hjD w hlen) → v ∉ ws → C₃ v = C₂ v) ∧
        C₃ (p2R L R T hL hR) = C₂ (p2R L R T hL hR) ∧
        C₃ (pDR L R T hL hR) = C₂ (pDR L R T hL hR) ∧
        (∀ (a : Nat) (wt : JRTVert L R T → Nat),
          (∀ v (hv : v ∈ ws), a * rRedGroup v ≤ wt (.spine (rRedSpineIdx v) (by
              rcases hws v hv with ⟨j, hj7, _, _, _, rfl⟩
              dsimp only [rRedSpineIdx]; split <;> omega) (by
              rcases hws v hv with ⟨j, _, hjD, _, _, rfl⟩
              dsimp only [rRedSpineIdx]; split <;> omega))) →
          BipartiteBalance.total (allRSpineVerts L R T) (fun s => C₂ s * wt s) + a * BipartiteBalance.total ws C₂ ≤
          BipartiteBalance.total (allRSpineVerts L R T) (fun s => C₃ s * wt s) + a * BipartiteBalance.total ws C₃) := by
    intro ws; induction ws with
    | nil =>
      intro _ _
      exact ⟨C₂, Reach.refl C₂, (fun _ h => by cases h), (fun _ _ _ => rfl), rfl, rfl, (fun _ _ _ => Nat.le_refl _)⟩
    | cons v rest ih =>
      intro hnd hws; rw [List.nodup_cons] at hnd
      rcases hws v (List.Mem.head rest) with ⟨j, hj7, hjD, w, hlen, rfl⟩
      rcases ih hnd.2 (fun x hx => hws x (List.Mem.tail _ hx)) with ⟨C', hr', hres', hkeep', hp2', hpD', hinv'⟩
      let v0 : JRTVert L R T := .word j hj7 hjD w hlen
      let g := rRedGroup v0
      let k := rRedSpineIdx v0
      let s : JRTVert L R T := .spine k (by dsimp only [k, rRedSpineIdx, v0]; split <;> omega)
        (by dsimp only [k, rRedSpineIdx, v0]; split <;> omega)
      let C'' : Board (JRTVert L R T) := fun x =>
        if x = v0 then C' v0 % g else if x = s then C' s + C' v0 / g else C' x
      have hr'' : Reach G C' C'' := reach_reduce_one_rword hL hR C' j hj7 hjD w hlen
      have hC'v : C' v0 = C₂ v0 := hkeep' v0 ⟨j, hj7, hjD, w, hlen, rfl⟩ hnd.1
      have hs_in : s ∈ allRSpineVerts L R T := by
        unfold allRSpineVerts; rw [List.mem_map]
        have hk2 : 2 ≤ k := by dsimp only [k, rRedSpineIdx, v0]; split <;> omega
        have hkD : k ≤ D := by dsimp only [k, rRedSpineIdx, v0]; split <;> omega
        have hk2' : k - 2 < DParamR L R - 1 := by omega
        exact ⟨⟨k - 2, hk2'⟩, mem_finList _, JRTVert.spine_eq_cast (by dsimp only; omega)⟩
      have hne_s_p2 : p2R L R T hL hR ≠ s := by
        intro h; have hr := congrArg JRTVert.rank h
        dsimp only [p2R, s, k, rRedSpineIdx, v0, JRTVert.rank] at hr; split at hr <;> omega
      have hne_s_pD : pDR L R T hL hR ≠ s := by
        intro h; have hr := congrArg JRTVert.rank h
        dsimp only [pDR, s, k, rRedSpineIdx, v0, JRTVert.rank] at hr; split at hr <;> omega
      have hg_pos : 0 < g := by dsimp only [g, rRedGroup, v0]; split <;> omega
      refine ⟨C'', hr'.trans hr'', ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hxr
        · simp only [C'', v0, ↓reduceIte]; exact Nat.mod_lt _ hg_pos
        · have hxv : x ≠ v0 := fun h => hnd.1 (by dsimp only [v0] at h; rw [← h]; exact hxr)
          have hxs : x ≠ s := by
            rcases hws x (List.Mem.tail _ hxr) with ⟨_, _, _, _, _, hx_eq⟩
            intro h; rw [hx_eq] at h; dsimp only [s] at h; cases h
          simp only [C'', hxv, hxs, ↓reduceIte]; exact hres' x hxr
      · intro x hxw hnx
        have hxv : x ≠ v0 := fun h => hnx (by dsimp only [v0] at h; rw [h]; exact List.Mem.head _)
        have hxs : x ≠ s := by
          rcases hxw with ⟨_, _, _, _, _, hx_eq⟩
          intro h; rw [hx_eq] at h; dsimp only [s] at h; cases h
        simp only [C'', hxv, hxs, ↓reduceIte]; exact hkeep' x hxw (fun h => hnx (List.Mem.tail _ h))
      · have hp2v : p2R L R T hL hR ≠ v0 := fun h => by dsimp only [p2R, v0] at h; cases h
        simp only [C'', hp2v, hne_s_p2, ↓reduceIte]; exact hp2'
      · have hpDv : pDR L R T hL hR ≠ v0 := fun h => by dsimp only [pDR, v0] at h; cases h
        simp only [C'', hpDv, hne_s_pD, ↓reduceIte]; exact hpD'
      · intro a wt hwt
        have h1 := hinv' a wt (fun x hx => hwt x (List.Mem.tail _ hx))
        have hwt_v := hwt v0 (List.Mem.head rest)
        have hsp_diff : BipartiteBalance.total (allRSpineVerts L R T) (fun x => C'' x * wt x) =
            BipartiteBalance.total (allRSpineVerts L R T) (fun x => C' x * wt x) + (C' v0 / g) * wt s := by
          have h2 : BipartiteBalance.total (allRSpineVerts L R T) (fun x => C'' x * wt x) =
              BipartiteBalance.total (allRSpineVerts L R T) (fun x => C' x * wt x + if x = s then (C' v0 / g) * wt s else 0) := by
            apply total_congr; intro x hx
            have hxv : x ≠ v0 := by
              unfold allRSpineVerts at hx; rw [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩
              intro h; dsimp only [v0] at h; cases h
            by_cases hxs : x = s
            · subst hxs; simp only [C'', hxv, ↓reduceIte, Nat.add_mul]
            · simp only [C'', hxv, hxs, ↓reduceIte, Nat.add_zero]
          rw [h2, total_add_fn, total_ite_eq (allRSpineVerts_nodup L R T) hs_in]
        have hrest_eq : BipartiteBalance.total rest C'' = BipartiteBalance.total rest C' := by
          apply total_congr; intro x hx
          have hxv : x ≠ v0 := fun h => hnd.1 (by dsimp only [v0] at h; rw [← h]; exact hx)
          have hxs : x ≠ s := by
            rcases hws x (List.Mem.tail _ hx) with ⟨_, _, _, _, _, hx_eq⟩
            intro h; rw [hx_eq] at h; dsimp only [s] at h; cases h
          simp only [C'', hxv, hxs, ↓reduceIte]
        have hdm : g * (C' v0 / g) + C'' v0 = C' v0 := by
          simp only [C'', ↓reduceIte]; exact Nat.div_add_mod (C' v0) g
        have hgain : a * (g * (C' v0 / g)) ≤ (C' v0 / g) * wt s := by
          calc a * (g * (C' v0 / g)) = (a * g) * (C' v0 / g) := (Nat.mul_assoc _ _ _).symm
            _ ≤ wt s * (C' v0 / g) := Nat.mul_le_mul_right _ hwt_v
            _ = (C' v0 / g) * wt s := Nat.mul_comm _ _
        have hLHS_v0 : a * C₂ v0 = a * (g * (C' v0 / g)) + a * C'' v0 := by
          calc a * C₂ v0 = a * C' v0 := by rw [hC'v]
            _ = a * (g * (C' v0 / g) + C'' v0) := congrArg (a * ·) hdm.symm
            _ = a * (g * (C' v0 / g)) + a * C'' v0 := Nat.mul_add _ _ _
        have hcons_C2 : BipartiteBalance.total (v0 :: rest) C₂ = C₂ v0 + BipartiteBalance.total rest C₂ := total_cons _ _ _
        have hcons_C'' : BipartiteBalance.total (v0 :: rest) C'' = C'' v0 + BipartiteBalance.total rest C'' := total_cons _ _ _
        change BipartiteBalance.total (allRSpineVerts L R T) (fun s => C₂ s * wt s) + a * BipartiteBalance.total (v0 :: rest) C₂ ≤
               BipartiteBalance.total (allRSpineVerts L R T) (fun s => C'' s * wt s) + a * BipartiteBalance.total (v0 :: rest) C''
        rw [hcons_C2, hcons_C'', Nat.mul_add, Nat.mul_add, hsp_diff, hrest_eq, hLHS_v0]
        omega
  rcases hred_list (allRWordVerts L R T) (allRWordVerts_nodup L R T) hall_rword with
    ⟨C₃, hr3, hres3, _, hp2_3, hpD_3, hinv3⟩
  let r := BipartiteBalance.total (allRWordVerts L R T) C₃
  have h2r_lt : 2 * r < 2 ^ h := by
    have hle3 : r ≤ 3 * (allRWordVerts L R T).length := by
      have h1 : r ≤ BipartiteBalance.total (allRWordVerts L R T) (fun _ => 3 * 1) := by
        apply total_le_total; intro v hv
        have := hres3 v hv; rcases hall_rword v hv with ⟨_, _, _, _, _, rfl⟩
        dsimp only [rRedGroup] at this; split at this <;> omega
      rw [total_scale_left, total_const_one] at h1; exact h1
    have hlen := allRWordVerts_length_le (T := T) hL hR
    have hsb := size_bound_R hL hR
    have h1 : 2 * r ≤ 6 * (DParamR L R * (mParamR L R) ^ (mParamR L R + 1)) := by omega
    rw [← Nat.mul_assoc] at h1
    dsimp only [h]; omega
  -- Suffices to solve `t` from `C₃`!
  suffices hsol3 : Solves G C₃ t by
    rcases hsol3 with ⟨D', hr', hD't⟩; exact ⟨D', hr3.trans hr', hD't⟩
  -- Helper: spine chains `[p_2, ..., p_c]` and `[p_D, ..., p_c]` via factored lemmas `rSpine_sum_fwd` / `rSpine_sum_rev`!
  have hsp_sum_fwd : ∀ (c : Nat) (hc2 : 2 ≤ c) (hcD : c ≤ D),
      ∃ rest : List (JRTVert L R T),
        (p2R L R T hL hR :: rest).Nodup ∧ AdjChain G (p2R L R T hL hR :: rest) ∧
        rest.length = c - 2 ∧ (p2R L R T hL hR :: rest).getLast (by simp) = .spine c hc2 hcD ∧
        BipartiteBalance.total (allRSpineVerts L R T) (fun v => if v.rank ≤ c then C₃ v * 2 ^ v.rank else 0) =
          4 * pathWeight C₃ (p2R L R T hL hR :: rest) := rSpine_sum_fwd hL hR C₃
  have hsp_sum_rev : ∀ (c : Nat) (hc2 : 2 ≤ c) (hcD : c ≤ D),
      ∃ rest : List (JRTVert L R T),
        (pDR L R T hL hR :: rest).Nodup ∧ AdjChain G (pDR L R T hL hR :: rest) ∧
        rest.length = D - c ∧ (pDR L R T hL hR :: rest).getLast (by simp) = .spine c hc2 hcD ∧
        BipartiteBalance.total (allRSpineVerts L R T) (fun v => if c ≤ v.rank then C₃ v * 2 ^ (D - v.rank) else 0) =
          pathWeight C₃ (pDR L R T hL hR :: rest) := rSpine_sum_rev hL hR C₃
  -- Helper: cut-weight inequality for ANY cut `1 ≤ c ≤ D - 1`:
  -- `∑_{2 ≤ i ≤ c} C₃ p_i * 2^i + ∑_{c < i ≤ D} C₃ p_i * 2^(D - i) ≥ F - r`!
  have hcut_ge : ∀ (c : Nat), 1 ≤ c → c ≤ D - 1 →
      F ≤ BipartiteBalance.total (allRSpineVerts L R T) (fun v => C₃ v * (if v.rank ≤ c then 2 ^ v.rank else 2 ^ (D - v.rank))) + r := by
    intro c hc1 hcD
    let wt : JRTVert L R T → Nat := fun v => if v.rank ≤ c then 2 ^ v.rank else 2 ^ (D - v.rank)
    have hinv := hinv3 1 wt (fun v hv => by
      rcases hall_rword v hv with ⟨j, hj7, hjD, w, hlen, rfl⟩
      dsimp only [wt, rRedGroup, rRedSpineIdx, JRTVert.rank]
      split
      · by_cases h6 : 6 ≤ c
        · simp only [h6, ↓reduceIte]; have h64 : 2 ^ 6 = 64 := rfl; omega
        · simp only [h6, ↓reduceIte]; have : 4 ≤ 2 ^ (D - 6) := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega)); omega
      · by_cases hjc : j - 1 ≤ c
        · simp only [hjc, ↓reduceIte]; have : 2 ≤ 2 ^ (j - 1) := Nat.le_trans (by decide : 2 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by omega) (by omega)); omega
        · simp only [hjc, ↓reduceIte]; have : 2 ≤ 2 ^ (D - (j - 1)) := Nat.le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega)); omega)
    have hwt_C2 : BipartiteBalance.total (allRSpineVerts L R T) C₂ + 3 * qTot ≤
        BipartiteBalance.total (allRSpineVerts L R T) (fun s => C₂ s * wt s) := by
      have hp2_in : p2R L R T hL hR ∈ allRSpineVerts L R T := by
        unfold allRSpineVerts; rw [List.mem_map]
        exact ⟨⟨0, by omega⟩, mem_finList _, JRTVert.spine_eq_cast rfl⟩
      have hwt2 : 4 ≤ wt (p2R L R T hL hR) := by
        dsimp only [wt, p2R, JRTVert.rank]
        by_cases h2c : 2 ≤ c
        · simp only [h2c, ↓reduceIte]; omega
        · simp only [h2c, ↓reduceIte]
          exact Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
      have h1 : BipartiteBalance.total (allRSpineVerts L R T) C₂ + 3 * qTot =
          BipartiteBalance.total (allRSpineVerts L R T) (fun s => C₂ s + if s = p2R L R T hL hR then 3 * qTot else 0) := by
        rw [total_add_fn, total_ite_eq (allRSpineVerts_nodup L R T) hp2_in]
      rw [h1]
      apply total_le_total; intro s hs
      by_cases hsp : s = p2R L R T hL hR
      · subst hsp; simp only [↓reduceIte]
        have hqle : qTot ≤ C₂ (p2R L R T hL hR) := by rw [hC2_p2_eq]; omega
        have := Nat.mul_le_mul_left (C₂ (p2R L R T hL hR)) hwt2; omega
      · simp only [hsp, ↓reduceIte, Nat.add_zero]
        have hwt_pos : 1 ≤ wt s := by dsimp only [wt]; split <;> exact two_pow_pos _
        calc C₂ s = C₂ s * 1 := (Nat.mul_one _).symm
          _ ≤ C₂ s * wt s := Nat.mul_le_mul_left _ hwt_pos
    simp only [Nat.one_mul] at hinv
    dsimp only [r, wt] at *
    omega
  -- Now solve EVERY target `t : JRTVert L R T` by cases!
  cases t with
  | u b =>
    -- Internal rank-1 target `u_b`: push from `p_D` down to `p_2` then 1 step to `u_b`!
    have hcut := hcut_ge 1 (Nat.le_refl 1) (by omega)
    rcases hsp_sum_rev 2 (Nat.le_refl 2) (by omega) with ⟨rest, hnd, hch, hlen, hlast, hsum⟩
    have hge_pw : F - r ≤ pathWeight C₃ (pDR L R T hL hR :: rest) := by
      rw [← hsum]
      have hle : BipartiteBalance.total (allRSpineVerts L R T) (fun v => C₃ v * (if v.rank ≤ 1 then 2 ^ v.rank else 2 ^ (D - v.rank))) ≤
          BipartiteBalance.total (allRSpineVerts L R T) (fun v => if 2 ≤ v.rank then C₃ v * 2 ^ (D - v.rank) else 0) := by
        apply total_le_total; intro v hv
        unfold allRSpineVerts at hv; rw [List.mem_map] at hv; rcases hv with ⟨k, _, rfl⟩
        simp only [JRTVert.rank, show ¬(k.val + 2 ≤ 1) by omega, show 2 ≤ k.val + 2 by omega, ↓reduceIte]
        exact Nat.le_refl _
      omega
    rcases path_push rest (pDR L R T hL hR) C₃ hnd hch with ⟨C₄, hr4, _, hdel⟩
    rw [hlast, hlen] at hdel
    have hge2 : 2 ≤ C₄ (p2R L R T hL hR) := by
      have hpow : 2 * 2 ^ (D - 2) ≤ pathWeight C₃ (pDR L R T hL hR :: rest) := by
        have hF4 : F = 4 * 2 ^ (D - 2) := by
          rw [hFdef]; exact pow2_split_add (by omega : D = (D - 2) + 2)
        have hr_lt : r < 2 ^ (D - 2) := by
          have : 2 ^ h ≤ 2 ^ (D - 2) := Nat.pow_le_pow_right (by omega) (by omega); omega
        omega
      have hdiv : 2 ≤ pathWeight C₃ (pDR L R T hL hR :: rest) / 2 ^ (D - 2) := by
        rw [Nat.le_div_iff_mul_le (two_pow_pos _)]; exact hpow
      exact Nat.le_trans hdiv hdel
    let C₅ := afterBatch C₄ (p2R L R T hL hR) (.u b) 1
    have hr5 : Reach G C₄ C₅ := reach_batchMove (Or.inr (JRTUp.u_to_p2 b _)) 1 (by omega)
    exact ⟨C₅, hr4.trans hr5, by simp [C₅, afterBatch, show JRTVert.u b ≠ p2R L R T hL hR from fun h => by cases h]⟩
  | spine c hc2 hcD =>
    by_cases hc_end : c = D
    · -- **Forward endpoint `t = p_D`**:
      subst hc_end
      -- Apply `hinv3` with `a = 2` and `wt v = 2 ^ v.rank`!
      have hfwd_inv := hinv3 2 (fun v => 2 ^ v.rank) (fun v hv => by
        rcases hall_rword v hv with ⟨j, hj7, hjD, w, hlen, rfl⟩
        dsimp only [rRedGroup, rRedSpineIdx, JRTVert.rank]
        split
        · have h64 : 2 ^ 6 = 64 := rfl; omega
        · have : 4 ≤ 2 ^ (j - 1) := Nat.le_trans (by decide : 4 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by omega) (by omega)); omega)
      let B₂ := C₃ (p2R L R T hL hR)
      let W_fwd := BipartiteBalance.total (allRSpineVerts L R T) (fun v => C₃ v * 2 ^ v.rank)
      -- Bookkeeping inequality: `2 * F ≤ 4 * B₂ + W_fwd + 2 * r` (unconditional in `Nat`!)
      have h2F_le : 2 * F ≤ 4 * B₂ + W_fwd + 2 * r := by
        have hB2_eq : B₂ = C₂ (p2R L R T hL hR) := hp2_3
        have hp2_in : p2R L R T hL hR ∈ allRSpineVerts L R T := by
          unfold allRSpineVerts; rw [List.mem_map]; exact ⟨⟨0, by omega⟩, mem_finList _, JRTVert.spine_eq_cast rfl⟩
        have hsp_le : 2 * BipartiteBalance.total (allRSpineVerts L R T) C₂ + 6 * qTot ≤
            4 * B₂ + BipartiteBalance.total (allRSpineVerts L R T) (fun s => C₂ s * 2 ^ s.rank) := by
          have h1 : 2 * BipartiteBalance.total (allRSpineVerts L R T) C₂ + 6 * qTot =
              BipartiteBalance.total (allRSpineVerts L R T) (fun s => 2 * C₂ s + if s = p2R L R T hL hR then 6 * qTot else 0) := by
            rw [total_add_fn, total_scale_left, total_ite_eq (allRSpineVerts_nodup L R T) hp2_in]
          have h2 : 4 * B₂ + BipartiteBalance.total (allRSpineVerts L R T) (fun s => C₂ s * 2 ^ s.rank) =
              BipartiteBalance.total (allRSpineVerts L R T) (fun s => C₂ s * 2 ^ s.rank + if s = p2R L R T hL hR then 4 * B₂ else 0) := by
            rw [total_add_fn, total_ite_eq (allRSpineVerts_nodup L R T) hp2_in, Nat.add_comm]
          rw [h1, h2]
          apply total_le_total; intro s hs
          by_cases hsp : s = p2R L R T hL hR
          · subst hsp; simp only [↓reduceIte]
            have hr2 : (p2R L R T hL hR).rank = 2 := rfl
            rw [hr2]
            have hqle : qTot ≤ B₂ := by rw [hB2_eq, hC2_p2_eq]; omega
            rw [← hB2_eq]; omega
          · simp only [hsp, ↓reduceIte, Nat.add_zero]
            have hr2 : 2 ≤ s.rank := by
              unfold allRSpineVerts at hs; rw [List.mem_map] at hs; rcases hs with ⟨k, _, rfl⟩; simp [JRTVert.rank]
            have hpow : 2 ≤ 2 ^ s.rank := Nat.le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hr2)
            have := Nat.mul_le_mul_left (C₂ s) hpow; omega
        omega
      rcases hsp_sum_fwd D (by omega) (Nat.le_refl D) with ⟨rest, hnd, hch, hlen, hlast, hsum⟩
      have hW_eq : W_fwd = 4 * pathWeight C₃ (p2R L R T hL hR :: rest) := by
        rw [← hsum]; apply total_congr; intro v hv
        have hrD : v.rank ≤ D := by
          unfold allRSpineVerts at hv; rw [List.mem_map] at hv; rcases hv with ⟨k, _, rfl⟩
          dsimp only [JRTVert.rank]; have := k.isLt; omega
        simp [hrD]
      by_cases hdirect : F ≤ W_fwd
      · -- Direct spine push `[p_2, ..., p_D]` solves `p_D`!
        rcases path_push rest (p2R L R T hL hR) C₃ hnd hch with ⟨C₄, hr4, _, hdel⟩
        rw [hlast, hlen] at hdel
        have hF4 : F = 4 * 2 ^ (D - 2) := by
          rw [hFdef]; exact pow2_split_add (by omega : D = (D - 2) + 2)
        have hpw_ge : 2 ^ (D - 2) ≤ pathWeight C₃ (p2R L R T hL hR :: rest) := by omega
        have hdiv : 1 ≤ pathWeight C₃ (p2R L R T hL hR :: rest) / 2 ^ (D - 2) := by
          rw [Nat.le_div_iff_mul_le (two_pow_pos _), Nat.one_mul]; exact hpw_ge
        exact ⟨C₄, hr4, Nat.le_trans hdiv hdel⟩
      · -- `W_fwd < F`, so `F < 4 * B₂ + 2 * r` (forcing `1 ≤ r`)!
        have h4B2_gt : F < 4 * B₂ + 2 * r := by omega
        have h4B2_le : 4 * B₂ ≤ W_fwd := by
          have hp2_in : p2R L R T hL hR ∈ allRSpineVerts L R T := by
            unfold allRSpineVerts; rw [List.mem_map]; exact ⟨⟨0, by omega⟩, mem_finList _, JRTVert.spine_eq_cast rfl⟩
          have h1 : BipartiteBalance.total (allRSpineVerts L R T) (fun v => if v = p2R L R T hL hR then 4 * B₂ else 0) ≤ W_fwd := by
            apply total_le_total; intro v _
            by_cases hvp : v = p2R L R T hL hR
            · subst hvp; simp only [↓reduceIte, p2R, JRTVert.rank, B₂]; omega
            · simp [hvp]
          rw [total_ite_eq (allRSpineVerts_nodup L R T) hp2_in] at h1; exact h1
        have hr_pos : 1 ≤ r := by omega
        -- Check whether ANY occupied word vertex lies at rank `≥ h`!
        by_cases hhigh : ∃ v ∈ allRWordVerts L R T, h ≤ v.rank ∧ 1 ≤ C₃ v
        · -- High-rank shortcut: single helper path from `p_2` through `v` to `p_D`!
          rcases hhigh with ⟨v, hv_in, hvr, hvC⟩
          rcases hall_rword v hv_in with ⟨j, hj7, hjD, w, hlen_w, rfl⟩
          dsimp only [JRTVert.rank] at hvr
          have hp1 : JRTUpPath L R T (p2R L R T hL hR) (.word j hj7 hjD w hlen_w) :=
            (JRT_spine_upPath 2 (j - 1) (by omega) (by omega) (by omega)).trans
              (JRTUpPath.step (JRTUp.spine_to_word j hj7 hjD (by omega) w hlen_w) (JRTUpPath.refl _))
          have hlD1 : w.letters.length ≤ max 1 ((D - 1) / h) := by
            have := Nat.div_le_div_right (c := h) (by omega : j ≤ D - 1); omega
          have hp2 : JRTUpPath L R T (.word j hj7 hjD w hlen_w) (pDR L R T hL hR) :=
            (JRT_word_repeat_upPath j (D - 1) hj7 (by omega) (Nat.le_refl _) hlen_w hlD1).trans
              (JRTUpPath.step (JRTUp.word_to_top _ (by omega) (Nat.le_refl _) w hlD1) (JRTUpPath.refl _))
          rcases hp1.concat_through hL hR hp2 with ⟨fullR, hndF, hchF, hlenF, hlastF, hvlt, hvat⟩
          have hr_len : fullR.length = D - 2 := by dsimp only [p2R, pDR, JRTVert.rank] at hlenF; omega
          have hidx_eq : (.word j hj7 hjD w hlen_w : JRTVert L R T).rank - (p2R L R T hL hR).rank = j - 2 := rfl
          have hvlt' : j - 2 < (p2R L R T hL hR :: fullR).length := hidx_eq ▸ hvlt
          have hvat' : (p2R L R T hL hR :: fullR)[j - 2]'hvlt' = .word j hj7 hjD w hlen_w := by
            simpa only [hidx_eq] using hvat
          rcases path_push fullR (p2R L R T hL hR) C₃ hndF hchF with ⟨C₄, hr4, _, hdel⟩
          rw [hlastF, hr_len] at hdel
          have hpw_ge : B₂ + 2 ^ (j - 2) ≤ pathWeight C₃ (p2R L R T hL hR :: fullR) := by
            cases hfr : fullR with
            | nil => rw [hfr] at hr_len; simp at hr_len; omega
            | cons u us =>
              have hidx := pathWeight_ge_of_idx (C := C₃) (u :: us) (j - 3) (by rw [hfr] at hvlt'; simp at hvlt' ⊢; omega)
              have hget : (u :: us)[j - 3]'(by rw [hfr] at hvlt'; simp at hvlt' ⊢; omega) = .word j hj7 hjD w hlen_w := by
                have h1 : (p2R L R T hL hR :: u :: us)[j - 2]'(by rw [← hfr]; exact hvlt') = .word j hj7 hjD w hlen_w := by
                  simpa [hfr] using hvat'
                have h2 : j - 2 = (j - 3) + 1 := by omega
                simpa [h2] using h1
              rw [hget] at hidx
              have hmul : 2 ^ (j - 3) ≤ C₃ (.word j hj7 hjD w hlen_w) * 2 ^ (j - 3) := by
                calc 2 ^ (j - 3) = 1 * 2 ^ (j - 3) := (Nat.one_mul _).symm
                  _ ≤ _ := Nat.mul_le_mul_right _ hvC
              have h2j : 2 * 2 ^ (j - 3) = 2 ^ (j - 2) :=
                (pow2_split_add (by omega : j - 2 = (j - 3) + 1)).symm
              simp only [pathWeight]; dsimp only [B₂]; omega
          have h4_ge : F ≤ 4 * (B₂ + 2 ^ (j - 2)) := by
            have h4j : 4 * 2 ^ (j - 2) = 2 ^ j :=
              (pow2_split_add (by omega : j = (j - 2) + 2)).symm
            have hpow_h : 2 ^ h ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hvr
            rw [Nat.mul_add, h4j]; omega
          have hF4 : F = 4 * 2 ^ (D - 2) := by
            rw [hFdef]; exact pow2_split_add (by omega : D = (D - 2) + 2)
          have hdiv : 1 ≤ pathWeight C₃ (p2R L R T hL hR :: fullR) / 2 ^ (D - 2) := by
            rw [Nat.le_div_iff_mul_le (two_pow_pos _), Nat.one_mul]; omega
          exact ⟨C₄, hr4, Nat.le_trans hdiv hdel⟩
        · -- Subcase 2b: Every occupied word vertex has `7 ≤ rank < h`! Use `dominant_rank_exists` + `selection_lemma_R` + `hub_delivery`!
          let singleAtR : (j : Nat) → (7 ≤ j) → (j ≤ D - 1) → RLetter L R → JRTVert L R T :=
            fun j hj7 hjD a => .word j hj7 hjD (singleRWord hR a) (by simp only [singleRWord, List.length_singleton]; exact Nat.le_max_left _ _)
          let rAt : Nat → Nat := fun j =>
            if hj : 7 ≤ j ∧ j < h then
              BipartiteBalance.total (allRLetters L R) (fun a => C₃ (singleAtR j hj.1 (by omega) a))
            else 0
          -- Show `r = BipartiteBalance.total (finList h) (fun i => rAt i.val)`!
          have hr_eq_sum : r = BipartiteBalance.total (finList h) (fun i => rAt i.val) := by
            unfold r allRWordVerts; rw [total_flatMap]
            have hhigh0 : ∀ j : Fin D, h ≤ j.val →
                BipartiteBalance.total (if hj7 : 7 ≤ j.val then rwordsAtRank (T := T) j.val hj7 (by have := j.isLt; omega) (allRWords L R) else []) C₃ = 0 := by
              intro j hjh; split
              · apply total_eq_zero_of_all_zero; intro v hv
                have hv_in : v ∈ allRWordVerts L R T := by
                  unfold allRWordVerts; rw [List.mem_flatMap]
                  refine ⟨j, mem_finList j, ?_⟩; simp only [‹7 ≤ j.val›, ↓reduceDIte]; exact hv
                have hvr : v.rank = j.val := by
                  rw [mem_rwordsAtRank_iff] at hv; rcases hv with ⟨_, _, _, rfl⟩; rfl
                exact Classical.byContradiction fun hne => hhigh ⟨v, hv_in, by omega, by omega⟩
              · rfl
            have hlow_eq : ∀ (j : Nat) (hj7 : 7 ≤ j) (hjh : j < h),
                BipartiteBalance.total (rwordsAtRank (T := T) j hj7 (by omega) (allRWords L R)) C₃ = rAt j := by
              intro j hj7 hjh
              have hcond : 7 ≤ j ∧ j < h := ⟨hj7, hjh⟩
              have hrAt_eq : rAt j = BipartiteBalance.total (allRLetters L R) (fun a => C₃ (singleAtR j hj7 (by omega) a)) := by
                dsimp only [rAt]; split
                · rfl
                · exact absurd hcond ‹_›
              rw [hrAt_eq]
              let sList := (allRLetters L R).map (singleAtR j hj7 (by omega))
              have hs_nd : sList.Nodup := nodup_map_inj (fun _ _ heq => by cases heq; rfl) (allRLetters_nodup L R)
              have hw_nd := rwordsAtRank_nodup (T := T) j hj7 (by omega) (allRWords_nodup L R)
              have hmem_iff : ∀ v, v ∈ rwordsAtRank (T := T) j hj7 (by omega) (allRWords L R) ↔ v ∈ sList := by
                intro v; rw [mem_rwordsAtRank_iff]; constructor
                · rintro ⟨w, hlen, _, rfl⟩
                  have hdiv0 : j / hParamR L R = 0 := Nat.div_eq_of_lt hjh
                  have hmax1 : max 1 (j / hParamR L R) = 1 := by rw [hdiv0]; rfl
                  have hlen1 : w.letters.length = 1 := by
                    cases hwl : w.letters with
                    | nil => exact absurd hwl w.ne_nil
                    | cons a tl => cases tl with | nil => rfl | cons _ _ => rw [hwl, hmax1] at hlen; simp at hlen
                  cases hwl : w.letters with
                  | nil => exact absurd hwl w.ne_nil
                  | cons a tl =>
                    cases tl with
                    | cons _ _ => simp [hwl] at hlen1
                    | nil =>
                      have hweq : w = singleRWord hR a := RWord.ext hwl
                      subst hweq; exact List.mem_map.mpr ⟨a, mem_allRLetters a, rfl⟩
                · intro hv; rw [List.mem_map] at hv; rcases hv with ⟨a, _, rfl⟩
                  exact ⟨singleRWord hR a, by simp only [singleRWord, List.length_singleton]; exact Nat.le_max_left _ _, mem_allRWords _, rfl⟩
              have hperm : ∀ (l₁ l₂ : List (JRTVert L R T)), l₁.Nodup → l₂.Nodup →
                  (∀ x, x ∈ l₁ ↔ x ∈ l₂) → BipartiteBalance.total l₁ C₃ = BipartiteBalance.total l₂ C₃ := by
                intro l₁ l₂ h1 h2 hiff; induction l₁ generalizing l₂ with
                | nil => cases l₂ with | nil => rfl | cons b _ => exfalso; exact absurd ((hiff b).mpr (List.Mem.head _)) (by simp)
                | cons a t ih =>
                  rw [List.nodup_cons] at h1
                  rcases List.append_of_mem ((hiff a).mp (List.Mem.head t)) with ⟨p, q, rfl⟩
                  have hpq_nd : (p ++ q).Nodup := by
                    rw [List.nodup_append] at h2 ⊢; rw [List.nodup_cons] at h2
                    exact ⟨h2.1, h2.2.1.2, fun x hx y hy => h2.2.2 x hx y (List.Mem.tail a hy)⟩
                  have hiff' : ∀ x, x ∈ t ↔ x ∈ p ++ q := fun x => by
                    constructor
                    · intro hx
                      have hx2 := (hiff x).mp (List.Mem.tail a hx)
                      rw [List.mem_append, List.mem_cons] at hx2; rw [List.mem_append]
                      rcases hx2 with h_l | rfl | h_r; exact Or.inl h_l; exact absurd hx h1.1; exact Or.inr h_r
                    · intro hx
                      have hxa : x ≠ a := by
                        rw [List.nodup_append] at h2; rw [List.nodup_cons] at h2; rw [List.mem_append] at hx
                        rintro rfl; rcases hx with h_l | h_r
                        · exact h2.2.2 x h_l x (List.Mem.head q) rfl
                        · exact h2.2.1.1 h_r
                      have hx2 : x ∈ p ++ a :: q := by
                        rw [List.mem_append] at hx ⊢
                        rcases hx with h_l | h_r; exact Or.inl h_l; exact Or.inr (List.Mem.tail a h_r)
                      rcases List.mem_cons.mp ((hiff x).mpr hx2) with rfl | hm; exact absurd rfl hxa; exact hm
                  rw [total_cons, total_append, total_cons, ih (p ++ q) h1.2 hpq_nd hiff', total_append]; omega
              rw [hperm _ sList hw_nd hs_nd hmem_iff, total_map]
            have htrunc : ∀ (n k : Nat) (fn : Nat → Nat), (∀ i, n ≤ i → fn i = 0) →
                BipartiteBalance.total (finList (n + k)) (fun i => fn i.val) = BipartiteBalance.total (finList n) (fun i => fn i.val) := by
              intro n k fn hfn; induction k with
              | zero => rfl
              | succ s ih =>
                rw [total_finList_cast (by omega : n + (s + 1) = (n + s) + 1)]
                simp only [finList, total_append, total_map, total_cons, total_nil, Nat.add_zero, Fin.val_last, Fin.val_castSucc]
                rw [hfn (n + s) (by omega), Nat.add_zero, ih]
            let gRank : Nat → Nat := fun j =>
              if hjD' : j < D then
                if hj7 : 7 ≤ j then BipartiteBalance.total (rwordsAtRank (T := T) j hj7 (by omega) (allRWords L R)) C₃ else 0
              else 0
            have hc1 : BipartiteBalance.total (finList D) (fun j =>
                BipartiteBalance.total (if hj7 : 7 ≤ j.val then rwordsAtRank (T := T) j.val hj7 (by have := j.isLt; omega) (allRWords L R) else []) C₃) =
                BipartiteBalance.total (finList D) (fun j => gRank j.val) := by
              apply total_congr; intro j _
              simp only [gRank, j.isLt, ↓reduceDIte]
              split <;> rfl
            rw [hc1, total_finList_cast (by omega : D = h + (D - h))]
            rw [htrunc h (D - h) gRank (fun k hk => by
              simp only [gRank]; split
              · have := hhigh0 ⟨k, ‹_›⟩ hk
                by_cases h7 : 7 ≤ k <;> simp [h7] at this ⊢ <;> exact this
              · rfl)]
            apply total_congr; intro i _
            have hiD : i.val < D := by have := i.isLt; omega
            simp only [gRank, hiD, ↓reduceDIte]
            by_cases hi7 : 7 ≤ i.val
            · simp only [hi7, ↓reduceDIte]; exact hlow_eq i.val hi7 i.isLt
            · have hnot7 : ¬(7 ≤ i.val ∧ i.val < h) := by omega
              simp only [hi7, ↓reduceDIte]; dsimp only [rAt]; split
              · exact absurd ‹_› hnot7
              · rfl
          rcases dominant_rank_exists (by omega : 8 ≤ h) rAt (fun j hj => by
            simp [rAt, show ¬(7 ≤ j ∧ j < h) by omega]) with ⟨j₀, hj0_7, hj0_h, hdom⟩
          rw [← hr_eq_sum] at hdom
          let A := (allRLetters L R).filter (fun a => decide (1 ≤ C₃ (singleAtR j₀ hj0_7 (by omega) a)))
          have hA_nd : A.Nodup := (allRLetters_nodup L R).filter _
          have hr0_le : rAt j₀ ≤ 3 * A.length := by
            have hcond : 7 ≤ j₀ ∧ j₀ < h := ⟨hj0_7, hj0_h⟩
            have hrAt_eq : rAt j₀ = BipartiteBalance.total (allRLetters L R) (fun a => C₃ (singleAtR j₀ hj0_7 (by omega) a)) := by
              dsimp only [rAt]; split
              · rfl
              · exact absurd hcond ‹_›
            rw [hrAt_eq]
            have hfilt_len : 3 * A.length = BipartiteBalance.total (allRLetters L R)
                (fun a => if 1 ≤ C₃ (singleAtR j₀ hj0_7 (by omega) a) then 3 else 0) := by
              have haux : ∀ ls : List (RLetter L R),
                  3 * (ls.filter (fun a => decide (1 ≤ C₃ (singleAtR j₀ hj0_7 (by omega) a)))).length =
                  BipartiteBalance.total ls (fun a => if 1 ≤ C₃ (singleAtR j₀ hj0_7 (by omega) a) then 3 else 0) := by
                intro ls; induction ls with
                | nil => rfl
                | cons a rs ihr =>
                  rw [List.filter_cons, total_cons]
                  by_cases ha : 1 ≤ C₃ (singleAtR j₀ hj0_7 (by omega) a)
                  · simp only [ha, decide_true, ↓reduceIte, List.length_cons, Nat.mul_add, Nat.mul_one, ihr]; omega
                  · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ihr]
              exact haux (allRLetters L R)
            rw [hfilt_len]; apply total_le_total; intro a _
            by_cases ha : 1 ≤ C₃ (singleAtR j₀ hj0_7 (by omega) a)
            · simp only [ha, ↓reduceIte]
              have hv_in : singleAtR j₀ hj0_7 (by omega) a ∈ allRWordVerts L R T := by
                unfold allRWordVerts; rw [List.mem_flatMap]
                refine ⟨⟨j₀, by omega⟩, mem_finList _, ?_⟩
                simp only [hj0_7, ↓reduceDIte, mem_rwordsAtRank_iff]
                exact ⟨singleRWord hR a, by simp only [singleRWord, List.length_singleton]; exact Nat.le_max_left _ _, mem_allRWords _, rfl⟩
              have hlt := hres3 _ hv_in
              simp only [singleAtR, rRedGroup] at hlt ⊢; split at hlt <;> omega
            · simp only [ha, ↓reduceIte]; omega
          have hA_ne : A ≠ [] := by
            intro hnil; have h0 : A.length = 0 := by rw [hnil]; rfl
            rw [h0, Nat.mul_zero] at hr0_le; have hr0z : rAt j₀ = 0 := by omega
            rw [hr0z, Nat.mul_zero] at hdom; omega
          rcases selection_lemma_R (by omega : 1 ≤ L) hR A hA_ne hA_nd with ⟨w, hw_sub, hw_len4⟩
          have h2r_le : 2 * r ≤ w.letters.length * 2 ^ j₀ := by
            have h12 : rAt j₀ ≤ 12 * w.letters.length := by omega
            have hmul := Nat.mul_le_mul_left (2 ^ j₀) h12
            have heq : 2 ^ j₀ * (12 * w.letters.length) = 12 * (w.letters.length * 2 ^ j₀) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ j₀) 12, Nat.mul_assoc, Nat.mul_comm (2 ^ j₀) w.letters.length]
            omega
          -- Hub `z = [D - h, w]` at rank `D - h` (`f' = D - h - 2` from `o = p_2`, `D' - f' = h` to `p_D`)!
          have hw_m : w.letters.length ≤ m := w.length_le_m
          have hdiv_Dh : m ≤ (D - h) / h := by
            rw [Nat.le_div_iff_mul_le (by omega)]
            dsimp only [D, m, h, DParamR]
            have hstep : (mParamR L R + 3) * hParamR L R = (mParamR L R + 2) * hParamR L R + hParamR L R := by
              rw [show mParamR L R + 3 = (mParamR L R + 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
            rw [hstep, Nat.add_sub_cancel]; exact Nat.mul_le_mul_right _ (by omega)
          have hlen_Dh : w.letters.length ≤ max 1 ((D - h) / h) := by omega
          let z : JRTVert L R T := .word (D - h) (by omega) (by omega) w hlen_Dh
          -- Chain `o = p_2 → z` (pure delivery spine-to-word) and `z → p_D` (word-repeat-to-top)!
          have hoz_up : JRTUpPath L R T (p2R L R T hL hR) z :=
            (JRT_spine_upPath 2 (D - h - 1) (by omega) (by omega) (by omega)).trans
              (JRTUpPath.step (JRTUp.spine_to_word (D - h) (by omega) (by omega) (by omega) w hlen_Dh) (JRTUpPath.refl _))
          have hlen_D1 : w.letters.length ≤ max 1 ((D - 1) / h) := by
            have := Nat.div_le_div_right (c := h) (by omega : D - h ≤ D - 1); omega
          have hzb_up : JRTUpPath L R T z (pDR L R T hL hR) :=
            (JRT_word_repeat_upPath (D - h) (D - 1) (by omega) (by omega) (Nat.le_refl _) hlen_Dh hlen_D1).trans
              (JRTUpPath.step (JRTUp.word_to_top _ (by omega) (Nat.le_refl _) w hlen_D1) (JRTUpPath.refl _))
          rcases hoz_up.to_chain hL hR with ⟨oz_rest, hoz_nd, hoz_ch, hoz_len, hoz_last, _, _⟩
          rcases hzb_up.to_chain hL hR with ⟨zb_rest, hzb_nd, hzb_ch, hzb_len, hzb_last, _, _⟩
          -- Build token list `toks` of `w.letters.length` single pebbles at `[j₀, a]` (`a ∈ w.letters`), rank offset `j₀ - 2`!
          let toks : List (JRTVert L R T × Nat) := w.letters.map (fun a => (singleAtR j₀ hj0_7 (by omega) a, j₀ - 2))
          have htoks_sub : boardLe (tokenBoard toks) C₃ := by
            have haux : ∀ ls : List (RLetter L R), ls.Nodup → (∀ a ∈ ls, 1 ≤ C₃ (singleAtR j₀ hj0_7 (by omega) a)) →
                boardLe (tokenBoard (ls.map (fun a => (singleAtR j₀ hj0_7 (by omega) a, j₀ - 2)))) C₃ := by
              intro ls hnd h1; induction ls with
              | nil => intro _; exact Nat.zero_le _
              | cons a rs ihr =>
                rw [List.nodup_cons] at hnd
                have hrec := ihr hnd.2 (fun x hx => h1 x (List.Mem.tail a hx))
                intro x; simp only [List.map_cons, tokenBoard, boardAdd, unitBoard]
                by_cases hx : x = singleAtR j₀ hj0_7 (by omega) a
                · subst hx
                  have h0 : ∀ rs' : List (RLetter L R), a ∉ rs' →
                      tokenBoard (rs'.map (fun b => (singleAtR j₀ hj0_7 (by omega) b, j₀ - 2))) (singleAtR j₀ hj0_7 (by omega) a) = 0 := by
                    intro rs' hna; induction rs' with
                    | nil => rfl
                    | cons b bs ihb =>
                      have hba : singleAtR j₀ hj0_7 (by omega) a ≠ singleAtR j₀ hj0_7 (by omega) b := fun heq => by
                        cases heq; exact hna (List.Mem.head bs)
                      simp [tokenBoard, boardAdd, unitBoard, hba, ihb (fun hm => hna (List.Mem.tail b hm))]
                  rw [h0 rs hnd.1]; simp [h1 a (List.Mem.head rs)]
                · simp only [hx, ↓reduceIte, Nat.zero_add]; exact hrec x
            exact haux w.letters w.nodup (fun a ha => of_decide_eq_true (List.mem_filter.mp (hw_sub a ha)).2)
          have htoks_paths : ∀ p ∈ toks, 1 ≤ p.2 ∧ p.2 ≤ D - h - 2 ∧
              ∃ rest : List (JRTVert L R T), (p2R L R T hL hR :: rest).Nodup ∧ AdjChain G (p2R L R T hL hR :: rest) ∧
                rest.length = D - h - 2 ∧ (p2R L R T hL hR :: rest).getLast (by simp) = z ∧
                ∃ hr : p.2 < (p2R L R T hL hR :: rest).length, (p2R L R T hL hR :: rest)[p.2]'hr = p.1 := by
            intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨a, ha, rfl⟩
            refine ⟨by omega, by omega, ?_⟩
            -- Build `p2 → [j₀, a] → [m*h, a] → [m*h + (|w|-1), w] → [D - h, w] = z`!
            have hp_to_j0 : JRTUpPath L R T (p2R L R T hL hR) (singleAtR j₀ hj0_7 (by omega) a) := by
              by_cases hj8 : j₀ = 8
              · subst hj8
                have h1 := JRT_spine_upPath (L := L) (R := R) (T := T) 2 6 (by omega) (by omega) (by omega)
                have h2 := JRTUp.spine_to_word (L := L) (R := R) (T := T) 7 (by omega) (by omega) (by omega) (singleRWord hR a)
                  (by simp only [singleRWord, List.length_singleton]; exact Nat.le_max_left _ _)
                have h3 := JRTUp.word_repeat (L := L) (R := R) (T := T) 7 (by omega) (by omega) (singleRWord hR a)
                  (by simp only [singleRWord, List.length_singleton]; exact Nat.le_max_left _ _)
                  (by simp only [singleRWord, List.length_singleton]; exact Nat.le_max_left _ _)
                exact h1.trans (JRTUpPath.step h2 (JRTUpPath.step h3 (JRTUpPath.refl _)))
              · exact (JRT_spine_upPath 2 (j₀ - 1) (by omega) (by omega) (by omega)).trans
                  (JRTUpPath.step (JRTUp.spine_to_word j₀ hj0_7 (by omega) hj8 (singleRWord hR a)
                    (by simp only [singleRWord, List.length_singleton]; exact Nat.le_max_left _ _)) (JRTUpPath.refl _))
            rcases JRT_word_insert_upPath (T := T) hL hR w ha with ⟨hj0_mh, hj0_D, hl0, hjf, hjfD, hlf, hins_path⟩
            have hmh_ge : j₀ ≤ m * h := by
              have : 1 * h ≤ m * h := Nat.mul_le_mul_right h (by omega); omega
            have hrep1 := JRT_word_repeat_upPath (T := T) j₀ (m * h) hj0_7 hmh_ge hj0_D
              (by simp only [singleRWord, List.length_singleton]; exact Nat.le_max_left _ _) hl0
            have hmf_le_Dh : m * h + (w.letters.length - 1) ≤ D - h := by
              have hstep : (m + 3) * h = m * h + 2 * h + h := by rw [Nat.add_mul]; omega
              have hmh_le : m ≤ h := by
                change mParamR L R ≤ 4 * (mParamR L R) ^ 2
                rw [Nat.pow_two]; have := Nat.le_mul_self (mParamR L R); omega
              have hD_eq : D = (m + 3) * h := rfl
              omega
            have hrep2 := JRT_word_repeat_upPath (T := T) (m * h + (w.letters.length - 1)) (D - h) hjf hmf_le_Dh (by omega) hlf hlen_Dh
            have hp_to_z : JRTUpPath L R T (singleAtR j₀ hj0_7 (by omega) a) z :=
              (hrep1.trans hins_path).trans hrep2
            rcases hp_to_j0.concat_through hL hR hp_to_z with ⟨rp, hndp, hchp, hlenp, hlastp, hvp, hvatp⟩
            refine ⟨rp, hndp, hchp, by dsimp only [p2R, z, JRTVert.rank] at hlenp; omega, hlastp, ?_⟩
            have hidx : (singleAtR j₀ hj0_7 (by omega) a).rank - (p2R L R T hL hR).rank = j₀ - 2 := rfl
            exact ⟨hidx ▸ hvp, by simpa only [hidx] using hvatp⟩
          have htoks_len : toks.length ≤ 2 ^ ((D - 2) - (D - h - 2)) := by
            have heq : (D - 2) - (D - h - 2) = h := by omega
            rw [heq]; simp only [toks, List.length_map]
            have hmlt : m < 2 ^ m := lt_two_pow m
            have hmh : m ≤ h := by
              change mParamR L R ≤ 4 * (mParamR L R) ^ 2
              rw [Nat.pow_two]; have := Nat.le_mul_self (mParamR L R); omega
            have h2m : 2 ^ m ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hmh
            omega
          have htoks_budget : 2 ^ (D - 2) ≤ C₃ (p2R L R T hL hR) + BipartiteBalance.total toks (fun p => 2 ^ p.2) := by
            have hsum_t : BipartiteBalance.total toks (fun p => 2 ^ p.2) = w.letters.length * 2 ^ (j₀ - 2) := by
              simp only [toks, total_map]
              have h1 : BipartiteBalance.total w.letters (fun _ => 1 * 2 ^ (j₀ - 2)) = w.letters.length * 2 ^ (j₀ - 2) := by
                rw [total_scale_right, total_const_one]
              simpa [Nat.one_mul] using h1
            rw [hsum_t]
            have h4_eq : 4 * (B₂ + w.letters.length * 2 ^ (j₀ - 2)) = 4 * B₂ + w.letters.length * 2 ^ j₀ := by
              rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 4 w.letters.length, Nat.mul_assoc]
              have h4p : 4 * 2 ^ (j₀ - 2) = 2 ^ j₀ :=
                (pow2_split_add (by omega : j₀ = (j₀ - 2) + 2)).symm
              rw [h4p]
            have hF4 : F = 4 * 2 ^ (D - 2) := by
              rw [hFdef]; exact pow2_split_add (by omega : D = (D - 2) + 2)
            dsimp only [B₂] at h4_eq h4B2_gt; omega
          exact hub_delivery (D := D - 2) (f := D - h - 2) (by omega)
            hoz_nd hoz_ch (by dsimp only [p2R, z, JRTVert.rank] at hoz_len; omega) hoz_last
            hzb_nd hzb_ch (by dsimp only [z, pDR, JRTVert.rank] at hzb_len; omega) hzb_last
            toks htoks_len
            (fun p hp => by rw [List.mem_map] at hp; rcases hp with ⟨a, _, rfl⟩; intro heq; cases heq)
            htoks_sub htoks_paths htoks_budget
    · -- Internal spine target `2 ≤ c ≤ D - 1`:
      have hcut := hcut_ge c (by omega) (by omega)
      rcases hsp_sum_fwd c hc2 hcD with ⟨rL, hndL, hchL, hlenL, hlastL, hsumL⟩
      rcases hsp_sum_rev c hc2 hcD with ⟨rR, hndR, hchR, hlenR, hlastR, hsumR⟩
      have hsplit_cut : BipartiteBalance.total (allRSpineVerts L R T) (fun v => C₃ v * (if v.rank ≤ c then 2 ^ v.rank else 2 ^ (D - v.rank))) ≤
          4 * pathWeight C₃ (p2R L R T hL hR :: rL) + pathWeight C₃ (pDR L R T hL hR :: rR) := by
        rw [← hsumL, ← hsumR, ← total_add_fn]
        apply total_le_total; intro v _
        by_cases hvc : v.rank ≤ c
        · simp only [hvc, ↓reduceIte]; omega
        · have hge : c ≤ v.rank := by omega
          simp only [hvc, hge, ↓reduceIte]; omega
      by_cases hLwin : 2 ^ c ≤ 4 * pathWeight C₃ (p2R L R T hL hR :: rL)
      · rcases path_push rL (p2R L R T hL hR) C₃ hndL hchL with ⟨C₄, hr4, _, hdel⟩
        rw [hlastL, hlenL] at hdel
        have h2c : 2 ^ c = 4 * 2 ^ (c - 2) :=
          pow2_split_add (by omega : c = (c - 2) + 2)
        have hdiv : 1 ≤ pathWeight C₃ (p2R L R T hL hR :: rL) / 2 ^ (c - 2) := by
          rw [Nat.le_div_iff_mul_le (two_pow_pos _), Nat.one_mul]; omega
        exact ⟨C₄, hr4, Nat.le_trans hdiv hdel⟩
      · rcases path_push rR (pDR L R T hL hR) C₃ hndR hchR with ⟨C₄, hr4, _, hdel⟩
        rw [hlastR, hlenR] at hdel
        have hRwin : 2 ^ (D - c) ≤ pathWeight C₃ (pDR L R T hL hR :: rR) := by
          have hsum_pow : 2 ^ c + 2 ^ (D - c) + r ≤ F := by
            have h1 : 2 ^ c ≤ 2 ^ (D - 1) := Nat.pow_le_pow_right (by omega) (by omega)
            have h2 : 2 ^ (D - c) ≤ 2 ^ (D - 2) := Nat.pow_le_pow_right (by omega) (by omega)
            have h3 : r < 2 ^ (D - 2) := by
              have : 2 ^ h ≤ 2 ^ (D - 2) := Nat.pow_le_pow_right (by omega) (by omega); omega
            have hF1 : F = 2 ^ (D - 1) + 2 ^ (D - 1) := by
              have hp : F = 2 * 2 ^ (D - 1) := by rw [hFdef]; exact pow2_split_add (by omega : D = (D - 1) + 1)
              omega
            have hF2 : 2 ^ (D - 1) = 2 ^ (D - 2) + 2 ^ (D - 2) := by
              have hp : 2 ^ (D - 1) = 2 * 2 ^ (D - 2) := pow2_split_add (by omega : D - 1 = (D - 2) + 1)
              omega
            omega
          omega
        have hdiv : 1 ≤ pathWeight C₃ (pDR L R T hL hR :: rR) / 2 ^ (D - c) := by
          rw [Nat.le_div_iff_mul_le (two_pow_pos _), Nat.one_mul]; exact hRwin
        exact ⟨C₄, hr4, Nat.le_trans hdiv hdel⟩
  | x a =>
    -- **Reverse endpoint `t = x_a`**: apply `hinv3` with `a = 2`, `wt v = 2 ^ (D - v.rank)`!
    have hrev_inv := hinv3 2 (fun v => 2 ^ (D - v.rank)) (fun v hv => by
      rcases hall_rword v hv with ⟨j, hj7, hjD, w, hlen, rfl⟩
      dsimp only [rRedGroup, rRedSpineIdx, JRTVert.rank]
      split
      · have : 8 ≤ 2 ^ (D - 6) := Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega)); omega
      · have : 4 ≤ 2 ^ (D - (j - 1)) := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega)); omega)
    let bD := C₃ (pDR L R T hL hR)
    let W_rev := BipartiteBalance.total (allRSpineVerts L R T) (fun v => C₃ v * 2 ^ (D - v.rank))
    -- Bookkeeping inequality: `2 * F ≤ bD + W_rev + 2 * r`!
    have h2F_rev : 2 * F ≤ bD + W_rev + 2 * r := by
      have hbD_eq : bD = C₂ (pDR L R T hL hR) := hpD_3
      have hp2_in : p2R L R T hL hR ∈ allRSpineVerts L R T := by
        unfold allRSpineVerts; rw [List.mem_map]; exact ⟨⟨0, by omega⟩, mem_finList _, JRTVert.spine_eq_cast rfl⟩
      have hpD_in : pDR L R T hL hR ∈ allRSpineVerts L R T := by
        unfold allRSpineVerts; rw [List.mem_map]
        have hD2 : D - 2 < DParamR L R - 1 := by dsimp only [D]; omega
        exact ⟨⟨D - 2, hD2⟩, mem_finList _, JRTVert.spine_eq_cast (by dsimp only [D]; omega)⟩
      have hsp_le : 2 * BipartiteBalance.total (allRSpineVerts L R T) C₂ + 6 * qTot ≤
          bD + BipartiteBalance.total (allRSpineVerts L R T) (fun s => C₂ s * 2 ^ (D - s.rank)) := by
        have h1 : 2 * BipartiteBalance.total (allRSpineVerts L R T) C₂ + 6 * qTot =
            BipartiteBalance.total (allRSpineVerts L R T) (fun s => 2 * C₂ s + if s = p2R L R T hL hR then 6 * qTot else 0) := by
          rw [total_add_fn, total_scale_left, total_ite_eq (allRSpineVerts_nodup L R T) hp2_in]
        have h2 : bD + BipartiteBalance.total (allRSpineVerts L R T) (fun s => C₂ s * 2 ^ (D - s.rank)) =
            BipartiteBalance.total (allRSpineVerts L R T) (fun s => C₂ s * 2 ^ (D - s.rank) + if s = pDR L R T hL hR then bD else 0) := by
          rw [total_add_fn, total_ite_eq (allRSpineVerts_nodup L R T) hpD_in, Nat.add_comm]
        rw [h1, h2]
        apply total_le_total; intro s hs
        by_cases hsD : s = pDR L R T hL hR
        · subst hsD
          have hne : pDR L R T hL hR ≠ p2R L R T hL hR := by intro h; have := congrArg JRTVert.rank h; dsimp [pDR, p2R, JRTVert.rank] at this; omega
          have hrD : (pDR L R T hL hR).rank = D := rfl
          simp only [hne, ↓reduceIte, hrD, Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
          rw [← hbD_eq]; omega
        · by_cases hs2 : s = p2R L R T hL hR
          · subst hs2
            have hr2 : (p2R L R T hL hR).rank = 2 := rfl
            simp only [hsD, ↓reduceIte, Nat.add_zero, hr2]
            have hqle : qTot ≤ C₂ (p2R L R T hL hR) := by rw [hC2_p2_eq]; omega
            have hpow8 : 8 ≤ 2 ^ (D - 2) := Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
            have := Nat.mul_le_mul_left (C₂ (p2R L R T hL hR)) hpow8; omega
          · simp only [hs2, hsD, ↓reduceIte, Nat.add_zero]
            have hr_lt : s.rank < D := by
              unfold allRSpineVerts at hs; rw [List.mem_map] at hs; rcases hs with ⟨k, _, rfl⟩
              have hlt : k.val < D - 1 := k.isLt
              by_cases hk : k.val + 2 = D
              · exact absurd (JRTVert.spine_eq_cast hk) hsD
              · dsimp only [JRTVert.rank]; omega
            have hpow2 : 2 ≤ 2 ^ (D - s.rank) := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
            have := Nat.mul_le_mul_left (C₂ s) hpow2; omega
      omega
    rcases hsp_sum_rev 2 (Nat.le_refl 2) (by omega) with ⟨rRev, hndR, hchR, hlenR, hlastR, hsumR⟩
    have hWrev_eq : W_rev = pathWeight C₃ (pDR L R T hL hR :: rRev) := by
      rw [← hsumR]; apply total_congr; intro v hv
      have hr2 : 2 ≤ v.rank := by
        unfold allRSpineVerts at hv; rw [List.mem_map] at hv; rcases hv with ⟨_, _, rfl⟩; simp [JRTVert.rank]
      simp [hr2]
    by_cases hdirect : F ≤ W_rev
    · -- Direct reversed push `[p_D, ..., p_2]` delivers `≥ 4` pebbles to `p_2`, then 2 steps `p_2 → u_a → x_a`!
      rcases path_push rRev (pDR L R T hL hR) C₃ hndR hchR with ⟨C₄, hr4, _, hdel⟩
      rw [hlastR, hlenR] at hdel
      have hF4 : F = 4 * 2 ^ (D - 2) := by
        rw [hFdef]; exact pow2_split_add (by omega : D = (D - 2) + 2)
      have hge4 : 4 ≤ C₄ (p2R L R T hL hR) := by
        have hdiv : 4 ≤ pathWeight C₃ (pDR L R T hL hR :: rRev) / 2 ^ (D - 2) := by
          rw [Nat.le_div_iff_mul_le (two_pow_pos _)]; omega
        exact Nat.le_trans hdiv hdel
      let C₅ := afterBatch C₄ (p2R L R T hL hR) (.u a) 2
      have hr5 : Reach G C₄ C₅ := reach_batchMove (Or.inr (JRTUp.u_to_p2 a _)) 2 (by omega)
      have hC5u : 2 ≤ C₅ (.u a) := by simp [C₅, afterBatch, show JRTVert.u a ≠ p2R L R T hL hR from fun h => by cases h]
      let C₆ := afterBatch C₅ (.u a) (.x a) 1
      have hr6 : Reach G C₅ C₆ := reach_batchMove (Or.inr (JRTUp.x_to_u a a (Nat.le_refl _))) 1 (by omega)
      exact ⟨C₆, (hr4.trans hr5).trans hr6, by simp [C₆, afterBatch, show JRTVert.x a ≠ JRTVert.u a from fun h => by cases h]⟩
    · -- `W_rev < F`, so `F < bD + 2 * r` (forcing `1 ≤ r`)!
      have hbD_gt : F < bD + 2 * r := by omega
      have hbD_le : bD ≤ W_rev := by
        have hpD_in : pDR L R T hL hR ∈ allRSpineVerts L R T := by
          unfold allRSpineVerts; rw [List.mem_map]
          have hD2 : D - 2 < DParamR L R - 1 := by dsimp only [D]; omega
          exact ⟨⟨D - 2, hD2⟩, mem_finList _, JRTVert.spine_eq_cast (by dsimp only [D]; omega)⟩
        have h1 : BipartiteBalance.total (allRSpineVerts L R T) (fun v => if v = pDR L R T hL hR then bD else 0) ≤ W_rev := by
          apply total_le_total; intro v _
          by_cases hvD : v = pDR L R T hL hR
          · subst hvD
            have hrD : (pDR L R T hL hR).rank = D := rfl
            simp only [↓reduceIte, hrD, Nat.sub_self, Nat.pow_zero, Nat.mul_one, bD]; omega
          · simp [hvD]
        rw [total_ite_eq (allRSpineVerts_nodup L R T) hpD_in] at h1; exact h1
      -- Helper: any word vertex `v = [j, w]` has an increasing path `x_a → v → p_D`!
      have hword_up_from_x : ∀ (j : Nat) (hj7 : 7 ≤ j) (hjD : j ≤ D - 1) (w : RWord L R)
          (hlen_w : w.letters.length ≤ max 1 (j / h)),
          JRTUpPath L R T (.x a) (.word j hj7 hjD w hlen_w) ∧
          JRTUpPath L R T (.word j hj7 hjD w hlen_w) (pDR L R T hL hR) := by
        intro j hj7 hjD w hlen_w
        have hx_to_p2 : JRTUpPath L R T (.x a) (p2R L R T hL hR) :=
          JRTUpPath.step (JRTUp.x_to_u a a (Nat.le_refl _))
            (JRTUpPath.step (JRTUp.u_to_p2 a _) (JRTUpPath.refl _))
        have hp2_to_v : JRTUpPath L R T (p2R L R T hL hR) (.word j hj7 hjD w hlen_w) := by
          by_cases hj8 : j = 8
          · subst hj8
            have hlen7 : w.letters.length ≤ max 1 (7 / h) := by
              have : 8 / h = 0 := Nat.div_eq_of_lt (by omega)
              have : 7 / h = 0 := Nat.div_eq_of_lt (by omega)
              omega
            exact (JRT_spine_upPath 2 6 (by omega) (by omega) (by omega)).trans
              (JRTUpPath.step (JRTUp.spine_to_word 7 (by omega) (by omega) (by omega) w hlen7)
                (JRTUpPath.step (JRTUp.word_repeat 7 (by omega) (by omega) w hlen7 hlen_w) (JRTUpPath.refl _)))
          · exact (JRT_spine_upPath 2 (j - 1) (by omega) (by omega) (by omega)).trans
              (JRTUpPath.step (JRTUp.spine_to_word j hj7 hjD hj8 w hlen_w) (JRTUpPath.refl _))
        have hlD1 : w.letters.length ≤ max 1 ((D - 1) / h) := by
          have := Nat.div_le_div_right (c := h) (by omega : j ≤ D - 1); omega
        exact ⟨hx_to_p2.trans hp2_to_v,
               (JRT_word_repeat_upPath j (D - 1) hj7 (by omega) (Nat.le_refl _) hlen_w hlD1).trans
                 (JRTUpPath.step (JRTUp.word_to_top _ (by omega) (Nat.le_refl _) w hlD1) (JRTUpPath.refl _))⟩
      by_cases hhigh : ∃ v ∈ allRWordVerts L R T, h ≤ D - v.rank ∧ 1 ≤ C₃ v
      · -- Reverse high-rank shortcut: single helper path from `p_D` through `v` to `x_a`!
        rcases hhigh with ⟨v, hv_in, hvr, hvC⟩
        rcases hall_rword v hv_in with ⟨j, hj7, hjD, w, hlen_w, rfl⟩
        dsimp only [JRTVert.rank] at hvr
        rcases hword_up_from_x j hj7 hjD w hlen_w with ⟨hp1, hp2⟩
        rcases hp1.concat_through_rev hL hR hp2 with ⟨fullR, hndF, hchF, hlenF, hlastF, hvlt, hvat⟩
        have hr_len : fullR.length = D := by dsimp only [pDR, JRTVert.rank] at hlenF; omega
        have hidx_eq : (pDR L R T hL hR).rank - (.word j hj7 hjD w hlen_w : JRTVert L R T).rank = D - j := rfl
        have hvlt' : D - j < (pDR L R T hL hR :: fullR).length := hidx_eq ▸ hvlt
        have hvat' : (pDR L R T hL hR :: fullR)[D - j]'hvlt' = .word j hj7 hjD w hlen_w := by
          simpa only [hidx_eq] using hvat
        rcases path_push fullR (pDR L R T hL hR) C₃ hndF hchF with ⟨C₄, hr4, _, hdel⟩
        rw [hlastF, hr_len] at hdel
        have hpw_ge : bD + 2 ^ (D - j) ≤ pathWeight C₃ (pDR L R T hL hR :: fullR) := by
          cases hfr : fullR with
          | nil => rw [hfr] at hr_len; simp at hr_len; omega
          | cons u us =>
            have hidx := pathWeight_ge_of_idx (C := C₃) (u :: us) (D - j - 1) (by rw [hfr] at hvlt'; simp at hvlt' ⊢; omega)
            have hget : (u :: us)[D - j - 1]'(by rw [hfr] at hvlt'; simp at hvlt' ⊢; omega) = .word j hj7 hjD w hlen_w := by
              have h1 : (pDR L R T hL hR :: u :: us)[D - j]'(by rw [← hfr]; exact hvlt') = .word j hj7 hjD w hlen_w := by
                simpa [hfr] using hvat'
              have h2 : (D - j - 1) + 1 = D - j := by omega
              have h3 : (pDR L R T hL hR :: u :: us)[(D - j - 1) + 1]'(by rw [h2, ← hfr]; exact hvlt') = (u :: us)[D - j - 1]'(by rw [hfr] at hvlt'; simp at hvlt' ⊢; omega) := rfl
              rw [← h3]
              simpa only [h2] using h1
            rw [hget] at hidx
            have hmul : 2 ^ (D - j - 1) ≤ C₃ (.word j hj7 hjD w hlen_w) * 2 ^ (D - j - 1) := by
              calc 2 ^ (D - j - 1) = 1 * 2 ^ (D - j - 1) := (Nat.one_mul _).symm
                _ ≤ _ := Nat.mul_le_mul_right _ hvC
            have h2d : 2 * 2 ^ (D - j - 1) = 2 ^ (D - j) :=
              (pow2_split_add (by omega : D - j = (D - j - 1) + 1)).symm
            simp only [pathWeight]; dsimp only [bD]; omega
        have hpow_h : 2 ^ h ≤ 2 ^ (D - j) := Nat.pow_le_pow_right (by omega) hvr
        have hdiv : 1 ≤ pathWeight C₃ (pDR L R T hL hR :: fullR) / 2 ^ D := by
          rw [Nat.le_div_iff_mul_le (two_pow_pos _), Nat.one_mul, ← hFdef]; omega
        exact ⟨C₄, hr4, Nat.le_trans hdiv hdel⟩
      · -- Reverse Subcase 2a: every occupied word vertex has `D - v.rank < h`, hub `z = p_{D - h}`!
        let z : JRTVert L R T := .spine (D - h) (by omega) (by omega)
        have hoz_up : JRTUpPath L R T z (pDR L R T hL hR) := JRT_spine_upPath (D - h) D (by omega) (by omega) (Nat.le_refl D)
        have hzb_up : JRTUpPath L R T (.x a) z :=
          JRTUpPath.step (JRTUp.x_to_u a a (Nat.le_refl _))
            (JRTUpPath.step (JRTUp.u_to_p2 a _) (JRT_spine_upPath 2 (D - h) (by omega) (by omega) (by omega)))
        rcases (JRTUpPath.refl z).concat_through_rev hL hR hoz_up with ⟨oz_rest, hoz_nd, hoz_ch, hoz_len, hoz_last, _, _⟩
        rcases (JRTUpPath.refl (.x a)).concat_through_rev hL hR hzb_up with ⟨zb_rest, hzb_nd, hzb_ch, hzb_len, hzb_last, _, _⟩
        let toks : List (JRTVert L R T × Nat) :=
          (allRWordVerts L R T).flatMap (fun v => List.replicate (C₃ v) (v, D - v.rank))
        have htoks_len : toks.length = r := by
          rw [← total_const_one]; simp only [toks, total_flatMap]
          apply total_congr; intro v _; rw [total_const_one, List.length_replicate]
        have htoks_sub : boardLe (tokenBoard toks) C₃ := by
          have haux : ∀ (ws : List (JRTVert L R T)) (x : JRTVert L R T), ws.Nodup →
              tokenBoard (ws.flatMap (fun v => List.replicate (C₃ v) (v, D - v.rank))) x =
              if x ∈ ws then C₃ x else 0 := by
            intro ws x hnd
            have htb_app : ∀ (l₁ l₂ : List (JRTVert L R T × Nat)),
                tokenBoard (l₁ ++ l₂) x = tokenBoard l₁ x + tokenBoard l₂ x := by
              intro l₁ l₂; induction l₁ with | nil => simp [tokenBoard] | cons p t ih => simp [tokenBoard, boardAdd, ih, Nat.add_assoc]
            have htb_rep : ∀ (n : Nat) (v : JRTVert L R T) (d0 : Nat),
                tokenBoard (List.replicate n (v, d0)) x = if x = v then n else 0 := by
              intro n v d0; induction n with
              | zero => simp [tokenBoard]
              | succ s ih => simp only [List.replicate_succ, tokenBoard, boardAdd, unitBoard, ih]; by_cases h : x = v <;> simp [h] <;> omega
            induction ws with
            | nil => simp [tokenBoard]
            | cons v rest ih =>
              rw [List.nodup_cons] at hnd; rw [List.flatMap_cons, htb_app, htb_rep, ih hnd.2]
              by_cases h : x = v
              · subst h; simp [hnd.1]
              · simp [h]
          intro x; rw [haux (allRWordVerts L R T) x (allRWordVerts_nodup L R T)]; split <;> omega
        have htoks_wsum : 2 * r ≤ BipartiteBalance.total toks (fun p => 2 ^ p.2) := by
          have h2 : ∀ p ∈ toks, 2 ≤ 2 ^ p.2 := by
            intro p hp; simp only [toks, List.mem_flatMap, List.mem_replicate] at hp
            rcases hp with ⟨v, hv_in, _, rfl⟩
            rcases hall_rword v hv_in with ⟨j, _, hjD, _, _, rfl⟩
            exact Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by dsimp [JRTVert.rank]; omega))
          have h1 : BipartiteBalance.total toks (fun _ => 2 * 1) ≤ BipartiteBalance.total toks (fun p => 2 ^ p.2) :=
            total_le_total toks _ _ h2
          rw [total_scale_left, total_const_one, htoks_len] at h1; exact h1
        have htoks_paths : ∀ p ∈ toks, 1 ≤ p.2 ∧ p.2 ≤ h ∧
            ∃ rest : List (JRTVert L R T), (pDR L R T hL hR :: rest).Nodup ∧ AdjChain G (pDR L R T hL hR :: rest) ∧
              rest.length = h ∧ (pDR L R T hL hR :: rest).getLast (by simp) = z ∧
              ∃ hr : p.2 < (pDR L R T hL hR :: rest).length, (pDR L R T hL hR :: rest)[p.2]'hr = p.1 := by
          intro p hp; simp only [toks, List.mem_flatMap, List.mem_replicate] at hp
          rcases hp with ⟨v, hv_in, hCv_ne, rfl⟩
          have hlt_h : D - v.rank < h := Classical.byContradiction fun hge =>
            hhigh ⟨v, hv_in, by omega, by omega⟩
          rcases hall_rword v hv_in with ⟨j, hj7, hjD, w, hlen_w, rfl⟩
          dsimp only [JRTVert.rank] at hlt_h ⊢
          have hz_to_v : JRTUpPath L R T z (.word j hj7 hjD w hlen_w) :=
            (JRT_spine_upPath (D - h) (j - 1) (by omega) (by omega) (by omega)).trans
              (JRTUpPath.step (JRTUp.spine_to_word j hj7 hjD (by omega) w hlen_w) (JRTUpPath.refl _))
          have hv_to_pD := (hword_up_from_x j hj7 hjD w hlen_w).2
          rcases hz_to_v.concat_through_rev hL hR hv_to_pD with ⟨rp, hndp, hchp, hlenp, hlastp, hvp, hvatp⟩
          refine ⟨by omega, by omega, rp, hndp, hchp, by dsimp only [z, pDR, JRTVert.rank] at hlenp; omega, hlastp, ?_⟩
          have hidx : (pDR L R T hL hR).rank - (.word j hj7 hjD w hlen_w : JRTVert L R T).rank = D - j := rfl
          exact ⟨hidx ▸ hvp, by simpa only [hidx] using hvatp⟩
        have htoks_len_le : toks.length ≤ 2 ^ (D - h) := by
          rw [htoks_len]
          have : 2 ^ h ≤ 2 ^ (D - h) := Nat.pow_le_pow_right (by omega) (by omega); omega
        exact hub_delivery (D := D) (f := h) (by omega)
          hoz_nd hoz_ch (by dsimp only [z, pDR, JRTVert.rank] at hoz_len; omega) hoz_last
          hzb_nd hzb_ch (by dsimp only [z, JRTVert.rank] at hzb_len; omega) hzb_last
          toks htoks_len_le
          (fun p hp => by
            simp only [toks, List.mem_flatMap, List.mem_replicate] at hp
            rcases hp with ⟨v, hv_in, _, rfl⟩
            rcases hall_rword v hv_in with ⟨_, _, _, _, _, rfl⟩
            intro heq; cases heq)
          htoks_sub htoks_paths (by dsimp only [bD] at hbD_gt; omega)
  | word j hj7 hjD w hlen =>
    exact prop_many_origin_word_target hL hR C₃ r h2r_lt hcut_ge j hj7 hjD w hlen

end ManyOriginFactor

/-! ## Section 5: Asymmetric Many-Origin Bipartite Counterexample (`thm:many-origin`) -/

section ManyOriginTheorem

noncomputable section

/-- Complementary pair predicate in `Σ^(R) × Σ^(1)`: `a.cls + b.cls = L - 1`. -/
def RComp (L R : Nat) (a : RLetter L R) (b : RLetter L 1) : Prop :=
  a.cls.val + b.cls.val = L - 1

instance (L R : Nat) (a : RLetter L R) (b : RLetter L 1) : Decidable (RComp L R a b) :=
  inferInstanceAs (Decidable (a.cls.val + b.cls.val = L - 1))

/-- Rank-8 single-letter word vertex `[8, a]` in `J(R, T)`. -/
def rword8 {L R T : Nat} (hL : 4 ≤ L) (hR : 1 ≤ R) (a : RLetter L R) : JRTVert L R T :=
  .word 8 (by omega) (by have := DParamR_ge hL hR; have := hParamR_ge hL hR; omega)
    (singleRWord hR a) (by simp only [singleRWord, List.length_singleton]; exact Nat.le_max_left _ _)

def rcenterVert {L R T : Nat} (hL : 4 ≤ L) (hR : 1 ≤ R) (a : RLetter L R) (b : RLetter L 1) :
    JRTVert L R T × JRTVert L 1 1 :=
  (rword8 hL hR a, rword8 hL (Nat.le_refl 1) b)

def isRCenter {L R T : Nat} (hL : 4 ≤ L) (hR : 1 ≤ R) (p : JRTVert L R T × JRTVert L 1 1) : Prop :=
  ∃ a b, RComp L R a b ∧ p = rcenterVert hL hR a b

def rprodRank {L R T : Nat} (p : JRTVert L R T × JRTVert L 1 1) : Nat := p.1.rank + p.2.rank

theorem rprodRank_valid {L R T : Nat} (hL : 4 ≤ L) (hR : 1 ≤ R) :
    ValidRank (Cart (JRTGraph L R T hL hR) (JRTGraph L 1 1 hL (Nat.le_refl 1))) rprodRank := by
  intro p q hadj
  rcases hadj with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · rcases JRT_rank_valid hL (Nat.le_refl 1) p.2 q.2 h2 with hu | hd
    · left; unfold rprodRank; rw [h1, hu]; omega
    · right; unfold rprodRank; rw [h1, hd]; omega
  · rcases JRT_rank_valid hL hR p.1 q.1 h1 with hu | hd
    · left; unfold rprodRank; rw [h2, hu]; omega
    · right; unfold rprodRank; rw [h2, hd]; omega

theorem rword8_inj {L R T : Nat} {hL : 4 ≤ L} {hR : 1 ≤ R} {a₁ a₂ : RLetter L R}
    (h : rword8 (T := T) hL hR a₁ = rword8 hL hR a₂) : a₁ = a₂ := by
  unfold rword8 at h; cases h; rfl

theorem rcenterVert_inj {L R T : Nat} {hL : 4 ≤ L} {hR : 1 ≤ R}
    {a₁ a₂ : RLetter L R} {b₁ b₂ : RLetter L 1}
    (h : rcenterVert (T := T) hL hR a₁ b₁ = rcenterVert hL hR a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  unfold rcenterVert at h
  exact ⟨rword8_inj (Prod.mk.inj h).1, rword8_inj (Prod.mk.inj h).2⟩

/-- Exact count of complementary pairs for fixed `a : RLetter L R` equals `rdurNum a`. -/
theorem total_rcomp_for_left {L R : Nat} (a : RLetter L R) :
    BipartiteBalance.total (allRLetters L 1) (fun b => if RComp L R a b then 1 else 0) = rdurNum a := by
  unfold allRLetters; rw [total_flatMap]
  let c0 : Fin L := ⟨L - 1 - a.cls.val, by have := a.cls.isLt; omega⟩
  have heq : BipartiteBalance.total (finList L) (fun i =>
      BipartiteBalance.total ((finList (1 * 2 ^ i.val)).map (fun j => (⟨i, j⟩ : RLetter L 1)))
        (fun b => if RComp L R a b then 1 else 0)) =
      BipartiteBalance.total (finList L) (fun i => if i = c0 then rdurNum a else 0) := by
    apply total_congr; intro i _
    rw [total_map]
    by_cases hi : i = c0
    · subst hi; simp only [↓reduceIte]
      have hall : ∀ j ∈ finList (1 * 2 ^ c0.val), (if RComp L R a ⟨c0, j⟩ then 1 else 0) = 1 := by
        intro j _; have h1 : a.cls.val + c0.val = L - 1 := by dsimp only [c0]; have := a.cls.isLt; omega
        simp [RComp, h1]
      rw [total_congr _ _ (fun _ => 1) hall, total_const_one, finList_length]; simp [c0, rdurNum]
    · simp only [hi, ↓reduceIte]
      apply total_eq_zero_of_all_zero; intro j _
      have hne : ¬ RComp L R a ⟨i, j⟩ := by
        intro hc; apply hi; apply Fin.ext; dsimp only [c0, RComp] at hc ⊢; have := a.cls.isLt; omega
      simp [hne]
  rw [heq, total_ite_eq (finList_nodup L) (mem_finList c0)]

/-- Exact count of complementary pairs for fixed `b : RLetter L 1` equals `R * rdurNum b`. -/
theorem total_rcomp_for_right {L R : Nat} (b : RLetter L 1) :
    BipartiteBalance.total (allRLetters L R) (fun a => if RComp L R a b then 1 else 0) = R * rdurNum b := by
  unfold allRLetters; rw [total_flatMap]
  let c0 : Fin L := ⟨L - 1 - b.cls.val, by have := b.cls.isLt; omega⟩
  have heq : BipartiteBalance.total (finList L) (fun i =>
      BipartiteBalance.total ((finList (R * 2 ^ i.val)).map (fun j => (⟨i, j⟩ : RLetter L R)))
        (fun a => if RComp L R a b then 1 else 0)) =
      BipartiteBalance.total (finList L) (fun i => if i = c0 then R * rdurNum b else 0) := by
    apply total_congr; intro i _
    rw [total_map]
    by_cases hi : i = c0
    · subst hi; simp only [↓reduceIte]
      have hall : ∀ j ∈ finList (R * 2 ^ c0.val), (if RComp L R ⟨c0, j⟩ b then 1 else 0) = 1 := by
        intro j _; have h1 : c0.val + b.cls.val = L - 1 := by dsimp only [c0]; have := b.cls.isLt; omega
        simp [RComp, h1]
      rw [total_congr _ _ (fun _ => 1) hall, total_const_one, finList_length]; rfl
    · simp only [hi, ↓reduceIte]
      apply total_eq_zero_of_all_zero; intro j _
      have hne : ¬ RComp L R ⟨i, j⟩ b := by
        intro hc; apply hi; apply Fin.ext; dsimp only [c0, RComp] at hc ⊢; have := b.cls.isLt; omega
      simp [hne]
  rw [heq, total_ite_eq (finList_nodup L) (mem_finList c0)]

/-- Total number of complementary pairs `(a, b) ∈ Σ^(R) × Σ^(1)` equals `L * BParamR L R`! -/
theorem total_rcomp_pairs (L R : Nat) :
    BipartiteBalance.total (allRLetters L R) (fun a =>
      BipartiteBalance.total (allRLetters L 1) (fun b => if RComp L R a b then 1 else 0)) =
    L * BParamR L R := by
  have h1 : BipartiteBalance.total (allRLetters L R) (fun a =>
      BipartiteBalance.total (allRLetters L 1) (fun b => if RComp L R a b then 1 else 0)) =
      BipartiteBalance.total (allRLetters L R) rdurNum :=
    total_congr _ _ _ (fun a _ => total_rcomp_for_left a)
  rw [h1]; unfold allRLetters; rw [total_flatMap]
  have h2 : BipartiteBalance.total (finList L) (fun i =>
      BipartiteBalance.total ((finList (R * 2 ^ i.val)).map (fun j => (⟨i, j⟩ : RLetter L R))) rdurNum) =
      BipartiteBalance.total (finList L) (fun _ => 1 * BParamR L R) := by
    apply total_congr; intro i _
    rw [total_map]
    have hconst : BipartiteBalance.total (finList (R * 2 ^ i.val)) (fun _ => 1 * 2 ^ (L - 1 - i.val)) =
        (R * 2 ^ i.val) * 2 ^ (L - 1 - i.val) := by
      rw [total_scale_right, total_const_one, finList_length]
    have heq : BipartiteBalance.total (finList (R * 2 ^ i.val)) (fun j => rdurNum (⟨i, j⟩ : RLetter L R)) =
        (R * 2 ^ i.val) * 2 ^ (L - 1 - i.val) := by
      simpa [rdurNum, Nat.one_mul] using hconst
    rw [heq, Nat.one_mul, Nat.mul_assoc, ← Nat.pow_add]
    unfold BParamR; congr 2; have := i.isLt; omega
  rw [h2, total_scale_right, total_const_one, finList_length]

/-- Every word `w : RWord L R` covers at most `BParamR L R` complementary pairs in `Σ^(1)`. -/
theorem rword_left_comp_le {L R : Nat} (w : RWord L R) :
    BipartiteBalance.total (allRLetters L R) (fun a =>
      BipartiteBalance.total (allRLetters L 1) (fun b => if RComp L R a b ∧ a ∈ w.letters then 1 else 0)) ≤
    BParamR L R := by
  have h1 : BipartiteBalance.total (allRLetters L R) (fun a =>
      BipartiteBalance.total (allRLetters L 1) (fun b => if RComp L R a b ∧ a ∈ w.letters then 1 else 0)) =
      BipartiteBalance.total (allRLetters L R) (fun a => if a ∈ w.letters then rdurNum a else 0) := by
    apply total_congr; intro a _
    by_cases ha : a ∈ w.letters
    · have hc := total_rcomp_for_left a
      simpa [ha] using hc
    · simp [ha]; exact total_eq_zero_of_all_zero _ _ (fun _ _ => rfl)
  rw [h1]
  have hsum_w : BipartiteBalance.total (allRLetters L R) (fun a => if a ∈ w.letters then rdurNum a else 0) = rdurSum w.letters := by
    have haux : ∀ (ls : List (RLetter L R)), ls.Nodup → (∀ x ∈ ls, x ∈ allRLetters L R) →
        BipartiteBalance.total (allRLetters L R) (fun a => if a ∈ ls then rdurNum a else 0) = rdurSum ls := by
      intro ls; induction ls with
      | nil => intro _ _; simp [rdurSum]; exact total_eq_zero_of_all_zero _ _ (fun _ _ => rfl)
      | cons x r ih =>
        intro hnd hsub; rw [List.nodup_cons] at hnd
        have hsplit : BipartiteBalance.total (allRLetters L R) (fun a => if a ∈ x :: r then rdurNum a else 0) =
            BipartiteBalance.total (allRLetters L R) (fun a => (if a = x then rdurNum x else 0) + (if a ∈ r then rdurNum a else 0)) := by
          apply total_congr; intro a _
          by_cases hax : a = x
          · subst hax; simp [hnd.1]
          · simp [hax]
        rw [hsplit, total_add_fn, total_ite_eq (allRLetters_nodup L R) (hsub x (List.Mem.head r)),
            ih hnd.2 (fun y hy => hsub y (List.Mem.tail x hy))]
        rfl
    exact haux w.letters w.nodup (fun a _ => mem_allRLetters a)
  rw [hsum_w]; exact w.dur_le

/-- Every word `w : RWord L 1` covers at most `BParamR L R` complementary pairs in `Σ^(R)`. -/
theorem rword_right_comp_le {L R : Nat} (w : RWord L 1) :
    BipartiteBalance.total (allRLetters L R) (fun a =>
      BipartiteBalance.total (allRLetters L 1) (fun b => if RComp L R a b ∧ b ∈ w.letters then 1 else 0)) ≤
    BParamR L R := by
  have hswap : ∀ (l₁ : List (RLetter L R)) (l₂ : List (RLetter L 1)) (f : RLetter L R → RLetter L 1 → Nat),
      BipartiteBalance.total l₁ (fun a => BipartiteBalance.total l₂ (fun b => f a b)) =
      BipartiteBalance.total l₂ (fun b => BipartiteBalance.total l₁ (fun a => f a b)) := by
    intro l₁ l₂ f; induction l₁ with
    | nil => simp; exact (total_eq_zero_of_all_zero l₂ _ (fun _ _ => rfl)).symm
    | cons a r ih =>
      rw [total_cons, ih, ← total_add_fn]
      apply total_congr; intro b _; rw [total_cons]
  rw [hswap]
  have h1 : BipartiteBalance.total (allRLetters L 1) (fun b =>
      BipartiteBalance.total (allRLetters L R) (fun a => if RComp L R a b ∧ b ∈ w.letters then 1 else 0)) =
      BipartiteBalance.total (allRLetters L 1) (fun b => if b ∈ w.letters then R * rdurNum b else 0) := by
    apply total_congr; intro b _
    by_cases hb : b ∈ w.letters
    · have hc := total_rcomp_for_right (R := R) b
      simpa [hb] using hc
    · simp [hb]; exact total_eq_zero_of_all_zero _ _ (fun _ _ => rfl)
  rw [h1]
  have hsum_w : BipartiteBalance.total (allRLetters L 1) (fun b => if b ∈ w.letters then R * rdurNum b else 0) = R * rdurSum w.letters := by
    have haux : ∀ (ls : List (RLetter L 1)), ls.Nodup → (∀ x ∈ ls, x ∈ allRLetters L 1) →
        BipartiteBalance.total (allRLetters L 1) (fun b => if b ∈ ls then R * rdurNum b else 0) = R * rdurSum ls := by
      intro ls; induction ls with
      | nil => intro _ _; simp [rdurSum]; exact total_eq_zero_of_all_zero _ _ (fun _ _ => rfl)
      | cons x r ih =>
        intro hnd hsub; rw [List.nodup_cons] at hnd
        have hsplit : BipartiteBalance.total (allRLetters L 1) (fun b => if b ∈ x :: r then R * rdurNum b else 0) =
            BipartiteBalance.total (allRLetters L 1) (fun b => (if b = x then R * rdurNum x else 0) + (if b ∈ r then R * rdurNum b else 0)) := by
          apply total_congr; intro b _
          by_cases hbx : b = x
          · subst hbx; simp [hnd.1]
          · simp [hbx]
        rw [hsplit, total_add_fn, total_ite_eq (allRLetters_nodup L 1) (hsub x (List.Mem.head r)),
            ih hnd.2 (fun y hy => hsub y (List.Mem.tail x hy))]
        simp [rdurSum, Nat.mul_add]
    exact haux w.letters w.nodup (fun b _ => mem_allRLetters b)
  rw [hsum_w]
  have hw := w.dur_le; unfold BParamR at hw ⊢
  have hmul := Nat.mul_le_mul_left R hw
  simpa only [Nat.one_mul] using hmul

/-- Letter persistence along strictly increasing paths in `J(R, T)`:
    any `JRTUpPath` from `[j, w]` with `a ∈ w.letters` to a vertex `v` of rank `< D` lands on a word vertex containing `a`! -/
theorem JRTUpPath_word_letter_persist {L R T : Nat} (hL : 4 ≤ L) (hR : 1 ≤ R)
    {u v : JRTVert L R T} (hp : JRTUpPath L R T u v) :
    ∀ {a : RLetter L R},
      (∃ j hj7 hjD w hlen, u = .word j hj7 hjD w hlen ∧ a ∈ w.letters) →
      v.rank < DParamR L R →
      ∃ j' hj7' hjD' w' hlen', v = .word j' hj7' hjD' w' hlen' ∧ a ∈ w'.letters := by
  induction hp with
  | refl _ => intro _ hu _; exact hu
  | @step x y z hxy hrest ih =>
    intro a hu hz
    rcases hu with ⟨j, hj7, hjD, w, hlen, hx_eq, ha⟩
    subst hx_eq
    cases hxy with
    | word_to_top _ _ _ _ _ =>
      have hge : DParamR L R ≤ z.rank := by
        rcases hrest.to_chain hL hR with ⟨_, _, _, hl, _, _, _⟩
        have hrTop : (JRTVert.spine (DParamR L R) (by have := DParamR_ge hL hR; have := hParamR_ge hL hR; omega) (Nat.le_refl _) : JRTVert L R T).rank = DParamR L R := rfl
        rw [hrTop] at hl; omega
      omega
    | word_repeat _ _ hjD' _ _ hlen₂ =>
      exact ih ⟨j + 1, by omega, hjD', w, hlen₂, rfl, ha⟩ hz
    | word_insert _ _ hjD' _ w₂ _ hlen₂ hins =>
      have ha2 : a ∈ w₂.letters := by
        rcases hins with ⟨pre, post, c, h1, h2⟩
        rw [h1] at ha; rw [h2]; simp only [List.mem_append, List.mem_cons] at ha ⊢
        rcases ha with h | h; exact Or.inl h; exact Or.inr (Or.inr h)
      exact ih ⟨j + 1, by omega, hjD', w₂, hlen₂, rfl, ha2⟩ hz

/-- Unique characterization of neighbors of `[8, a]` in `J(R, T)`: ONLY `[7, a]` and `[9, a]`! -/
theorem JRT_rword8_adj_iff {L R T : Nat} (hL : 4 ≤ L) (hR : 1 ≤ R) (a : RLetter L R) (v : JRTVert L R T) :
    (JRTGraph L R T hL hR).adj (rword8 hL hR a) v →
    ∃ (j : Nat) (hj7 : 7 ≤ j) (hjD : j ≤ DParamR L R - 1) (hlen : (singleRWord hR a).letters.length ≤ max 1 (j / hParamR L R)),
      (j = 7 ∨ j = 9) ∧ v = .word j hj7 hjD (singleRWord hR a) hlen := by
  have hh := hParamR_ge hL hR; have hD := DParamR_ge hL hR
  generalize hu_eq : rword8 (T := T) hL hR a = u
  rintro (hup | hdn)
  · cases hup with
    | x_to_u _ _ _ => simp [rword8] at hu_eq
    | u_to_p2 _ _ => simp [rword8] at hu_eq
    | spine_step _ _ _ => simp [rword8] at hu_eq
    | spine_to_word _ _ _ _ _ _ => simp [rword8] at hu_eq
    | word_to_top _ _ _ _ _ =>
      have hr := congrArg JRTVert.rank hu_eq; simp [rword8, JRTVert.rank] at hr; omega
    | word_repeat j hj7 hjD w hlen₁ hlen₂ =>
      have hj8 : j = 8 := by have hr := congrArg JRTVert.rank hu_eq; simpa [rword8, JRTVert.rank] using hr.symm
      subst hj8
      have hweq : w = singleRWord hR a := by unfold rword8 at hu_eq; cases hu_eq; rfl
      subst hweq
      exact ⟨9, by omega, by omega, hlen₂, Or.inr rfl, rfl⟩
    | word_insert j hj7 hjD w₁ w₂ hlen₁ hlen₂ hins =>
      have hj8 : j = 8 := by have hr := congrArg JRTVert.rank hu_eq; simpa [rword8, JRTVert.rank] using hr.symm
      subst hj8
      have hweq : w₁ = singleRWord hR a := by unfold rword8 at hu_eq; cases hu_eq; rfl
      subst hweq
      have hlen2 : w₂.letters.length = 2 := by rw [hins.length_eq]; rfl
      have hdiv : 9 / hParamR L R = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv, hlen2] at hlen₂
  · cases hdn with
    | x_to_u _ _ _ => simp [rword8] at hu_eq
    | u_to_p2 _ _ => simp [rword8] at hu_eq
    | spine_step _ _ _ => simp [rword8] at hu_eq
    | spine_to_word j _ _ hj8 _ _ =>
      have hj8' : j = 8 := by have hr := congrArg JRTVert.rank hu_eq; simpa [rword8, JRTVert.rank] using hr.symm
      exact absurd hj8' hj8
    | word_to_top _ _ _ _ _ => simp [rword8] at hu_eq
    | word_repeat j hj7 hjD w hlen₁ hlen₂ =>
      have hj7' : j = 7 := by have hr := congrArg JRTVert.rank hu_eq; simp [rword8, JRTVert.rank] at hr; omega
      subst hj7'
      have hweq : w = singleRWord hR a := by unfold rword8 at hu_eq; cases hu_eq; rfl
      subst hweq
      exact ⟨7, hj7, by omega, hlen₁, Or.inl rfl, rfl⟩
    | word_insert j hj7 hjD w₁ w₂ hlen₁ hlen₂ hins =>
      have hj7' : j = 7 := by have hr := congrArg JRTVert.rank hu_eq; simp [rword8, JRTVert.rank] at hr; omega
      subst hj7'
      have hweq : w₂ = singleRWord hR a := by unfold rword8 at hu_eq; cases hu_eq; rfl
      subst hweq
      have hlen1 := hins.length_eq
      have hne := w₁.ne_nil
      cases h : w₁.letters with
      | nil => exact absurd h hne
      | cons _ _ => simp [singleRWord, h] at hlen1

/-- Explicit losing board `XMany` on `J(R, T) □ J(1, 1)` for `thm:many-origin`:
    places `3` pebbles at every complementary center `([8, a], [8, b])` and divides `P0`
    as evenly as possible (`P0 / T` or `P0 / T + 1`) across the `T` rank-0 sites `(x_0, x_0), …, (x_{T-1}, x_0)`. -/
def XMany {L R T : Nat} (hL : 4 ≤ L) (hR : 1 ≤ R) (P0 : Nat) :
    Board (JRTVert L R T × JRTVert L 1 1) := fun p =>
  match p with
  | (.x a, .x _) => P0 / T + (if a.val < P0 % T then 1 else 0)
  | _ => if @decide (isRCenter hL hR p) (Classical.propDecidable _) then 3 else 0

/-- **Theorem `thm:many-origin`** (Appendix A of `main.tex`):
    For all `L ≥ 2^21` and `T ≥ 1`, let `H = J(1, 1)` (`Q = π(H) = 2^E`), `R = (T * Q)^2`,
    `G = J(R, T)` (`P = 2^D + 4T ≥ π(G)`), `M = L * R * 2^(L - 1)`, and `P_0 = P * Q - 3 * M`.
    Then:
    1. `G` and `H` are finite connected bipartite graphs with `deg_G(x_a) = T - a.val` (pairwise distinct),
       `HasExactPrice H Q`, and `HasUpperPrice G P`;
    2. `XMany` has exact mass `P * Q`, places `3` pebbles on each complementary center `([8, a], [8, b])`,
       divides `P_0` nearly evenly across `(x_0, x_0), …, (x_{T-1}, x_0)` (every pile `≥ P_0 / T > 2`),
       and is `0` everywhere else;
    3. `¬ Solves (Cart G H) XMany (pD, pE)` (hence `π(G □ H) ≥ P * Q + 1 > π(G) * π(H)`).
    4. Moreover, if `T = 2^k` is any power of 2, then `T ∣ P_0`, so all `T` rank-0 sites receive
       the exact same pile `P_0 / T`! -/
theorem thm_many_origin {L T : Nat} (hL21 : 2 ^ 21 ≤ L) (hT : 1 ≤ T) :
    let hL : 4 ≤ L := by have : 2 ^ 21 = 2097152 := rfl; omega
    let E := DParamR L 1
    let Q := FParamR L 1
    let R := (T * Q) ^ 2
    let hR : 1 ≤ R := by
      have hQ : 1 ≤ Q := two_pow_pos E
      have hTQ : 1 ≤ T * Q := Nat.mul_pos hT hQ
      dsimp only [R]; rw [Nat.pow_two]; exact Nat.mul_pos hTQ hTQ
    let H := JRTGraph L 1 1 hL (Nat.le_refl 1)
    let G := JRTGraph L R T hL hR
    let P := FParamR L R + 4 * T
    let M := L * BParamR L R
    let P0 := P * Q - 3 * M
    let X := XMany (T := T) hL hR P0
    Connected G ∧ Bipartite G ∧ Connected H ∧ Bipartite H ∧
    (∀ a : Fin T, (G.verts.filter (fun v => @decide (G.adj (.x a) v) (Classical.propDecidable _))).length = T - a.val) ∧
    HasExactPrice H Q ∧ HasUpperPrice G P ∧
    mass (Cart G H) X = P * Q ∧
    (∀ a : Fin T, 2 < X (.x a, .x ⟨0, Nat.zero_lt_one⟩) ∧
      X (.x a, .x ⟨0, Nat.zero_lt_one⟩) = P0 / T + (if a.val < P0 % T then 1 else 0)) ∧
    (∀ a b, RComp L R a b → X (rcenterVert hL hR a b) = 3) ∧
    (∀ k : Nat, T = 2 ^ k → P0 % T = 0) ∧
    ¬ Solves (Cart G H) X (pDR L R T hL hR, pDR L 1 1 hL (Nat.le_refl 1)) := by
  have h21 : 2 ^ 21 = 2097152 := rfl
  have hL : 4 ≤ L := by omega
  let E := DParamR L 1
  let Q := FParamR L 1
  have hQ_pos : 1 ≤ Q := two_pow_pos E
  let R := (T * Q) ^ 2
  have hR : 1 ≤ R := by
    have hTQ : 1 ≤ T * Q := Nat.mul_pos hT hQ_pos
    dsimp only [R]; rw [Nat.pow_two]; exact Nat.mul_pos hTQ hTQ
  let H := JRTGraph L 1 1 hL (Nat.le_refl 1)
  let G := JRTGraph L R T hL hR
  let D := DParamR L R
  let F := FParamR L R
  let P := F + 4 * T
  let B0 := BParamR L R
  let M := L * B0
  let U := UParam
  let d := D + E
  let P0 := P * Q - 3 * M
  let X := XMany (T := T) hL hR P0
  have hm8 : 8 ≤ mParamR L R := mParamR_ge_eight hL hR
  have hh256 : 256 ≤ hParamR L R := hParamR_ge hL hR
  have hDge : 11 * hParamR L R ≤ D := DParamR_ge hL hR
  have hEge : 11 * hParamR L 1 ≤ E := DParamR_ge hL (Nat.le_refl 1)
  have hh1 : 256 ≤ hParamR L 1 := hParamR_ge hL (Nat.le_refl 1)
  -- Key arithmetic bounds:
  -- 1. `4 * T * Q < B0`
  have h4TQ_lt_B0 : 4 * T * Q < B0 := by
    have hTQ_le_R : T * Q ≤ R := by
      dsimp only [R]; rw [Nat.pow_two]; exact Nat.le_mul_self (T * Q)
    have h4_lt : 4 < 2 ^ (L - 1) := by
      have h1 : 2 ^ 20 ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 4 < 2 ^ 20 := by decide
      omega
    have hTQ_pos : 0 < T * Q := Nat.mul_pos hT hQ_pos
    calc 4 * T * Q = (T * Q) * 4 := by rw [Nat.mul_assoc, Nat.mul_comm 4 (T * Q)]
      _ < (T * Q) * 2 ^ (L - 1) := Nat.mul_lt_mul_of_pos_left h4_lt hTQ_pos
      _ ≤ R * 2 ^ (L - 1) := Nat.mul_le_mul_right _ hTQ_le_R
  -- 2. `24 * U < L` (hence `24 * U < 3 * L` and `24 * U + 1 ≤ 3 * L`)
  have h24U_lt_L : 24 * U < L := by unfold U UParam; omega
  -- 3. `4 * T * Q + 3 * M * U < 2 ^ (d - 3)`
  have hMU_lt : 4 * T * Q + 3 * M * U < 2 ^ (d - 3) := by
    -- `M = L * R * 2^(L - 1) ≤ m * m` since `L * R ≤ m` and `2^(L - 1) ≤ m`!
    have hL_lt : L < 2 ^ L - 1 := by
      have h1 : L + 1 < 2 ^ L := by
        have hlt := lt_two_pow (L - 1)
        have hp : 2 ^ L = 2 * 2 ^ (L - 1) := pow2_split_add (by omega : L = (L - 1) + 1)
        have hpos : 2 ≤ 2 ^ (L - 1) := Nat.le_trans (by decide : 2 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      omega
    have hLR_le_m : L * R ≤ mParamR L R := by
      unfold mParamR; rw [Nat.mul_comm L R]; exact Nat.mul_le_mul_left R (Nat.le_of_lt hL_lt)
    have h2L1_le_m : 2 ^ (L - 1) ≤ mParamR L R := by
      unfold mParamR
      have h1 : 2 ^ (L - 1) ≤ 2 ^ L - 1 := by
        have hp : 2 ^ L = 2 * 2 ^ (L - 1) := pow2_split_add (by omega : L = (L - 1) + 1)
        have hpos : 1 ≤ 2 ^ (L - 1) := two_pow_pos _
        omega
      have h2 : 1 * (2 ^ L - 1) ≤ R * (2 ^ L - 1) := Nat.mul_le_mul_right _ hR
      omega
    have hM_le_msq : M ≤ mParamR L R * mParamR L R := by
      have hMeq : M = (L * R) * 2 ^ (L - 1) := by dsimp only [M, B0, BParamR]; rw [Nat.mul_assoc]
      rw [hMeq]; exact Nat.mul_le_mul hLR_le_m h2L1_le_m
    have hmsq_lt : mParamR L R * mParamR L R ≤ 2 ^ (2 * mParamR L R) := by
      have h1 : mParamR L R ≤ 2 ^ mParamR L R := Nat.le_of_lt (lt_two_pow _)
      calc mParamR L R * mParamR L R ≤ 2 ^ mParamR L R * 2 ^ mParamR L R := Nat.mul_le_mul h1 h1
        _ = 2 ^ (mParamR L R + mParamR L R) := (Nat.pow_add 2 _ _).symm
        _ = 2 ^ (2 * mParamR L R) := by congr 1; omega
    have h4U : 4 * U = 2 ^ 18 := by unfold U UParam; rfl
    have hB0_le_MU : B0 ≤ M * U := by
      have h1 : 1 * B0 ≤ L * B0 := Nat.mul_le_mul_right B0 (by omega)
      have h2 : M * 1 ≤ M * U := Nat.mul_le_mul_left M (by unfold U UParam; omega)
      omega
    have h4MU_lt : 4 * M * U < 2 ^ (d - 3) := by
      have hrew : 4 * M * U = (4 * U) * M := by rw [Nat.mul_comm (4 * M) U, ← Nat.mul_assoc, Nat.mul_comm U 4, Nat.mul_assoc]
      rw [hrew, h4U]
      have h1 : 2 ^ 18 * M ≤ 2 ^ (18 + 2 * mParamR L R) := by
        rw [Nat.pow_add]; exact Nat.mul_le_mul_left (2 ^ 18) (Nat.le_trans hM_le_msq hmsq_lt)
      have hexp : 18 + 2 * mParamR L R < d - 3 := by
        have hsq : 8 * mParamR L R ≤ mParamR L R * mParamR L R := Nat.mul_le_mul_right _ hm8
        have hh_eq : hParamR L R = 4 * (mParamR L R * mParamR L R) := by unfold hParamR; rw [Nat.pow_two]
        omega
      exact Nat.lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by omega) hexp)
    have h3a : 3 * M * U = 3 * (M * U) := Nat.mul_assoc 3 M U
    have h4a : 4 * M * U = 4 * (M * U) := Nat.mul_assoc 4 M U
    omega
  -- 4. Exact identities `P * Q = 2^d + 4 * T * Q`, `3 * M < 2^d`, `P0 ≥ 3 * T`!
  have hPQ_eq : P * Q = 2 ^ d + 4 * T * Q := by
    dsimp only [P, F, Q, d, FParamR]; rw [Nat.add_mul, Nat.pow_add]
  have h2d_split : 2 ^ d = 8 * 2 ^ (d - 3) := pow2_split_add (by omega : d = (d - 3) + 3)
  have h3M_lt : 3 * M < 2 ^ (d - 3) := by
    have hU : 1 ≤ U := by unfold U UParam; omega
    have h1 : 3 * M * 1 ≤ 3 * M * U := Nat.mul_le_mul_left (3 * M) hU
    omega
  have hP0_add : P0 + 3 * M = P * Q := by dsimp only [P0]; omega
  have hP0_ge_3T : 3 * T ≤ P0 := by
    have hTQ_le : T ≤ 4 * T * Q := by
      have : 1 * 1 ≤ 4 * Q := Nat.mul_le_mul (by omega) hQ_pos
      calc T = T * 1 := (Nat.mul_one T).symm
        _ ≤ T * (4 * Q) := Nat.mul_le_mul_left T this
        _ = 4 * T * Q := by rw [← Nat.mul_assoc, Nat.mul_comm T 4]
    omega
  -- 5. Power-of-2 divisibility: if `T = 2 ^ k`, then `P0 % T = 0`!
  have hpow2_div : ∀ k : Nat, T = 2 ^ k → P0 % T = 0 := by
    intro k hTk
    have hT_le_R : T ≤ R := by
      have hTQ : T ≤ T * Q := Nat.le_mul_of_pos_right T hQ_pos
      have hRge : T * Q ≤ R := by dsimp only [R]; rw [Nat.pow_two]; exact Nat.le_mul_self _
      omega
    have hk_lt_D : k < D := by
      have hk_lt_T : k < T := by rw [hTk]; exact lt_two_pow k
      have hR_le_m : R ≤ mParamR L R := by
        unfold mParamR; exact Nat.le_mul_of_pos_right R (by have := mParam_ge_eight hL; unfold mParam at this; omega)
      have hm_le_h : mParamR L R ≤ hParamR L R := by
        unfold hParamR; rw [Nat.pow_two]; have := Nat.le_mul_self (mParamR L R); omega
      omega
    have hdvd_F : T ∣ F := by
      rw [hTk]; dsimp only [F, FParamR]
      refine ⟨2 ^ (D - k), ?_⟩
      rw [← Nat.pow_add]; congr 1; omega
    have hdvd_P : T ∣ P := Nat.dvd_add hdvd_F ⟨4, Nat.mul_comm 4 T⟩
    have hdvd_PQ : T ∣ P * Q := by rcases hdvd_P with ⟨c, hc⟩; exact ⟨c * Q, by rw [hc, Nat.mul_assoc]⟩
    have hdvd_R : T ∣ R := by
      dsimp only [R]; rw [Nat.pow_two]
      exact ⟨Q * (T * Q), Nat.mul_assoc T Q (T * Q)⟩
    have hdvd_3M : T ∣ 3 * M := by
      dsimp only [M, B0, BParamR]
      rcases hdvd_R with ⟨c, hc⟩
      refine ⟨3 * L * c * 2 ^ (L - 1), ?_⟩
      rw [hc]
      calc 3 * (L * (T * c * 2 ^ (L - 1))) = 3 * (L * (T * (c * 2 ^ (L - 1)))) := by rw [Nat.mul_assoc T c _]
        _ = 3 * (T * (L * (c * 2 ^ (L - 1)))) := by rw [← Nat.mul_assoc L T _, Nat.mul_comm L T, Nat.mul_assoc T L _]
        _ = T * (3 * (L * (c * 2 ^ (L - 1)))) := by rw [← Nat.mul_assoc 3 T _, Nat.mul_comm 3 T, Nat.mul_assoc T 3 _]
        _ = T * (3 * L * c * 2 ^ (L - 1)) := by congr 1; rw [← Nat.mul_assoc 3 L _, ← Nat.mul_assoc (3 * L) c _]
    have hdvd_P0 : T ∣ P0 := Nat.dvd_sub hdvd_PQ hdvd_3M
    exact Nat.mod_eq_zero_of_dvd hdvd_P0
  -- 6. Helper: summing over `Cart G H` for functions supported on complementary centers!
  have htotal_centers : ∀ (fn : JRTVert L R T × JRTVert L 1 1 → Nat),
      (∀ p, ¬ isRCenter hL hR p → fn p = 0) →
      BipartiteBalance.total (Cart G H).verts fn =
      BipartiteBalance.total (allRLetters L R) (fun a =>
        BipartiteBalance.total (allRLetters L 1) (fun b => if RComp L R a b then fn (rcenterVert hL hR a b) else 0)) := by
    intro fn hzero
    let pairs := (allRLetters L R).flatMap (fun a => (allRLetters L 1).map (fun b => (a, b)))
    have hpairs_nd : pairs.Nodup := by
      have haux : ∀ (l₁ : List (RLetter L R)) (l₂ : List (RLetter L 1)), l₁.Nodup → l₂.Nodup →
          (l₁.flatMap (fun a => l₂.map (fun b => (a, b)))).Nodup := by
        intro l₁ l₂ h1 h2; induction l₁ with
        | nil => exact List.nodup_nil
        | cons a r ih =>
          rw [List.nodup_cons] at h1; rw [List.flatMap_cons, List.nodup_append]
          refine ⟨nodup_map_inj (fun _ _ h => (Prod.mk.inj h).2) h2, ih h1.2, ?_⟩
          intro x hx y hy heq; subst heq
          rw [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩
          rw [List.mem_flatMap] at hy; rcases hy with ⟨a₂, ha₂, hm⟩
          rw [List.mem_map] at hm; rcases hm with ⟨_, _, hp⟩
          exact h1.1 ((Prod.mk.inj hp).1 ▸ ha₂)
      exact haux _ _ (allRLetters_nodup L R) (allRLetters_nodup L 1)
    let cPairs := pairs.filter (fun ab => decide (RComp L R ab.1 ab.2))
    let cList := cPairs.map (fun ab => rcenterVert (T := T) hL hR ab.1 ab.2)
    have hcl_nd : cList.Nodup :=
      nodup_map_inj (fun p q h => by
        cases p; cases q; have ⟨h1, h2⟩ := rcenterVert_inj h; subst h1; subst h2; rfl) (hpairs_nd.filter _)
    have hsub_tot : BipartiteBalance.total (Cart G H).verts fn = BipartiteBalance.total cList fn := by
      have haux : ∀ (l₁ l₂ : List (JRTVert L R T × JRTVert L 1 1)), l₁.Nodup → l₂.Nodup →
          (∀ x ∈ l₂, x ∈ l₁) → (∀ x ∈ l₁, x ∉ l₂ → fn x = 0) →
          BipartiteBalance.total l₁ fn = BipartiteBalance.total l₂ fn := by
        intro l₁ l₂ h1 h2 hsub hz; induction l₁ generalizing l₂ with
        | nil =>
          cases l₂ with | nil => rfl | cons b _ => exfalso; exact absurd (hsub b (List.Mem.head _)) (by simp)
        | cons a r ih =>
          rw [List.nodup_cons] at h1
          by_cases ha : a ∈ l₂
          · rcases List.append_of_mem ha with ⟨p, q, rfl⟩
            have hpq_nd : (p ++ q).Nodup := by
              rw [List.nodup_append] at h2 ⊢; rw [List.nodup_cons] at h2
              exact ⟨h2.1, h2.2.1.2, fun x hx y hy => h2.2.2 x hx y (List.Mem.tail a hy)⟩
            have hsub' : ∀ x ∈ p ++ q, x ∈ r := by
              intro x hx
              have hxa : x ≠ a := by
                rw [List.nodup_append] at h2; rw [List.nodup_cons] at h2; rw [List.mem_append] at hx
                rintro rfl; rcases hx with h_l | h_r
                · exact h2.2.2 x h_l x (List.Mem.head q) rfl
                · exact h2.2.1.1 h_r
              have hx1 : x ∈ a :: r := hsub x (by rw [List.mem_append] at hx ⊢; rcases hx with h | h; exact Or.inl h; exact Or.inr (List.Mem.tail a h))
              rcases List.mem_cons.mp hx1 with rfl | hxr; exact absurd rfl hxa; exact hxr
            have hz' : ∀ x ∈ r, x ∉ p ++ q → fn x = 0 := fun x hx hnx =>
              hz x (List.Mem.tail a hx) (fun hm => by
                rw [List.mem_append, List.mem_cons] at hm
                rcases hm with h_l | rfl | h_r
                · exact hnx (List.mem_append_left q h_l)
                · exact h1.1 hx
                · exact hnx (List.mem_append_right p h_r))
            rw [total_cons, total_append, total_cons, ih (p ++ q) h1.2 hpq_nd hsub' hz', total_append]; omega
          · rw [total_cons, hz a (List.Mem.head r) ha, Nat.zero_add]
            exact ih l₂ h1.2 h2 (fun x hx => by
              rcases List.mem_cons.mp (hsub x hx) with rfl | hxr; exact absurd hx ha; exact hxr)
              (fun x hx => hz x (List.Mem.tail a hx))
      exact haux (Cart G H).verts cList (Cart G H).nodup hcl_nd (fun x _ => (Cart G H).complete x) (fun x _ hnx => by
        apply hzero; rintro ⟨a, b, hc, rfl⟩; apply hnx
        rw [List.mem_map]; refine ⟨(a, b), List.mem_filter.mpr ⟨?_, decide_eq_true hc⟩, rfl⟩
        exact List.mem_flatMap.mpr ⟨a, mem_allRLetters a, List.mem_map.mpr ⟨b, mem_allRLetters b, rfl⟩⟩)
    rw [hsub_tot]; simp only [cList, cPairs, total_map]
    have hfilt_tot : ∀ (ps : List (RLetter L R × RLetter L 1)),
        BipartiteBalance.total (ps.filter (fun ab => decide (RComp L R ab.1 ab.2))) (fun ab => fn (rcenterVert hL hR ab.1 ab.2)) =
        BipartiteBalance.total ps (fun ab => if RComp L R ab.1 ab.2 then fn (rcenterVert hL hR ab.1 ab.2) else 0) := by
      intro ps; induction ps with
      | nil => rfl
      | cons ab r ih =>
        rw [List.filter_cons, total_cons]
        by_cases hc : RComp L R ab.1 ab.2
        · simp [hc, ih]
        · simp [hc, ih]
    rw [hfilt_tot]; dsimp only [pairs]; rw [total_flatMap]
    apply total_congr; intro a _; rw [total_map]
  -- 7. Exact mass of `X` equals `P * Q`, and initial rank-weight `Φ(X) < 2^d + 2^(d - 3)`!
  have hX_split : ∀ p, X p =
      (match p with | (.x a, .x _) => P0 / T + (if a.val < P0 % T then 1 else 0) | _ => 0) +
      (if @decide (isRCenter hL hR p) (Classical.propDecidable _) then 3 else 0) := by
    intro p; cases p with
    | mk u v =>
      cases u <;> cases v
      · rename_i a b
        have hnc : ¬ isRCenter (T := T) hL hR (.x a, .x b) := by rintro ⟨_, _, _, h⟩; cases (Prod.mk.inj h).1
        simp only [X, XMany, hnc, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      all_goals simp only [X, XMany, Nat.zero_add]
  have hsum_rank0 : BipartiteBalance.total (Cart G H).verts
      (fun p => match p with | (.x a, .x _) => P0 / T + (if a.val < P0 % T then 1 else 0) | _ => 0) = P0 := by
    let f0 : JRTVert L R T × JRTVert L 1 1 → Nat := fun p =>
      match p with | (.x a, .x _) => P0 / T + (if a.val < P0 % T then 1 else 0) | _ => 0
    let sites : List (JRTVert L R T × JRTVert L 1 1) := (finList T).map (fun a => (JRTVert.x a, JRTVert.x ⟨0, Nat.zero_lt_one⟩))
    have hsites_nd : sites.Nodup := nodup_map_inj (fun _ _ h => by have := (Prod.mk.inj h).1; cases this; rfl) (finList_nodup T)
    have hsub : BipartiteBalance.total (Cart G H).verts f0 = BipartiteBalance.total sites f0 := by
      have haux : ∀ (l₁ l₂ : List (JRTVert L R T × JRTVert L 1 1)), l₁.Nodup → l₂.Nodup →
          (∀ x ∈ l₂, x ∈ l₁) → (∀ x ∈ l₁, x ∉ l₂ → f0 x = 0) →
          BipartiteBalance.total l₁ f0 = BipartiteBalance.total l₂ f0 := by
        intro l₁ l₂ h1 h2 hs hz; induction l₁ generalizing l₂ with
        | nil => cases l₂ with | nil => rfl | cons b _ => exfalso; exact absurd (hs b (List.Mem.head _)) (by simp)
        | cons a r ih =>
          rw [List.nodup_cons] at h1
          by_cases ha : a ∈ l₂
          · rcases List.append_of_mem ha with ⟨p, q, rfl⟩
            have hpq_nd : (p ++ q).Nodup := by
              rw [List.nodup_append] at h2 ⊢; rw [List.nodup_cons] at h2
              exact ⟨h2.1, h2.2.1.2, fun x hx y hy => h2.2.2 x hx y (List.Mem.tail a hy)⟩
            have hs' : ∀ x ∈ p ++ q, x ∈ r := fun x hx => by
              have hxa : x ≠ a := by
                rw [List.nodup_append] at h2; rw [List.nodup_cons] at h2; rw [List.mem_append] at hx
                rintro rfl; rcases hx with hl | hr
                · exact h2.2.2 x hl x (List.Mem.head q) rfl
                · exact h2.2.1.1 hr
              rcases List.mem_cons.mp (hs x (by rw [List.mem_append] at hx ⊢; rcases hx with h | h; exact Or.inl h; exact Or.inr (List.Mem.tail a h))) with rfl | hr
              · exact absurd rfl hxa
              · exact hr
            have hz' : ∀ x ∈ r, x ∉ p ++ q → f0 x = 0 := fun x hx hnx =>
              hz x (List.Mem.tail a hx) (fun hm => by
                rw [List.mem_append, List.mem_cons] at hm
                rcases hm with hl | rfl | hr
                · exact hnx (List.mem_append_left q hl)
                · exact h1.1 hx
                · exact hnx (List.mem_append_right p hr))
            rw [total_cons, total_append, total_cons, ih (p ++ q) h1.2 hpq_nd hs' hz', total_append]; omega
          · rw [total_cons, hz a (List.Mem.head r) ha, Nat.zero_add]
            exact ih l₂ h1.2 h2 (fun x hx => by rcases List.mem_cons.mp (hs x hx) with rfl | hr; exact absurd hx ha; exact hr)
              (fun x hx => hz x (List.Mem.tail a hx))
      exact haux (Cart G H).verts sites (Cart G H).nodup hsites_nd (fun x _ => (Cart G H).complete x) (fun x _ hnx => by
        cases x with
        | mk u v =>
          cases u with
          | x a =>
            cases v with
            | x b =>
              exfalso; apply hnx; rw [List.mem_map]
              have hb_lt : b.val < 1 := b.isLt
              have hb : b = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
              subst hb; exact ⟨a, mem_finList a, rfl⟩
            | u _ => rfl
            | spine _ _ _ => rfl
            | word _ _ _ _ _ => rfl
          | u _ => rfl
          | spine _ _ _ => rfl
          | word _ _ _ _ _ => rfl)
    rw [hsub]; dsimp only [sites]; rw [total_map]
    simp only [f0]
    rw [total_add_fn]
    have hconst : BipartiteBalance.total (finList T) (fun _ => 1 * (P0 / T)) = T * (P0 / T) := by
      rw [total_scale_right, total_const_one, finList_length]
    have h1 : BipartiteBalance.total (finList T) (fun _ => P0 / T) = T * (P0 / T) := by simpa [Nat.one_mul] using hconst
    have h2 : BipartiteBalance.total (finList T) (fun a => if a.val < P0 % T then 1 else 0) = P0 % T := by
      have hrem : P0 % T ≤ T := Nat.le_of_lt (Nat.mod_lt P0 (by omega))
      have hcnt : ∀ (n m : Nat), m ≤ n → BipartiteBalance.total (finList n) (fun a : Fin n => if a.val < m then 1 else 0) = m := by
        intro n; induction n with
        | zero => intro m hm; simp [finList]; omega
        | succ s ih =>
          intro m hm
          simp only [finList, total_append, total_map, total_cons, total_nil, Nat.add_zero, Fin.val_last]
          by_cases hms : m ≤ s
          · have hlt : ¬(s < m) := by omega
            simp only [hlt, ↓reduceIte, Nat.add_zero]; exact ih m hms
          · have hmeq : m = s + 1 := by omega
            have hlt : s < m := by omega
            simp only [hlt, ↓reduceIte]
            have hall : ∀ a ∈ finList s, (if a.castSucc.val < m then 1 else 0) = 1 := fun a _ => by
              have := a.isLt; simp [show a.val < m by omega]
            rw [total_congr _ _ (fun _ => 1) hall, total_const_one, finList_length]; omega
      exact hcnt T (P0 % T) hrem
    rw [h1, h2]; exact Nat.div_add_mod P0 T
  have hsum_centers : BipartiteBalance.total (Cart G H).verts
      (fun p => if @decide (isRCenter hL hR p) (Classical.propDecidable _) then 3 else 0) = 3 * M := by
    rw [htotal_centers _ (fun p hnc => by simp [hnc])]
    have h3 : BipartiteBalance.total (allRLetters L R) (fun a =>
        BipartiteBalance.total (allRLetters L 1) (fun b =>
          if RComp L R a b then (if @decide (isRCenter (T := T) hL hR (rcenterVert hL hR a b)) (Classical.propDecidable _) then 3 else 0) else 0)) =
        3 * BipartiteBalance.total (allRLetters L R) (fun a =>
          BipartiteBalance.total (allRLetters L 1) (fun b => if RComp L R a b then 1 else 0)) := by
      rw [← total_scale_left]; apply total_congr; intro a _
      rw [← total_scale_left]; apply total_congr; intro b _
      by_cases hc : RComp L R a b
      · have hisc : isRCenter (T := T) hL hR (rcenterVert hL hR a b) := ⟨a, b, hc, rfl⟩
        simp [hc, hisc]
      · simp [hc]
    rw [h3, total_rcomp_pairs L R]
  have hX_mass : mass (Cart G H) X = P * Q := by
    unfold mass
    rw [total_congr _ X _ (fun p _ => hX_split p), total_add_fn, hsum_rank0, hsum_centers]
    exact hP0_add
  have hX_Phi : rankWeight (Cart G H) rprodRank X < 2 ^ d + 2 ^ (d - 3) := by
    unfold rankWeight
    have hsplit_w : ∀ p, X p * 2 ^ rprodRank p =
        (match p with | (.x a, .x _) => P0 / T + (if a.val < P0 % T then 1 else 0) | _ => 0) +
        (if @decide (isRCenter hL hR p) (Classical.propDecidable _) then 3 * U else 0) := by
      intro p
      by_cases hx0 : ∃ a b, p = (.x a, .x b)
      · rcases hx0 with ⟨a, b, rfl⟩
        have hnc : ¬ isRCenter (T := T) hL hR (.x a, .x b) := by rintro ⟨_, _, _, h⟩; cases (Prod.mk.inj h).1
        have hr0 : rprodRank (JRTVert.x (L := L) (R := R) (T := T) a, JRTVert.x (L := L) (R := 1) (T := 1) b) = 0 := rfl
        rw [hr0, Nat.pow_zero, Nat.mul_one]
        simp only [X, XMany, hnc, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      · have hmatch0 : (match p with | (.x a, .x _) => P0 / T + (if a.val < P0 % T then 1 else 0) | _ => 0) = 0 := by
          cases p with
          | mk u v =>
            cases u with
            | x a =>
              cases v with
              | x b => exact absurd ⟨a, b, rfl⟩ hx0
              | u _ => rfl
              | spine _ _ _ => rfl
              | word _ _ _ _ _ => rfl
            | u _ => rfl
            | spine _ _ _ => rfl
            | word _ _ _ _ _ => rfl
        rw [hmatch0, Nat.zero_add, hX_split p, hmatch0, Nat.zero_add]
        by_cases hc : isRCenter hL hR p
        · rcases hc with ⟨a, b, hcomp, rfl⟩
          have hisc : isRCenter (T := T) hL hR (rcenterVert hL hR a b) := ⟨a, b, hcomp, rfl⟩
          have hr16 : rprodRank (rcenterVert (T := T) hL hR a b) = 16 := rfl
          have hU16 : 2 ^ 16 = U := by unfold U UParam; decide
          simp only [hisc, decide_true, ↓reduceIte, hr16, hU16]
        · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
    rw [total_congr _ _ _ (fun p _ => hsplit_w p), total_add_fn, hsum_rank0]
    have h3MU : BipartiteBalance.total (Cart G H).verts
        (fun p => if @decide (isRCenter hL hR p) (Classical.propDecidable _) then 3 * U else 0) = 3 * M * U := by
      have hscale : BipartiteBalance.total (Cart G H).verts
          (fun p => if @decide (isRCenter hL hR p) (Classical.propDecidable _) then 3 * U else 0) =
          U * BipartiteBalance.total (Cart G H).verts
            (fun p => if @decide (isRCenter hL hR p) (Classical.propDecidable _) then 3 else 0) := by
        rw [← total_scale_left]; apply total_congr; intro p _; split <;> omega
      rw [hscale, hsum_centers]; rw [Nat.mul_comm U (3 * M)]
    rw [h3MU]; omega
  -- 8. Prove `¬ Solves (Cart G H) X (pDR, pER)` by exact `BipartiteBalance.balance_certificate`!
  have hX_not_solves : ¬ Solves (Cart G H) X (pDR L R T hL hR, pDR L 1 1 hL (Nat.le_refl 1)) := by
    let GH := Cart G H
    let t := (pDR L R T hL hR, pDR L 1 1 hL (Nat.le_refl 1))
    let g : JRTVert L R T × JRTVert L 1 1 → Nat := fun i => if i = t then 1 else 0
    rintro ⟨X_end, hreach, ht⟩
    rcases hbalance_of_reach hreach ht with ⟨y, hsupp, hcons, hbal⟩
    have ht_rank : rprodRank t = d := rfl
    have hEnd : 2 ^ d ≤ rankWeight GH rprodRank X_end := by
      unfold rankWeight
      have h1 := single_le_total (GH.complete t) (fun v => X_end v * 2 ^ rprodRank v)
      rw [ht_rank] at h1
      have h2 : 1 * 2 ^ d ≤ X_end t * 2 ^ d := Nat.mul_le_mul_right _ ht
      omega
    have hXhigh : ∀ v, d - 3 ≤ rprodRank v → X v = 0 := by
      intro v hrv
      have h1 := hX_split v
      have h0a : (match v with | (.x a, .x _) => P0 / T + (if a.val < P0 % T then 1 else 0) | _ => 0) = 0 := by
        cases v with | mk u w =>
          cases u <;> cases w
          · simp [rprodRank, JRTVert.rank] at hrv; omega
          all_goals rfl
      have hnc : ¬ isRCenter hL hR v := by
        rintro ⟨a, b, _, rfl⟩; simp [rprodRank, rcenterVert, rword8, JRTVert.rank] at hrv; omega
      rw [h1, h0a]; simp [hnc]
    have hcross8 : crossTotal GH rprodRank d y ≤ 8 :=
      crossTotal_le_eight (rprodRank_valid hL hR) (by omega) hsupp hcons hX_Phi hEnd hXhigh
    let cs := crossingSources GH rprodRank d y
    have hcs_len : cs.length ≤ 8 :=
      Nat.le_trans (crossingSources_length_le_crossTotal GH rprodRank d y) hcross8
    -- Crossing match predicate: checks coordinate 1 if `s.1.rank < D`, else coordinate 2 (`s.2.rank < E`)!
    let matchesCross : JRTVert L R T × JRTVert L 1 1 → RLetter L R → RLetter L 1 → Prop := fun s a b =>
      if s.1.rank < D then
        ∃ j hj7 hjD w hlen, s.1 = .word j hj7 hjD w hlen ∧ a ∈ w.letters
      else
        ∃ j hj7 hjD w hlen, s.2 = .word j hj7 hjD w hlen ∧ b ∈ w.letters
    let isRet : RLetter L R → RLetter L 1 → Prop := fun a b => ∃ s ∈ cs, matchesCross s a b
    -- Each single crossing source `s` matches at most `B0` complementary pairs `(a, b)`!
    have hmatch_one_le : ∀ s : JRTVert L R T × JRTVert L 1 1,
        BipartiteBalance.total (allRLetters L R) (fun a =>
          BipartiteBalance.total (allRLetters L 1) (fun b =>
            if RComp L R a b ∧ @decide (matchesCross s a b) (Classical.propDecidable _) then 1 else 0)) ≤ B0 := by
      intro s
      by_cases hlt1 : s.1.rank < D
      · cases hs1 : s.1 with
        | word j hj7 hjD w hlen =>
          have heq : BipartiteBalance.total (allRLetters L R) (fun a =>
              BipartiteBalance.total (allRLetters L 1) (fun b =>
                if RComp L R a b ∧ @decide (matchesCross s a b) (Classical.propDecidable _) then 1 else 0)) =
              BipartiteBalance.total (allRLetters L R) (fun a =>
                BipartiteBalance.total (allRLetters L 1) (fun b =>
                  if RComp L R a b ∧ a ∈ w.letters then 1 else 0)) := by
            apply total_congr; intro a _; apply total_congr; intro b _
            have hiff : matchesCross s a b ↔ a ∈ w.letters := by
              dsimp only [matchesCross]
              rw [ite_eq_left_iff.mpr (fun hn => absurd hlt1 hn), hs1]
              constructor
              · rintro ⟨_, _, _, w', _, heq', ha⟩; cases heq'; exact ha
              · intro ha; exact ⟨j, hj7, hjD, w, hlen, rfl, ha⟩
            by_cases hc : RComp L R a b <;> by_cases ha : a ∈ w.letters
            · have hm : matchesCross s a b := hiff.mpr ha; simp [hc, ha, hm]
            · have hm : ¬ matchesCross s a b := fun h => ha (hiff.mp h); simp [hc, ha, hm]
            · simp [hc]
            · simp [hc]
          rw [heq]; exact rword_left_comp_le w
        | _ =>
          have hzero : BipartiteBalance.total (allRLetters L R) (fun a =>
              BipartiteBalance.total (allRLetters L 1) (fun b =>
                if RComp L R a b ∧ @decide (matchesCross s a b) (Classical.propDecidable _) then 1 else 0)) = 0 := by
            apply total_eq_zero_of_all_zero; intro a _
            apply total_eq_zero_of_all_zero; intro b _
            have hnm : ¬ matchesCross s a b := by
              dsimp only [matchesCross]
              rw [ite_eq_left_iff.mpr (fun hn => absurd hlt1 hn), hs1]
              rintro ⟨_, _, _, _, _, heq', _⟩; cases heq'
            simp [hnm]
          rw [hzero]; exact Nat.zero_le _
      · cases hs2 : s.2 with
        | word j hj7 hjD w hlen =>
          have heq : BipartiteBalance.total (allRLetters L R) (fun a =>
              BipartiteBalance.total (allRLetters L 1) (fun b =>
                if RComp L R a b ∧ @decide (matchesCross s a b) (Classical.propDecidable _) then 1 else 0)) =
              BipartiteBalance.total (allRLetters L R) (fun a =>
                BipartiteBalance.total (allRLetters L 1) (fun b =>
                  if RComp L R a b ∧ b ∈ w.letters then 1 else 0)) := by
            apply total_congr; intro a _; apply total_congr; intro b _
            have hiff : matchesCross s a b ↔ b ∈ w.letters := by
              dsimp only [matchesCross]
              rw [ite_eq_right_iff.mpr (fun hp => absurd hp hlt1), hs2]
              constructor
              · rintro ⟨_, _, _, w', _, heq', hb⟩; cases heq'; exact hb
              · intro hb; exact ⟨j, hj7, hjD, w, hlen, rfl, hb⟩
            by_cases hc : RComp L R a b <;> by_cases hb : b ∈ w.letters
            · have hm : matchesCross s a b := hiff.mpr hb; simp [hc, hb, hm]
            · have hm : ¬ matchesCross s a b := fun h => hb (hiff.mp h); simp [hc, hb, hm]
            · simp [hc]
            · simp [hc]
          rw [heq]; exact rword_right_comp_le w
        | _ =>
          have hzero : BipartiteBalance.total (allRLetters L R) (fun a =>
              BipartiteBalance.total (allRLetters L 1) (fun b =>
                if RComp L R a b ∧ @decide (matchesCross s a b) (Classical.propDecidable _) then 1 else 0)) = 0 := by
            apply total_eq_zero_of_all_zero; intro a _
            apply total_eq_zero_of_all_zero; intro b _
            have hnm : ¬ matchesCross s a b := by
              dsimp only [matchesCross]
              rw [ite_eq_right_iff.mpr (fun hp => absurd hp hlt1), hs2]
              rintro ⟨_, _, _, _, _, heq', _⟩; cases heq'
            simp [hnm]
          rw [hzero]; exact Nat.zero_le _
    -- Union bound over all crossing sources `cs`: retained pairs `≤ cs.length * B0 ≤ 8 * B0`!
    have hret_count_le : ∀ ss : List (JRTVert L R T × JRTVert L 1 1),
        BipartiteBalance.total (allRLetters L R) (fun a =>
          BipartiteBalance.total (allRLetters L 1) (fun b =>
            if RComp L R a b ∧ @decide (∃ x ∈ ss, matchesCross x a b) (Classical.propDecidable _) then 1 else 0)) ≤
        ss.length * B0 := by
      intro ss; induction ss with
      | nil =>
        have hz : BipartiteBalance.total (allRLetters L R) (fun a =>
            BipartiteBalance.total (allRLetters L 1) (fun b =>
              if RComp L R a b ∧ @decide (∃ x ∈ ([] : List _), matchesCross x a b) (Classical.propDecidable _) then 1 else 0)) = 0 := by
          apply total_eq_zero_of_all_zero; intro a _; apply total_eq_zero_of_all_zero; intro b _; simp
        rw [hz]; exact Nat.zero_le _
      | cons s rest ih =>
        have hle : BipartiteBalance.total (allRLetters L R) (fun a =>
            BipartiteBalance.total (allRLetters L 1) (fun b =>
              if RComp L R a b ∧ @decide (∃ x ∈ s :: rest, matchesCross x a b) (Classical.propDecidable _) then 1 else 0)) ≤
            BipartiteBalance.total (allRLetters L R) (fun a =>
              BipartiteBalance.total (allRLetters L 1) (fun b =>
                if RComp L R a b ∧ @decide (matchesCross s a b) (Classical.propDecidable _) then 1 else 0)) +
            BipartiteBalance.total (allRLetters L R) (fun a =>
              BipartiteBalance.total (allRLetters L 1) (fun b =>
                if RComp L R a b ∧ @decide (∃ x ∈ rest, matchesCross x a b) (Classical.propDecidable _) then 1 else 0)) := by
          rw [← total_add_fn]; apply total_le_total; intro a _
          rw [← total_add_fn]; apply total_le_total; intro b _
          by_cases hc : RComp L R a b
          · by_cases hms : matchesCross s a b
            · simp [hc, hms]
            · by_cases hmr : ∃ x ∈ rest, matchesCross x a b <;> simp [hc, hms, hmr]
          · simp [hc]
        have h1 := hmatch_one_le s
        rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    -- Closed neighborhood `N[c]` disjointness for `c = rcenterVert a b`:
    let inNbhd : (JRTVert L R T × JRTVert L 1 1) → (JRTVert L R T × JRTVert L 1 1) → Prop :=
      fun c v => v = c ∨ GH.adj c v
    have hnbhd_coords : ∀ {a : RLetter L R} {b : RLetter L 1} {v},
        inNbhd (rcenterVert hL hR a b) v →
        (∃ j hj7 hjD hl, j ≤ 9 ∧ v.1 = .word j hj7 hjD (singleRWord hR a) hl) ∧
        (∃ j hj7 hjD hl, j ≤ 9 ∧ v.2 = .word j hj7 hjD (singleRWord (Nat.le_refl 1) b) hl) := by
      intro a b v hn; rcases hn with rfl | hadj
      · exact ⟨⟨8, _, _, _, by omega, rfl⟩, ⟨8, _, _, _, by omega, rfl⟩⟩
      · rcases hadj with ⟨heq1, hadj2⟩ | ⟨heq2, hadj1⟩
        · rcases JRT_rword8_adj_iff hL (Nat.le_refl 1) b v.2 hadj2 with ⟨j, hj7, hjD, hl, hj9, hv2⟩
          exact ⟨⟨8, _, _, _, by omega, heq1.symm⟩, ⟨j, hj7, hjD, hl, by omega, hv2⟩⟩
        · rcases JRT_rword8_adj_iff hL hR a v.1 hadj1 with ⟨j, hj7, hjD, hl, hj9, hv1⟩
          exact ⟨⟨j, hj7, hjD, hl, by omega, hv1⟩, ⟨8, _, _, _, by omega, heq2.symm⟩⟩
    have hnbhd_disj : ∀ {a₁ a₂ : RLetter L R} {b₁ b₂ : RLetter L 1} {v},
        inNbhd (rcenterVert hL hR a₁ b₁) v → inNbhd (rcenterVert hL hR a₂ b₂) v →
        a₁ = a₂ ∧ b₁ = b₂ := by
      intro a₁ a₂ b₁ b₂ v h1 h2
      rcases hnbhd_coords h1 with ⟨⟨_, _, _, _, _, hv1a⟩, ⟨_, _, _, _, _, hv2a⟩⟩
      rcases hnbhd_coords h2 with ⟨⟨_, _, _, _, _, hv1b⟩, ⟨_, _, _, _, _, hv2b⟩⟩
      rw [hv1a] at hv1b; rw [hv2a] at hv2b
      cases hv1b; cases hv2b; exact ⟨rfl, rfl⟩
    have hnbhd_rank : ∀ {a b v}, inNbhd (rcenterVert hL hR a b) v → 15 ≤ rprodRank v ∧ rprodRank v ≤ 17 := by
      intro a b v hn
      have h16 : rprodRank (rcenterVert (T := T) hL hR a b) = 16 := rfl
      rcases hn with rfl | hadj
      · omega
      · rcases rprodRank_valid hL hR _ _ hadj with h | h <;> omega
    have hcenter_not_adj : ∀ {a₁ a₂ b₁ b₂}, ¬ GH.adj (rcenterVert hL hR a₁ b₁) (rcenterVert hL hR a₂ b₂) := by
      intro a₁ a₂ b₁ b₂ hadj
      have h16a : rprodRank (rcenterVert (T := T) hL hR a₁ b₁) = 16 := rfl
      have h16b : rprodRank (rcenterVert (T := T) hL hR a₂ b₂) = 16 := rfl
      rcases rprodRank_valid hL hR _ _ hadj with h | h <;> omega
    -- Classify vertices into `BipartiteBalance.Kind` (`active`, `dormant`, `receiver`, `plain`)!
    let isUnret : JRTVert L R T × JRTVert L 1 1 → Prop := fun c =>
      ∃ a b, RComp L R a b ∧ ¬ isRet a b ∧ c = rcenterVert hL hR a b
    let isDorm : JRTVert L R T × JRTVert L 1 1 → Prop := fun c => isUnret c ∧ BipartiteBalance.arrivals GH.verts y c = 0
    let isAct : JRTVert L R T × JRTVert L 1 1 → Prop := fun c => isUnret c ∧ 1 ≤ BipartiteBalance.arrivals GH.verts y c
    let isRecv : JRTVert L R T × JRTVert L 1 1 → Prop := fun v => ∃ c, isDorm c ∧ 0 < y c v
    have hdorm_out : ∀ c, isDorm c → BipartiteBalance.total GH.verts (y c) ≤ 1 := by
      intro c hdc; rcases hdc with ⟨⟨a, b, hc, _, rfl⟩, harr0⟩
      have hb_c := hbal (rcenterVert hL hR a b)
      have hXc : X (rcenterVert hL hR a b) = 3 := by
        rw [hX_split]
        have hisc : isRCenter (T := T) hL hR (rcenterVert hL hR a b) := ⟨a, b, hc, rfl⟩
        simp only [hisc, decide_true, ↓reduceIte]; rfl
      have hnet : rcenterVert hL hR a b ≠ t := fun h => by
        have := congrArg rprodRank h; change 16 = d at this; omega
      change 2 * BipartiteBalance.total GH.verts (y (rcenterVert hL hR a b)) + (if rcenterVert hL hR a b = t then 1 else 0) ≤
        X (rcenterVert hL hR a b) + BipartiteBalance.arrivals GH.verts y (rcenterVert hL hR a b) at hb_c
      rw [hXc, harr0] at hb_c; simp only [hnet, ↓reduceIte] at hb_c; omega
    have hdorm_arc_one : ∀ c v, isDorm c → 0 < y c v → y c v = 1 := by
      intro c v hd hy
      have hle := single_le_total (GH.complete v) (y c)
      have hout := hdorm_out c hd; omega
    have hdorm_unique : ∀ c₁ c₂ v, isDorm c₁ → isDorm c₂ → 0 < y c₁ v → 0 < y c₂ v → c₁ = c₂ := by
      intro c₁ c₂ v ⟨⟨a₁, b₁, _, _, hc1⟩, _⟩ ⟨⟨a₂, b₂, _, _, hc2⟩, _⟩ hy1 hy2
      subst hc1; subst hc2
      have ⟨ha, hb⟩ := hnbhd_disj (Or.inr (hsupp _ _ hy1)) (Or.inr (hsupp _ _ hy2))
      subst ha; subst hb; rfl
    have hrecv_props : ∀ v, isRecv v → ¬ isRCenter hL hR v ∧ X v = 0 ∧ v ≠ t := by
      intro v hrv; rcases hrv with ⟨c, ⟨⟨a, b, _, _, rfl⟩, _⟩, hy⟩
      have hadj := hsupp _ _ hy
      have hr := hnbhd_rank (Or.inr hadj)
      have hnc : ¬ isRCenter hL hR v := by rintro ⟨a', b', _, rfl⟩; exact hcenter_not_adj hadj
      refine ⟨hnc, ?_, fun h => by subst h; omega⟩
      have h1 := hX_split v
      have h0a : (match v with | (.x a, .x _) => P0 / T + (if a.val < P0 % T then 1 else 0) | _ => 0) = 0 := by
        cases v with
        | mk u w =>
          cases u with
          | x _ =>
            cases w with
            | x _ => simp [rprodRank, JRTVert.rank] at hr
            | u _ => rfl
            | spine _ _ _ => rfl
            | word _ _ _ _ _ => rfl
          | u _ => rfl
          | spine _ _ _ => rfl
          | word _ _ _ _ _ => rfl
      rw [h1, h0a]; simp [hnc]
    let k : JRTVert L R T × JRTVert L 1 1 → BipartiteBalance.Kind := fun v =>
      if @decide (isAct v) (Classical.propDecidable _) then .active
      else if @decide (isDorm v) (Classical.propDecidable _) then .dormant
      else if @decide (isRecv v) (Classical.propDecidable _) then .receiver
      else .plain
    have hk_act : ∀ v, k v = .active ↔ isAct v := fun v => by
      simp only [k]; by_cases ha : isAct v; · simp [ha]
      · by_cases hd : isDorm v; · simp [ha, hd]
        · by_cases hr : isRecv v <;> simp [ha, hd, hr]
    have hk_dorm : ∀ v, k v = .dormant ↔ isDorm v := fun v => by
      simp only [k]; by_cases ha : isAct v
      · have hnd : ¬ isDorm v := fun hd => by have := ha.2; have := hd.2; omega
        simp [ha, hnd]
      · by_cases hd : isDorm v; · simp [ha, hd]
        · by_cases hr : isRecv v <;> simp [ha, hd, hr]
    have hk_recv : ∀ v, k v = .receiver ↔ isRecv v := fun v => by
      simp only [k]; by_cases ha : isAct v
      · have hnr : ¬ isRecv v := fun hr => (hrecv_props v hr).1 (by rcases ha.1 with ⟨a, b, hc, _, rfl⟩; exact ⟨a, b, hc, rfl⟩)
        simp [ha, hnr]
      · by_cases hd : isDorm v
        · have hnr : ¬ isRecv v := fun hr => (hrecv_props v hr).1 (by rcases hd.1 with ⟨a, b, hc, _, rfl⟩; exact ⟨a, b, hc, rfl⟩)
          simp [ha, hd, hnr]
        · by_cases hr : isRecv v <;> simp [ha, hd, hr]
    -- Every `v` in `E` (`active` or `receiver`) lies in a unique unretained `N[c]`, and at most one `E`-site per `N[c]`!
    have hE_nbhd : ∀ v, (k v ≠ .plain ∧ k v ≠ .dormant) →
        ∃ a b, RComp L R a b ∧ ¬ isRet a b ∧ inNbhd (rcenterVert hL hR a b) v := by
      intro v ⟨hnp, hnd⟩
      cases hkv : k v with
      | plain => exact absurd hkv hnp
      | dormant => exact absurd hkv hnd
      | active => rcases ((hk_act v).mp hkv).1 with ⟨a, b, hc, hnr, rfl⟩; exact ⟨a, b, hc, hnr, Or.inl rfl⟩
      | receiver =>
        rcases (hk_recv v).mp hkv with ⟨_, ⟨⟨a, b, hc, hnr, rfl⟩, _⟩, hy⟩
        exact ⟨a, b, hc, hnr, Or.inr (hsupp _ _ hy)⟩
    have hE_uniq : ∀ {a b u v}, (k u ≠ .plain ∧ k u ≠ .dormant) → (k v ≠ .plain ∧ k v ≠ .dormant) →
        inNbhd (rcenterVert hL hR a b) u → inNbhd (rcenterVert hL hR a b) v → u = v := by
      intro a b u v ⟨hup, hud⟩ ⟨hvp, hvd⟩ hnu hnv
      cases hku : k u with
      | plain => exact absurd hku hup
      | dormant => exact absurd hku hud
      | active =>
        have hau := (hk_act u).mp hku; rcases hau.1 with ⟨a₁, b₁, _, _, rfl⟩
        have ⟨ea, eb⟩ := hnbhd_disj (Or.inl rfl) hnu; subst ea; subst eb
        cases hkv : k v with
        | plain => exact absurd hkv hvp
        | dormant => exact absurd hkv hvd
        | active =>
          rcases ((hk_act v).mp hkv).1 with ⟨a₂, b₂, _, _, rfl⟩
          have ⟨ea2, eb2⟩ := hnbhd_disj (Or.inl rfl) hnv; subst ea2; subst eb2; rfl
        | receiver =>
          rcases (hk_recv v).mp hkv with ⟨c, hdc, hyc⟩; rcases hdc.1 with ⟨a₂, b₂, _, _, rfl⟩
          have ⟨ea2, eb2⟩ := hnbhd_disj (Or.inr (hsupp _ _ hyc)) hnv; subst ea2; subst eb2
          have := hau.2; have := hdc.2; omega
      | receiver =>
        rcases (hk_recv u).mp hku with ⟨c₁, hd1, hy1⟩; rcases hd1.1 with ⟨a₁, b₁, _, _, rfl⟩
        have ⟨ea1, eb1⟩ := hnbhd_disj (Or.inr (hsupp _ _ hy1)) hnu; subst ea1; subst eb1
        cases hkv : k v with
        | plain => exact absurd hkv hvp
        | dormant => exact absurd hkv hvd
        | active =>
          have hav := (hk_act v).mp hkv; rcases hav.1 with ⟨a₂, b₂, _, _, rfl⟩
          have ⟨ea2, eb2⟩ := hnbhd_disj (Or.inl rfl) hnv; subst ea2; subst eb2
          have := hav.2; have := hd1.2; omega
        | receiver =>
          rcases (hk_recv v).mp hkv with ⟨c₂, hd2, hy2⟩; rcases hd2.1 with ⟨a₂, b₂, _, _, rfl⟩
          have ⟨ea2, eb2⟩ := hnbhd_disj (Or.inr (hsupp _ _ hy2)) hnv; subst ea2; subst eb2
          apply Classical.byContradiction; intro huv
          have hsum : y (rcenterVert hL hR a₂ b₂) u + y (rcenterVert hL hR a₂ b₂) v ≤
              BipartiteBalance.total GH.verts (y (rcenterVert hL hR a₂ b₂)) := by
            have h1 : BipartiteBalance.total GH.verts (fun w => (if w = u then y (rcenterVert hL hR a₂ b₂) u else 0) +
                (if w = v then y (rcenterVert hL hR a₂ b₂) v else 0)) ≤
                BipartiteBalance.total GH.verts (y (rcenterVert hL hR a₂ b₂)) := by
              apply total_le_total; intro w _
              by_cases hwu : w = u
              · subst hwu; simp [huv]
              · by_cases hwv : w = v
                · subst hwv; simp [hwu]
                · simp [hwu, hwv]
            rw [total_add_fn, total_ite_eq GH.nodup (GH.complete u), total_ite_eq GH.nodup (GH.complete v)] at h1
            exact h1
          have hout := hdorm_out _ hd2; omega
    -- Exact relation `arrivals = usable + (if isRecv i then 1 else 0)`!
    have harr_usable : ∀ i,
        BipartiteBalance.arrivals GH.verts y i =
        BipartiteBalance.usable GH.verts y k i + (if @decide (isRecv i) (Classical.propDecidable _) then 1 else 0) := by
      intro i
      have hdiff : BipartiteBalance.arrivals GH.verts y i =
          BipartiteBalance.usable GH.verts y k i +
          BipartiteBalance.total GH.verts (fun j => if k j = .dormant then y j i else 0) := by
        unfold BipartiteBalance.arrivals BipartiteBalance.usable
        rw [← total_add_fn]; apply total_congr; intro j _
        cases hkj : k j <;> simp [BipartiteBalance.incoming]
      rw [hdiff]; congr 1
      by_cases hri : isRecv i
      · simp only [hri, decide_true, ↓reduceIte]
        rcases hri with ⟨c, hdc, hyci⟩
        have h1 : BipartiteBalance.total GH.verts (fun j => if k j = .dormant then y j i else 0) =
                  BipartiteBalance.total GH.verts (fun j => if j = c then 1 else 0) := by
          apply total_congr; intro j _
          by_cases hjc : j = c
          · subst hjc
            have hkc : k j = .dormant := (hk_dorm j).mpr hdc
            simp [hkc, hdorm_arc_one j i hdc hyci]
          · by_cases hkj : k j = .dormant
            · have hdj := (hk_dorm j).mp hkj
              have hy0 : y j i = 0 := by
                apply Classical.byContradiction; intro hne
                exact hjc (hdorm_unique j c i hdj hdc (by omega) hyci)
              simp [hjc, hkj, hy0]
            · simp [hjc, hkj]
        rw [h1, total_ite_eq GH.nodup (GH.complete c) 1]
      · simp only [hri, decide_false, Bool.false_eq_true, ↓reduceIte]
        apply total_eq_zero_of_all_zero; intro j _
        by_cases hkj : k j = .dormant
        · have hdj := (hk_dorm j).mp hkj
          have hy0 : y j i = 0 := by
            apply Classical.byContradiction; intro hne; exact hri ⟨j, hdj, by omega⟩
          simp [hkj, hy0]
        · simp [hkj]
    -- Local classification `BipartiteBalance.Local (k i) (X i) (g i) (arrivals y i) (usable y k i)`!
    have hclass : ∀ i, BipartiteBalance.Local (k i) (X i) (g i)
        (BipartiteBalance.arrivals GH.verts y i) (BipartiteBalance.usable GH.verts y k i) := by
      intro i
      have hau := harr_usable i
      cases hki : k i with
      | plain =>
        have hnr : ¬ isRecv i := fun hr => by have := (hk_recv i).mpr hr; rw [hki] at this; cases this
        simp only [hnr, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hau
        exact hau
      | active =>
        have hai := (hk_act i).mp hki
        have hnr : ¬ isRecv i := fun hr => by have := (hk_recv i).mpr hr; rw [hki] at this; cases this
        simp only [hnr, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hau
        rcases hai.1 with ⟨a, b, hc, _, rfl⟩
        have hXc : X (rcenterVert hL hR a b) = 3 := by
          rw [hX_split]
          have hisc : isRCenter (T := T) hL hR (rcenterVert hL hR a b) := ⟨a, b, hc, rfl⟩
          simp only [hisc, decide_true, ↓reduceIte]; rfl
        have hnet : rcenterVert hL hR a b ≠ t := fun h => by
          have := congrArg rprodRank h; change 16 = d at this; omega
        exact ⟨hXc, by simp [g, hnet], hai.2, hau⟩
      | dormant =>
        have hdi := (hk_dorm i).mp hki
        have hnr : ¬ isRecv i := fun hr => by have := (hk_recv i).mpr hr; rw [hki] at this; cases this
        simp only [hnr, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hau
        rcases hdi.1 with ⟨a, b, hc, _, rfl⟩
        have hXc : X (rcenterVert hL hR a b) = 3 := by
          rw [hX_split]
          have hisc : isRCenter (T := T) hL hR (rcenterVert hL hR a b) := ⟨a, b, hc, rfl⟩
          simp only [hisc, decide_true, ↓reduceIte]; rfl
        have hnet : rcenterVert hL hR a b ≠ t := fun h => by
          have := congrArg rprodRank h; change 16 = d at this; omega
        have ha0 : BipartiteBalance.arrivals GH.verts y (rcenterVert hL hR a b) = 0 := hdi.2
        have hb0 : BipartiteBalance.usable GH.verts y k (rcenterVert hL hR a b) = 0 := by rw [← hau, ha0]
        exact ⟨hXc, by simp [g, hnet], ha0, hb0⟩
      | receiver =>
        have hri := (hk_recv i).mp hki
        simp only [hri, decide_true, ↓reduceIte] at hau
        have ⟨_, hX0, hnt⟩ := hrecv_props i hri
        exact ⟨hX0, by simp [g, hnt], hau⟩
    -- Componentwise projection of `IncPosPath` into `JRTUpPath`s!
    have hcomp_up : ∀ {p q : JRTVert L R T × JRTVert L 1 1},
        IncPosPath GH rprodRank y k p q → JRTUpPath L R T p.1 q.1 ∧ JRTUpPath L 1 1 p.2 q.2 := by
      intro p q h; induction h with
      | @single a b _ hy hr =>
        rcases hsupp a b hy with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · rcases h2 with hup | hdn
          · exact ⟨h1 ▸ JRTUpPath.refl _, JRTUpPath.step hup (JRTUpPath.refl _)⟩
          · have := JRTUp.rank_succ (hL := hL) (hR := Nat.le_refl 1) hdn; unfold rprodRank at hr; rw [h1] at hr; omega
        · rcases h1 with hup | hdn
          · exact ⟨JRTUpPath.step hup (JRTUpPath.refl _), h2 ▸ JRTUpPath.refl _⟩
          · have := JRTUp.rank_succ (hL := hL) (hR := hR) hdn; unfold rprodRank at hr; rw [h2] at hr; omega
      | @step a b c _ hy hr _ ih =>
        rcases hsupp a b hy with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · rcases h2 with hup | hdn
          · exact ⟨h1 ▸ ih.1, JRTUpPath.step hup ih.2⟩
          · have := JRTUp.rank_succ (hL := hL) (hR := Nat.le_refl 1) hdn; unfold rprodRank at hr; rw [h1] at hr; omega
        · rcases h1 with hup | hdn
          · exact ⟨JRTUpPath.step hup ih.1, h2 ▸ ih.2⟩
          · have := JRTUp.rank_succ (hL := hL) (hR := hR) hdn; unfold rprodRank at hr; rw [h2] at hr; omega
    -- Crossing extraction on `IncPosPath` at rank `d - 4 → d - 3`!
    have hcut : ∀ {p q : JRTVert L R T × JRTVert L 1 1},
        IncPosPath GH rprodRank y k p q → rprodRank p ≤ d - 4 → d - 3 ≤ rprodRank q →
        ∃ s s', rprodRank s = d - 4 ∧ rprodRank s' = d - 3 ∧ 0 < y s s' ∧
          JRTUpPath L R T p.1 s.1 ∧ JRTUpPath L 1 1 p.2 s.2 := by
      intro p q h; induction h with
      | @single a b _ hy hr =>
        intro ha hb; exact ⟨a, b, by omega, by omega, hy, JRTUpPath.refl _, JRTUpPath.refl _⟩
      | @step a b c _ hy hr _ ih =>
        intro ha hc
        by_cases hbr : rprodRank b ≤ d - 4
        · rcases ih hbr hc with ⟨s, s', hs, hs', hys, hp1, hp2⟩
          have hstep := hcomp_up (IncPosPath.single (k := k) ‹_› hy hr)
          exact ⟨s, s', hs, hs', hys, hstep.1.trans hp1, hstep.2.trans hp2⟩
        · exact ⟨a, b, by omega, by omega, hy, JRTUpPath.refl _, JRTUpPath.refl _⟩
    -- Discounted set `S`: reachable from `E` by nonempty positive non-dormant increasing path!
    let S : JRTVert L R T × JRTVert L 1 1 → Prop := fun v =>
      ∃ u, k u ≠ .plain ∧ k u ≠ .dormant ∧ IncPosPath GH rprodRank y k u v
    -- `S ∩ E = ∅` by letter persistence in both coordinates + `hE_uniq`!
    have hS_disj_E : ∀ v, k v ≠ .plain → k v ≠ .dormant → ¬ S v := by
      intro v hvp hvd ⟨u, hup, hud, hpath⟩
      rcases hE_nbhd u ⟨hup, hud⟩ with ⟨a₁, b₁, _, _, hnu⟩
      rcases hE_nbhd v ⟨hvp, hvd⟩ with ⟨a₂, b₂, _, _, hnv⟩
      have hlt := hpath.rank_lt
      have ⟨hp1, hp2⟩ := hcomp_up hpath
      rcases hnbhd_coords hnu with ⟨⟨ju1, hju1_7, hju1_D, hlu1, _, hu1⟩, ⟨ju2, hju2_7, hju2_D, hlu2, _, hu2⟩⟩
      rcases hnbhd_coords hnv with ⟨⟨jv1, hjv1_7, hjv1_D, hlv1, hjv1_9, hv1⟩, ⟨jv2, hjv2_7, hjv2_D, hlv2, hjv2_9, hv2⟩⟩
      have ha : a₁ = a₂ := by
        have hv1_lt : v.1.rank < D := by rw [hv1]; simp only [JRTVert.rank]; omega
        rcases JRTUpPath_word_letter_persist hL hR hp1 ⟨ju1, hju1_7, hju1_D, singleRWord hR a₁, hlu1, hu1, List.Mem.head _⟩ hv1_lt with
          ⟨_, _, _, w', _, hveq, ha1⟩
        rw [hv1] at hveq; cases hveq; simp only [singleRWord, List.mem_singleton] at ha1; exact ha1
      have hb : b₁ = b₂ := by
        have hv2_lt : v.2.rank < E := by rw [hv2]; simp only [JRTVert.rank]; omega
        rcases JRTUpPath_word_letter_persist hL (Nat.le_refl 1) hp2
            ⟨ju2, hju2_7, hju2_D, singleRWord (Nat.le_refl 1) b₁, hlu2, hu2, List.Mem.head _⟩ hv2_lt with
          ⟨_, _, _, w', _, hveq, hb1⟩
        rw [hv2] at hveq; cases hveq; simp only [singleRWord, List.mem_singleton] at hb1; exact hb1
      subst ha; subst hb
      have huv := hE_uniq ⟨hup, hud⟩ ⟨hvp, hvd⟩ hnu hnv
      subst huv; exact Nat.lt_irrefl _ hlt
    -- `t ∉ S` by crossing cut at `d - 4 → d - 3` + letter persistence!
    have ht_not_S : ¬ S t := by
      rintro ⟨u, hup, hud, hpath⟩
      rcases hE_nbhd u ⟨hup, hud⟩ with ⟨a, b, _, hnret, hnb⟩
      have hur := hnbhd_rank hnb
      rcases hcut hpath (by omega) (by rw [ht_rank]; omega) with ⟨s, s', hs_rk, hs'_rk, hys, hp1, hp2⟩
      have hs_in : s ∈ cs := mem_crossingSources_of_arc GH rprodRank d y hs_rk hs'_rk hys
      rcases hnbhd_coords hnb with ⟨⟨ju1, hju1_7, hju1_D, hlu1, _, hu1⟩, ⟨ju2, hju2_7, hju2_D, hlu2, _, hu2⟩⟩
      have hs1_le : s.1.rank ≤ D := by
        cases s.1 with
        | x _ => dsimp [JRTVert.rank]; omega
        | u _ => dsimp [JRTVert.rank]; omega
        | spine _ _ hiD => exact hiD
        | word _ _ hjD _ _ => dsimp [JRTVert.rank]; omega
      apply hnret; refine ⟨s, hs_in, ?_⟩
      dsimp only [matchesCross]
      by_cases hlt1 : s.1.rank < D
      · simp only [hlt1, ↓reduceIte]
        exact JRTUpPath_word_letter_persist hL hR hp1 ⟨ju1, hju1_7, hju1_D, singleRWord hR a, hlu1, hu1, List.Mem.head _⟩ hlt1
      · simp only [hlt1, ↓reduceIte]
        have hlt2 : s.2.rank < E := by unfold rprodRank at hs_rk; omega
        exact JRTUpPath_word_letter_persist hL (Nat.le_refl 1) hp2
          ⟨ju2, hju2_7, hju2_D, singleRWord (Nat.le_refl 1) b, hlu2, hu2, List.Mem.head _⟩ hlt2
    -- Define dual weights `z i = BipartiteBalance.scaled (2 ^ rprodRank i) (disc i)` and invoke `BipartiteBalance.balance_certificate`.
    let disc : JRTVert L R T × JRTVert L 1 1 → Bool := fun i => @decide (S i) (Classical.propDecidable _)
    let z : JRTVert L R T × JRTVert L 1 1 → Nat := fun i => BipartiteBalance.scaled (2 ^ rprodRank i) (disc i)
    have hedge : ∀ i j, 0 < y i j → k i ≠ .dormant → 2 * z j ≤ BipartiteBalance.rate (k i) (z i) := by
      intro i j hypos hki_nd
      have hplain_disc : k i ≠ .plain → disc i = false := fun hnp => by
        have hns : ¬ S i := hS_disj_E i hnp hki_nd; simp [disc, hns]
      have hstep : (2 ^ rprodRank j = 2 * 2 ^ rprodRank i ∧
                    ((disc i = true ∨ k i ≠ .plain) → disc j = true)) ∨
                   2 ^ rprodRank i = 2 * 2 ^ rprodRank j := by
        rcases rprodRank_valid hL hR i j (hsupp i j hypos) with hup | hdn
        · left
          refine ⟨by rw [hup, Nat.pow_succ, Nat.mul_comm], ?_⟩
          intro hcond
          have hSj : S j := by
            rcases hcond with hdi | hnp
            · have hSi : S i := @of_decide_eq_true (S i) (Classical.propDecidable _) hdi
              rcases hSi with ⟨u, hup', hud', hpu⟩
              exact ⟨u, hup', hud', hpu.append_single hki_nd hypos hup⟩
            · exact ⟨i, hnp, hki_nd, IncPosPath.single hki_nd hypos hup⟩
          simp [disc, hSj]
        · right; rw [hdn, Nat.pow_succ, Nat.mul_comm]
      exact BipartiteBalance.arc_rate (k i) (2 ^ rprodRank i) (2 ^ rprodRank j) (disc i) (disc j) hki_nd hplain_disc hstep
    have hcert : BipartiteBalance.total GH.verts (fun i => z i * g i) ≤
                 BipartiteBalance.total GH.verts (fun i => z i * BipartiteBalance.credit (k i) (X i)) :=
      BipartiteBalance.balance_certificate GH.verts y k X g z hbal hclass hedge
    -- Evaluate LHS = `4 * 2^d`!
    have hzt : z t = 4 * 2 ^ d := by
      have hd : disc t = false := by simp [disc, ht_not_S]
      simp only [z, hd, BipartiteBalance.scaled, ht_rank, Bool.false_eq_true, ↓reduceIte]
    have hlhs : BipartiteBalance.total GH.verts (fun i => z i * g i) = 4 * 2 ^ d := by
      have hcon : BipartiteBalance.total GH.verts (fun i => z i * g i) =
                  BipartiteBalance.total GH.verts (fun i => if i = t then 4 * 2 ^ d else 0) := by
        apply total_congr; intro i _
        by_cases hit : i = t
        · subst hit; simp [g, hzt]
        · simp [g, hit]
      rw [hcon, total_ite_eq GH.nodup (GH.complete t)]
    -- Bound RHS ≤ `4 * (P0 + 3 * U * (8 * B0))`!
    have hrhs : BipartiteBalance.total GH.verts (fun i => z i * BipartiteBalance.credit (k i) (X i)) ≤
                4 * (P0 + 3 * U * (8 * B0)) := by
      have hz_le4 : ∀ i, z i ≤ 4 * 2 ^ rprodRank i := fun i => by
        simp only [z]; cases disc i <;> simp [BipartiteBalance.scaled] <;> omega
      let origTerm : JRTVert L R T × JRTVert L 1 1 → Nat := fun p =>
        4 * (match p with | (.x a, .x _) => P0 / T + (if a.val < P0 % T then 1 else 0) | _ => 0)
      let retTerm : JRTVert L R T × JRTVert L 1 1 → Nat := fun i =>
        if @decide (∃ a b, RComp L R a b ∧ isRet a b ∧ i = rcenterVert hL hR a b) (Classical.propDecidable _)
        then 4 * (3 * U) else 0
      have hpoint : ∀ i, z i * BipartiteBalance.credit (k i) (X i) ≤ origTerm i + retTerm i := by
        intro i
        by_cases hc : isRCenter hL hR i
        · rcases hc with ⟨a, b, hcomp, rfl⟩
          by_cases hret : isRet a b
          · have h1 : z (rcenterVert hL hR a b) ≤ 4 * U := by
              have hle := hz_le4 (rcenterVert hL hR a b)
              have hr16 : rprodRank (rcenterVert (T := T) hL hR a b) = 16 := rfl
              have hU16 : 2 ^ 16 = U := by unfold U UParam; decide
              rw [hr16, hU16] at hle; exact hle
            have h2 : BipartiteBalance.credit (k (rcenterVert hL hR a b)) (X (rcenterVert hL hR a b)) ≤ 3 := by
              have hXc : X (rcenterVert hL hR a b) = 3 := by
                rw [hX_split]
                have hisc : isRCenter (T := T) hL hR (rcenterVert hL hR a b) := ⟨a, b, hcomp, rfl⟩
                simp only [hisc, decide_true, ↓reduceIte]; rfl
              rw [hXc]; cases k (rcenterVert hL hR a b) <;> simp [BipartiteBalance.credit]
            have hmul : z (rcenterVert hL hR a b) * BipartiteBalance.credit (k (rcenterVert hL hR a b)) (X (rcenterVert hL hR a b)) ≤
                4 * (3 * U) := by
              calc _ ≤ (4 * U) * 3 := Nat.mul_le_mul h1 h2
                _ = 4 * (3 * U) := by rw [Nat.mul_assoc, Nat.mul_comm U 3]
            have hcond : ∃ a' b', RComp L R a' b' ∧ isRet a' b' ∧ rcenterVert (T := T) hL hR a b = rcenterVert hL hR a' b' :=
              ⟨a, b, hcomp, hret, rfl⟩
            have hrt : retTerm (rcenterVert hL hR a b) = 4 * (3 * U) := by
              simp only [retTerm, hcond, decide_true, ↓reduceIte]
            rw [hrt]; omega
          · have hunret : isUnret (rcenterVert hL hR a b) := ⟨a, b, hcomp, hret, rfl⟩
            have hcred0 : BipartiteBalance.credit (k (rcenterVert hL hR a b)) (X (rcenterVert hL hR a b)) = 0 := by
              by_cases ha : 1 ≤ BipartiteBalance.arrivals GH.verts y (rcenterVert hL hR a b)
              · rw [(hk_act _).mpr ⟨hunret, ha⟩]; rfl
              · rw [(hk_dorm _).mpr ⟨hunret, by omega⟩]; rfl
            rw [hcred0, Nat.mul_zero]; exact Nat.zero_le _
        · have hcred_le : BipartiteBalance.credit (k i) (X i) ≤ X i := by cases k i <;> simp [BipartiteBalance.credit]
          by_cases hx0 : ∃ a b, i = (.x a, .x b)
          · rcases hx0 with ⟨a, b, rfl⟩
            have hz4 : z (.x a, .x b) ≤ 4 := by
              have := hz_le4 (.x a, .x b); simp [rprodRank, JRTVert.rank] at this; exact this
            have hmul : z (.x a, .x b) * BipartiteBalance.credit (k (.x a, .x b)) (X (.x a, .x b)) ≤
                4 * X (.x a, .x b) := Nat.mul_le_mul hz4 hcred_le
            have hXeq : X (.x a, .x b) = P0 / T + (if a.val < P0 % T then 1 else 0) := by
              rw [hX_split (.x a, .x b)]; simp [hc]
            calc z (.x a, .x b) * BipartiteBalance.credit (k (.x a, .x b)) (X (.x a, .x b))
                ≤ 4 * X (.x a, .x b) := hmul
              _ = origTerm (.x a, .x b) := by dsimp only [origTerm]; rw [hXeq]
              _ ≤ origTerm (.x a, .x b) + retTerm (.x a, .x b) := Nat.le_add_right _ _
          · have hX0 : X i = 0 := by
              rw [hX_split i]; simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              cases i with
              | mk u v =>
                cases u with
                | x a =>
                  cases v with
                  | x b => exact absurd ⟨a, b, rfl⟩ hx0
                  | u _ => rfl
                  | spine _ _ _ => rfl
                  | word _ _ _ _ _ => rfl
                | u _ => rfl
                | spine _ _ _ => rfl
                | word _ _ _ _ _ => rfl
            have hc0 : BipartiteBalance.credit (k i) (X i) = 0 := by omega
            rw [hc0, Nat.mul_zero]; exact Nat.zero_le _
      have hsum_le : BipartiteBalance.total GH.verts (fun i => z i * BipartiteBalance.credit (k i) (X i)) ≤
          BipartiteBalance.total GH.verts origTerm + BipartiteBalance.total GH.verts retTerm := by
        rw [← total_add_fn]; exact total_le_total GH.verts _ _ (fun i _ => hpoint i)
      have ho_tot : BipartiteBalance.total GH.verts origTerm = 4 * P0 := by
        dsimp only [origTerm]; rw [total_scale_left, hsum_rank0]
      have hr_tot : BipartiteBalance.total GH.verts retTerm ≤ 4 * (3 * U * (8 * B0)) := by
        rw [htotal_centers retTerm (fun p hnc => by
          have hno : ¬ ∃ a b, RComp L R a b ∧ isRet a b ∧ p = rcenterVert hL hR a b := by
            rintro ⟨a, b, hcomp, _, rfl⟩; exact hnc ⟨a, b, hcomp, rfl⟩
          simp [retTerm, hno])]
        have hrew : BipartiteBalance.total (allRLetters L R) (fun a =>
            BipartiteBalance.total (allRLetters L 1) (fun b => if RComp L R a b then retTerm (rcenterVert hL hR a b) else 0)) =
            (4 * (3 * U)) * BipartiteBalance.total (allRLetters L R) (fun a =>
              BipartiteBalance.total (allRLetters L 1) (fun b =>
                if RComp L R a b ∧ @decide (isRet a b) (Classical.propDecidable _) then 1 else 0)) := by
          rw [← total_scale_left]; apply total_congr; intro a _
          rw [← total_scale_left]; apply total_congr; intro b _
          by_cases hcomp : RComp L R a b
          · by_cases hret : isRet a b
            · have hcond : ∃ a' b', RComp L R a' b' ∧ isRet a' b' ∧ rcenterVert (T := T) hL hR a b = rcenterVert hL hR a' b' :=
                ⟨a, b, hcomp, hret, rfl⟩
              simp [retTerm, hcomp, hret, hcond]
            · have hno : ¬ ∃ a' b', RComp L R a' b' ∧ isRet a' b' ∧ rcenterVert (T := T) hL hR a b = rcenterVert hL hR a' b' := by
                rintro ⟨a', b', _, hret', heq⟩
                have ⟨ea, eb⟩ := rcenterVert_inj heq; subst ea; subst eb; exact hret hret'
              simp [retTerm, hcomp, hret, hno]
          · simp [hcomp]
        rw [hrew]
        have hcnt := hret_count_le cs
        have hcnt8 : cs.length * B0 ≤ 8 * B0 := Nat.mul_le_mul_right B0 hcs_len
        calc (4 * (3 * U)) * _
            ≤ (4 * (3 * U)) * (8 * B0) := Nat.mul_le_mul_left _ (Nat.le_trans hcnt hcnt8)
          _ = 4 * (3 * U * (8 * B0)) := Nat.mul_assoc 4 (3 * U) (8 * B0)
      rw [ho_tot] at hsum_le; rw [Nat.mul_add]; omega
    -- Final arithmetic contradiction:
    -- `2^d ≤ P0 + 24*U*B0` and `P0 + 3*L*B0 = 2^d + 4*T*Q` ⇒ `3*L*B0 ≤ 4*T*Q + 24*U*B0 < (24*U + 1)*B0 ≤ L*B0`!
    have hle_cancel : 2 ^ d ≤ P0 + 24 * U * B0 := by
      rw [hlhs] at hcert
      have h4 : 4 * 2 ^ d ≤ 4 * (P0 + 3 * U * (8 * B0)) := Nat.le_trans hcert hrhs
      have h2 : 2 ^ d ≤ P0 + 3 * U * (8 * B0) := Nat.le_of_mul_le_mul_left h4 (by omega)
      have h24 : 3 * U * (8 * B0) = 24 * U * B0 := by
        calc 3 * U * (8 * B0) = (3 * U * 8) * B0 := (Nat.mul_assoc _ 8 B0).symm
          _ = (3 * 8 * U) * B0 := by rw [Nat.mul_assoc 3 U 8, Nat.mul_comm U 8, ← Nat.mul_assoc 3 8 U]
          _ = 24 * U * B0 := rfl
      rw [h24] at h2; exact h2
    have h3LB : 3 * L * B0 = 3 * M := by dsimp only [M]; rw [Nat.mul_assoc]
    have h24B : 24 * U * B0 + B0 = (24 * U + 1) * B0 := by rw [Nat.add_mul, Nat.one_mul]
    have hLB_le : (24 * U + 1) * B0 ≤ L * B0 := Nat.mul_le_mul_right B0 (by omega)
    have hL_le_3L : L * B0 ≤ 3 * L * B0 := Nat.mul_le_mul_right B0 (by omega)
    omega
  refine ⟨JRT_connected hL hR, JRT_bipartite hL hR,
          JRT_connected hL (Nat.le_refl 1), JRT_bipartite hL (Nat.le_refl 1),
          fun a => JRT_deg_x hL hR a,
          JRT_1_1_exact_price hL,
          prop_many_origin_factor hL hR hT,
          hX_mass,
          fun a => ⟨by
            have hdiv : 3 ≤ P0 / T := by rw [Nat.le_div_iff_mul_le (by omega)]; omega
            change 2 < P0 / T + (if a.val < P0 % T then 1 else 0)
            omega, rfl⟩,
          fun a b hc => by
            change X (rcenterVert hL hR a b) = 3
            rw [hX_split]
            have hisc : isRCenter (T := T) hL hR (rcenterVert hL hR a b) := ⟨a, b, hc, rfl⟩
            simp only [hisc, decide_true, ↓reduceIte]
            rfl,
          hpow2_div,
          hX_not_solves⟩

end

end ManyOriginTheorem

end GraphPebbling.PaperA.AppendixA

