import PaperR5.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cheapest winning substock and binary run-length compression

Given a finite rooted tree `T`, bounds `0 ≤ L ≤ U`, and nonnegative site prices `p_v`
charged per unit chosen above `L_v`:
1. At each vertex `v`, merge its local sorted list (`L_v` zeros followed by `U_v - L_v`
   copies of `p_v`) with the paired child lists `pairList (nodeList c)`.
2. Prove `prefixSum (nodeList v) k` equals the exact minimum cost
   `∑_{u ∈ subtree v} (C u - L u) * p u` over all `L ≤ C ≤ U` with `k ≤ harvest T C v`
   (both lower bound and attainment), for every `k ≤ harvest T U v`.
3. Prove the total length of all pre-pair lists satisfies `∑_v |nodeList v| ≤ 2 * mass U`.
4. Prove the binary run-length compression bound: defining ordinary values at `v` as
   `{0} ∪ {2^{d(v,u)} p_u : u ∈ subtree v}`, every `nodeList v` contains at most
   `(subtreeSize v - 1)^2 ≤ n^2` exceptional occurrences and at most
   `subtreeSize v + 1 ≤ n + 1` ordinary distinct values (runs).
5. Define the run-length compressed merge and pair operators and prove exact equivalence
   `expandRuns (runNodeList v) = nodeList v`.
-/

namespace PaperR5

universe u

/-! ## Sorted list primitives: merge, pair, prefix sum -/

/-- Prefix sum of the first `k` entries of a list. -/
def prefixSum (l : List ℕ) (k : ℕ) : ℕ := (l.take k).sum

lemma prefixSum_zero (l : List ℕ) : prefixSum l 0 = 0 := by
  simp [prefixSum]

lemma prefixSum_mono {l : List ℕ} {i j : ℕ} (h : i ≤ j) :
    prefixSum l i ≤ prefixSum l j := by
  unfold prefixSum
  induction l generalizing i j with
  | nil => simp
  | cons a rest ih =>
    cases i with
    | zero => simp
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [List.take_succ_cons, List.sum_cons]
        exact Nat.add_le_add_left (ih (by omega)) a

lemma prefixSum_length (l : List ℕ) : prefixSum l l.length = l.sum := by
  simp [prefixSum]

lemma prefixSum_of_le {l : List ℕ} {k : ℕ} (h : l.length ≤ k) :
    prefixSum l k = l.sum := by
  rw [prefixSum, List.take_of_length_le h]

/-- Merge two sorted lists of natural numbers. -/
def sortedMerge : List ℕ → List ℕ → List ℕ
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys =>
    if x ≤ y then x :: sortedMerge xs (y :: ys)
    else y :: sortedMerge (x :: xs) ys
termination_by a b => a.length + b.length

lemma sortedMerge_length (a b : List ℕ) :
    (sortedMerge a b).length = a.length + b.length := by
  fun_induction sortedMerge a b with
  | case1 b => simp
  | case2 a => simp
  | case3 x xs y ys hxy ih => simp [ih]; omega
  | case4 x xs y ys hxy ih => simp [ih]; omega

lemma mem_sortedMerge (a b : List ℕ) (z : ℕ) :
    z ∈ sortedMerge a b ↔ z ∈ a ∨ z ∈ b := by
  fun_induction sortedMerge a b with
  | case1 b => simp
  | case2 a => simp
  | case3 x xs y ys hxy ih =>
    simp only [List.mem_cons, ih]; tauto
  | case4 x xs y ys hxy ih =>
    simp only [List.mem_cons, ih]; tauto

lemma sortedMerge_pairwise (a b : List ℕ)
    (ha : a.Pairwise (· ≤ ·)) (hb : b.Pairwise (· ≤ ·)) :
    (sortedMerge a b).Pairwise (· ≤ ·) := by
  fun_induction sortedMerge a b with
  | case1 b => exact hb
  | case2 a => exact ha
  | case3 x xs y ys hxy ih =>
    rw [List.pairwise_cons] at ha ⊢
    refine ⟨?_, ih ha.2 hb⟩
    intro z hz
    rcases (mem_sortedMerge xs (y :: ys) z).mp hz with h1 | h2
    · exact ha.1 z h1
    · rcases List.mem_cons.mp h2 with rfl | hys
      · exact hxy
      · exact le_trans hxy ((List.pairwise_cons.mp hb).1 z hys)
  | case4 x xs y ys hxy ih =>
    rw [List.pairwise_cons] at hb ⊢
    have hyx : y ≤ x := by omega
    refine ⟨?_, ih ha hb.2⟩
    intro z hz
    rcases (mem_sortedMerge (x :: xs) ys z).mp hz with h1 | h2
    · rcases List.mem_cons.mp h1 with rfl | hxs
      · exact hyx
      · exact le_trans hyx ((List.pairwise_cons.mp ha).1 z hxs)
    · exact hb.1 z h2

lemma sortedMerge_perm (a b : List ℕ) : (sortedMerge a b).Perm (a ++ b) := by
  fun_induction sortedMerge a b with
  | case1 b => simp
  | case2 a => simp
  | case3 x xs y ys _ ih => exact ih.cons x
  | case4 x xs y ys _ ih =>
    have h1 : (y :: sortedMerge (x :: xs) ys).Perm (y :: ((x :: xs) ++ ys)) := ih.cons y
    have h2 : (y :: ((x :: xs) ++ ys)).Perm ((x :: xs) ++ y :: ys) := List.perm_middle.symm
    exact h1.trans h2

/-- Exactness: for any sorted `a, b` and `k ≤ a.length + b.length`, the prefix sum of
`sortedMerge a b` is attained by some valid split `i + j = k`. -/
lemma exists_split_prefixSum_sortedMerge (a b : List ℕ) (k : ℕ)
    (hk : k ≤ a.length + b.length) :
    ∃ i j : ℕ, i ≤ a.length ∧ j ≤ b.length ∧ i + j = k ∧
      prefixSum a i + prefixSum b j = prefixSum (sortedMerge a b) k := by
  fun_induction sortedMerge a b generalizing k with
  | case1 b =>
    refine ⟨0, k, by simp, by simpa using hk, by omega, ?_⟩
    simp [prefixSum]
  | case2 a =>
    refine ⟨k, 0, by simpa using hk, by simp, by omega, ?_⟩
    simp [prefixSum]
  | case3 x xs y ys hxy ih =>
    cases k with
    | zero => exact ⟨0, 0, Nat.zero_le _, Nat.zero_le _, rfl, by simp [prefixSum]⟩
    | succ k =>
      have hk' : k ≤ xs.length + (y :: ys).length := by simp at hk ⊢; omega
      rcases ih k hk' with ⟨i, j, hi, hj, hij, hsum⟩
      refine ⟨i + 1, j, by simp [hi], hj, by omega, ?_⟩
      simp only [prefixSum, List.take_succ_cons, List.sum_cons] at hsum ⊢
      omega
  | case4 x xs y ys hxy ih =>
    cases k with
    | zero => exact ⟨0, 0, Nat.zero_le _, Nat.zero_le _, rfl, by simp [prefixSum]⟩
    | succ k =>
      have hk' : k ≤ (x :: xs).length + ys.length := by simp at hk ⊢; omega
      rcases ih k hk' with ⟨i, j, hi, hj, hij, hsum⟩
      refine ⟨i, j + 1, hi, by simp [hj], by omega, ?_⟩
      simp only [prefixSum, List.take_succ_cons, List.sum_cons] at hsum ⊢
      omega

/-- Sum of the first `k` elements of a sorted list is ≤ sum of any `k`-element submultiset. -/
theorem prefixSum_le_of_take_perm {s sub : List ℕ} (hs : s.Pairwise (· ≤ ·))
    (hperm : ∃ rest, s.Perm (sub ++ rest)) :
    prefixSum s sub.length ≤ sub.sum := by
  have haux : ∀ (s : List ℕ), s.Pairwise (· ≤ ·) →
      ∀ (sub rest : List ℕ), s.Perm (sub ++ rest) →
        (s.take sub.length).sum ≤ sub.sum := by
    intro s
    induction s with
    | nil =>
      intro _ sub rest hp
      have : sub.length = 0 := by have := hp.length_eq; simp at this; omega
      simp [List.eq_nil_of_length_eq_zero this]
    | cons a as ih =>
      intro hs sub rest hp
      cases sub with
      | nil => simp
      | cons b bs =>
        rw [List.pairwise_cons] at hs
        have ha_mem : a ∈ (b :: bs) ++ rest := hp.symm.mem_iff.mpr List.mem_cons_self
        have ha_le_b : a ≤ b := by
          have hb_mem : b ∈ a :: as := hp.mem_iff.mpr List.mem_cons_self
          rcases List.mem_cons.mp hb_mem with rfl | hb_as
          · exact le_rfl
          · exact hs.1 b hb_as
        simp only [List.length_cons, List.take_succ_cons, List.sum_cons]
        have hp_er : as.Perm (((b :: bs) ++ rest).erase a) := by
          simpa [List.erase_cons_head] using hp.erase a
        by_cases ha_in_sub : a ∈ b :: bs
        · have heq : ((b :: bs) ++ rest).erase a = (b :: bs).erase a ++ rest :=
            List.erase_append_left _ ha_in_sub
          rw [heq] at hp_er
          have hlen : ((b :: bs).erase a).length = bs.length := by
            rw [List.length_erase_of_mem ha_in_sub]; simp
          have hih := ih hs.2 ((b :: bs).erase a) rest hp_er
          rw [hlen] at hih
          have hsum_eq : a + ((b :: bs).erase a).sum = (b :: bs).sum := by
            have := List.perm_cons_erase ha_in_sub
            have := this.sum_eq; simp at this ⊢; omega
          simp only [List.sum_cons] at hsum_eq
          omega
        · have ha_in_rest : a ∈ rest := by
            rcases List.mem_append.mp ha_mem with h1 | h2
            · exact absurd h1 ha_in_sub
            · exact h2
          have heq : ((b :: bs) ++ rest).erase a = (b :: bs) ++ rest.erase a :=
            List.erase_append_right _ ha_in_sub
          rw [heq] at hp_er
          have hp_swap : as.Perm (bs ++ (b :: rest.erase a)) :=
            hp_er.trans (List.perm_middle.symm : ((b :: bs) ++ rest.erase a).Perm (bs ++ b :: rest.erase a))
          have hih := ih hs.2 bs (b :: rest.erase a) hp_swap
          omega
  rcases hperm with ⟨rest, hp⟩
  exact haux s hs sub rest hp

/-- Exact optimal prefix-sum inequality for `sortedMerge`. -/
theorem prefixSum_sortedMerge_opt (a b : List ℕ)
    (ha : a.Pairwise (· ≤ ·)) (hb : b.Pairwise (· ≤ ·))
    (i j : ℕ) (hi : i ≤ a.length) (hj : j ≤ b.length) :
    prefixSum (sortedMerge a b) (i + j) ≤ prefixSum a i + prefixSum b j := by
  have hperm : (sortedMerge a b).Perm
      ((a.take i ++ b.take j) ++ (a.drop i ++ b.drop j)) := by
    refine (sortedMerge_perm a b).trans ?_
    have ha_sp : a = a.take i ++ a.drop i := (List.take_append_drop i a).symm
    have hb_sp : b = b.take j ++ b.drop j := (List.take_append_drop j b).symm
    conv_lhs => rw [ha_sp, hb_sp]
    rw [List.append_assoc, List.append_assoc]
    apply List.Perm.append_left
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  have hlen : (a.take i ++ b.take j).length = i + j := by
    simp [Nat.min_eq_left hi, Nat.min_eq_left hj]
  have hsum := prefixSum_le_of_take_perm (sortedMerge_pairwise a b ha hb) ⟨_, hperm⟩
  rw [hlen, List.sum_append] at hsum
  exact hsum

/-- Pair consecutive elements of a list, discarding an unmatched trailing element. -/
def pairList : List ℕ → List ℕ
  | x :: y :: rest => (x + y) :: pairList rest
  | _ => []

lemma pairList_length (l : List ℕ) : (pairList l).length = l.length / 2 := by
  fun_induction pairList l with
  | case1 x y rest ih => simp [ih]; omega
  | case2 l h =>
    match l with
    | [] => simp
    | [_] => simp
    | _ :: _ :: _ => exact absurd rfl (h _ _ _)

lemma pairList_pairwise {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    (pairList l).Pairwise (· ≤ ·) := by
  fun_induction pairList l with
  | case1 x y rest ih =>
    rw [List.pairwise_cons] at hl
    have hl2 := List.pairwise_cons.mp hl.2
    rw [List.pairwise_cons]
    refine ⟨?_, ih hl2.2⟩
    intro z hz
    have hmem_pair : ∀ (r : List ℕ) (w : ℕ), w ∈ pairList r →
        ∃ u v, u ∈ r ∧ v ∈ r ∧ w = u + v := by
      intro r
      fun_induction pairList r with
      | case1 a b rs ihr =>
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hrest
        · exact ⟨a, b, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
        · rcases ihr w hrest with ⟨u, v, hu, hv, rfl⟩
          exact ⟨u, v, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu),
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv), rfl⟩
      | case2 r hr => intro w hw; cases hw
    rcases hmem_pair rest z hz with ⟨u, v, hu, hv, rfl⟩
    have hxu : x ≤ u := hl.1 u (List.mem_cons_of_mem y hu)
    have hyv : y ≤ v := hl2.1 v hv
    omega
  | case2 _ _ => simp

lemma prefixSum_pairList (l : List ℕ) (k : ℕ) (hk : k ≤ l.length / 2) :
    prefixSum (pairList l) k = prefixSum l (2 * k) := by
  fun_induction pairList l generalizing k with
  | case1 x y rest ih =>
    cases k with
    | zero => simp [prefixSum]
    | succ k =>
      have hk2 : 2 * (k + 1) = (2 * k) + 2 := by omega
      have hk' : k ≤ rest.length / 2 := by simp at hk; omega
      have := ih k hk'
      simp only [prefixSum, List.take_succ_cons, List.sum_cons, hk2] at this ⊢
      omega
  | case2 l h =>
    match l with
    | [] => simp [prefixSum]
    | [x] =>
      simp at hk; subst hk; simp [prefixSum]
    | _ :: _ :: _ => exact absurd rfl (h _ _ _)

/-- Merge a list of sorted lists sequentially. -/
def sortedMergeAll : List (List ℕ) → List ℕ
  | [] => []
  | l :: ls => sortedMerge l (sortedMergeAll ls)

lemma sortedMergeAll_length (ls : List (List ℕ)) :
    (sortedMergeAll ls).length = (ls.map List.length).sum := by
  induction ls with
  | nil => simp [sortedMergeAll]
  | cons l ls ih => simp [sortedMergeAll, sortedMerge_length, ih]

lemma sortedMergeAll_pairwise (ls : List (List ℕ))
    (h : ∀ l ∈ ls, l.Pairwise (· ≤ ·)) :
    (sortedMergeAll ls).Pairwise (· ≤ ·) := by
  induction ls with
  | nil => simp [sortedMergeAll]
  | cons l ls ih =>
    exact sortedMerge_pairwise l (sortedMergeAll ls)
      (h l List.mem_cons_self) (ih fun l' hl' => h l' (List.mem_cons_of_mem l hl'))

lemma sortedMergeAll_perm (ls : List (List ℕ)) :
    (sortedMergeAll ls).Perm ls.flatten := by
  induction ls with
  | nil => simp [sortedMergeAll]
  | cons l ls ih =>
    exact (sortedMerge_perm l (sortedMergeAll ls)).trans (List.Perm.append_left l ih)

/-- Merge a finset of sorted lists indexed by `α`. -/
noncomputable def mergeFinset {α : Type*} (S : Finset α) (f : α → List ℕ) : List ℕ :=
  sortedMergeAll (S.toList.map f)

lemma mergeFinset_length {α : Type*} (S : Finset α) (f : α → List ℕ) :
    (mergeFinset S f).length = ∑ c ∈ S, (f c).length := by
  unfold mergeFinset
  rw [sortedMergeAll_length, List.map_map]
  exact Finset.sum_map_toList S (fun c => (f c).length)

lemma mergeFinset_pairwise {α : Type*} (S : Finset α) (f : α → List ℕ)
    (hf : ∀ c ∈ S, (f c).Pairwise (· ≤ ·)) :
    (mergeFinset S f).Pairwise (· ≤ ·) := by
  apply sortedMergeAll_pairwise
  intro l hl
  rcases List.mem_map.mp hl with ⟨c, hc, rfl⟩
  exact hf c (Finset.mem_toList.mp hc)

lemma prefixSum_mergeFinset_le {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → List ℕ) (hf : ∀ c ∈ S, (f c).Pairwise (· ≤ ·))
    (q : α → ℕ) (hq : ∀ c ∈ S, q c ≤ (f c).length) :
    prefixSum (mergeFinset S f) (∑ c ∈ S, q c) ≤ ∑ c ∈ S, prefixSum (f c) (q c) := by
  have haux : ∀ (L : List α), (∀ c ∈ L, (f c).Pairwise (· ≤ ·)) →
      (∀ c ∈ L, q c ≤ (f c).length) →
      prefixSum (sortedMergeAll (L.map f)) ((L.map q).sum) ≤
        (L.map fun c => prefixSum (f c) (q c)).sum := by
    intro L
    induction L with
    | nil => intro _ _; simp [sortedMergeAll, prefixSum]
    | cons a as ih =>
      intro hfa hqa
      simp only [List.map_cons, List.sum_cons, sortedMergeAll]
      have hlen_rest : ((as.map q).sum) ≤ (sortedMergeAll (as.map f)).length := by
        rw [sortedMergeAll_length, List.map_map]
        have hsum_le : ∀ (L' : List α), (∀ c ∈ L', q c ≤ (f c).length) →
            (L'.map q).sum ≤ (L'.map (List.length ∘ f)).sum := by
          intro L'; induction L' with
          | nil => intro _; simp
          | cons b bs ihb =>
            intro hb
            simp only [List.map_cons, List.sum_cons, Function.comp_apply]
            exact Nat.add_le_add (hb b List.mem_cons_self)
              (ihb fun c hc => hb c (List.mem_cons_of_mem b hc))
        exact hsum_le as (fun c hc => hqa c (List.mem_cons_of_mem a hc))
      calc prefixSum (sortedMerge (f a) (sortedMergeAll (as.map f))) (q a + (as.map q).sum)
          ≤ prefixSum (f a) (q a) + prefixSum (sortedMergeAll (as.map f)) ((as.map q).sum) :=
            prefixSum_sortedMerge_opt (f a) (sortedMergeAll (as.map f))
              (hfa a List.mem_cons_self)
              (sortedMergeAll_pairwise (as.map f) fun l hl => by
                rcases List.mem_map.mp hl with ⟨c, hc, rfl⟩
                exact hfa c (List.mem_cons_of_mem a hc))
              (q a) ((as.map q).sum) (hqa a List.mem_cons_self) hlen_rest
        _ ≤ prefixSum (f a) (q a) + (as.map fun c => prefixSum (f c) (q c)).sum :=
            Nat.add_le_add_left (ih (fun c hc => hfa c (List.mem_cons_of_mem a hc))
              (fun c hc => hqa c (List.mem_cons_of_mem a hc))) _
  have h := haux S.toList (fun c hc => hf c (Finset.mem_toList.mp hc))
    (fun c hc => hq c (Finset.mem_toList.mp hc))
  simpa [mergeFinset, Finset.sum_toList] using h

lemma exists_split_prefixSum_mergeFinset {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → List ℕ) (k : ℕ) (hk : k ≤ ∑ c ∈ S, (f c).length) :
    ∃ q : α → ℕ, (∀ c ∈ S, q c ≤ (f c).length) ∧
      ∑ c ∈ S, q c = k ∧
      ∑ c ∈ S, prefixSum (f c) (q c) = prefixSum (mergeFinset S f) k := by
  have haux : ∀ (L : List α), L.Nodup → ∀ k, k ≤ (L.map fun c => (f c).length).sum →
      ∃ q : α → ℕ, (∀ c ∈ L, q c ≤ (f c).length) ∧
        (L.map q).sum = k ∧
        (L.map fun c => prefixSum (f c) (q c)).sum =
          prefixSum (sortedMergeAll (L.map f)) k := by
    intro L
    induction L with
    | nil =>
      intro _ k hk
      simp at hk; subst hk
      exact ⟨fun _ => 0, fun _ h => by simp at h, rfl, by simp [sortedMergeAll, prefixSum]⟩
    | cons a as ih =>
      intro hnd k hk
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons, sortedMergeAll] at hk ⊢
      have hk' : k ≤ (f a).length + (sortedMergeAll (as.map f)).length := by
        rw [sortedMergeAll_length, List.map_map]; exact hk
      rcases exists_split_prefixSum_sortedMerge (f a) (sortedMergeAll (as.map f)) k hk'
        with ⟨i, j, hi, hj, hij, hsum⟩
      have hj' : j ≤ (as.map fun c => (f c).length).sum := by
        rw [sortedMergeAll_length, List.map_map] at hj; exact hj
      rcases ih hnd.2 j hj' with ⟨q0, hq0_le, hq0_sum, hq0_ps⟩
      let q : α → ℕ := fun c => if c = a then i else q0 c
      have hmap_q : as.map q = as.map q0 :=
        List.map_congr_left fun c hc => by simp [q, show c ≠ a from fun h => hnd.1 (h ▸ hc)]
      have hmap_ps : (as.map fun c => prefixSum (f c) (q c)) =
          (as.map fun c => prefixSum (f c) (q0 c)) :=
        List.map_congr_left fun c hc => by simp [q, show c ≠ a from fun h => hnd.1 (h ▸ hc)]
      refine ⟨q, ?_, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hcas
        · simp [q, hi]
        · simp [q, show c ≠ a from fun h => hnd.1 (h ▸ hcas), hq0_le c hcas]
      · simp [q, hmap_q, hq0_sum, hij]
      · simp [q, hmap_ps, hq0_ps, hsum]
  have hk' : k ≤ (S.toList.map fun c => (f c).length).sum := by
    rw [Finset.sum_map_toList]; exact hk
  rcases haux S.toList S.nodup_toList k hk' with ⟨q, hq_le, hq_sum, hq_ps⟩
  exact ⟨q, fun c hc => hq_le c (Finset.mem_toList.mpr hc),
    by rw [← Finset.sum_map_toList]; exact hq_sum,
    by rw [← Finset.sum_map_toList]; exact hq_ps⟩

/-! ## Substock cost optimization on a rooted tree -/

namespace RootedTree

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Local sorted list at vertex `v`: `L v` zeros followed by `U v - L v` copies of `p v`. -/
def localList (L U p : Config V) (v : V) : List ℕ :=
  List.replicate (L v) 0 ++ List.replicate (U v - L v) (p v)

omit [Fintype V] [DecidableEq V] in
lemma localList_length (L U p : Config V) (hLU : ∀ v, L v ≤ U v) (v : V) :
    (localList L U p v).length = U v := by
  simp [localList]; have := hLU v; omega

omit [Fintype V] [DecidableEq V] in
lemma localList_pairwise (L U p : Config V) (v : V) :
    (localList L U p v).Pairwise (· ≤ ·) := by
  unfold localList
  rw [List.pairwise_append]
  refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
    List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
  intro x hx y hy
  rw [List.mem_replicate.mp hx |>.2]; exact Nat.zero_le _

omit [Fintype V] [DecidableEq V] in
lemma prefixSum_localList (L U p : Config V) (v : V) (q : ℕ) (hq : q ≤ U v) :
    prefixSum (localList L U p v) q = (q - L v) * p v := by
  unfold prefixSum localList
  rw [List.take_append]
  simp only [List.length_replicate, List.take_replicate, List.sum_append,
    List.sum_replicate, smul_eq_mul, mul_zero, zero_add]
  congr 1; omega

/-- Bottom-up merged-and-paired sorted cost list at vertex `v`. -/
noncomputable def nodeList (T : RootedTree V) (L U p : Config V) : V → List ℕ :=
  T.recBottomUp fun v rec =>
    sortedMerge (localList L U p v)
      (mergeFinset (T.children v) fun c =>
        if hc : c ∈ T.children v then pairList (rec c hc) else [])

lemma nodeList_eq (T : RootedTree V) (L U p : Config V) (v : V) :
    T.nodeList L U p v =
      sortedMerge (localList L U p v)
        (mergeFinset (T.children v) fun c => pairList (T.nodeList L U p c)) := by
  unfold nodeList
  rw [recBottomUp_eq]
  congr 1
  unfold mergeFinset
  congr 1
  apply List.map_congr_left
  intro c hc
  simp [Finset.mem_toList.mp hc]

lemma nodeList_length (T : RootedTree V) (L U p : Config V) (hLU : ∀ v, L v ≤ U v) :
    ∀ v, (T.nodeList L U p v).length = T.harvest U v :=
  T.induction_bottom_up fun v ih => by
    rw [nodeList_eq, sortedMerge_length, localList_length L U p hLU v,
      mergeFinset_length, harvest_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro c hc
    rw [pairList_length, ih c hc]

lemma nodeList_pairwise (T : RootedTree V) (L U p : Config V) :
    ∀ v, (T.nodeList L U p v).Pairwise (· ≤ ·) :=
  T.induction_bottom_up fun v ih => by
    rw [nodeList_eq]
    exact sortedMerge_pairwise _ _ (localList_pairwise L U p v)
      (mergeFinset_pairwise _ _ fun c hc => pairList_pairwise (ih c hc))

/-- **Total pre-pair list length bound (Theorem 13):** `∑_v |nodeList v| ≤ 2 * mass U`. -/
theorem total_list_length_le_two_mass (T : RootedTree V) (L U p : Config V)
    (hLU : ∀ v, L v ≤ U v) :
    ∑ v : V, (T.nodeList L U p v).length ≤ 2 * mass U := by
  have heq : ∑ v : V, (T.nodeList L U p v).length = ∑ v : V, T.harvest U v :=
    Finset.sum_congr rfl fun v _ => T.nodeList_length L U p hLU v
  rw [heq]
  exact T.sum_harvest_le_two_mass U

/-- **Theorem 13 (Cheapest winning substock):**
For every `v : V` and every attainable quota `k ≤ harvest T U v`:
1. Every substock `L ≤ C ≤ U` with `k ≤ harvest T C v` costs at least `prefixSum (nodeList v) k`.
2. There exists a substock `L ≤ C ≤ U` (equal to `L` outside `subtree v`) achieving
   `k ≤ harvest T C v` with exact cost `prefixSum (nodeList v) k`. -/
theorem cheapest_substock_exact (T : RootedTree V) (L U p : Config V)
    (hLU : ∀ v, L v ≤ U v) :
    ∀ (v : V) (k : ℕ), k ≤ T.harvest U v →
      (∀ C : Config V, (∀ u, L u ≤ C u) → (∀ u, C u ≤ U u) →
        k ≤ T.harvest C v →
        prefixSum (T.nodeList L U p v) k ≤ ∑ u ∈ T.subtree v, (C u - L u) * p u) ∧
      (∃ C : Config V, (∀ u, L u ≤ C u) ∧ (∀ u, C u ≤ U u) ∧
        (∀ u, u ∉ T.subtree v → C u = L u) ∧
        k ≤ T.harvest C v ∧
        ∑ u ∈ T.subtree v, (C u - L u) * p u = prefixSum (T.nodeList L U p v) k) := by
  refine T.induction_bottom_up fun v ih => ?_
  intro k hk
  constructor
  · -- Lower bound: decompose `C`'s harvest into `C v` and child outputs `q_c`.
    intro C hLC hCU hCk
    have hq_le : ∀ c ∈ T.children v, T.harvest C c / 2 ≤ (pairList (T.nodeList L U p c)).length := by
      intro c _
      rw [pairList_length, T.nodeList_length L U p hLU c]
      exact Nat.div_le_div_right (T.harvest_mono hCU c)
    have hsum_ge : k ≤ C v + ∑ c ∈ T.children v, T.harvest C c / 2 := by
      rwa [← T.harvest_eq C v]
    have hchild_ps : ∀ c ∈ T.children v,
        prefixSum (pairList (T.nodeList L U p c)) (T.harvest C c / 2) ≤
          ∑ u ∈ T.subtree c, (C u - L u) * p u := by
      intro c hc
      rw [prefixSum_pairList _ _ (by rw [T.nodeList_length L U p hLU c]; exact Nat.div_le_div_right (T.harvest_mono hCU c))]
      have h2le : 2 * (T.harvest C c / 2) ≤ T.harvest C c := Nat.mul_div_le _ _
      have h2U : 2 * (T.harvest C c / 2) ≤ T.harvest U c :=
        le_trans h2le (T.harvest_mono hCU c)
      exact (ih c hc (2 * (T.harvest C c / 2)) h2U).1 C hLC hCU h2le
    calc prefixSum (T.nodeList L U p v) k
        ≤ prefixSum (T.nodeList L U p v) (C v + ∑ c ∈ T.children v, T.harvest C c / 2) :=
          prefixSum_mono hsum_ge
      _ ≤ prefixSum (localList L U p v) (C v) +
          prefixSum (mergeFinset (T.children v) fun c => pairList (T.nodeList L U p c))
            (∑ c ∈ T.children v, T.harvest C c / 2) := by
          rw [nodeList_eq]
          apply prefixSum_sortedMerge_opt _ _ (localList_pairwise L U p v)
            (mergeFinset_pairwise _ _ fun c _ => pairList_pairwise (T.nodeList_pairwise L U p c))
          · rw [localList_length L U p hLU v]; exact hCU v
          · rw [mergeFinset_length]; exact Finset.sum_le_sum hq_le
      _ ≤ (C v - L v) * p v +
          ∑ c ∈ T.children v, prefixSum (pairList (T.nodeList L U p c)) (T.harvest C c / 2) := by
          rw [prefixSum_localList L U p v (C v) (hCU v)]
          exact Nat.add_le_add_left
            (prefixSum_mergeFinset_le (T.children v)
              (fun c => pairList (T.nodeList L U p c))
              (fun c _ => pairList_pairwise (T.nodeList_pairwise L U p c))
              (fun c => T.harvest C c / 2) hq_le) _
      _ ≤ (C v - L v) * p v + ∑ c ∈ T.children v, ∑ u ∈ T.subtree c, (C u - L u) * p u :=
          Nat.add_le_add_left (Finset.sum_le_sum hchild_ps) _
      _ = ∑ u ∈ T.subtree v, (C u - L u) * p u :=
          (T.sum_over_subtree (fun u => (C u - L u) * p u) v).symm
  · -- Attainment: split `k` along `nodeList v`, then recursively build disjoint child substocks.
    have hk_len : k ≤ (localList L U p v).length +
        (mergeFinset (T.children v) fun c => pairList (T.nodeList L U p c)).length := by
      rw [← sortedMerge_length, ← nodeList_eq, T.nodeList_length L U p hLU v]; exact hk
    rcases exists_split_prefixSum_sortedMerge (localList L U p v)
      (mergeFinset (T.children v) fun c => pairList (T.nodeList L U p c)) k hk_len
      with ⟨kv, kch, hkv, hkch, hsum_k, hps_split⟩
    have hkvU : kv ≤ U v := by rwa [localList_length L U p hLU v] at hkv
    have hkch' : kch ≤ ∑ c ∈ T.children v, (pairList (T.nodeList L U p c)).length := by
      rwa [mergeFinset_length] at hkch
    rcases exists_split_prefixSum_mergeFinset (T.children v)
      (fun c => pairList (T.nodeList L U p c)) kch hkch' with ⟨q, hq_le, hq_sum, hq_ps⟩
    have hch : ∀ c ∈ T.children v,
        ∃ Cc : Config V, (∀ u, L u ≤ Cc u) ∧ (∀ u, Cc u ≤ U u) ∧
          (∀ u, u ∉ T.subtree c → Cc u = L u) ∧
          2 * q c ≤ T.harvest Cc c ∧
          ∑ u ∈ T.subtree c, (Cc u - L u) * p u = prefixSum (T.nodeList L U p c) (2 * q c) := by
      intro c hc
      have h2U : 2 * q c ≤ T.harvest U c := by
        have := hq_le c hc
        rw [pairList_length, T.nodeList_length L U p hLU c] at this
        omega
      exact (ih c hc (2 * q c) h2U).2
    classical
    choose Cc hCc using hch
    -- Combine `C v := max (L v) kv` with disjoint child substocks.
    let C : Config V := fun u =>
      if u = v then max (L v) kv
      else if h : ∃ c ∈ T.children v, u ∈ T.subtree c then
        Cc h.choose h.choose_spec.1 u
      else L u
    have hC_v : C v = max (L v) kv := by simp [C]
    have hC_on_c : ∀ (c : V) (hc : c ∈ T.children v) (u : V),
        u ∈ T.subtree c → C u = Cc c hc u := by
      intro c hc u hu
      have huv : u ≠ v := fun heq => by
        subst heq
        have := isDesc_depth_le ((T.mem_subtree_iff c u).mp hu)
        have := T.hdepth c u (mem_children.mp hc); omega
      have hex : ∃ c' ∈ T.children v, u ∈ T.subtree c' := ⟨c, hc, hu⟩
      simp only [C, huv, ite_false, dite_eq_left hex]
      have heq_c : hex.choose = c :=
        isDesc_children_disjoint hex.choose_spec.1 hc
          ((T.mem_subtree_iff hex.choose u).mp hex.choose_spec.2)
          ((T.mem_subtree_iff c u).mp hu)
      cases heq_c; rfl
    refine ⟨C, ?_, ?_, ?_, ?_, ?_⟩
    · intro u
      by_cases huv : u = v
      · subst huv; simp [C]
      · by_cases hex : ∃ c ∈ T.children v, u ∈ T.subtree c
        · simp only [C, huv, ite_false, dite_eq_left hex]; exact (hCc _ hex.choose_spec.1).1 u
        · simp [C, huv, hex]
    · intro u
      by_cases huv : u = v
      · subst huv; simp [C, hLU u, hkvU]
      · by_cases hex : ∃ c ∈ T.children v, u ∈ T.subtree c
        · simp only [C, huv, ite_false, dite_eq_left hex]; exact (hCc _ hex.choose_spec.1).2.1 u
        · simp [C, huv, hex, hLU u]
    · intro u hu
      have huv : u ≠ v := fun heq => hu (heq ▸ (T.mem_subtree_iff v v).mpr (isDesc_refl T v))
      have hno : ¬ ∃ c ∈ T.children v, u ∈ T.subtree c := by
        rintro ⟨c, hc, huc⟩
        exact hu ((T.mem_subtree_iff v u).mpr
          (isDesc_trans (isDesc_child T hc) ((T.mem_subtree_iff c u).mp huc)))
      simp [C, huv, hno]
    · rw [T.harvest_eq C v, hC_v]
      have hsum_q : ∑ c ∈ T.children v, q c ≤ ∑ c ∈ T.children v, T.harvest C c / 2 := by
        apply Finset.sum_le_sum
        intro c hc
        have hcongr : T.harvest C c = T.harvest (Cc c hc) c :=
          T.harvest_congr_subtree c fun u hu => hC_on_c c hc u hu
        rw [hcongr]
        have := (hCc c hc).2.2.2.1; omega
      omega
    · rw [T.sum_over_subtree (fun u => (C u - L u) * p u) v, hC_v]
      have hv_cost : (max (L v) kv - L v) * p v = prefixSum (localList L U p v) kv := by
        rw [prefixSum_localList L U p v kv hkvU]; congr 1; omega
      have hch_cost : ∑ c ∈ T.children v, ∑ u ∈ T.subtree c, (C u - L u) * p u =
          ∑ c ∈ T.children v, prefixSum (pairList (T.nodeList L U p c)) (q c) := by
        apply Finset.sum_congr rfl
        intro c hc
        rw [Finset.sum_congr rfl fun u hu => by rw [hC_on_c c hc u hu]]
        rw [(hCc c hc).2.2.2.2, prefixSum_pairList _ _ (by have := hq_le c hc; rwa [pairList_length] at this)]
      rw [hv_cost, hch_cost, hq_ps, nodeList_eq, hps_split]

end RootedTree

/-! ## Binary run-length compression and polynomial size bound -/

/-- Expand a run-length encoded list of `(value, count)` pairs into a flat list. -/
def expandRuns : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (v, k) :: rest => List.replicate k v ++ expandRuns rest

/-- Merge two sorted run-length lists, coalescing equal values. -/
def runMerge : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], b => b
  | a, [] => a
  | (x, kx) :: xs, (y, ky) :: ys =>
    if x < y then (x, kx) :: runMerge xs ((y, ky) :: ys)
    else if y < x then (y, ky) :: runMerge ((x, kx) :: xs) ys
    else (x, kx + ky) :: runMerge xs ys
termination_by a b => a.length + b.length

/-- Push a single run `(v, k)` onto the front of a run-length list, coalescing if equal. -/
def consRun (v k : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => if k = 0 then [] else [(v, k)]
  | (w, kw) :: rest =>
    if k = 0 then (w, kw) :: rest
    else if v = w then (v, k + kw) :: rest
    else (v, k) :: (w, kw) :: rest

lemma expandRuns_consRun (v k : ℕ) (rs : List (ℕ × ℕ)) :
    expandRuns (consRun v k rs) = List.replicate k v ++ expandRuns rs := by
  cases rs with
  | nil =>
    simp only [consRun]
    split_ifs with hk
    · subst hk; simp [expandRuns]
    · simp [expandRuns]
  | cons p rest =>
    rcases p with ⟨w, kw⟩
    simp only [consRun]
    split_ifs with hk heq
    · subst hk; simp [expandRuns]
    · subst heq
      simp only [expandRuns]
      rw [← List.append_assoc, ← List.replicate_add]
    · simp [expandRuns]

/-- Pair consecutive elements of a run-length list using integer counts and at most one leftover. -/
def runPairAux : Option ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [] => []
  | none, (v, k) :: rest =>
    if k = 0 then runPairAux none rest
    else if k % 2 = 0 then consRun (2 * v) (k / 2) (runPairAux none rest)
    else consRun (2 * v) (k / 2) (runPairAux (some v) rest)
  | some c, (v, k) :: rest =>
    if k = 0 then runPairAux (some c) rest
    else if (k - 1) % 2 = 0 then
      consRun (c + v) 1 (consRun (2 * v) ((k - 1) / 2) (runPairAux none rest))
    else
      consRun (c + v) 1 (consRun (2 * v) ((k - 1) / 2) (runPairAux (some v) rest))

/-- Public run-length pairing operator. -/
def runPair (rs : List (ℕ × ℕ)) : List (ℕ × ℕ) := runPairAux none rs

private lemma pairList_replicate_self (v k : ℕ) (tail : List ℕ) :
    pairList (List.replicate (2 * k) v ++ tail) =
      List.replicate k (2 * v) ++ pairList tail := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : 2 * (k + 1) = 2 + 2 * k := by omega
    rw [heq, List.replicate_add, List.append_assoc]
    change (v + v) :: pairList (List.replicate (2 * k) v ++ tail) = _
    rw [ih, show v + v = 2 * v by omega, List.replicate_succ, List.cons_append]

lemma expandRuns_runPairAux (carry : Option ℕ) (rs : List (ℕ × ℕ)) :
    expandRuns (runPairAux carry rs) =
      pairList (match carry with | none => expandRuns rs | some c => c :: expandRuns rs) := by
  induction rs generalizing carry with
  | nil =>
    cases carry <;> simp [runPairAux, expandRuns, pairList]
  | cons p rest ih =>
    rcases p with ⟨v, k⟩
    cases carry with
    | none =>
      simp only [runPairAux, expandRuns]
      split_ifs with hk hev
      · subst hk; simpa using ih none
      · rw [expandRuns_consRun, ih none]
        have h2 : 2 * (k / 2) = k := by omega
        have := pairList_replicate_self v (k / 2) (expandRuns rest)
        rw [h2] at this; exact this.symm
      · rw [expandRuns_consRun, ih (some v)]
        have h2 : k = 2 * (k / 2) + 1 := by omega
        conv_rhs => rw [h2, List.replicate_add]
        simp only [List.replicate_one, List.append_assoc, List.singleton_append]
        exact (pairList_replicate_self v (k / 2) (v :: expandRuns rest)).symm
    | some c =>
      simp only [runPairAux, expandRuns]
      split_ifs with hk hev
      · subst hk; simpa using ih (some c)
      · rw [expandRuns_consRun, expandRuns_consRun, ih none]
        have h2 : k = 1 + 2 * ((k - 1) / 2) := by omega
        conv_rhs => rw [h2, List.replicate_add]
        rw [List.replicate_one, List.append_assoc, List.singleton_append]
        change (c + v) :: _ = (c + v) :: pairList (List.replicate (2 * ((k - 1) / 2)) v ++ expandRuns rest)
        rw [pairList_replicate_self v ((k - 1) / 2) (expandRuns rest)]
      · rw [expandRuns_consRun, expandRuns_consRun, ih (some v)]
        have h2 : k = 1 + 2 * ((k - 1) / 2) + 1 := by omega
        conv_rhs => rw [h2, List.replicate_add, List.replicate_add,
          List.append_assoc, List.append_assoc]
        have hsimp_rhs :
            pairList (c :: (List.replicate 1 v ++
              (List.replicate (2 * ((k - 1) / 2)) v ++ (List.replicate 1 v ++ expandRuns rest)))) =
            (c + v) :: pairList (List.replicate (2 * ((k - 1) / 2)) v ++ (v :: expandRuns rest)) := by
          simp [List.replicate_one, pairList]
        rw [hsimp_rhs, pairList_replicate_self v ((k - 1) / 2) (v :: expandRuns rest)]
        simp [List.replicate_one]

/-- Exact semantic equivalence of run-length pairing. -/
theorem expandRuns_runPair (rs : List (ℕ × ℕ)) :
    expandRuns (runPair rs) = pairList (expandRuns rs) :=
  expandRuns_runPairAux none rs

/-! ## Polynomial run-count bound: ≤ (n - 1)^2 exceptional + ≤ n + 1 ordinary runs -/

/-- Collect the consecutive disjoint pairs of a list (matching `pairList`). -/
def pairTuples : List ℕ → List (ℕ × ℕ)
  | x :: y :: rest => (x, y) :: pairTuples rest
  | _ => []

lemma pairList_eq_map_add (l : List ℕ) :
    pairList l = (pairTuples l).map (fun p => p.1 + p.2) := by
  fun_induction pairList l with
  | case1 x y rest ih => simp [pairTuples, ih]
  | case2 l h =>
    match l with
    | [] => simp [pairTuples]
    | [_] => simp [pairTuples]
    | _ :: _ :: _ => exact absurd rfl (h _ _ _)

/-- In any sorted list, the number of disjoint pairs `(x, y)` with `x ∈ S, y ∈ S, x ≠ y`
is at most `S.card - 1`. -/
lemma count_unequal_pairs_le (l : List ℕ) (S : Finset ℕ) (hl : l.Pairwise (· ≤ ·)) :
    ((pairTuples l).filter fun p => decide (p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2)).length ≤
      S.card - 1 := by
  let bad := (pairTuples l).filter fun p => decide (p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2)
  have hord_pair : ∀ (t : List ℕ) (q : ℕ × ℕ), t.Pairwise (· ≤ ·) → q ∈ pairTuples t → q.1 ≤ q.2 := by
    intro t
    fun_induction pairTuples t with
    | case1 u v ts iht =>
      intro q ht hq
      rw [List.pairwise_cons] at ht
      rcases List.mem_cons.mp hq with rfl | hrest
      · exact ht.1 v List.mem_cons_self
      · exact iht q (List.pairwise_cons.mp ht.2).2 hrest
    | case2 _ _ => intro _ _ h; cases h
  have hnodup_snd : (bad.map Prod.snd).Nodup := by
    have hmem_pair : ∀ (r : List ℕ) (p : ℕ × ℕ), p ∈ pairTuples r → p.1 ∈ r ∧ p.2 ∈ r := by
      intro r
      fun_induction pairTuples r with
      | case1 a b rs ihr =>
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hr
        · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
        · rcases ihr p hr with ⟨h1, h2⟩
          exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1),
                 List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)⟩
      | case2 r hr => intro p hp; cases hp
    have haux : ∀ (r : List ℕ), r.Pairwise (· ≤ ·) →
        (((pairTuples r).filter fun p => decide (p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2)).map Prod.snd).Nodup := by
      intro r
      fun_induction pairTuples r with
      | case1 a b rs ihr =>
        intro hr
        rw [List.pairwise_cons] at hr
        have hr2 := List.pairwise_cons.mp hr.2
        simp only [List.filter_cons]
        split_ifs with hcond
        · simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, ihr hr2.2⟩
          intro hb_in
          rcases List.mem_map.mp hb_in with ⟨p, hp_f, hp_snd⟩
          have hp_m := List.mem_filter.mp hp_f
          have hp_c := of_decide_eq_true hp_m.2
          have ⟨h1_rs, _⟩ := hmem_pair rs p hp_m.1
          have hb_le_1 : b ≤ p.1 := hr2.1 p.1 h1_rs
          have h1_le_2 : p.1 ≤ p.2 := hord_pair rs p hr2.2 hp_m.1
          omega
        · exact ihr hr2.2
      | case2 _ _ => intro _; simp
    exact haux l hl
  by_cases hS : S.Nonempty
  · let m := S.min' hS
    have hm_mem : m ∈ S := Finset.min'_mem S hS
    have hsub : (bad.map Prod.snd).toFinset ⊆ S.erase m := by
      intro y hy
      rcases List.mem_map.mp (List.mem_toFinset.mp hy) with ⟨p, hp_f, rfl⟩
      have hp_m := List.mem_filter.mp hp_f
      have hp_c := of_decide_eq_true hp_m.2
      have hle : p.1 ≤ p.2 := hord_pair l p hl hp_m.1
      have hm_le : m ≤ p.1 := Finset.min'_le S p.1 hp_c.1
      have hne_m : p.2 ≠ m := by omega
      exact Finset.mem_erase.mpr ⟨hne_m, hp_c.2.1⟩
    calc bad.length
        = (bad.map Prod.snd).length := (List.length_map _).symm
      _ = (bad.map Prod.snd).toFinset.card := (List.toFinset_card_of_nodup hnodup_snd).symm
      _ ≤ (S.erase m).card := Finset.card_le_card hsub
      _ = S.card - 1 := Finset.card_erase_of_mem hm_mem
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS; simp

/-- Count of occurrences in `l` outside the finite set `S`. -/
def excCount (S : Finset ℕ) (l : List ℕ) : ℕ :=
  (l.filter fun x => decide (x ∉ S)).length

lemma excCount_pairList_le (l : List ℕ) (S S' : Finset ℕ)
    (hl : l.Pairwise (· ≤ ·))
    (hdbl : ∀ x ∈ S, 2 * x ∈ S') :
    excCount S' (pairList l) ≤ excCount S l + (S.card - 1) := by
  have hbad_exc : ((pairTuples l).filter fun p => decide (p.1 ∉ S ∨ p.2 ∉ S)).length ≤
      excCount S l := by
    unfold excCount
    have haux : ∀ (t : List ℕ),
        ((pairTuples t).filter fun p => decide (p.1 ∉ S ∨ p.2 ∉ S)).length ≤
        (t.filter fun x => decide (x ∉ S)).length := by
      let P : ℕ × ℕ → Bool := fun p => decide (p.1 ∉ S ∨ p.2 ∉ S)
      let Q : ℕ → Bool := fun x => decide (x ∉ S)
      intro t
      change ((pairTuples t).filter P).length ≤ (t.filter Q).length
      fun_induction pairTuples t with
      | case1 a b rs ih =>
        show (List.filter P ((a, b) :: pairTuples rs)).length ≤
             (List.filter Q (a :: b :: rs)).length
        rw [List.filter_cons, List.filter_cons, List.filter_cons]
        have hPQ : P (a, b) = true → Q a = true ∨ Q b = true := by
          simp only [P, Q, decide_eq_true_eq]; exact id
        cases hP : P (a, b) <;> cases hQa : Q a <;> cases hQb : Q b <;>
          simp only [ite_true, ite_false, Bool.false_eq_true, List.length_cons] <;>
          first | omega | (exfalso; have := hPQ hP; simp [hQa, hQb] at this)
      | case2 t h => simp
    exact haux l
  have hsplit : excCount S' (pairList l) ≤
      ((pairTuples l).filter fun p => decide (p.1 ∉ S ∨ p.2 ∉ S)).length +
      ((pairTuples l).filter fun p => decide (p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2)).length := by
    unfold excCount
    rw [pairList_eq_map_add, List.filter_map, List.length_map]
    let R : ℕ × ℕ → Bool := (fun x => decide (x ∉ S')) ∘ fun p => p.1 + p.2
    let P1 : ℕ × ℕ → Bool := fun p => decide (p.1 ∉ S ∨ p.2 ∉ S)
    let P2 : ℕ × ℕ → Bool := fun p => decide (p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2)
    have hRP : ∀ p : ℕ × ℕ, R p = true → P1 p = true ∨ P2 p = true := by
      intro p hR
      simp only [R, P1, P2, Function.comp_apply, decide_eq_true_eq] at hR ⊢
      by_cases h1 : p.1 ∈ S
      · by_cases h2 : p.2 ∈ S
        · by_cases heq : p.1 = p.2
          · have := hdbl p.2 h2; rw [two_mul] at this; rw [heq] at hR; exact absurd this hR
          · right; exact ⟨h1, h2, heq⟩
        · left; right; exact h2
      · left; left; exact h1
    have haux : ∀ (ps : List (ℕ × ℕ)),
        (ps.filter R).length ≤ (ps.filter P1).length + (ps.filter P2).length := by
      intro ps
      induction ps with
      | nil => simp
      | cons p rest ih =>
        rw [List.filter_cons, List.filter_cons, List.filter_cons]
        cases hR : R p <;> cases h1 : P1 p <;> cases h2 : P2 p <;>
          simp only [ite_true, ite_false, Bool.false_eq_true, List.length_cons] <;>
          first | omega | (exfalso; have := hRP p hR; simp [h1, h2] at this)
    exact haux (pairTuples l)
  have hun := count_unequal_pairs_le l S hl
  omega

namespace RootedTree

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The set of ordinary price values at vertex `v`: `{0} ∪ {2^{d(v,u)} p_u : u ∈ subtree v}`. -/
def ordinarySet (T : RootedTree V) (p : Config V) (v : V) : Finset ℕ :=
  insert 0 ((T.subtree v).image fun u => 2 ^ (T.depth u - T.depth v) * p u)

lemma ordinarySet_card_le (T : RootedTree V) (p : Config V) (v : V) :
    (T.ordinarySet p v).card ≤ T.subtreeSize v + 1 := by
  unfold ordinarySet subtreeSize
  calc (insert 0 ((T.subtree v).image fun u => 2 ^ (T.depth u - T.depth v) * p u)).card
      ≤ ((T.subtree v).image fun u => 2 ^ (T.depth u - T.depth v) * p u).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ (T.subtree v).card + 1 := Nat.add_le_add_right Finset.card_image_le 1

lemma double_mem_ordinarySet_parent (T : RootedTree V) (p : Config V) {v c : V}
    (hc : c ∈ T.children v) {x : ℕ} (hx : x ∈ T.ordinarySet p c) :
    2 * x ∈ T.ordinarySet p v := by
  unfold ordinarySet at hx ⊢
  rcases Finset.mem_insert.mp hx with rfl | himg
  · simp
  · apply Finset.mem_insert_of_mem
    rcases Finset.mem_image.mp himg with ⟨u, hu, rfl⟩
    refine Finset.mem_image.mpr ⟨u, ?_, ?_⟩
    · exact (T.mem_subtree_iff v u).mpr
        (isDesc_trans (isDesc_child T hc) ((T.mem_subtree_iff c u).mp hu))
    · have hdu := isDesc_depth_le ((T.mem_subtree_iff c u).mp hu)
      have hdc := T.hdepth c v (mem_children.mp hc)
      have hexp : T.depth u - T.depth v = (T.depth u - T.depth c) + 1 := by omega
      rw [hexp, pow_succ]; ring

lemma excCount_localList_eq_zero (T : RootedTree V) (L U p : Config V) (v : V) :
    excCount (T.ordinarySet p v) (localList L U p v) = 0 := by
  unfold excCount localList
  apply List.length_eq_zero_iff.mpr
  rw [List.filter_eq_nil_iff]
  intro x hx
  simp only [decide_eq_true_eq, not_not]
  rcases List.mem_append.mp hx with h0 | hpv
  · rw [(List.mem_replicate.mp h0).2]
    exact Finset.mem_insert_self 0 _
  · rw [(List.mem_replicate.mp hpv).2]
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨v, (T.mem_subtree_iff v v).mpr (isDesc_refl T v), by simp⟩

/-- **Theorem 14 (Binary run-length compression bound):**
At every vertex `v`, `nodeList v` contains at most `(subtreeSize v - 1)^2` exceptional
occurrences (hence at most `(|V| - 1)^2 ≤ |V|^2`). -/
theorem exceptional_count_le (T : RootedTree V) (L U p : Config V) :
    ∀ v : V, excCount (T.ordinarySet p v) (T.nodeList L U p v) ≤ (T.subtreeSize v - 1) ^ 2 := by
  refine T.induction_bottom_up fun v ih => ?_
  have hperm := sortedMerge_perm (localList L U p v)
    (mergeFinset (T.children v) fun c => pairList (T.nodeList L U p c))
  have hexc_perm : ∀ {l₁ l₂ : List ℕ}, l₁.Perm l₂ →
      excCount (T.ordinarySet p v) l₁ = excCount (T.ordinarySet p v) l₂ := fun hp =>
    (hp.filter _).length_eq
  rw [nodeList_eq, hexc_perm hperm]
  have hsplit : excCount (T.ordinarySet p v)
      (localList L U p v ++ mergeFinset (T.children v) fun c => pairList (T.nodeList L U p c)) =
      excCount (T.ordinarySet p v) (localList L U p v) +
      excCount (T.ordinarySet p v) (mergeFinset (T.children v) fun c => pairList (T.nodeList L U p c)) := by
    unfold excCount; simp [List.filter_append]
  rw [hsplit, T.excCount_localList_eq_zero L U p v, Nat.zero_add]
  have hmerge_perm : (mergeFinset (T.children v) fun c => pairList (T.nodeList L U p c)).Perm
      ((T.children v).toList.map fun c => pairList (T.nodeList L U p c)).flatten :=
    sortedMergeAll_perm _
  rw [hexc_perm hmerge_perm]
  have hflat : excCount (T.ordinarySet p v)
      (((T.children v).toList.map fun c => pairList (T.nodeList L U p c)).flatten) =
      ∑ c ∈ T.children v, excCount (T.ordinarySet p v) (pairList (T.nodeList L U p c)) := by
    have haux : ∀ (ls : List (List ℕ)),
        excCount (T.ordinarySet p v) ls.flatten =
          (ls.map (excCount (T.ordinarySet p v))).sum := by
      intro ls; induction ls with
      | nil => simp [excCount]
      | cons l ls ih =>
        unfold excCount at ih ⊢
        rw [List.flatten_cons, List.filter_append, List.length_append, ih, List.map_cons, List.sum_cons]
    rw [haux, List.map_map]
    exact Finset.sum_map_toList (T.children v)
      (fun c => excCount (T.ordinarySet p v) (pairList (T.nodeList L U p c)))
  rw [hflat]
  have hch_bound : ∀ c ∈ T.children v,
      excCount (T.ordinarySet p v) (pairList (T.nodeList L U p c)) ≤
        (T.subtreeSize c) ^ 2 := by
    intro c hc
    have hstep := excCount_pairList_le (T.nodeList L U p c)
      (T.ordinarySet p c) (T.ordinarySet p v)
      (T.nodeList_pairwise L U p c)
      (fun _ hx => T.double_mem_ordinarySet_parent p hc hx)
    have hih := ih c hc
    have hord := T.ordinarySet_card_le p c
    have h1 := T.one_le_subtreeSize c
    have hsub_le : (T.ordinarySet p c).card - 1 ≤ T.subtreeSize c := by omega
    calc excCount (T.ordinarySet p v) (pairList (T.nodeList L U p c))
        ≤ (T.subtreeSize c - 1) ^ 2 + T.subtreeSize c := by omega
      _ ≤ T.subtreeSize c ^ 2 := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T.subtreeSize c ≠ 0)
          rw [hm, Nat.succ_sub_one]; nlinarith
  have hsum_sq : ∑ c ∈ T.children v, (T.subtreeSize c) ^ 2 ≤
      (∑ c ∈ T.children v, T.subtreeSize c) ^ 2 := by
    induction (T.children v) using Finset.cons_induction with
    | empty => simp
    | @cons a s ha ihs =>
      rw [Finset.sum_cons, Finset.sum_cons]
      have hsq : (T.subtreeSize a + ∑ x ∈ s, T.subtreeSize x) ^ 2 =
          T.subtreeSize a ^ 2 + (∑ x ∈ s, T.subtreeSize x) ^ 2 +
            2 * T.subtreeSize a * ∑ x ∈ s, T.subtreeSize x := by ring
      omega
  calc ∑ c ∈ T.children v, excCount (T.ordinarySet p v) (pairList (T.nodeList L U p c))
      ≤ ∑ c ∈ T.children v, (T.subtreeSize c) ^ 2 := Finset.sum_le_sum hch_bound
    _ ≤ (∑ c ∈ T.children v, T.subtreeSize c) ^ 2 := hsum_sq
    _ = (T.subtreeSize v - 1) ^ 2 := by rw [T.sum_children_subtreeSize v]

/-- Corollary: the total number of distinct values (maximal constant runs) in `nodeList v`
is at most `(n + 1) + n^2`. -/
theorem distinct_values_le (T : RootedTree V) (L U p : Config V) (v : V) :
    (T.nodeList L U p v).toFinset.card ≤ (Fintype.card V + 1) + (Fintype.card V) ^ 2 := by
  set S := T.ordinarySet p v
  set l := T.nodeList L U p v
  have hsub : l.toFinset ⊆ S ∪ (l.filter fun x => decide (x ∉ S)).toFinset := by
    intro x hx
    rw [Finset.mem_union]
    by_cases hxs : x ∈ S
    · left; exact hxs
    · right; rw [List.mem_toFinset, List.mem_filter]
      exact ⟨List.mem_toFinset.mp hx, decide_eq_true hxs⟩
  have hcard_sz : T.subtreeSize v ≤ Fintype.card V := by
    unfold subtreeSize; exact Finset.card_le_univ _
  have hord : S.card ≤ Fintype.card V + 1 :=
    le_trans (T.ordinarySet_card_le p v) (Nat.add_le_add_right hcard_sz 1)
  have hexc : (l.filter fun x => decide (x ∉ S)).toFinset.card ≤ (Fintype.card V) ^ 2 :=
    calc (l.filter fun x => decide (x ∉ S)).toFinset.card
        ≤ (l.filter fun x => decide (x ∉ S)).length := List.toFinset_card_le _
      _ = excCount S l := rfl
      _ ≤ (T.subtreeSize v - 1) ^ 2 := T.exceptional_count_le L U p v
      _ ≤ (Fintype.card V) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc l.toFinset.card
      ≤ (S ∪ (l.filter fun x => decide (x ∉ S)).toFinset).card := Finset.card_le_card hsub
    _ ≤ S.card + (l.filter fun x => decide (x ∉ S)).toFinset.card := Finset.card_union_le _ _
    _ ≤ (Fintype.card V + 1) + (Fintype.card V) ^ 2 := Nat.add_le_add hord hexc

end RootedTree

end PaperR5
