import WeightedGraph
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find

/-!
# Weighted Move Tables and Coordinate Periodicity

For a finite connected simple graph with symmetric integer edge weights
`a u v ≥ 2`, this module establishes:
1. Move-table equivalence via optimal acyclic balance tables.
2. Natural-number ceiling arithmetic `⌈⌈q / w⌉ / a⌉ = ⌈q / (a * w)⌉`.
3. Available paths, weighted slack bounds, and vertex/edge summation cancellation.
4. Coordinate periodicity: for `M = n^2` and `q = cost W y x`,
   `M * q ≤ B x → mu W y (addAt B x q) = mu W y B + 1`.
-/

open scoped BigOperators

namespace WeightedPebbling

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A directed move table recording the number of moves `F u v` made from `u` to `v`. -/
abbrev Table (V : Type*) := V → V → ℕ

/-- Total outgoing move count at vertex `u`. -/
def outFlow (F : Table V) (u : V) : ℕ := ∑ v : V, F u v

/-- Total incoming move count at vertex `v`. -/
def inFlow (F : Table V) (v : V) : ℕ := ∑ u : V, F u v

/-- Total outgoing pebble cost at vertex `u`. -/
def outCost (W : WeightedGraph V) (F : Table V) (u : V) : ℕ :=
  ∑ v : V, W.wt u v * F u v

/-- Total number of moves recorded in `F`. -/
def totalMoves (F : Table V) : ℕ := ∑ u : V, outFlow F u

/-- Support-edge count (number of positive directed entries). -/
def width (F : Table V) : ℕ :=
  ((Finset.univ : Finset (V × V)).filter (fun p => 0 < F p.1 p.2)).card

/-- `F` is supported on directed edges of `W.graph`. -/
def Supported (W : WeightedGraph V) (F : Table V) : Prop :=
  ∀ u v : V, 0 < F u v → W.graph.Adj u v

/-- `F` satisfies the weighted balance inequalities paying demand `D` from board `B`. -/
def Pays (W : WeightedGraph V) (F : Table V) (B D : Board V) : Prop :=
  ∀ u : V, outCost W F u + D u ≤ B u + inFlow F u

/-- `F` is acyclic: its positive support has no directed cycle. -/
def Acyclic (F : Table V) : Prop :=
  ∀ u : V, ¬ Relation.TransGen (fun a b => 0 < F a b) u u

/-- Zero move table. -/
def zeroTable : Table V := fun _ _ => 0

/-- Increment entry `(u, v)` of a move table by `k`. -/
def tableAdd (F : Table V) (u v : V) (k : ℕ) : Table V :=
  fun i j => if i = u ∧ j = v then F i j + k else F i j

/-- Decrement entry `(u, v)` of a move table by `k` (truncated at `0`). -/
def tableSub (F : Table V) (u v : V) (k : ℕ) : Table V :=
  fun i j => if i = u ∧ j = v then F i j - k else F i j

/-- Pointwise order on tables. -/
def tableLe (F₁ F₂ : Table V) : Prop := ∀ u v, F₁ u v ≤ F₂ u v

lemma acyclic_of_le {F₁ F₂ : Table V} (hle : tableLe F₁ F₂) (hA : Acyclic F₂) :
    Acyclic F₁ := by
  intro u hcyc
  exact hA u (Relation.TransGen.mono (fun a b h => lt_of_lt_of_le h (hle a b)) u u hcyc)

lemma width_le_card_mul_sub_one (W : WeightedGraph V) {F : Table V} (hsupp : Supported W F) :
    width F ≤ Fintype.card V * (Fintype.card V - 1) := by
  unfold width
  have hsub : ((Finset.univ : Finset (V × V)).filter (fun p => 0 < F p.1 p.2))
      ⊆ (Finset.univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact (hsupp p.1 p.2 hp).ne
  calc ((Finset.univ : Finset (V × V)).filter (fun p => 0 < F p.1 p.2)).card
      ≤ ((Finset.univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2)).card :=
        Finset.card_le_card hsub
    _ = Fintype.card V * Fintype.card V - Fintype.card V := by
        have hdiag : ((Finset.univ : Finset (V × V)).filter (fun p => p.1 = p.2)).card
            = Fintype.card V := by
          have : (Finset.univ : Finset (V × V)).filter (fun p => p.1 = p.2)
              = Finset.univ.image (fun v : V => (v, v)) := by
            ext ⟨a, b⟩
            simp [eq_comm]
          rw [this, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
            Finset.card_univ]
        have htot : ((Finset.univ : Finset (V × V)).filter (fun p => p.1 = p.2)).card
            + ((Finset.univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2)).card
            = (Finset.univ : Finset (V × V)).card :=
          Finset.card_filter_add_card_filter_not (fun p : V × V => p.1 = p.2)
        have hcard : (Finset.univ : Finset (V × V)).card = Fintype.card V * Fintype.card V := by
          rw [Finset.card_univ, Fintype.card_prod]
        omega
    _ = Fintype.card V * (Fintype.card V - 1) := by
        cases h : Fintype.card V with
        | zero => simp
        | succ n => simp [Nat.mul_succ]

lemma card_add_width_le_sq (W : WeightedGraph V) {F : Table V} (hsupp : Supported W F) :
    Fintype.card V + width F ≤ Fintype.card V * Fintype.card V := by
  have hw := width_le_card_mul_sub_one W hsupp
  cases h : Fintype.card V with
  | zero => simp [h] at hw ⊢; omega
  | succ n =>
    simp only [h, Nat.add_sub_cancel] at hw ⊢
    calc n + 1 + width F
        ≤ n + 1 + (n + 1) * n := Nat.add_le_add_left hw _
      _ = (n + 1) * (n + 1) := by ring

/-! ### Sum helper lemmas for single-entry updates -/

lemma outFlow_tableAdd (F : Table V) (u v : V) (k : ℕ) (i : V) :
    outFlow (tableAdd F u v k) i = outFlow F i + if i = u then k else 0 := by
  unfold outFlow tableAdd
  by_cases hi : i = u
  · subst hi
    simp only [true_and, ↓reduceIte]
    have hsplit : ∀ j : V, (if j = v then F i j + k else F i j)
        = F i j + if j = v then k else 0 := by
      intro j; by_cases hj : j = v <;> simp [hj]
    rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib]
    simp
  · simp [hi]

lemma inFlow_tableAdd (F : Table V) (u v : V) (k : ℕ) (j : V) :
    inFlow (tableAdd F u v k) j = inFlow F j + if j = v then k else 0 := by
  unfold inFlow tableAdd
  by_cases hj : j = v
  · subst hj
    simp only [and_true, ↓reduceIte]
    have hsplit : ∀ i : V, (if i = u then F i j + k else F i j)
        = F i j + if i = u then k else 0 := by
      intro i; by_cases hi : i = u <;> simp [hi]
    rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib]
    simp
  · simp [hj]

lemma outCost_tableAdd (W : WeightedGraph V) (F : Table V) (u v : V) (k : ℕ) (i : V) :
    outCost W (tableAdd F u v k) i = outCost W F i + if i = u then W.wt u v * k else 0 := by
  unfold outCost tableAdd
  by_cases hi : i = u
  · subst hi
    simp only [true_and, ↓reduceIte]
    have hsplit : ∀ j : V, W.wt i j * (if j = v then F i j + k else F i j)
        = W.wt i j * F i j + if j = v then W.wt i v * k else 0 := by
      intro j; by_cases hj : j = v <;> simp [hj, Nat.mul_add]
    rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib]
    simp
  · simp [hi]

lemma tableAdd_tableSub_of_le {F : Table V} {u v : V} {k : ℕ} (h : k ≤ F u v) :
    tableAdd (tableSub F u v k) u v k = F := by
  funext i j
  by_cases hij : i = u ∧ j = v
  · rcases hij with ⟨rfl, rfl⟩
    simp [tableAdd, tableSub, Nat.sub_add_cancel h]
  · simp [tableAdd, tableSub, hij]

lemma outFlow_tableSub_of_le {F : Table V} {u v : V} {k : ℕ} (h : k ≤ F u v) (i : V) :
    outFlow (tableSub F u v k) i + (if i = u then k else 0) = outFlow F i := by
  have := outFlow_tableAdd (tableSub F u v k) u v k i
  rw [tableAdd_tableSub_of_le h] at this
  exact this.symm

lemma inFlow_tableSub_of_le {F : Table V} {u v : V} {k : ℕ} (h : k ≤ F u v) (j : V) :
    inFlow (tableSub F u v k) j + (if j = v then k else 0) = inFlow F j := by
  have := inFlow_tableAdd (tableSub F u v k) u v k j
  rw [tableAdd_tableSub_of_le h] at this
  exact this.symm

lemma outCost_tableSub_of_le (W : WeightedGraph V) {F : Table V} {u v : V} {k : ℕ}
    (h : k ≤ F u v) (i : V) :
    outCost W (tableSub F u v k) i + (if i = u then W.wt u v * k else 0) = outCost W F i := by
  have := outCost_tableAdd W (tableSub F u v k) u v k i
  rw [tableAdd_tableSub_of_le h] at this
  exact this.symm

lemma totalMoves_tableSub_of_le {F : Table V} {u v : V} {k : ℕ} (h : k ≤ F u v) :
    totalMoves (tableSub F u v k) + k = totalMoves F := by
  unfold totalMoves
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => outFlow_tableSub_of_le h i
  rw [Finset.sum_add_distrib] at hsum
  simpa using hsum

lemma supported_tableSub {W : WeightedGraph V} {F : Table V} (hsupp : Supported W F)
    (u v : V) (k : ℕ) : Supported W (tableSub F u v k) := by
  intro i j hpos
  refine hsupp i j ?_
  by_cases hij : i = u ∧ j = v
  · rcases hij with ⟨rfl, rfl⟩; simp [tableSub] at hpos; omega
  · simp [tableSub, hij] at hpos; exact hpos

lemma tableSub_le (F : Table V) (u v : V) (k : ℕ) : tableLe (tableSub F u v k) F := by
  intro i j
  by_cases hij : i = u ∧ j = v
  · rcases hij with ⟨rfl, rfl⟩; simp [tableSub]
  · simp [tableSub, hij]

/-! ### Move-table equivalence -/

/-- Any reachable play produces a supported balance table paying its endpoint. -/
lemma exists_table_of_reachable {W : WeightedGraph V} {B B' : Board V}
    (hreach : Reachable W B B') :
    ∃ F : Table V, Supported W F ∧ Pays W F B B' := by
  induction hreach with
  | refl =>
    refine ⟨zeroTable, ?_, ?_⟩
    · intro u v h; simp [zeroTable] at h
    · intro u; simp [outCost, inFlow, zeroTable]
  | @tail B₁ B₂ _ hstep ih =>
    rcases ih with ⟨F, hsupp, hpays⟩
    rcases hstep with ⟨u, v, hadj, hcost, rfl⟩
    refine ⟨tableAdd F u v 1, ?_, ?_⟩
    · intro i j hpos
      by_cases hij : i = u ∧ j = v
      · rcases hij with ⟨rfl, rfl⟩; exact hadj
      · simp [tableAdd, hij] at hpos; exact hsupp i j hpos
    · intro i
      have hi := hpays i
      rw [outCost_tableAdd, inFlow_tableAdd]
      by_cases hiu : i = u
      · subst hiu
        have hne : i ≠ v := hadj.ne
        simp only [↓reduceIte, hne, addAt, subAt, Nat.mul_one] at hi ⊢
        omega
      · by_cases hiv : i = v
        · subst hiv
          simp only [hiu, ↓reduceIte, addAt, subAt] at hi ⊢
          omega
        · simp only [hiu, hiv, ↓reduceIte, addAt, subAt] at hi ⊢
          exact hi

/-- Extracting a simple directed cycle from a `TransGen` cycle yields a table subtraction
    that preserves balance and strictly reduces `totalMoves`. -/
private lemma reduce_cycle {W : WeightedGraph V} {F : Table V} {B D : Board V}
    (hsupp : Supported W F) (hpays : Pays W F B D) (hnot : ¬ Acyclic F) :
    ∃ F' : Table V, Supported W F' ∧ Pays W F' B D ∧ totalMoves F' < totalMoves F := by
  classical
  unfold Acyclic at hnot
  push Not at hnot
  rcases hnot with ⟨u₀, hcyc₀⟩
  -- Define directed edge lists forming a nonempty cycle in support of F.
  let isCycle (l : List V) : Prop :=
    ∃ hne : l ≠ [],
      (∀ i (hi : i + 1 < l.length), 0 < F l[i] l[i + 1]) ∧
      0 < F (l.getLast hne) (l.head hne)
  have hex : ∃ n : ℕ, ∃ l : List V, l.length = n ∧ isCycle l := by
    have toList : ∀ {a b : V}, Relation.TransGen (fun x y => 0 < F x y) a b →
        ∃ mid : List V,
          let full := a :: mid
          ∃ hne : full ≠ [],
            (∀ i (hi : i + 1 < full.length), 0 < F full[i] full[i + 1]) ∧
            0 < F (full.getLast hne) b := by
      intro a b h
      induction h with
      | @single b hab =>
        refine ⟨[], List.cons_ne_nil _ _, ?_, ?_⟩
        · intro i hi; simp at hi
        · simpa using hab
      | @tail b c _ hbc ih =>
        rcases ih with ⟨mid, hne, hchain, hlast⟩
        refine ⟨mid ++ [b], List.cons_ne_nil _ _, ?_, ?_⟩
        · intro i hi
          have hlen : (a :: (mid ++ [b])).length = (a :: mid).length + 1 := by simp
          by_cases hlt : i + 1 < (a :: mid).length
          · have h1 : (a :: (mid ++ [b]))[i]'(by omega) = (a :: mid)[i]'(by omega) := by
              cases i with
              | zero => rfl
              | succ j =>
                simp only [List.getElem_cons_succ]
                exact List.getElem_append_left (by simp at hlt; omega)
            have h2 : (a :: (mid ++ [b]))[i + 1]'hi = (a :: mid)[i + 1]'hlt := by
              simp only [List.getElem_cons_succ]
              exact List.getElem_append_left (by simp at hlt; omega)
            rw [h1, h2]
            exact hchain i hlt
          · have heq : i + 1 = (a :: mid).length := by omega
            have hi_eq : i = (a :: mid).length - 1 := by omega
            have h1 : (a :: (mid ++ [b]))[i]'(by omega) = (a :: mid).getLast hne := by
              rw [List.getLast_eq_getElem]
              cases i with
              | zero =>
                have : mid = [] := by
                  cases mid with
                  | nil => rfl
                  | cons _ _ => simp at hi_eq
                subst this; simp
              | succ j =>
                have hj : j + 1 = mid.length := by simp only [List.length_cons] at hi_eq; omega
                cases mid with
                | nil => simp at hj
                | cons m ms =>
                  simp only [List.length_cons] at hj ⊢
                  rw [List.getElem_cons_succ, List.getElem_append_left (by simp at hj ⊢; omega)]
                  have hidx : j = ms.length := by omega
                  simp [hidx]
            have h2 : (a :: (mid ++ [b]))[i + 1]'hi = b := by
              have hlen_mid : i = mid.length := by
                simp only [List.length_cons] at heq; omega
              have hidx : (mid ++ [b])[i]'(by simp [hlen_mid]) = b := by
                rw [List.getElem_append_right (by omega)]
                simp [hlen_mid]
              simpa [List.getElem_cons_succ] using hidx
            rw [h1, h2]
            exact hlast
        · have hlast_app : ∀ (x : V) (xs : List V),
              (x :: (xs ++ [b])).getLast (List.cons_ne_nil _ _) = b := by
            intro x xs
            induction xs generalizing x with
            | nil => rfl
            | cons m ms ih => exact ih m
          rw [hlast_app a mid]
          exact hbc
    rcases toList hcyc₀ with ⟨mid, hne, hchain, hlast⟩
    exact ⟨(u₀ :: mid).length, u₀ :: mid, rfl, hne, hchain, hlast⟩
  -- Pick a shortest cycle l; it must be Nodup (hence all its directed edges are distinct).
  let l := (Nat.find_spec hex).choose
  have hlen_min : ∀ l' : List V, isCycle l' → l.length ≤ l'.length := by
    intro l' hl'
    rw [(Nat.find_spec hex).choose_spec.1]
    exact Nat.find_min' hex ⟨l', rfl, hl'⟩
  have hspec := (Nat.find_spec hex).choose_spec
  have hl_cyc : isCycle l := hspec.2
  rcases hl_cyc with ⟨hne, hchain, hlast⟩
  have hnodup : l.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    by_contra hne_idx
    have hlt_or : i < j ∨ j < i := by
      have : i ≠ j := fun h => hne_idx (Fin.ext h)
      omega
    have hcut : ∀ p q (hp : p < l.length) (hq : q < l.length),
        p < q → l[p] = l[q] → False := by
      intro p q hp hq hpq hlpq
      let sub := (l.drop p).take (q - p)
      have hsub_len : sub.length = q - p := by
        simp [sub, List.length_take, List.length_drop]; omega
      have hsub_ne : sub ≠ [] := by
        intro h0; simp [h0] at hsub_len; omega
      have hsub_get : ∀ k (hk : k < sub.length), sub[k] = l[p + k]'(by omega) := by
        intro k hk
        simp [sub, List.getElem_take, List.getElem_drop]
      have hsub_cyc : isCycle sub := by
        refine ⟨hsub_ne, ?_, ?_⟩
        · intro k hk
          rw [hsub_get k (by omega), hsub_get (k + 1) hk]
          have := hchain (p + k) (by omega)
          simpa [Nat.add_assoc] using this
        · have hgl : sub.getLast hsub_ne = l[q - 1]'(by omega) := by
            rw [List.getLast_eq_getElem, hsub_get (sub.length - 1) (by omega)]
            congr 1; omega
          have hhd : sub.head hsub_ne = l[q] := by
            rw [← hlpq, List.head_eq_getElem_zero, hsub_get 0 (by omega)]
            simp
          rw [hgl, hhd]
          have := hchain (q - 1) (by omega)
          have hqeq : q - 1 + 1 = q := by omega
          simpa [hqeq] using this
      have hmin := hlen_min sub hsub_cyc
      omega
    rcases hlt_or with h | h
    · exact hcut i j hi hj h heq
    · exact hcut j i hj hi h heq.symm
  -- Subtract 1 along each directed edge of the simple cycle l.
  let nextIdx (i : Fin l.length) : Fin l.length :=
    ⟨(i.val + 1) % l.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hne)⟩
  let edges : Finset (V × V) := Finset.univ.image (fun i : Fin l.length => (l[i.val], l[(nextIdx i).val]))
  let R : Table V := fun a b => if (a, b) ∈ edges then 1 else 0
  have hR_le : tableLe R F := by
    intro a b
    by_cases hmem : (a, b) ∈ edges
    · simp only [R, hmem, ↓reduceIte]
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      rcases Prod.mk.inj hi with ⟨ha, hb⟩
      subst ha; subst hb
      by_cases hlt : i.val + 1 < l.length
      · have : (nextIdx i).val = i.val + 1 := Nat.mod_eq_of_lt hlt
        exact Nat.succ_le_of_lt (by simpa [this] using hchain i.val hlt)
      · have hieq : i.val = l.length - 1 := by omega
        have hnxt : (nextIdx i).val = 0 := by
          change (i.val + 1) % l.length = 0
          have : i.val + 1 = l.length := by omega
          rw [this, Nat.mod_self]
        rw [List.getLast_eq_getElem, List.head_eq_getElem_zero] at hlast
        exact Nat.succ_le_of_lt (by simpa [hieq, hnxt] using hlast)
    · simp [R, hmem]
  have hR_inj : Function.Injective (fun i : Fin l.length => (l[i.val], l[(nextIdx i).val])) := by
    intro i j hij
    have h1 : l[i.val] = l[j.val] := (Prod.mk.inj hij).1
    exact (List.nodup_iff_injective_getElem.mp hnodup) h1
  have hnext_bij : Function.Bijective nextIdx := by
    refine (Fintype.bijective_iff_injective_and_card nextIdx).mpr ⟨?_, rfl⟩
    intro i j hij
    have hval := congrArg Fin.val hij
    change (i.val + 1) % l.length = (j.val + 1) % l.length at hval
    have hlen_pos : 0 < l.length := List.length_pos_of_ne_nil hne
    ext
    have hi := i.isLt
    have hj := j.isLt
    by_cases h1 : i.val + 1 < l.length <;> by_cases h2 : j.val + 1 < l.length
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
    · have : j.val + 1 = l.length := by omega
      rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at hval; omega
    · have : i.val + 1 = l.length := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2] at hval; omega
    · omega
  have hR_bal : ∀ u : V, outFlow R u = inFlow R u := by
    intro u
    by_cases hu : u ∈ l
    · rcases List.mem_iff_getElem.mp hu with ⟨k, hk, hlk⟩
      have hout : outFlow R u = 1 := by
        unfold outFlow
        have : ∀ v : V, R u v = if v = l[(nextIdx ⟨k, hk⟩).val] then 1 else 0 := by
          intro v
          by_cases hv : v = l[(nextIdx ⟨k, hk⟩).val]
          · subst hv
            simp only [R, ↓reduceIte]
            have hmem : (u, l[(nextIdx ⟨k, hk⟩).val]) ∈ edges :=
              Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, by simp [hlk]⟩
            simp [hmem]
          · simp only [R, hv, ↓reduceIte]
            have hnotmem : (u, v) ∉ edges := by
              intro hmem
              rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
              rcases Prod.mk.inj hi with ⟨h1, h2⟩
              have hidx : i = ⟨k, hk⟩ :=
                (List.nodup_iff_injective_getElem.mp hnodup) (h1.trans hlk.symm)
              subst hidx
              exact hv h2.symm
            simp [hnotmem]
        rw [Finset.sum_congr rfl fun v _ => this v]
        simp
      have hin : inFlow R u = 1 := by
        rcases hnext_bij.2 ⟨k, hk⟩ with ⟨p, hp⟩
        unfold inFlow
        have : ∀ v : V, R v u = if v = l[p.val] then 1 else 0 := by
          intro v
          by_cases hv : v = l[p.val]
          · subst hv
            simp only [R, ↓reduceIte]
            have hmem : (l[p.val], u) ∈ edges :=
              Finset.mem_image.mpr ⟨p, Finset.mem_univ _, by simp [hp, hlk]⟩
            simp [hmem]
          · simp only [R, hv, ↓reduceIte]
            have hnotmem : (v, u) ∉ edges := by
              intro hmem
              rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
              rcases Prod.mk.inj hi with ⟨h1, h2⟩
              have hni : nextIdx i = ⟨k, hk⟩ :=
                (List.nodup_iff_injective_getElem.mp hnodup) (h2.trans hlk.symm)
              have hip : i = p := hnext_bij.1 (hni.trans hp.symm)
              subst hip
              exact hv h1.symm
            simp [hnotmem]
        rw [Finset.sum_congr rfl fun v _ => this v]
        simp
      rw [hout, hin]
    · have hout : outFlow R u = 0 := by
        unfold outFlow
        refine Finset.sum_eq_zero fun v _ => ?_
        have hnotmem : (u, v) ∉ edges := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
          have h1 : l[i.val] = u := (Prod.mk.inj hi).1
          exact hu (h1 ▸ List.getElem_mem i.isLt)
        simp [R, hnotmem]
      have hin : inFlow R u = 0 := by
        unfold inFlow
        refine Finset.sum_eq_zero fun v _ => ?_
        have hnotmem : (v, u) ∉ edges := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
          have h2 : l[(nextIdx i).val] = u := (Prod.mk.inj hi).2
          exact hu (h2 ▸ List.getElem_mem (nextIdx i).isLt)
        simp [R, hnotmem]
      rw [hout, hin]
  let F' : Table V := fun a b => F a b - R a b
  refine ⟨F', ?_, ?_, ?_⟩
  · intro a b hpos
    exact hsupp a b (by simp [F'] at hpos; omega)
  · intro u
    have hu := hpays u
    have hbal := hR_bal u
    have hout_eq : outCost W F' u + outCost W R u = outCost W F u := by
      unfold outCost F'
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Nat.mul_add, Nat.sub_add_cancel (hR_le u v)]
    have hin_eq : inFlow F' u + inFlow R u = inFlow F u := by
      unfold inFlow F'
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (hR_le v u)
    have hR_le_cost : outFlow R u ≤ outCost W R u := by
      unfold outFlow outCost
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases hr : 0 < R u v
      · have h2 := W.wt_ge_two u v (hsupp u v (lt_of_lt_of_le hr (hR_le u v)))
        exact Nat.le_mul_of_pos_left _ (by omega)
      · have : R u v = 0 := by omega
        simp [this]
    omega
  · have hsum_eq : totalMoves F' + totalMoves R = totalMoves F := by
      unfold totalMoves outFlow F'
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (hR_le u v)
    have hR_pos : 0 < totalMoves R := by
      have h0 : 0 < l.length := List.length_pos_of_ne_nil hne
      let e := (l[0], l[(nextIdx ⟨0, h0⟩).val])
      have hmem : e ∈ edges := Finset.mem_image.mpr ⟨⟨0, h0⟩, Finset.mem_univ _, rfl⟩
      have h1 : 0 < R e.1 e.2 := by simp [R, hmem]
      have h2 : R e.1 e.2 ≤ outFlow R e.1 :=
        Finset.single_le_sum (fun v _ => Nat.zero_le _) (Finset.mem_univ e.2)
      have h3 : outFlow R e.1 ≤ totalMoves R :=
        Finset.single_le_sum (fun u _ => Nat.zero_le _) (Finset.mem_univ e.1)
      omega
    omega

/-- Any deliverable board admits an acyclic supported move table paying the demand. -/
theorem exists_acyclic_table {W : WeightedGraph V} {B : Board V} {y : V} {t : ℕ}
    (hdel : Delivers W B y t) :
    ∃ F : Table V, Supported W F ∧ Acyclic F ∧ Pays W F B (fun u => if u = y then t else 0) := by
  classical
  have hex : ∃ m : ℕ, ∃ F : Table V,
      totalMoves F = m ∧ Supported W F ∧ Pays W F B (fun u => if u = y then t else 0) := by
    rcases hdel with ⟨B', hR, ht⟩
    rcases exists_table_of_reachable hR with ⟨F, hsupp, hpays⟩
    refine ⟨totalMoves F, F, rfl, hsupp, fun u => ?_⟩
    have hu := hpays u
    by_cases huy : u = y
    · subst huy; simp at hu ⊢; omega
    · simp [huy] at hu ⊢; omega
  let m := Nat.find hex
  rcases Nat.find_spec hex with ⟨F, hm, hsupp, hpays⟩
  refine ⟨F, hsupp, ?_, hpays⟩
  by_contra hnot
  rcases reduce_cycle hsupp hpays hnot with ⟨F', hsupp', hpays', hlt⟩
  exact Nat.find_min hex (hm ▸ hlt) ⟨F', rfl, hsupp', hpays'⟩

/-- Every acyclic supported table paying `D` from `B` is realizable by legal moves. -/
theorem solves_of_acyclic_pays {W : WeightedGraph V} {F : Table V} {B D : Board V}
    (hsupp : Supported W F) (hacyc : Acyclic F) (hpays : Pays W F B D) :
    Solves W B D := by
  generalize hm : totalMoves F = m
  induction m using Nat.strong_induction_on generalizing F B with
  | ind m ih =>
    by_cases hzero : totalMoves F = 0
    · refine ⟨B, reachable_refl W B, fun u => ?_⟩
      have hu := hpays u
      have hin : inFlow F u = 0 := by
        unfold inFlow
        refine Finset.sum_eq_zero fun v _ => ?_
        have h1 : F v u ≤ outFlow F v :=
          Finset.single_le_sum (fun w _ => Nat.zero_le _) (Finset.mem_univ u)
        have h2 : outFlow F v ≤ totalMoves F :=
          Finset.single_le_sum (fun w _ => Nat.zero_le _) (Finset.mem_univ v)
        omega
      omega
    · -- Since F is finite, acyclic, and nonzero, some vertex has outFlow > 0 and inFlow = 0.
      have hsrc : ∃ u : V, 0 < outFlow F u ∧ inFlow F u = 0 := by
        by_contra hno
        push Not at hno
        let S : Finset V := Finset.univ.filter (fun u => 0 < outFlow F u)
        have hSne : S.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have : totalMoves F = 0 := by
            unfold totalMoves
            refine Finset.sum_eq_zero fun u _ => ?_
            have hu : u ∉ S := by simp [hemp]
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
            omega
          exact hzero this
        have hpred : ∀ u ∈ S, ∃ p ∈ S, 0 < F p u := by
          intro u hu
          have hout : 0 < outFlow F u := (Finset.mem_filter.mp hu).2
          have hin : 0 < inFlow F u := Nat.pos_of_ne_zero (hno u hout)
          have hexp : ∃ p : V, 0 < F p u := by
            by_contra hnone
            push Not at hnone
            have : inFlow F u = 0 :=
              Finset.sum_eq_zero fun p _ => Nat.eq_zero_of_le_zero (hnone p)
            omega
          rcases hexp with ⟨p, hp⟩
          refine ⟨p, ?_, hp⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact lt_of_lt_of_le hp (Finset.single_le_sum (fun w _ => Nat.zero_le _) (Finset.mem_univ u))
        classical
        let pick : V → V := fun u =>
          if hu : u ∈ S then (hpred u hu).choose else u
        have hpick_mem : ∀ u ∈ S, pick u ∈ S := by
          intro u hu; simp only [pick, hu, ↓reduceDIte]; exact (hpred u hu).choose_spec.1
        have hpick_edge : ∀ u ∈ S, 0 < F (pick u) u := by
          intro u hu; simp only [pick, hu, ↓reduceDIte]; exact (hpred u hu).choose_spec.2
        let u₀ := hSne.choose
        have hu₀ : u₀ ∈ S := hSne.choose_spec
        have hiter_mem : ∀ k : ℕ, pick^[k] u₀ ∈ S := by
          intro k
          induction k with
          | zero => simpa using hu₀
          | succ k ihk => rw [Function.iterate_succ_apply']; exact hpick_mem _ ihk
        have hnotinj : ¬ Function.Injective (fun k : Fin (S.card + 1) =>
            (⟨pick^[k.val] u₀, hiter_mem k.val⟩ : S)) := by
          intro hinj
          have hcard := Fintype.card_le_of_injective _ hinj
          simp at hcard
        unfold Function.Injective at hnotinj
        push Not at hnotinj
        rcases hnotinj with ⟨i, j, hij, hne⟩
        have hval : pick^[i.val] u₀ = pick^[j.val] u₀ := congrArg Subtype.val hij
        have hcyc_of_lt : ∀ a b : ℕ, a < b → pick^[a] u₀ = pick^[b] u₀ → False := by
          intro a b hab heq
          have htrans : ∀ d : ℕ, 1 ≤ d →
              Relation.TransGen (fun x y => 0 < F x y) (pick^[a + d] u₀) (pick^[a] u₀) := by
            intro d hd
            induction d with
            | zero => omega
            | succ d ihd =>
              have hstep : 0 < F (pick^[a + d + 1] u₀) (pick^[a + d] u₀) := by
                have := hpick_edge (pick^[a + d] u₀) (hiter_mem (a + d))
                rwa [← Function.iterate_succ_apply' pick (a + d) u₀] at this
              cases d with
              | zero => exact Relation.TransGen.single hstep
              | succ d =>
                exact Relation.TransGen.head hstep (ihd (Nat.succ_pos d))
          have h := htrans (b - a) (by omega)
          have hb : a + (b - a) = b := by omega
          rw [hb, ← heq] at h
          exact hacyc (pick^[a] u₀) h
        have hne_val : i.val ≠ j.val := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hne_val with h | h
        · exact hcyc_of_lt i.val j.val h hval
        · exact hcyc_of_lt j.val i.val h hval.symm
      rcases hsrc with ⟨u, hout, hin⟩
      have hexv : ∃ v : V, 0 < F u v := by
        by_contra hnone
        push Not at hnone
        have : outFlow F u = 0 :=
          Finset.sum_eq_zero fun v _ => Nat.eq_zero_of_le_zero (hnone v)
        omega
      rcases hexv with ⟨v, hFuv⟩
      have hadj : W.graph.Adj u v := hsupp u v hFuv
      have hcost_le : W.wt u v ≤ B u := by
        have hu := hpays u
        have h1 : W.wt u v ≤ W.wt u v * F u v := Nat.le_mul_of_pos_right _ hFuv
        have h2 : W.wt u v * F u v ≤ outCost W F u := by
          unfold outCost
          exact Finset.single_le_sum (f := fun w => W.wt u w * F u w)
            (fun w _ => Nat.zero_le _) (Finset.mem_univ v)
        omega
      let B₁ := addAt (subAt B u (W.wt u v)) v 1
      let F₁ := tableSub F u v 1
      have hstep : Step W B B₁ := ⟨u, v, hadj, hcost_le, rfl⟩
      have hsupp₁ : Supported W F₁ := supported_tableSub hsupp u v 1
      have hacyc₁ : Acyclic F₁ := acyclic_of_le (tableSub_le F u v 1) hacyc
      have hpays₁ : Pays W F₁ B₁ D := by
        intro x
        have hx := hpays x
        have hoc : outCost W F₁ x + (if x = u then W.wt u v * 1 else 0) = outCost W F x :=
          outCost_tableSub_of_le W (Nat.succ_le_of_lt hFuv) x
        have hif : inFlow F₁ x + (if x = v then 1 else 0) = inFlow F x :=
          inFlow_tableSub_of_le (Nat.succ_le_of_lt hFuv) x
        by_cases hxu : x = u
        · subst hxu
          have hne : x ≠ v := hadj.ne
          simp only [B₁, ↓reduceIte, hne, addAt, subAt, Nat.mul_one, Nat.add_zero] at hoc hif ⊢
          rw [hif]; omega
        · by_cases hxv : x = v
          · subst hxv
            simp only [B₁, hxu, ↓reduceIte, addAt, subAt, Nat.add_zero] at hoc hif ⊢
            rw [hoc]; omega
          · simp only [B₁, hxu, hxv, ↓reduceIte, addAt, subAt, Nat.add_zero] at hoc hif ⊢
            rw [hoc, hif]; exact hx
      have hm₁ : totalMoves F₁ < m := by
        have htot : totalMoves F₁ + 1 = totalMoves F := totalMoves_tableSub_of_le (Nat.succ_le_of_lt hFuv)
        omega
      rcases ih (totalMoves F₁) hm₁ hsupp₁ hacyc₁ hpays₁ rfl with ⟨B', hR, hle⟩
      exact ⟨B', Relation.ReflTransGen.head hstep hR, hle⟩

/-! ### Natural-number ceiling arithmetic -/

/-- Integer ceiling `⌈q / w⌉` for `w ≥ 1`. -/
def ceilDiv (q w : ℕ) : ℕ := (q + w - 1) / w

lemma ceilDiv_le_iff {q w m : ℕ} (hw : 1 ≤ w) :
    ceilDiv q w ≤ m ↔ q ≤ m * w := by
  unfold ceilDiv
  have h1 : (q + w - 1) / w ≤ m ↔ q + w - 1 < (m + 1) * w := by
    constructor
    · intro h
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < w)).mp (Nat.lt_succ_of_le h)
    · intro h
      have := (Nat.div_lt_iff_lt_mul (by omega : 0 < w)).mpr h
      omega
  rw [h1, Nat.add_mul, Nat.one_mul]
  omega

lemma ceilDiv_pos {q w : ℕ} (hq : 1 ≤ q) (hw : 1 ≤ w) : 1 ≤ ceilDiv q w := by
  by_contra h0
  have hle : ceilDiv q w ≤ 0 := by omega
  rw [ceilDiv_le_iff hw] at hle
  simp at hle
  omega

lemma ceilDiv_mul_ge {q w : ℕ} (hw : 1 ≤ w) : q ≤ w * ceilDiv q w := by
  rw [Nat.mul_comm]
  exact (ceilDiv_le_iff hw).mp le_rfl

lemma mul_ceilDiv_sub_one_lt {q w : ℕ} (hq : 1 ≤ q) (hw : 1 ≤ w) :
    w * (ceilDiv q w - 1) < q := by
  have hpos : 1 ≤ ceilDiv q w := ceilDiv_pos hq hw
  by_contra hge
  push Not at hge
  have hle : ceilDiv q w ≤ ceilDiv q w - 1 := by
    rw [ceilDiv_le_iff hw, Nat.mul_comm]
    exact hge
  omega

lemma ceilDiv_ceilDiv {q w a : ℕ} (hw : 1 ≤ w) (ha : 1 ≤ a) :
    ceilDiv (ceilDiv q w) a = ceilDiv q (a * w) := by
  apply le_antisymm
  · rw [ceilDiv_le_iff ha, ceilDiv_le_iff hw]
    have h := ceilDiv_mul_ge (q := q) (w := a * w) (Nat.mul_pos ha hw)
    linarith
  · rw [ceilDiv_le_iff (Nat.mul_pos ha hw)]
    have h1 := ceilDiv_mul_ge (q := ceilDiv q w) (w := a) ha
    have h2 := ceilDiv_mul_ge (q := q) (w := w) hw
    have h3 : w * ceilDiv q w ≤ w * (a * ceilDiv (ceilDiv q w) a) :=
      Nat.mul_le_mul_left w h1
    linarith

lemma ceilDiv_eq_one_of_le {q w : ℕ} (hq : 1 ≤ q) (hle : q ≤ w) :
    ceilDiv q w = 1 := by
  have hw : 1 ≤ w := hq.trans hle
  have h1 : ceilDiv q w ≤ 1 := by rw [ceilDiv_le_iff hw]; simpa using hle
  have h2 : 1 ≤ ceilDiv q w := ceilDiv_pos hq hw
  omega

lemma lt_ceilDiv_iff {q w m : ℕ} (hw : 1 ≤ w) :
    m < ceilDiv q w ↔ m * w < q := by
  have h := ceilDiv_le_iff (q := q) (w := w) (m := m) hw
  omega

/-! ### Coordinate periodicity of maximum delivery -/

/-- Available path state from source `x` with weight `w`, group size `k = ⌈q / w⌉`,
    and residual acyclic table `F'` obtained by subtracting along the path. -/
private inductive AvailState (W : WeightedGraph V) (F : Table V) (B : Board V)
    (y x : V) (q t : ℕ) : V → ℕ → ℕ → Prop
  | base :
      AvailState W F B y x q t x 1 q
  | step {u v : V} {w k : ℕ} :
      AvailState W F B y x q t u w k →
      W.graph.Adj u v →
      ceilDiv k (W.wt u v) ≤ F u v →
      AvailState W F B y x q t v (W.wt u v * w) (ceilDiv k (W.wt u v))

/-- Basic numerical and reachability invariants of an available path. -/
private lemma avail_basic {W : WeightedGraph V} {F : Table V} {B : Board V}
    {y x : V} {q t : ℕ} (hq : 1 ≤ q)
    {u : V} {w k : ℕ} (h : AvailState W F B y x q t u w k) :
    1 ≤ w ∧ 1 ≤ k ∧ k = ceilDiv q w ∧
    (∃ p : W.graph.Walk x u, walkCost W p = w) ∧
    (u = x ∨ Relation.TransGen (fun a b => 0 < F a b) x u) := by
  induction h with
  | base =>
    refine ⟨le_rfl, hq, ?_, ⟨SimpleGraph.Walk.nil, rfl⟩, Or.inl rfl⟩
    simp [ceilDiv]
  | @step u v w k _ hadj hFuv ih =>
    rcases ih with ⟨hw, hkpos, hk, ⟨p, hp⟩, hreach⟩
    have ha : 1 ≤ W.wt u v := by have := W.wt_ge_two u v hadj; omega
    have hk'pos : 1 ≤ ceilDiv k (W.wt u v) := ceilDiv_pos hkpos ha
    have hFpos : 0 < F u v := lt_of_lt_of_le hk'pos hFuv
    refine ⟨Nat.mul_pos ha hw, hk'pos, ?_, ?_, ?_⟩
    · rw [hk, ceilDiv_ceilDiv hw ha]
    · refine ⟨p.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), ?_⟩
      simp [walkCost_append, walkCost, hp, Nat.mul_comm]
    · rcases hreach with rfl | htg
      · exact Or.inr (Relation.TransGen.single hFpos)
      · exact Or.inr (htg.tail hFpos)

/-- Under acyclicity, an available path ending back at `x` must be the length-zero path (`k = q`). -/
private lemma avail_eq_q_at_start {W : WeightedGraph V} {F : Table V} {B : Board V}
    {y x : V} {q t : ℕ} (hq : 1 ≤ q) (hacyc : Acyclic F)
    {u : V} {w k : ℕ} (h : AvailState W F B y x q t u w k) :
    u = x → k = q := by
  cases h with
  | base => intro _; rfl
  | @step u' _ w' k' hav' hadj' hF' =>
    intro hvx; subst hvx
    rcases avail_basic hq hav' with ⟨_, hk'pos, _, _, hreach⟩
    have ha : 1 ≤ W.wt u' u := by have := W.wt_ge_two u' u hadj'; omega
    have hFpos : 0 < F u' u := lt_of_lt_of_le (ceilDiv_pos hk'pos ha) hF'
    rcases hreach with rfl | htg
    · exact absurd rfl hadj'.ne
    · exact absurd (htg.tail hFpos) (hacyc u)

/-- Table-subtraction invariant along an available path in an acyclic table `F`. -/
private lemma avail_subtract {W : WeightedGraph V} {F : Table V} {B : Board V}
    {y x : V} {q t : ℕ}
    (hq : 1 ≤ q) (hacyc : Acyclic F)
    (hpays : Pays W F (addAt B x q) (fun u => if u = y then t else 0))
    {u : V} {w k : ℕ} (h : AvailState W F B y x q t u w k) :
    ∃ F' : Table V, tableLe F' F ∧
      (∀ a b, F' a b < F a b →
        (a = x ∨ Relation.TransGen (fun i j => 0 < F i j) x a) ∧
        Relation.TransGen (fun i j => 0 < F i j) x b ∧
        (b = u ∨ Relation.TransGen (fun i j => 0 < F i j) b u)) ∧
      (∀ z : V, z ≠ u → outCost W F' z + (if z = y then t else 0) ≤ B z + inFlow F' z) ∧
      (outCost W F' u = outCost W F u) ∧
      (inFlow F' u + (if u = x then 0 else k) = inFlow F u) := by
  induction h with
  | base =>
    refine ⟨F, fun _ _ => le_rfl, ?_, ?_, rfl, ?_⟩
    · intro a b hlt; exact absurd hlt (lt_irrefl _)
    · intro z hz
      have := hpays z
      simpa [addAt, hz] using this
    · simp
  | @step u v w k hav hadj hFuv ih =>
    rcases ih with ⟨F', hle, hdiff, hbal, hout_u, hin_u⟩
    rcases avail_basic hq hav with ⟨_, hkpos, _, _, hxu⟩
    have ha : 2 ≤ W.wt u v := W.wt_ge_two u v hadj
    have hFpos : 0 < F u v := lt_of_lt_of_le (ceilDiv_pos hkpos (by omega)) hFuv
    have hF'uv : F' u v = F u v := by
      by_contra hne
      rcases hdiff u v (lt_of_le_of_ne (hle u v) hne) with ⟨_, _, hvu⟩
      rcases hvu with hvu | htg
      · exact hadj.ne hvu.symm
      · exact hacyc v (htg.tail hFpos)
    have hv_ne_x : v ≠ x := by
      intro hvx; subst hvx
      rcases hxu with rfl | htg
      · exact hadj.ne rfl
      · exact hacyc v (htg.tail hFpos)
    have hno_out_v : ∀ z : V, F' v z = F v z := by
      intro z
      by_contra hne
      have hlt := lt_of_le_of_ne (hle v z) hne
      have hFvz : 0 < F v z := lt_of_le_of_lt (Nat.zero_le _) hlt
      rcases hdiff v z hlt with ⟨_, _, hzu⟩
      rcases hzu with rfl | htg
      · exact hacyc v (Relation.TransGen.head hFvz (Relation.TransGen.single hFpos))
      · exact hacyc v (Relation.TransGen.head hFvz (htg.tail hFpos))
    have hno_in_v : ∀ z : V, F' z v = F z v := by
      intro z
      by_contra hne
      rcases hdiff z v (lt_of_le_of_ne (hle z v) hne) with ⟨_, _, hvu⟩
      rcases hvu with hvu | htg
      · exact hadj.ne hvu.symm
      · exact hacyc v (htg.tail hFpos)
    let k' := ceilDiv k (W.wt u v)
    have hk'_le : k' ≤ F' u v := by rwa [hF'uv]
    let F'' := tableSub F' u v k'
    have hle'' : tableLe F'' F := fun a b => (tableSub_le F' u v k' a b).trans (hle a b)
    have hxv : Relation.TransGen (fun i j => 0 < F i j) x v := by
      rcases hxu with rfl | htg
      · exact Relation.TransGen.single hFpos
      · exact htg.tail hFpos
    refine ⟨F'', hle'', ?_, ?_, ?_, ?_⟩
    · intro a b hlt
      by_cases hab : a = u ∧ b = v
      · rcases hab with ⟨rfl, rfl⟩
        exact ⟨hxu, hxv, Or.inl rfl⟩
      · have hlt' : F' a b < F a b := by simpa [F'', tableSub, hab] using hlt
        rcases hdiff a b hlt' with ⟨h1, h2, h3⟩
        refine ⟨h1, h2, ?_⟩
        rcases h3 with rfl | htg
        · exact Or.inr (Relation.TransGen.single hFpos)
        · exact Or.inr (htg.tail hFpos)
    · intro z hz
      have hoc : outCost W F'' z + (if z = u then W.wt u v * k' else 0) = outCost W F' z :=
        outCost_tableSub_of_le W hk'_le z
      have hif : inFlow F'' z + (if z = v then k' else 0) = inFlow F' z :=
        inFlow_tableSub_of_le hk'_le z
      by_cases hzu : z = u
      · subst hzu
        have hne_uv : z ≠ v := hadj.ne
        have hpu := hpays z
        simp only [↓reduceIte, hne_uv, Nat.add_zero] at hoc hif
        have hmul_ge : k ≤ W.wt z v * k' := ceilDiv_mul_ge (by omega)
        by_cases hzx : z = x
        · subst hzx
          have hkq : k = q := avail_eq_q_at_start hq hacyc hav rfl
          simp only [↓reduceIte, addAt, Nat.add_zero] at hpu hin_u
          rw [hif, hin_u]; rw [hout_u] at hoc; omega
        · simp only [hzx, ↓reduceIte, addAt] at hpu hin_u
          rw [hif]; rw [hout_u] at hoc; omega
      · simp only [hzu, hz, ↓reduceIte, Nat.add_zero] at hoc hif
        have hz' := hbal z hzu
        rw [hif, hoc]; exact hz'
    · unfold outCost
      refine Finset.sum_congr rfl fun z _ => ?_
      have hne_vu : v ≠ u := hadj.ne.symm
      simp only [F'', tableSub, hne_vu, false_and, ↓reduceIte]
      rw [hno_out_v z]
    · have hif : inFlow F'' v + (if v = v then k' else 0) = inFlow F' v :=
        inFlow_tableSub_of_le hk'_le v
      simp only [↓reduceIte, hv_ne_x] at hif ⊢
      have hin_eq : inFlow F' v = inFlow F v :=
        Finset.sum_congr rfl fun z _ => hno_in_v z
      rw [hin_eq] at hif
      exact hif

/-- **Coordinate periodicity of maximum delivery** (Section 1 of the proof).
    With `M = n^2` and `q = cost W y x`, whenever `B x ≥ M * q`,
    adding one group of size `q` at `x` raises `mu W y` by exactly `1`. -/
theorem mu_add_cost_eq (W : WeightedGraph V) (y x : V) (B : Board V)
    (hBx : (Fintype.card V * Fintype.card V) * cost W y x ≤ B x) :
    mu W y (addAt B x (cost W y x)) = mu W y B + 1 := by
  classical
  set q := cost W y x
  set P := addAt B x q
  set t := mu W y P
  have hq : 1 ≤ q := cost_pos W y x
  have hlower : mu W y B + 1 ≤ t := by
    have := mu_add_mul_cost_ge W B y x 1
    simpa [q, P, t] using this
  suffices hupper : t ≤ mu W y B + 1 by omega
  by_contra hlt
  push Not at hlt
  have hnotB : ¬ Delivers W B y (t - 1) := by
    intro hdel
    have := le_mu_of_delivers hdel
    omega
  -- Pick an acyclic supported move table F paying t at y from P.
  rcases exists_acyclic_table (delivers_mu W y P) with ⟨F, hsupp, hacyc, hpays⟩
  -- For every available path ending at u with weight w and group size k,
  -- balance slack at u is strictly less than k - 1.
  have hslack : ∀ (u : V) (w k : ℕ), AvailState W F B y x q t u w k →
      P u + inFlow F u + 1 ≤ outCost W F u + (if u = y then t else 0) + (k - 1) := by
    intro u w k hav
    rcases avail_subtract hq hacyc hpays hav with ⟨F', hle, _, hbal, hout_u, hin_u⟩
    by_contra hge
    push Not at hge
    have hpays' : Pays W F' (addAt B u 1) (fun z => if z = y then t else 0) := by
      intro z
      by_cases hzu : z = u
      · subst hzu
        simp only [addAt, ↓reduceIte]
        by_cases hzx : z = x
        · subst hzx
          have hkq : k = q := avail_eq_q_at_start hq hacyc hav rfl
          simp only [↓reduceIte, P, addAt] at hin_u hge
          omega
        · simp only [hzx, ↓reduceIte, P, addAt] at hin_u hge
          omega
      · have := hbal z hzu
        simpa [addAt, hzu] using this
    have hdel_add : Delivers W (addAt B u 1) y t := by
      rw [← solves_target_iff]
      exact solves_of_acyclic_pays
        (fun a b hp => hsupp a b (lt_of_lt_of_le hp (hle a b)))
        (acyclic_of_le hle hacyc)
        hpays'
    exact hnotB (delivers_sub_one_of_add_unit hdel_add)
  -- Every available path has weight strictly less than q.
  have hw_lt_q : ∀ (u : V) (w k : ℕ), AvailState W F B y x q t u w k → w < q := by
    intro u w k hav
    have hs := hslack u w k hav
    have hp : outCost W F u + (if u = y then t else 0) ≤ P u + inFlow F u := hpays u
    have hk_ge_two : 2 ≤ k := by omega
    rcases avail_basic hq hav with ⟨hw_pos, _, hk_eq, _, _⟩
    by_contra hge
    push Not at hge
    have : k = 1 := hk_eq ▸ ceilDiv_eq_one_of_le hq hge
    omega
  -- Define label wLabel u = maximum available path weight reaching u, or 0 if unreachable.
  let reachWt (u : V) : Finset ℕ :=
    (Finset.range q).filter (fun w => ∃ k : ℕ, AvailState W F B y x q t u w k)
  let wLabel (u : V) : ℕ := (reachWt u).max.getD 0
  have hmem_of_avail : ∀ (u : V) (w k : ℕ), AvailState W F B y x q t u w k →
      w ∈ reachWt u := by
    intro u w k hav
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hw_lt_q u w k hav), k, hav⟩
  have hle_wLabel : ∀ (u : V) (w k : ℕ), AvailState W F B y x q t u w k →
      w ≤ wLabel u := by
    intro u w k hav
    have hmem := hmem_of_avail u w k hav
    have hle := Finset.le_max hmem
    unfold wLabel
    cases hmax : (reachWt u).max with
    | bot => simp [hmax] at hle
    | coe m =>
      simp only [hmax, WithBot.coe_le_coe] at hle
      simpa [Option.getD] using hle
  have hex_of_wLabel_pos : ∀ u : V, 0 < wLabel u →
      ∃ k : ℕ, AvailState W F B y x q t u (wLabel u) k := by
    intro u hpos
    unfold wLabel at hpos ⊢
    cases hmax : (reachWt u).max with
    | bot => simp [hmax, Option.getD] at hpos
    | coe m =>
      have hmem : m ∈ reachWt u := Finset.mem_of_max hmax
      simpa [Option.getD] using (Finset.mem_filter.mp hmem).2
  -- In particular, wLabel y = 0 by minimality of q = cost W y x.
  have hwLabel_y : wLabel y = 0 := by
    by_contra hne
    have hpos : 0 < wLabel y := Nat.pos_of_ne_zero hne
    rcases hex_of_wLabel_pos y hpos with ⟨k, hav⟩
    rcases (avail_basic hq hav).2.2.2.1 with ⟨p, hp⟩
    have hge : q ≤ wLabel y := hp ▸ cost_le_walkCost W p
    have hlt' : wLabel y < q := hw_lt_q y (wLabel y) k hav
    omega
  -- Also wLabel x ≥ 1 since the length-zero path is available.
  have hwLabel_x_pos : 1 ≤ wLabel x :=
    hle_wLabel x 1 q AvailState.base
  -- Vertex inequality: P x * [u = x] + wLabel u * inFlow F u + 1 ≤ wLabel u * outCost W F u + q.
  have hV : ∀ u : V,
      (if u = x then P x else 0) + wLabel u * inFlow F u + 1
        ≤ wLabel u * outCost W F u + q := by
    intro u
    by_cases hwu : wLabel u = 0
    · have hux : u ≠ x := by
        intro h; subst h; omega
      simp [hwu, hux]
      exact hq
    · have hw_pos : 1 ≤ wLabel u := Nat.pos_of_ne_zero hwu
      rcases hex_of_wLabel_pos u hw_pos with ⟨k, hav⟩
      have hs := hslack u (wLabel u) k hav
      have hk_eq : k = ceilDiv q (wLabel u) := (avail_basic hq hav).2.2.1
      have hwk : wLabel u * (k - 1) < q := hk_eq ▸ mul_ceilDiv_sub_one_lt hq hw_pos
      have hy_zero : wLabel u * (if u = y then t else 0) = 0 := by
        by_cases huy : u = y
        · subst huy; simp [hwLabel_y]
        · simp [huy]
      have hmul := Nat.mul_le_mul_left (wLabel u) hs
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, hy_zero, Nat.add_zero] at hmul
      have hPx_le : (if u = x then P x else 0) ≤ wLabel u * P u := by
        by_cases hux : u = x
        · subst hux; simp only [↓reduceIte]; exact Nat.le_mul_of_pos_left _ hw_pos
        · simp [hux]
      omega
  -- Edge inequality: wt u v * wLabel u * F u v ≤ wLabel v * F u v + q * [0 < F u v].
  have hE : ∀ u v : V,
      W.wt u v * wLabel u * F u v ≤ wLabel v * F u v + (if 0 < F u v then q else 0) := by
    intro u v
    by_cases hFuv : 0 < F u v
    · simp only [hFuv, ↓reduceIte]
      by_cases hwu : wLabel u = 0
      · simp [hwu]
      · have hw_pos : 1 ≤ wLabel u := Nat.pos_of_ne_zero hwu
        rcases hex_of_wLabel_pos u hw_pos with ⟨k, hav⟩
        have hadj : W.graph.Adj u v := hsupp u v hFuv
        have ha_pos : 1 ≤ W.wt u v := by have := W.wt_ge_two u v hadj; omega
        have hk_eq : k = ceilDiv q (wLabel u) := (avail_basic hq hav).2.2.1
        by_cases hext : ceilDiv k (W.wt u v) ≤ F u v
        · have hav' := AvailState.step hav hadj hext
          have hle_v := hle_wLabel v (W.wt u v * wLabel u) (ceilDiv k (W.wt u v)) hav'
          exact le_trans (Nat.mul_le_mul_right _ hle_v) (Nat.le_add_right _ _)
        · push Not at hext
          have hlt_k : F u v * W.wt u v < k := (lt_ceilDiv_iff ha_pos).mp hext
          have hle_km1 : W.wt u v * F u v ≤ k - 1 := by
            rw [Nat.mul_comm]; omega
          have hwk : wLabel u * (k - 1) < q := hk_eq ▸ mul_ceilDiv_sub_one_lt hq hw_pos
          have hbound : W.wt u v * wLabel u * F u v < q := by
            calc W.wt u v * wLabel u * F u v
                = wLabel u * (W.wt u v * F u v) := by ring
              _ ≤ wLabel u * (k - 1) := Nat.mul_le_mul_left _ hle_km1
              _ < q := hwk
          omega
    · have : F u v = 0 := by omega
      simp [this]
  -- Sum hV over all vertices and hE over all directed pairs; weighted traffic cancels!
  have hsumV : P x + (∑ u : V, wLabel u * inFlow F u) + Fintype.card V
      ≤ (∑ u : V, wLabel u * outCost W F u) + Fintype.card V * q := by
    have h := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hV u
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at h
    simpa [Finset.sum_const, Finset.card_univ, smul_eq_mul] using h
  have hsumE : (∑ u : V, wLabel u * outCost W F u)
      ≤ (∑ u : V, wLabel u * inFlow F u) + width F * q := by
    have h := Finset.sum_le_sum fun p (_ : p ∈ (Finset.univ : Finset (V × V))) => hE p.1 p.2
    rw [Finset.sum_add_distrib] at h
    have hlhs : (∑ p : V × V, W.wt p.1 p.2 * wLabel p.1 * F p.1 p.2)
        = ∑ u : V, wLabel u * outCost W F u := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold outCost
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    have hrhs1 : (∑ p : V × V, wLabel p.2 * F p.1 p.2)
        = ∑ v : V, wLabel v * inFlow F v := by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold inFlow
      rw [Finset.mul_sum]
    have hrhs2 : (∑ p : V × V, if 0 < F p.1 p.2 then q else 0) = width F * q := by
      unfold width
      rw [Finset.sum_ite, Finset.sum_const_zero, Nat.add_zero, Finset.sum_const, smul_eq_mul]
    rw [hlhs, hrhs1, hrhs2] at h
    exact h
  have hcancel : P x + Fintype.card V ≤ (Fintype.card V + width F) * q := by
    rw [Nat.add_mul]
    omega
  have hsq : (Fintype.card V + width F) * q ≤ (Fintype.card V * Fintype.card V) * q :=
    Nat.mul_le_mul_right q (card_add_width_le_sq W hsupp)
  have hPx_ge : (Fintype.card V * Fintype.card V) * q + q ≤ P x := by
    simp only [P, addAt, ↓reduceIte]
    exact Nat.add_le_add_right hBx q
  omega

/-- Iterated coordinate periodicity: adding `k` groups of `cost W y x` at an eligible vertex `x`
    increases `mu W y` by exactly `k`. -/
theorem mu_add_mul_cost_eq (W : WeightedGraph V) (y x : V) (B : Board V) (k : ℕ)
    (hBx : (Fintype.card V * Fintype.card V) * cost W y x ≤ B x) :
    mu W y (addAt B x (k * cost W y x)) = mu W y B + k := by
  induction k with
  | zero => simp [addAt_zero]
  | succ k ih =>
    have hstep_ge : (Fintype.card V * Fintype.card V) * cost W y x
        ≤ addAt B x (k * cost W y x) x := by
      simp only [addAt, ↓reduceIte]
      omega
    have heq : addAt B x ((k + 1) * cost W y x)
        = addAt (addAt B x (k * cost W y x)) x (cost W y x) := by
      rw [addAt_add, Nat.add_mul, Nat.one_mul]
    rw [heq, mu_add_cost_eq W y x _ hstep_ge, ih]
    omega

end WeightedPebbling
