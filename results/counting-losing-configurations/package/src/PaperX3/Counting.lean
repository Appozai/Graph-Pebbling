import PaperX3.Reduction
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.SetTheory.Cardinal.Finite

/-! Critical-base decomposition and exact stars-and-bars counting formulas for
all `N`-losers (`L_N`) and componentwise maximal `N`-losers (`A_N`). -/

namespace PaperX3

open scoped Classical

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ### Stars and bars via `Fin (m + 1)`-bounded compositions -/

/-- Exact compositions of `m` into `|s|` nonnegative parts. -/
abbrev ExactComp {α : Type*} (s : Finset α) (m : ℕ) :=
  {f : s → Fin (m + 1) // ∑ i : s, (f i).val = m}

/-- Bounded weak compositions of at most `m` into `|s|` nonnegative parts. -/
abbrev LeComp {α : Type*} (s : Finset α) (m : ℕ) :=
  {f : s → Fin (m + 1) // ∑ i : s, (f i).val ≤ m}

def exactCompNatEquiv {α : Type*} (s : Finset α) (m : ℕ) :
    {f : s → ℕ // ∑ i : s, f i = m} ≃ ExactComp s m where
  toFun := fun ⟨f, hf⟩ =>
    ⟨fun i => ⟨f i, Nat.lt_succ_of_le (by
      have := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega)⟩, hf⟩
  invFun := fun ⟨f, hf⟩ => ⟨fun i => (f i).val, hf⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

def leCompNatEquiv {α : Type*} (s : Finset α) (m : ℕ) :
    {f : s → ℕ // ∑ i : s, f i ≤ m} ≃ LeComp s m where
  toFun := fun ⟨f, hf⟩ =>
    ⟨fun i => ⟨f i, Nat.lt_succ_of_le (by
      have := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega)⟩, hf⟩
  invFun := fun ⟨f, hf⟩ => ⟨fun i => (f i).val, hf⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

/-- Helper: split a sum over `↥(insert a s)` into the `a` term and the `s` sum. -/
theorem sum_coe_insert {α : Type*} [DecidableEq α] (a : α) (s : Finset α) (ha : a ∉ s)
    (f : ↥(insert a s) → ℕ) :
    ∑ i : ↥(insert a s), f i =
      f ⟨a, Finset.mem_insert_self a s⟩ + ∑ i : s, f ⟨i.1, Finset.mem_insert_of_mem i.2⟩ := by
  let F : α → ℕ := fun x => if hx : x ∈ insert a s then f ⟨x, hx⟩ else 0
  have h1 : ∑ i : ↥(insert a s), f i = ∑ x ∈ insert a s, F x :=
    Finset.sum_bij (fun i _ => i.1) (fun i _ => i.2) (fun _ _ _ _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ => by change f i = if hx : i.1 ∈ insert a s then f ⟨i.1, hx⟩ else 0; rw [dite_eq_left i.2])
  have h2 : ∑ x ∈ insert a s, F x = F a + ∑ x ∈ s, F x := Finset.sum_insert ha
  have h3 : ∑ x ∈ s, F x = ∑ i : s, f ⟨i.1, Finset.mem_insert_of_mem i.2⟩ :=
    Finset.sum_bij (fun x hx => ⟨x, hx⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h) (fun i _ => ⟨i.1, i.2, rfl⟩)
      (fun x hx => by
        change (if h : x ∈ insert a s then f ⟨x, h⟩ else 0) = _
        rw [dite_eq_left (Finset.mem_insert_of_mem hx)])
  rw [h1, h2, h3]
  change _ = _
  rw [show F a = f ⟨a, Finset.mem_insert_self a s⟩ from by
    dsimp only [F]; exact dite_eq_left (Finset.mem_insert_self a s)]

/-- Equivalence splitting `ExactComp (insert a s) m` on the coordinate at `a`. -/
def exactCompInsertEquiv {α : Type*} [DecidableEq α] (a : α) (s : Finset α) (ha : a ∉ s) (m : ℕ) :
    ExactComp (insert a s) m ≃ Σ r : Fin (m + 1), ExactComp s (m - r.val) :=
  (exactCompNatEquiv (insert a s) m).symm.trans <|
    ({ toFun := fun ⟨f, hf⟩ =>
        have hsp : f ⟨a, Finset.mem_insert_self a s⟩ +
            ∑ i : s, f ⟨i.1, Finset.mem_insert_of_mem i.2⟩ = m :=
          (sum_coe_insert a s ha f).symm.trans hf
        ⟨⟨f ⟨a, Finset.mem_insert_self a s⟩, Nat.lt_succ_of_le (by omega)⟩,
         ⟨fun i => f ⟨i.1, Finset.mem_insert_of_mem i.2⟩, by
           change ∑ i : s, f ⟨i.1, Finset.mem_insert_of_mem i.2⟩ =
             m - f ⟨a, Finset.mem_insert_self a s⟩
           omega⟩⟩
       invFun := fun ⟨r, g, hg⟩ =>
        ⟨fun i => if hia : i.1 = a then r.val
                  else g ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hia⟩, by
          rw [sum_coe_insert a s ha]
          simp only [dite_true]
          have hr : ∑ i : s, (if hia : i.1 = a then r.val
              else g ⟨i.1, (Finset.mem_insert_of_mem i.2 |> Finset.mem_insert.mp).resolve_left hia⟩) =
              ∑ i : s, g i :=
            Finset.sum_congr rfl fun i _ => by
              have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
              rw [dite_eq_right hne]
          rw [hr, hg]
          have := r.isLt; omega⟩
       left_inv := fun ⟨f, _⟩ => by
         apply Subtype.ext; funext i; dsimp only
         by_cases hia : i.1 = a
         · rw [dite_eq_left hia]; congr 1; exact Subtype.ext hia.symm
         · rw [dite_eq_right hia]
       right_inv := fun ⟨r, g, hg⟩ => by
         refine Sigma.ext (by apply Fin.ext; simp) ?_
         have hfun : ∀ (x : Fin (m + 1)) (hx : x = r) (f' : ↥s → ℕ) (hf' : ∑ i, f' i = m - x.val),
             (∀ i : s, f' i = g i) →
             (⟨f', hf'⟩ : {g : ↥s → ℕ // ∑ i, g i = m - x.val}) ≍
             (⟨g, hg⟩ : {g : ↥s → ℕ // ∑ i, g i = m - r.val}) := by
           rintro x rfl f' hf' heq
           exact heq_of_eq (Subtype.ext (funext heq))
         exact hfun _ (by apply Fin.ext; simp) _ _ fun i => by
           exact dite_eq_right (show i.1 ≠ a from fun h => ha (h ▸ i.2)) } :
      {f : ↥(insert a s) → ℕ // ∑ i, f i = m} ≃
      Σ r : Fin (m + 1), {g : ↥s → ℕ // ∑ i, g i = m - r.val}).trans <|
    Equiv.sigmaCongrRight fun r => exactCompNatEquiv s (m - r.val)

/-- Hockey-stick identity for binomial sums. -/
theorem sum_choose_hockey (r M : ℕ) :
    ∑ j ∈ Finset.range (M + 1), Nat.choose (j + r) r = Nat.choose (M + r + 1) (r + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_comm (Nat.choose (M + r + 1) (r + 1))]
    have := Nat.choose_succ_succ (M + r + 1) r
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this.symm

/-- Exact stars-and-bars count for `∑_{i ∈ s} f_i = m` (nonempty `s`). -/
theorem card_exactComp {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.Nonempty) (m : ℕ) :
    Fintype.card (ExactComp s m) = Nat.choose (m + s.card - 1) (s.card - 1) := by
  induction s using Finset.induction_on generalizing m with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hse : s.Nonempty
    · have hcard_ins : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
      have hpos : 1 ≤ s.card := Finset.card_pos.mpr hse
      rw [Fintype.card_congr (exactCompInsertEquiv a s ha m), Fintype.card_sigma]
      trans ∑ k : Fin (m + 1), Nat.choose (m - k.val + s.card - 1) (s.card - 1)
      · exact Finset.sum_congr rfl fun k _ => ih hse (m - k.val)
      rw [Fin.sum_univ_eq_sum_range (fun k => Nat.choose (m - k + s.card - 1) (s.card - 1)) (m + 1)]
      have hrev : ∑ k ∈ Finset.range (m + 1), Nat.choose (m - k + s.card - 1) (s.card - 1) =
          ∑ j ∈ Finset.range (m + 1), Nat.choose (j + (s.card - 1)) (s.card - 1) := by
        rw [← Finset.sum_range_reflect (fun j => Nat.choose (j + (s.card - 1)) (s.card - 1)) (m + 1)]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        congr 1; omega
      rw [hrev, hcard_ins, sum_choose_hockey (s.card - 1) m]
      congr 1 <;> omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hse
      subst hse
      have heq_s : insert a (∅ : Finset α) = {a} := rfl
      rw [heq_s]
      let x0 : ExactComp ({a} : Finset α) m := ⟨fun _ => ⟨m, Nat.lt_succ_self m⟩, by simp⟩
      have huniq : Fintype.card (ExactComp ({a} : Finset α) m) = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨x0, fun ⟨f, hf⟩ => by
          apply Subtype.ext; funext i; apply Fin.ext
          have hi : i = ⟨a, Finset.mem_singleton_self a⟩ := Subtype.ext (Finset.mem_singleton.mp i.2)
          rw [hi]
          have hsum : ∑ j : ({a} : Finset α), (f j).val = (f ⟨a, Finset.mem_singleton_self a⟩).val := by
            rw [Finset.sum_eq_single ⟨a, Finset.mem_singleton_self a⟩]
            · intro j _ hj; exact absurd (Subtype.ext (Finset.mem_singleton.mp j.2)) hj
            · intro h; exact absurd (Finset.mem_univ _) h
          exact hsum.symm.trans hf⟩
      rw [huniq]
      simp

/-- Exact stars-and-bars count for `∑_{i ∈ s} f_i ≤ m`. -/
theorem card_leComp {α : Type*} [DecidableEq α] (s : Finset α) (m : ℕ) :
    Fintype.card (LeComp s m) = Nat.choose (m + s.card) s.card := by
  by_cases hs : s.Nonempty
  · -- Partition `LeComp s m` by exact sum `r ∈ {0, ..., m}` and apply hockey-stick.
    have hpos : 1 ≤ s.card := Finset.card_pos.mpr hs
    let e : LeComp s m ≃ Σ r : Fin (m + 1), ExactComp s r.val :=
      (leCompNatEquiv s m).symm.trans <|
        ({ toFun := fun ⟨f, hf⟩ => ⟨⟨∑ i, f i, Nat.lt_succ_of_le hf⟩, ⟨f, rfl⟩⟩
           invFun := fun ⟨r, f, hf⟩ => ⟨f, by have := r.isLt; omega⟩
           left_inv := fun ⟨_, _⟩ => rfl
           right_inv := fun ⟨r, f, hf⟩ => by
             have hfin : (⟨∑ i, f i, Nat.lt_succ_of_le (by rw [hf]; have := r.isLt; omega)⟩ : Fin (m + 1)) = r :=
               Fin.ext hf
             refine Sigma.ext hfin ?_
             have htr : ∀ (x y : Fin (m + 1)) (h : x = y) (px : ∑ i, f i = x.val) (py : ∑ i, f i = y.val),
                 (⟨f, px⟩ : {f : s → ℕ // ∑ i, f i = x.val}) ≍
                 (⟨f, py⟩ : {f : s → ℕ // ∑ i, f i = y.val}) := by
               rintro x _ rfl px py; rfl
             exact htr _ _ hfin _ _ } :
          {f : s → ℕ // ∑ i, f i ≤ m} ≃
          Σ r : Fin (m + 1), {f : s → ℕ // ∑ i, f i = r.val}).trans <|
        Equiv.sigmaCongrRight fun r => exactCompNatEquiv s r.val
    rw [Fintype.card_congr e, Fintype.card_sigma]
    trans ∑ r : Fin (m + 1), Nat.choose (r.val + (s.card - 1)) (s.card - 1)
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [card_exactComp s hs r.val]
      congr 1; omega
    rw [Fin.sum_univ_eq_sum_range (fun r => Nat.choose (r + (s.card - 1)) (s.card - 1)) (m + 1),
        sum_choose_hockey (s.card - 1) m]
    congr 1 <;> omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs
    let x0 : LeComp (∅ : Finset α) m := ⟨fun i => (Finset.notMem_empty i.1 i.2).elim, by simp⟩
    have huniq : Fintype.card (LeComp (∅ : Finset α) m) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨x0, fun ⟨f, _⟩ =>
        Subtype.ext (funext fun i => (Finset.notMem_empty i.1 i.2).elim)⟩
    rw [huniq]
    simp

theorem card_nat_exactComp {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.Nonempty) (m : ℕ) :
    Nat.card {f : s → ℕ // ∑ i : s, f i = m} = Nat.choose (m + s.card - 1) (s.card - 1) := by
  rw [Nat.card_congr (exactCompNatEquiv s m), Nat.card_eq_fintype_card, card_exactComp s hs m]

theorem card_nat_leComp {α : Type*} [DecidableEq α] (s : Finset α) (m : ℕ) :
    Nat.card {f : s → ℕ // ∑ i : s, f i ≤ m} = Nat.choose (m + s.card) s.card := by
  rw [Nat.card_congr (leCompNatEquiv s m), Nat.card_eq_fintype_card, card_leComp s m]

/-! ### Finite base box and unique decomposition -/

/-- The finite base box `0 ≤ b_i < T_i + q_i` associated to cutoffs `T`. -/
abbrev Box (W : WeightedGraph V) (t : V) (T : V → ℕ) :=
  ∀ v : V, Fin (T v + purePrice W t v)

/-- Interpret a base box element as a configuration. -/
def Box.toConfig {W : WeightedGraph V} {t : V} {T : V → ℕ} (b : Box W t T) : Config V :=
  fun v => (b v).val

/-- Active coordinate set `S(b) = {i : b_i ≥ T_i}`. -/
def activeSet {W : WeightedGraph V} {t : V} {T : V → ℕ} (b : Box W t T) : Finset V :=
  Finset.univ.filter fun v => T v ≤ (b v).val

theorem target_mem_activeSet {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (hT : ValidCutoffs W t T) (b : Box W t T) : t ∈ activeSet b := by
  simp [activeSet, hT.1]

theorem activeSet_nonempty {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (hT : ValidCutoffs W t T) (b : Box W t T) : (activeSet b).Nonempty :=
  ⟨t, target_mem_activeSet hT b⟩

theorem activeSet_card_pos {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (hT : ValidCutoffs W t T) (b : Box W t T) : 0 < (activeSet b).card :=
  Finset.card_pos.mpr (activeSet_nonempty hT b)

/-- A base is *fully active* when every coordinate is at least `T_i`. -/
def IsFullyActive {W : WeightedGraph V} {t : V} {T : V → ℕ} (b : Box W t T) : Prop :=
  ∀ v : V, T v ≤ (b v).val

theorem isFullyActive_iff_activeSet_univ {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (b : Box W t T) : IsFullyActive b ↔ activeSet b = Finset.univ := by
  simp [IsFullyActive, activeSet, Finset.filter_eq_self]

theorem card_fullyActive (W : WeightedGraph V) (t : V) (T : V → ℕ) :
    Nat.card {b : Box W t T // IsFullyActive b} = priceProd W t := by
  let e : {b : Box W t T // IsFullyActive b} ≃ ∀ v : V, Fin (purePrice W t v) :=
    { toFun := fun ⟨b, hb⟩ v => ⟨(b v).val - T v, by have := (b v).isLt; have := hb v; omega⟩
      invFun := fun r =>
        ⟨fun v => ⟨T v + (r v).val, Nat.add_lt_add_left (r v).isLt (T v)⟩,
         fun v => Nat.le_add_right _ _⟩
      left_inv := fun ⟨b, hb⟩ => by
        apply Subtype.ext; funext v; apply Fin.ext
        have := hb v; dsimp only; omega
      right_inv := fun r => by
        funext v; apply Fin.ext; dsimp only; omega }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi]
  simp [priceProd]

/-- A configuration `b` is *critical* when every unit increment increases harvest. -/
def IsCritical (W : WeightedGraph V) (t : V) (b : Config V) : Prop :=
  ∀ v : V, harvest W t (configAdd b (unitConfig v)) = harvest W t b + 1

/-- Reconstruct a configuration from base `b` and active block counts `k`. -/
noncomputable def rebuild {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (b : Box W t T) (k : activeSet b → ℕ) : Config V :=
  fun v => (b v).val + if hv : v ∈ activeSet b then k ⟨v, hv⟩ * purePrice W t v else 0

/-- Reduce any configuration `C` to its base in `Box W t T`. -/
noncomputable def reduceBase (W : WeightedGraph V) (t : V) (T : V → ℕ) (C : Config V) :
    Box W t T := fun v =>
  if h : C v < T v then ⟨C v, Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)⟩
  else ⟨T v + (C v - T v) % purePrice W t v,
        Nat.add_lt_add_left (Nat.mod_lt _ (purePrice_pos W t v)) (T v)⟩

/-- Quotient vector of a configuration relative to cutoffs `T`. -/
noncomputable def reduceQuot (W : WeightedGraph V) (t : V) (T : V → ℕ) (C : Config V) :
    activeSet (reduceBase W t T C) → ℕ :=
  fun i => (C i.1 - T i.1) / purePrice W t i.1

/-- Canonical bijection between all configurations `Config V` and pairs
`(b, k)` with `b ∈ Box W t T` and `k : S(b) → ℕ`. -/
noncomputable def configDecompEquiv (W : WeightedGraph V) (t : V) (T : V → ℕ) :
    Config V ≃ Σ b : Box W t T, (activeSet b → ℕ) where
  toFun C := ⟨reduceBase W t T C, reduceQuot W t T C⟩
  invFun p := rebuild p.1 p.2
  left_inv C := by
    funext v
    dsimp only [rebuild, reduceQuot]
    by_cases h : C v < T v
    · have hrb : (reduceBase W t T C v).val = C v := by dsimp only [reduceBase]; rw [dite_eq_left h]
      have hnot : v ∉ activeSet (reduceBase W t T C) := by
        simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and, hrb]; omega
      rw [hrb, dite_eq_right hnot, Nat.add_zero]
    · push Not at h
      have hrb : (reduceBase W t T C v).val = T v + (C v - T v) % purePrice W t v := by
        dsimp only [reduceBase]; rw [dite_eq_right (not_lt_of_ge h)]
      have hmem : v ∈ activeSet (reduceBase W t T C) := by
        simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and, hrb]; omega
      rw [hrb, dite_eq_left hmem]
      have hdm := Nat.mod_add_div (C v - T v) (purePrice W t v)
      rw [Nat.mul_comm]
      omega
  right_inv := fun ⟨b, k⟩ => by
    have hb : reduceBase W t T (rebuild b k) = b := by
      funext v
      apply Fin.ext
      dsimp only [reduceBase]
      by_cases hv : v ∈ activeSet b
      · have hTv : T v ≤ (b v).val := (Finset.mem_filter.mp hv).2
        have hrb_eq : rebuild b k v = (b v).val + k ⟨v, hv⟩ * purePrice W t v := by
          dsimp only [rebuild]; exact congrArg ((b v).val + ·) (dite_eq_left hv)
        have hge : ¬ (rebuild b k v < T v) := by omega
        rw [dite_eq_right hge]
        have hlt : (b v).val - T v < purePrice W t v := by have := (b v).isLt; omega
        have hsub : rebuild b k v - T v = ((b v).val - T v) + k ⟨v, hv⟩ * purePrice W t v := by
          rw [hrb_eq]; omega
        dsimp only
        rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
        omega
      · have hlt : (b v).val < T v := by
          simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          omega
        have hrb_eq : rebuild b k v = (b v).val := by
          dsimp only [rebuild]; rw [dite_eq_right hv, Nat.add_zero]
        have hlt' : rebuild b k v < T v := hrb_eq ▸ hlt
        rw [dite_eq_left hlt']
        exact hrb_eq
    refine Sigma.ext hb ?_
    have htr : ∀ (b₁ b₂ : Box W t T) (h : b₁ = b₂) (g : activeSet b₁ → ℕ) (k' : activeSet b₂ → ℕ),
        (∀ i : activeSet b₂, g ⟨i.1, h.symm ▸ i.2⟩ = k' i) → g ≍ k' := by
      rintro b₁ _ rfl g k' heq
      exact heq_of_eq (funext heq)
    refine htr _ _ hb _ k fun i => ?_
    have hv : i.1 ∈ activeSet b := i.2
    have hTv : T i.1 ≤ (b i.1).val := (Finset.mem_filter.mp hv).2
    have hlt : (b i.1).val - T i.1 < purePrice W t i.1 := by have := (b i.1).isLt; omega
    dsimp only [reduceQuot, rebuild]
    rw [dite_eq_left hv]
    have hsub : (b i.1).val + k i * purePrice W t i.1 - T i.1 =
        ((b i.1).val - T i.1) + k i * purePrice W t i.1 := by omega
    rw [hsub, Nat.add_mul_div_right _ _ (purePrice_pos W t i.1), Nat.div_eq_of_lt hlt,
      Nat.zero_add]

theorem mass_rebuild {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (b : Box W t T) (k : activeSet b → ℕ) :
    mass (rebuild b k) = mass b.toConfig + ∑ i : activeSet b, k i * purePrice W t i.1 := by
  unfold mass rebuild Box.toConfig
  rw [Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ activeSet b)]
  have hz : ∑ v ∈ Finset.univ.filter (fun v => v ∉ activeSet b),
      (if hv : v ∈ activeSet b then k ⟨v, hv⟩ * purePrice W t v else 0) = 0 :=
    Finset.sum_eq_zero fun v hv => dite_eq_right (Finset.mem_filter.mp hv).2
  rw [hz, Nat.add_zero]
  refine Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun i _ => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
    (fun v hv => dite_eq_left (Finset.mem_filter.mp hv).2)

/-- Exact harvest identity on any decomposed configuration `C = b + ∑_{i∈S(b)} k_i q_i e_i`. -/
theorem harvest_rebuild {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (hT : ValidCutoffs W t T) (b : Box W t T) (k : activeSet b → ℕ) :
    harvest W t (rebuild b k) = harvest W t b.toConfig + ∑ i : activeSet b, k i := by
  let kExt : V → ℕ := fun v => if hv : v ∈ activeSet b then k ⟨v, hv⟩ else 0
  have h1 : rebuild b k = fun v => b.toConfig v + kExt v * purePrice W t v := by
    funext v
    by_cases hv : v ∈ activeSet b
    · dsimp only [rebuild, Box.toConfig, kExt]; rw [dite_eq_left hv, dite_eq_left hv]
    · dsimp only [rebuild, Box.toConfig, kExt]; rw [dite_eq_right hv, dite_eq_right hv, Nat.zero_mul]
  have hsup : ∀ v : V, 0 < kExt v → T v ≤ b.toConfig v := by
    intro v hv
    by_cases hmem : v ∈ activeSet b
    · exact (Finset.mem_filter.mp hmem).2
    · dsimp only [kExt] at hv; rw [dite_eq_right hmem] at hv; omega
  rw [h1, validCutoffs_add_sum W t hT b.toConfig kExt hsup]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ activeSet b) kExt]
  have hzero : ∑ v ∈ Finset.univ.filter (fun v => v ∉ activeSet b), kExt v = 0 :=
    Finset.sum_eq_zero fun v hv => dite_eq_right (Finset.mem_filter.mp hv).2
  rw [hzero, Nat.add_zero]
  refine Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun i _ => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
    (fun v hv => dite_eq_left (Finset.mem_filter.mp hv).2)

/-- Unit-increment harvest identity: holds even when `b + e_j` leaves `Box W t T`. -/
theorem harvest_rebuild_add_unit {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (hT : ValidCutoffs W t T) (b : Box W t T) (k : activeSet b → ℕ) (j : V) :
    harvest W t (configAdd (rebuild b k) (unitConfig j)) =
      harvest W t (configAdd b.toConfig (unitConfig j)) + ∑ i : activeSet b, k i := by
  let kExt : V → ℕ := fun v => if hv : v ∈ activeSet b then k ⟨v, hv⟩ else 0
  have h1 : configAdd (rebuild b k) (unitConfig j) =
      fun v => configAdd b.toConfig (unitConfig j) v + kExt v * purePrice W t v := by
    funext v
    by_cases hv : v ∈ activeSet b
    · dsimp only [rebuild, Box.toConfig, kExt, configAdd]
      rw [dite_eq_left hv, dite_eq_left hv]; omega
    · dsimp only [rebuild, Box.toConfig, kExt, configAdd]
      rw [dite_eq_right hv, dite_eq_right hv, Nat.zero_mul]; omega
  have hsup : ∀ v : V, 0 < kExt v → T v ≤ configAdd b.toConfig (unitConfig j) v := by
    intro v hv
    by_cases hmem : v ∈ activeSet b
    · exact Nat.le_trans (Finset.mem_filter.mp hmem).2 (Nat.le_add_right _ _)
    · dsimp only [kExt] at hv; rw [dite_eq_right hmem] at hv; omega
  rw [h1, validCutoffs_add_sum W t hT _ kExt hsup]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ activeSet b) kExt]
  have hzero : ∑ v ∈ Finset.univ.filter (fun v => v ∉ activeSet b), kExt v = 0 :=
    Finset.sum_eq_zero fun v hv => dite_eq_right (Finset.mem_filter.mp hv).2
  rw [hzero, Nat.add_zero]
  refine Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun i _ => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
    (fun v hv => dite_eq_left (Finset.mem_filter.mp hv).2)

/-- Losing and componentwise maximal losing predicates. -/
def IsLoser (W : WeightedGraph V) (t : V) (N : ℕ) (C : Config V) : Prop :=
  harvest W t C < N

def IsMaximalLoser (W : WeightedGraph V) (t : V) (N : ℕ) (C : Config V) : Prop :=
  harvest W t C < N ∧ ∀ j : V, N ≤ harvest W t (configAdd C (unitConfig j))

theorem isMaximalLoser_iff_eq_and_critical (W : WeightedGraph V) (t : V) {N : ℕ}
    (hN : 1 ≤ N) (C : Config V) :
    IsMaximalLoser W t N C ↔ harvest W t C = N - 1 ∧ IsCritical W t C := by
  constructor
  · rintro ⟨hlt, hinc⟩
    have ht := hinc t
    rw [harvest_add_target] at ht
    have heq : harvest W t C = N - 1 := by omega
    refine ⟨heq, fun j => ?_⟩
    have h1 := hinc j
    have h2 := harvest_add_unit_le W t C j
    omega
  · rintro ⟨heq, hcrit⟩
    refine ⟨by omega, fun j => ?_⟩
    rw [hcrit j]; omega

theorem isMaximalLoser_rebuild_iff {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (hT : ValidCutoffs W t T) {N : ℕ} (hN : 1 ≤ N) (b : Box W t T) (k : activeSet b → ℕ) :
    IsMaximalLoser W t N (rebuild b k) ↔
      harvest W t b.toConfig < N ∧
      IsCritical W t b.toConfig ∧
      ∑ i : activeSet b, k i = N - 1 - harvest W t b.toConfig := by
  rw [isMaximalLoser_iff_eq_and_critical W t hN]
  have hrb := harvest_rebuild hT b k
  constructor
  · rintro ⟨heq, hcrit⟩
    refine ⟨by omega, fun j => ?_, by omega⟩
    have hj := hcrit j
    rw [harvest_rebuild_add_unit hT b k j, hrb] at hj
    omega
  · rintro ⟨hlt, hcrit, hsum⟩
    refine ⟨by omega, fun j => ?_⟩
    rw [harvest_rebuild_add_unit hT b k j, hrb, hcrit j]; omega

/-! ### Exact counting formulas for `L_N` and `A_N` -/

/-- Exact count `L_N` of all `N`-losers (finite via `C v < N q_v`). -/
noncomputable def totalLosers (W : WeightedGraph V) (t : V) (N : ℕ) : ℕ :=
  Nat.card {C : ∀ v : V, Fin (N * purePrice W t v) //
    harvest W t (fun v => (C v).val) < N}

/-- Exact count `A_N` of all componentwise maximal `N`-losers. -/
noncomputable def maximalLosers (W : WeightedGraph V) (t : V) (N : ℕ) : ℕ :=
  Nat.card {C : ∀ v : V, Fin (N * purePrice W t v) //
    IsMaximalLoser W t N (fun v => (C v).val)}

private theorem sigma_subtype_roundtrip {α : Type*} {β : α → Type*}
    {P : ∀ a : α, β a → Prop} {x y : Σ a, β a} (h : x = y) (hx : P x.1 x.2) (hy : P y.1 y.2) :
    (⟨x.1, ⟨x.2, hx⟩⟩ : Σ a, {b : β a // P a b}) = ⟨y.1, ⟨y.2, hy⟩⟩ := by
  subst h; rfl

/-- Helper equivalence for fibers of `configDecompEquiv`. -/
noncomputable def loserDecompEquiv {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (hT : ValidCutoffs W t T) (N : ℕ) :
    {C : ∀ v : V, Fin (N * purePrice W t v) // harvest W t (fun v => (C v).val) < N} ≃
    Σ b : Box W t T, {k : activeSet b → ℕ //
      harvest W t b.toConfig < N ∧
      ∑ i : activeSet b, k i ≤ N - 1 - harvest W t b.toConfig} where
  toFun := fun ⟨C, hC⟩ =>
    let p := configDecompEquiv W t T (fun v => (C v).val)
    have hharv : harvest W t (rebuild p.1 p.2) < N := by
      have heq : rebuild p.1 p.2 = fun v => (C v).val := (configDecompEquiv W t T).left_inv _
      rwa [heq]
    have hhr := harvest_rebuild hT p.1 p.2
    ⟨p.1, ⟨p.2, by omega, by omega⟩⟩
  invFun := fun ⟨b, ⟨k, hlt, hsum⟩⟩ =>
    have hharv : harvest W t (rebuild b k) < N := by rw [harvest_rebuild hT]; omega
    ⟨fun v => ⟨rebuild b k v, coord_lt_of_loser W t hharv v⟩, hharv⟩
  left_inv := fun ⟨C, _⟩ => by
    apply Subtype.ext; funext v; apply Fin.ext
    exact congrFun ((configDecompEquiv W t T).left_inv (fun v => (C v).val)) v
  right_inv := fun ⟨b, ⟨k, hlt, hsum⟩⟩ => by
    dsimp only
    exact sigma_subtype_roundtrip
      (P := fun b k => harvest W t b.toConfig < N ∧
        ∑ i : activeSet b, k i ≤ N - 1 - harvest W t b.toConfig)
      ((configDecompEquiv W t T).right_inv ⟨b, k⟩) _ ⟨hlt, hsum⟩

/-- Helper equivalence for maximal-loser fibers of `configDecompEquiv`. -/
noncomputable def maxLoserDecompEquiv {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (hT : ValidCutoffs W t T) {N : ℕ} (hN : 1 ≤ N) :
    {C : ∀ v : V, Fin (N * purePrice W t v) // IsMaximalLoser W t N (fun v => (C v).val)} ≃
    Σ b : Box W t T, {k : activeSet b → ℕ //
      IsCritical W t b.toConfig ∧ harvest W t b.toConfig < N ∧
      ∑ i : activeSet b, k i = N - 1 - harvest W t b.toConfig} where
  toFun := fun ⟨C, hC⟩ =>
    let p := configDecompEquiv W t T (fun v => (C v).val)
    have hm : IsMaximalLoser W t N (rebuild p.1 p.2) := by
      have heq : rebuild p.1 p.2 = fun v => (C v).val := (configDecompEquiv W t T).left_inv _
      rwa [heq]
    have ⟨hlt, hcrit, hsum⟩ := (isMaximalLoser_rebuild_iff hT hN p.1 p.2).mp hm
    ⟨p.1, ⟨p.2, hcrit, hlt, hsum⟩⟩
  invFun := fun ⟨b, ⟨k, hcrit, hlt, hsum⟩⟩ =>
    have hm : IsMaximalLoser W t N (rebuild b k) :=
      (isMaximalLoser_rebuild_iff hT hN b k).mpr ⟨hlt, hcrit, hsum⟩
    ⟨fun v => ⟨rebuild b k v, coord_lt_of_loser W t hm.1 v⟩, hm⟩
  left_inv := fun ⟨C, _⟩ => by
    apply Subtype.ext; funext v; apply Fin.ext
    exact congrFun ((configDecompEquiv W t T).left_inv (fun v => (C v).val)) v
  right_inv := fun ⟨b, ⟨k, hcrit, hlt, hsum⟩⟩ => by
    dsimp only
    exact sigma_subtype_roundtrip
      (P := fun b k => IsCritical W t b.toConfig ∧ harvest W t b.toConfig < N ∧
        ∑ i : activeSet b, k i = N - 1 - harvest W t b.toConfig)
      ((configDecompEquiv W t T).right_inv ⟨b, k⟩) _ ⟨hcrit, hlt, hsum⟩

/-- Theorem 6 (counting `L_N`): stars-and-bars sum over the base box. -/
theorem totalLosers_eq {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (hT : ValidCutoffs W t T) {N : ℕ} (hN : 1 ≤ N) :
    totalLosers W t N =
      ∑ b : Box W t T,
        if harvest W t b.toConfig < N then
          Nat.choose (N - 1 - harvest W t b.toConfig + (activeSet b).card) (activeSet b).card
        else 0 := by
  unfold totalLosers
  rw [Nat.card_congr (loserDecompEquiv hT N)]
  haveI : ∀ b : Box W t T, Finite {k : activeSet b → ℕ //
      harvest W t b.toConfig < N ∧ ∑ i : activeSet b, k i ≤ N - 1 - harvest W t b.toConfig} := by
    intro b
    refine Finite.of_injective (fun x => leCompNatEquiv (activeSet b)
      (N - 1 - harvest W t b.toConfig) ⟨x.1, x.2.2⟩) ?_
    rintro ⟨k₁, _⟩ ⟨k₂, _⟩ h
    apply Subtype.ext; funext i
    exact congrArg (fun p : LeComp (activeSet b) _ => (p.1 i).val) h
  rw [Nat.card_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hlt : harvest W t b.toConfig < N
  · rw [ite_eq_left hlt]
    let ef : {k : activeSet b → ℕ // harvest W t b.toConfig < N ∧
        ∑ i : activeSet b, k i ≤ N - 1 - harvest W t b.toConfig} ≃
        {k : activeSet b → ℕ // ∑ i : activeSet b, k i ≤ N - 1 - harvest W t b.toConfig} :=
      { toFun := fun ⟨k, _, h⟩ => ⟨k, h⟩
        invFun := fun ⟨k, h⟩ => ⟨k, hlt, h⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr ef, card_nat_leComp]
  · rw [ite_eq_right hlt]
    exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨_, h, _⟩ => hlt h⟩)

/-- Theorem 6 (counting `A_N`): stars-and-bars sum over critical bases. -/
theorem maximalLosers_eq {W : WeightedGraph V} {t : V} {T : V → ℕ}
    (hT : ValidCutoffs W t T) {N : ℕ} (hN : 1 ≤ N) :
    maximalLosers W t N =
      ∑ b : Box W t T,
        if IsCritical W t b.toConfig ∧ harvest W t b.toConfig < N then
          Nat.choose (N - 1 - harvest W t b.toConfig + (activeSet b).card - 1)
            ((activeSet b).card - 1)
        else 0 := by
  unfold maximalLosers
  rw [Nat.card_congr (maxLoserDecompEquiv hT hN)]
  haveI : ∀ b : Box W t T, Finite {k : activeSet b → ℕ //
      IsCritical W t b.toConfig ∧ harvest W t b.toConfig < N ∧
      ∑ i : activeSet b, k i = N - 1 - harvest W t b.toConfig} := by
    intro b
    refine Finite.of_injective (fun x => exactCompNatEquiv (activeSet b)
      (N - 1 - harvest W t b.toConfig) ⟨x.1, x.2.2.2⟩) ?_
    rintro ⟨k₁, _⟩ ⟨k₂, _⟩ h
    apply Subtype.ext; funext i
    exact congrArg (fun p : ExactComp (activeSet b) _ => (p.1 i).val) h
  rw [Nat.card_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hcond : IsCritical W t b.toConfig ∧ harvest W t b.toConfig < N
  · rw [ite_eq_left hcond]
    let ef : {k : activeSet b → ℕ // IsCritical W t b.toConfig ∧ harvest W t b.toConfig < N ∧
        ∑ i : activeSet b, k i = N - 1 - harvest W t b.toConfig} ≃
        {k : activeSet b → ℕ // ∑ i : activeSet b, k i = N - 1 - harvest W t b.toConfig} :=
      { toFun := fun ⟨k, _, _, h⟩ => ⟨k, h⟩
        invFun := fun ⟨k, h⟩ => ⟨k, hcond.1, hcond.2, h⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr ef, card_nat_exactComp (activeSet b) (activeSet_nonempty hT b)]
  · rw [ite_eq_right hcond]
    exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨_, hc, hl, _⟩ => hcond ⟨hc, hl⟩⟩)

end PaperX3
