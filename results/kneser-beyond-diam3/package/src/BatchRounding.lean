import PebblingBasic

open scoped BigOperators Classical

namespace PaperJ2.Batching

private theorem mul_sum_nat {α : Type*} (s : Finset α) (c : ℕ) (f : α → ℕ) :
    ∑ x ∈ s, c * f x = c * ∑ x ∈ s, f x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_insert ha, ih, Nat.mul_add]

section Rounding

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {A B C D E : Board V}
variable {W : V → V → Prop} {x y z : V} {m : ℕ}

/-- `Assign W B D` witnesses sending one pebble along `W` for each request in `B`,
producing the arrival board `D`. -/
inductive Assign (W : V → V → Prop) : Board V → Board V → Prop where
  | nil : Assign W (fun _ => 0) (fun _ => 0)
  | push {B D : Board V} {x y : V} : W x y → Assign W B D →
      Assign W (addBoard B (single x 1)) (addBoard D (single y 1))

def possible (W : V → V → Prop) (B : Board V) (z : V) : Prop :=
  ∃ x : V, 0 < B x ∧ W x z

noncomputable def size (p : V → Prop) : ℕ :=
  (Finset.univ.filter p).card

noncomputable def budget (W : V → V → Prop) (B C : Board V) : ℕ :=
  size (fun z => possible W B z ∧ C z % 2 = 0)

def enough (W : V → V → Prop) (B : Board V) (m : ℕ) : Prop :=
  ∀ x : V, 0 < B x → m ≤ size (W x)

noncomputable def plus (B : Board V) (x : V) : Board V :=
  addBoard B (single x 1)

theorem rem (t : 0 < B x) : ∃ D : Board V, B = plus D x := by
  refine ⟨fun v => B v - single x 1 v, ?_⟩
  funext v
  by_cases h : v = x
  · subst h; simp [plus, addBoard, single]; omega
  · simp [plus, addBoard, single, h]

theorem plus_mass (B : Board V) (x : V) : mass (plus B x) = mass B + 1 := by
  rw [plus, mass_add, mass_single]

theorem plus_le (B : Board V) (x : V) : leBoard B (plus B x) :=
  fun _ => Nat.le_add_right _ _

theorem plus_pos (B : Board V) (x : V) : 0 < plus B x x := by
  simp [plus, addBoard, single]

theorem zeroBoard (h : ¬ ∃ x : V, 0 < B x) : B = (fun _ => 0) := by
  funext x; exact Nat.eq_zero_of_not_pos (fun e => h ⟨x, e⟩)

theorem possible_up (l : leBoard A B) (p : possible W A z) : possible W B z := by
  obtain ⟨i, hi, hw⟩ := p
  exact ⟨i, Nat.lt_of_lt_of_le hi (l i), hw⟩

theorem Assign.used (a : Assign W B D) (t : 0 < D z) : possible W B z := by
  induction a with
  | nil => exact absurd t (Nat.lt_irrefl 0)
  | @push B D x y hw _ ih =>
    by_cases h : z = y
    · subst h; exact ⟨x, plus_pos B x, hw⟩
    · exact possible_up (plus_le B x) (ih (by simpa [addBoard, single, h] using t))

theorem Assign.legal (a : Assign W B D) (edge : ∀ x y, W x y → G.Adj x y) :
    Reach G (addBoard B B) D := by
  induction a with
  | nil => exact reach_refl _
  | @push B D x y hw _ ih =>
    have heq : addBoard (addBoard B (single x 1)) (addBoard B (single x 1)) =
        addBoard (addBoard B B) (single x 2) := by
      funext i
      by_cases h : i = x
      · subst h; simp [addBoard, single]; omega
      · simp [addBoard, single, h]
    rw [heq]
    exact reach_add ih (reach_edge_push (edge x y hw))

theorem baseCost (l : leBoard A B) (C : Board V) (W : V → V → Prop) :
    budget W A C ≤ budget W B C := by
  apply Finset.card_le_card
  intro z hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  exact ⟨possible_up l hz.1, hz.2⟩

theorem uniqueCost (alone : ∀ y, W x y → ¬ possible W A y)
    (even : ∀ y, W x y → C y % 2 = 0) :
    budget W A C + size (W x) ≤ budget W (plus A x) C := by
  unfold budget size
  have h1 : (Finset.univ.filter (fun z => possible W A z ∧ C z % 2 = 0)).card +
      (Finset.univ.filter (W x)).card =
      (Finset.univ.filter (fun z => possible W A z ∧ C z % 2 = 0) ∪
        Finset.univ.filter (W x)).card := by
    apply (Finset.card_union_of_disjoint ?_).symm
    rw [Finset.disjoint_left]
    intro z ha hb
    exact alone z (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2.1
  have h2 : (Finset.univ.filter (fun z => possible W A z ∧ C z % 2 = 0) ∪
      Finset.univ.filter (W x)).card ≤
      (Finset.univ.filter (fun z => possible W (plus A x) z ∧ C z % 2 = 0)).card := by
    apply Finset.card_le_card
    intro z hz
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rcases hz with ⟨hp, he⟩ | hw
    · exact ⟨possible_up (plus_le A x) hp, he⟩
    · exact ⟨⟨x, plus_pos A x, hw⟩, even z hw⟩
  have hle := le_trans (le_of_eq h1) h2
  convert hle

theorem gain (C D : Board V) (z : V) :
    pairSum (addBoard C (plus D z)) = pairSum (addBoard C D) + (C z + D z) % 2 := by
  have hpt : ∀ i : V,
      addBoard C (plus D z) i / 2 =
        addBoard (fun j => addBoard C D j / 2) (single z ((C z + D z) % 2)) i := by
    intro i
    by_cases h : i = z
    · subst h; simp [plus, addBoard, single]; omega
    · simp [plus, addBoard, single, h]
  unfold pairSum
  simp_rw [hpt]
  change mass (addBoard (fun j => addBoard C D j / 2) (single z ((C z + D z) % 2))) = _
  rw [mass_add, mass_single]
  rfl

theorem gainTwo (C D : Board V) (z : V) :
    pairSum (addBoard C (plus (plus D z) z)) = pairSum (addBoard C D) + 1 := by
  rw [gain, gain]
  simp only [plus, addBoard, single, ↓reduceIte]
  omega

theorem choices (q : enough W B m) (l : leBoard A B) : enough W A m :=
  fun x hx => q x (Nat.lt_of_lt_of_le hx (l x))

theorem exists_slot (hm : 0 < m) (hsz : m ≤ size (W x)) : ∃ z : V, W x z := by
  have hne : (Finset.univ.filter (W x)).Nonempty :=
    Finset.card_pos.mp (Nat.lt_of_lt_of_le hm hsz)
  obtain ⟨z, hz⟩ := hne
  exact ⟨z, (Finset.mem_filter.mp hz).2⟩

theorem rounding (C : Board V) (hm : 0 < m) (q : enough W B m) :
    ∃ D : Board V, Assign W B D ∧
      m * (mass B + 2 * pairSum C) ≤ 2 * m * pairSum (addBoard C D) + budget W B C := by
  induction hn : mass B using Nat.strongRecOn generalizing B with
  | ind n ih =>
    by_cases pos : ∃ x : V, 0 < B x
    · obtain ⟨x, hx⟩ := pos
      obtain ⟨A, rfl⟩ := rem hx
      have hle := plus_le A x
      have hsmall := choices q hle
      have hu := plus_mass A x
      by_cases collide : ∃ z : V, W x z ∧ possible W A z
      · obtain ⟨z, hxz, y, hy, hyz⟩ := collide
        obtain ⟨E, rfl⟩ := rem hy
        have hs := plus_mass E y
        obtain ⟨F, hf, hv⟩ := ih _ (show mass E < n by omega) (choices hsmall (plus_le E y)) rfl
        have hcost := baseCost (fun i => Nat.le_trans (plus_le E y i) (hle i)) C W
        refine ⟨plus (plus F z) z, .push hxz (.push hyz hf), ?_⟩
        rw [gainTwo, ← hn, hu, hs]
        simp only [Nat.mul_add, Nat.mul_one] at hv ⊢
        omega
      · have alone : ∀ z, W x z → ¬ possible W A z := fun z hw hp => collide ⟨z, hw, hp⟩
        obtain ⟨F, hf, hv⟩ := ih _ (show mass A < n by omega) hsmall rfl
        by_cases hodd : ∃ z : V, W x z ∧ C z % 2 = 1
        · obtain ⟨z, hxz, hcz⟩ := hodd
          have hfz : F z = 0 := Nat.eq_zero_of_not_pos (fun hp => alone z hxz (hf.used hp))
          have hcost := baseCost hle C W
          refine ⟨plus F z, .push hxz hf, ?_⟩
          rw [gain, ← hn, hu, hfz]
          simp only [Nat.add_zero, hcz]
          simp only [Nat.mul_add, Nat.mul_one] at hv ⊢
          omega
        · have heven : ∀ z, W x z → C z % 2 = 0 := by
            intro z hw
            have hne1 : C z % 2 ≠ 1 := fun h1 => hodd ⟨z, hw, h1⟩
            omega
          have ha := q x hx
          have hcost := uniqueCost alone heven
          obtain ⟨z, hxz⟩ := exists_slot hm ha
          refine ⟨plus F z, .push hxz hf, ?_⟩
          rw [gain, ← hn, hu]
          simp only [Nat.mul_add, Nat.mul_one] at hv ⊢
          omega
    · have h0 := zeroBoard pos
      subst h0
      refine ⟨fun _ => 0, .nil, ?_⟩
      have heq : addBoard C (fun _ => 0) = C := by funext i; simp [addBoard]
      rw [heq, ← hn, mass_zero, Nat.zero_add, ← Nat.mul_assoc, Nat.mul_comm m 2]
      omega

/-- One-layer legal rounding inequality over any `SimpleGraph`. -/
theorem legal_rounding (C : Board V) (hm : 0 < m) (q : enough W B m)
    (edge : ∀ x y, W x y → G.Adj x y) :
    ∃ D : Board V, Reach G (addBoard C (addBoard B B)) (addBoard C D) ∧
      (∀ z, 0 < D z → possible W B z) ∧
      m * (mass B + 2 * pairSum C) ≤ 2 * m * pairSum (addBoard C D) + budget W B C := by
  obtain ⟨D, hassign, hineq⟩ := rounding C hm q
  exact ⟨D, reach_add_left C (hassign.legal edge), fun _ => hassign.used, hineq⟩

end Rounding

section Telescoping

variable {J : Type*} {d : ℕ}

/-- Sum over a contiguous range `[i, i + n)`. -/
def span (a : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => a i + span a (i + 1) n

theorem aggregate (links : Finset J) (p t u e : J → ℕ) (a z m : ℕ)
    (hm : 0 < m)
    (localBound : ∀ l ∈ links, m * (u l + 2 * p l) ≤ 2 * m * t l + e l)
    (count : a ≤ ∑ l ∈ links, p l)
    (cost : ∑ l ∈ links, e l ≤ m * (2 * d * z)) :
    2 * a + ∑ l ∈ links, u l ≤ 2 * (∑ l ∈ links, t l) + 2 * d * z := by
  have hsum : ∑ l ∈ links, m * (u l + 2 * p l) ≤ ∑ l ∈ links, (2 * m * t l + e l) :=
    Finset.sum_le_sum localBound
  rw [mul_sum_nat, Finset.sum_add_distrib, mul_sum_nat, Finset.sum_add_distrib, mul_sum_nat] at hsum
  have hcmp : m * ((∑ l ∈ links, u l) + 2 * (∑ l ∈ links, p l)) ≤
      m * (2 * (∑ l ∈ links, t l) + 2 * d * z) := by
    rw [Nat.mul_add m (2 * _), ← Nat.mul_assoc m 2, Nat.mul_comm m 2]
    omega
  have hdiv := Nat.le_of_mul_le_mul_left hcmp hm
  omega

theorem unfold_levels (a z t : ℕ → ℕ) (i n : ℕ)
    (step : ∀ j, i ≤ j → j < i + n →
      2 * ((4 * d * 2 ^ j) * a j) + t (j + 1) ≤ 2 * t j + 2 * d * z j) :
    (4 * d * 2 ^ i) * span a i n ≤ t i + d * span z i n := by
  induction n generalizing i with
  | zero => simp [span]
  | succ n ih =>
    have hnext := ih (i + 1) (fun j h1 h2 => step j (by omega) (by omega))
    have hcur := step i (by omega) (by omega)
    rw [Nat.pow_succ, ← Nat.mul_assoc (4 * d), Nat.mul_comm _ 2, Nat.mul_assoc 2] at hnext
    rw [span, span, Nat.mul_add, Nat.mul_add d]
    rw [Nat.mul_assoc 2 d] at hcur
    omega

theorem level_bound (links : Finset J) (p t e : ℕ → J → ℕ)
    (a z choices : ℕ → ℕ) (n : ℕ)
    (pos : ∀ i, i < n → 0 < choices i)
    (route : ∀ i, i < n → ∀ l ∈ links,
      choices i * (t (i + 1) l + 2 * p i l) ≤ 2 * choices i * t i l + e i l)
    (copies : ∀ i, i < n → (4 * d * 2 ^ i) * a i ≤ ∑ l ∈ links, p i l)
    (loss : ∀ i, i < n → ∑ l ∈ links, e i l ≤ choices i * (2 * d * z i)) :
    4 * d * span a 0 n ≤ (∑ l ∈ links, t 0 l) + d * span z 0 n := by
  have h := unfold_levels (d := d) a z (fun i => ∑ l ∈ links, t i l) 0 n (by
    intro i _ hi
    exact aggregate links (p i) (t i) (t (i + 1)) (e i) _ _ _ (pos i (by omega))
      (route i (by omega)) (copies i (by omega)) (loss i (by omega)))
  simpa using h

theorem order_control {B Q F E P T : ℕ} (hd : 0 < d)
    (sweeps : 4 * d * P ≤ T + d * E)
    (groups : 2 * d * B + T ≤ 2 * d * Q + d * E) :
    B + 2 * P + F ≤ Q + F + E := by
  have hw : 2 * d * (B + 2 * P) ≤ 2 * d * (Q + E) := by
    rw [Nat.mul_add, Nat.mul_add (2 * d) Q, ← Nat.mul_assoc (2 * d) 2,
      Nat.mul_comm (2 * d) 2, ← Nat.mul_assoc 2 2 d, Nat.mul_assoc 2 d E]
    change 2 * d * B + 4 * d * P ≤ 2 * d * Q + 2 * (d * E)
    omega
  have := Nat.le_of_mul_le_mul_left hw (by omega : 0 < 2 * d)
  omega

/-- Weighted version of `order_control` for a 2:1 integer blend of two legal sweeps. -/
theorem order_control_weighted {B Q F E P T₁ T₂ : ℕ} (hd : 0 < d)
    (sweeps : 6 * (4 * d * P) ≤ 2 * (2 * T₁) + 2 * T₂ + 6 * d * E)
    (groups₁ : 2 * d * B + T₁ ≤ 2 * d * Q + d * E)
    (groups₂ : 2 * d * B + T₂ ≤ 2 * d * Q + d * E) :
    B + 2 * P + F ≤ Q + F + E := by
  have hw : 6 * d * (B + 2 * P) ≤ 6 * d * (Q + E) := by
    have hg1 : 4 * (2 * d * B + T₁) ≤ 4 * (2 * d * Q + d * E) := Nat.mul_le_mul_left 4 groups₁
    have hg2 : 2 * (2 * d * B + T₂) ≤ 2 * (2 * d * Q + d * E) := Nat.mul_le_mul_left 2 groups₂
    linarith
  have := Nat.le_of_mul_le_mul_left hw (by omega : 0 < 6 * d)
  omega

end Telescoping

end PaperJ2.Batching
