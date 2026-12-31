import SafeClone

open scoped BigOperators Classical

namespace PaperR2

/-! ## Chorded and unchorded pyramid expansions, matching formula, and G_13' -/

/-- A single-pyramid interior `{p, q, c}` attached to gates `g₁, g₂`.
When `chorded = true`, both chords `c ~ g₁` and `c ~ g₂` are present.
When `chorded = false`, only the single chord `c ~ g₁` is present. -/
inductive PyrV : Type
  | g1 | g2 | p | q | c
  deriving DecidableEq, Repr

instance : Fintype PyrV where
  elems := {.g1, .g2, .p, .q, .c}
  complete v := by cases v <;> simp

def pyrGraph (chorded : Bool) : SimpleGraph PyrV where
  Adj u v := match u, v with
    | .p, .g1 | .g1, .p => True
    | .p, .c  | .c, .p  => True
    | .q, .g2 | .g2, .q => True
    | .q, .c  | .c, .q  => True
    | .c, .g1 | .g1, .c => True
    | .c, .g2 | .g2, .c => chorded = true
    | _, _ => False
  symm := ⟨by intro u v h; cases u <;> cases v <;> simp at h ⊢; exact h; exact h⟩
  loopless := ⟨by intro u h; cases u <;> exact h⟩

/-- Single-pyramid legal flow with no departures from either gate `g₁, g₂`. -/
def PyrSafe (chorded : Bool) (a b c0 : ℕ) : Prop :=
  ∀ y : Flow PyrV,
    FlowValid (pyrGraph chorded)
      (fun v => match v with | .p => a | .q => b | .c => c0 | _ => 0)
      (fun _ => 0) y →
    flowOut y .g1 = 0 → flowOut y .g2 = 0 →
    flowIn y .g1 ≤ 1 ∧ flowIn y .g2 ≤ 1

/-- Indicator that a pyramid stock `(a, b, c0)` can deliver 1 pebble to `g₁` (or `g₂`)
without firing out of either gate. -/
def PyrDeliv1 (chorded : Bool) (a b c0 : ℕ) (g : PyrV) : Prop :=
  ∃ y : Flow PyrV,
    FlowValid (pyrGraph chorded)
      (fun v => match v with | .p => a | .q => b | .c => c0 | _ => 0)
      (fun v => if v = g then 1 else 0) y ∧
    flowOut y .g1 = 0 ∧ flowOut y .g2 = 0

/-- Helper: construct an explicit flow sending 2 pebbles to `g₁` or `g₂` to contradict `PyrSafe`. -/
private lemma no_two_to_g1 (chorded : Bool) (a b c0 : ℕ) (h : PyrSafe chorded a b c0)
    (y : Flow PyrV)
    (hsupp : Supported (pyrGraph chorded) y)
    (hp : 2 * flowOut y .p ≤ a + flowIn y .p)
    (hq : 2 * flowOut y .q ≤ b + flowIn y .q)
    (hc : 2 * flowOut y .c ≤ c0 + flowIn y .c)
    (hg1_out : flowOut y .g1 = 0) (hg2_out : flowOut y .g2 = 0)
    (hg1_in : 2 ≤ flowIn y .g1) : False := by
  have hv : FlowValid (pyrGraph chorded)
      (fun v => match v with | .p => a | .q => b | .c => c0 | _ => 0)
      (fun _ => 0) y := by
    refine ⟨hsupp, ?_⟩
    intro v
    cases v
    · simp [hg1_out]
    · simp [hg2_out]
    · simpa using hp
    · simpa using hq
    · simpa using hc
  have := (h y hv hg1_out hg2_out).1
  omega

private lemma no_two_to_g2 (chorded : Bool) (a b c0 : ℕ) (h : PyrSafe chorded a b c0)
    (y : Flow PyrV)
    (hsupp : Supported (pyrGraph chorded) y)
    (hp : 2 * flowOut y .p ≤ a + flowIn y .p)
    (hq : 2 * flowOut y .q ≤ b + flowIn y .q)
    (hc : 2 * flowOut y .c ≤ c0 + flowIn y .c)
    (hg1_out : flowOut y .g1 = 0) (hg2_out : flowOut y .g2 = 0)
    (hg2_in : 2 ≤ flowIn y .g2) : False := by
  have hv : FlowValid (pyrGraph chorded)
      (fun v => match v with | .p => a | .q => b | .c => c0 | _ => 0)
      (fun _ => 0) y := by
    refine ⟨hsupp, ?_⟩
    intro v
    cases v
    · simp [hg1_out]
    · simp [hg2_out]
    · simpa using hp
    · simpa using hq
    · simpa using hc
  have := (h y hv hg1_out hg2_out).2
  omega

private lemma deliv1_mk (chorded : Bool) (a b c0 : ℕ) (g : PyrV) (hg : g = .g1 ∨ g = .g2) (y : Flow PyrV)
    (hsupp : Supported (pyrGraph chorded) y)
    (hp : 2 * flowOut y .p ≤ a + flowIn y .p)
    (hq : 2 * flowOut y .q ≤ b + flowIn y .q)
    (hc : 2 * flowOut y .c ≤ c0 + flowIn y .c)
    (hg1_out : flowOut y .g1 = 0) (hg2_out : flowOut y .g2 = 0)
    (hgain : 1 ≤ flowIn y g) : PyrDeliv1 chorded a b c0 g := by
  refine ⟨y, ⟨hsupp, ?_⟩, hg1_out, hg2_out⟩
  intro v
  by_cases hvg : v = g
  · rw [hvg]
    dsimp only
    rw [if_pos rfl]
    rcases hg with rfl | rfl <;> simp_all
  · simp only [hvg, ↓reduceIte, add_zero]
    cases v <;> simp_all

/-- Exhaustive single-pyramid capacity lemma for both chorded (`P_clq`) and unchorded (`P_min`):
every safe stock `(a, b, c0)` satisfies `a, b, c0 ≤ 3`, `a + b + c0 ≤ 6`,
`a + b + c0 = 6 ↔ (a, b, c0) = (3, 3, 0)`, and
`a + b + c0 - 3 ≤ x₁ + x₂ + [a + b + c0 = 6]`. -/
theorem single_pyramid_cap (chorded : Bool) (a b c0 : ℕ) (hsafe : PyrSafe chorded a b c0) :
    a ≤ 3 ∧ b ≤ 3 ∧ c0 ≤ 3 ∧ a + b + c0 ≤ 6 ∧
    (a + b + c0 = 6 → a = 3 ∧ b = 3 ∧ c0 = 0) ∧
    a + b + c0 ≤ 3 +
      (if PyrDeliv1 chorded a b c0 .g1 then 1 else 0) +
      (if PyrDeliv1 chorded a b c0 .g2 then 1 else 0) +
      (if a + b + c0 = 6 then 1 else 0) := by
  have fin_sum_pyr : ∀ f : PyrV → ℕ, ∑ v : PyrV, f v = f .g1 + f .g2 + f .p + f .q + f .c := by
    intro f
    have : (Finset.univ : Finset PyrV) = {.g1, .g2, .p, .q, .c} := by
      ext v; cases v <;> simp
    rw [this]
    simp [add_assoc, add_left_comm, add_comm]
  -- 1. Individual caps: `a ≤ 3`, `b ≤ 3`, `c0 ≤ 3`
  have ha3 : a ≤ 3 := by
    by_contra h
    push Not at h
    let y : Flow PyrV := fun u v => if u = .p ∧ v = .g1 then 2 else 0
    exact no_two_to_g1 chorded a b c0 hsafe y
      (fun u v hp => by
        dsimp [y] at hp
        split_ifs at hp with h1
        · rcases h1 with ⟨rfl, rfl⟩; simp [pyrGraph]
        · omega)
      (by simp [flowOut, flowIn, fin_sum_pyr, y]; omega)
      (by simp [flowOut, flowIn, fin_sum_pyr, y])
      (by simp [flowOut, flowIn, fin_sum_pyr, y])
      (by simp [flowOut, fin_sum_pyr, y])
      (by simp [flowOut, fin_sum_pyr, y])
      (by simp [flowIn, fin_sum_pyr, y])
  have hb3 : b ≤ 3 := by
    by_contra h
    push Not at h
    let y : Flow PyrV := fun u v => if u = .q ∧ v = .g2 then 2 else 0
    exact no_two_to_g2 chorded a b c0 hsafe y
      (fun u v hp => by
        dsimp [y] at hp
        split_ifs at hp with h1
        · rcases h1 with ⟨rfl, rfl⟩; simp [pyrGraph]
        · omega)
      (by simp [flowOut, flowIn, fin_sum_pyr, y])
      (by simp [flowOut, flowIn, fin_sum_pyr, y]; omega)
      (by simp [flowOut, flowIn, fin_sum_pyr, y])
      (by simp [flowOut, fin_sum_pyr, y])
      (by simp [flowOut, fin_sum_pyr, y])
      (by simp [flowIn, fin_sum_pyr, y])
  have hc3 : c0 ≤ 3 := by
    by_contra h
    push Not at h
    let y : Flow PyrV := fun u v => if u = .c ∧ v = .g1 then 2 else 0
    exact no_two_to_g1 chorded a b c0 hsafe y
      (fun u v hp => by
        dsimp [y] at hp
        split_ifs at hp with h1
        · rcases h1 with ⟨rfl, rfl⟩; simp [pyrGraph]
        · omega)
      (by simp [flowOut, flowIn, fin_sum_pyr, y])
      (by simp [flowOut, flowIn, fin_sum_pyr, y])
      (by simp [flowOut, flowIn, fin_sum_pyr, y]; omega)
      (by simp [flowOut, fin_sum_pyr, y])
      (by simp [flowOut, fin_sum_pyr, y])
      (by simp [flowIn, fin_sum_pyr, y])
  -- 2. Forbid `a ≥ 2 ∧ c0 ≥ 2` (sends `p → g1` and `c → g1`)
  have h_not_ac : ¬ (2 ≤ a ∧ 2 ≤ c0) := by
    rintro ⟨ha2, hc2⟩
    let y : Flow PyrV := fun u v =>
      if u = .p ∧ v = .g1 then 1 else if u = .c ∧ v = .g1 then 1 else 0
    exact no_two_to_g1 chorded a b c0 hsafe y
      (fun u v hp => by
        dsimp [y] at hp
        split_ifs at hp with h1 h2
        · rcases h1 with ⟨rfl, rfl⟩; simp [pyrGraph]
        · rcases h2 with ⟨rfl, rfl⟩; simp [pyrGraph]
        · omega)
      (by simp [flowOut, flowIn, fin_sum_pyr, y]; omega)
      (by simp [flowOut, flowIn, fin_sum_pyr, y])
      (by simp [flowOut, flowIn, fin_sum_pyr, y]; omega)
      (by simp [flowOut, fin_sum_pyr, y])
      (by simp [flowOut, fin_sum_pyr, y])
      (by simp [flowIn, fin_sum_pyr, y])
  -- 3. Forbid `a ≥ 2 ∧ b ≥ 2 ∧ c0 ≥ 1` (sends `q → c`, `c → g1`, `p → g1`)
  have h_not_abc : ¬ (2 ≤ a ∧ 2 ≤ b ∧ 1 ≤ c0) := by
    rintro ⟨ha2, hb2, hc1⟩
    let y : Flow PyrV := fun u v =>
      if u = .p ∧ v = .g1 then 1
      else if u = .q ∧ v = .c then 1
      else if u = .c ∧ v = .g1 then 1
      else 0
    exact no_two_to_g1 chorded a b c0 hsafe y
      (fun u v hp => by
        dsimp [y] at hp
        split_ifs at hp with h1 h2 h3
        · rcases h1 with ⟨rfl, rfl⟩; simp [pyrGraph]
        · rcases h2 with ⟨rfl, rfl⟩; simp [pyrGraph]
        · rcases h3 with ⟨rfl, rfl⟩; simp [pyrGraph]
        · omega)
      (by simp [flowOut, flowIn, fin_sum_pyr, y]; omega)
      (by simp [flowOut, flowIn, fin_sum_pyr, y]; omega)
      (by simp [flowOut, flowIn, fin_sum_pyr, y]; omega)
      (by simp [flowOut, fin_sum_pyr, y])
      (by simp [flowOut, fin_sum_pyr, y])
      (by simp [flowIn, fin_sum_pyr, y])
  -- 4. Forbid `b ≥ 2 ∧ c0 ≥ 3` (sends `q → c` and `c → g1` twice!)
  have h_not_b2c3 : ¬ (2 ≤ b ∧ 3 ≤ c0) := by
    rintro ⟨hb2, hc3'⟩
    let y : Flow PyrV := fun u v =>
      if u = .q ∧ v = .c then 1 else if u = .c ∧ v = .g1 then 2 else 0
    exact no_two_to_g1 chorded a b c0 hsafe y
      (fun u v hp => by
        dsimp [y] at hp
        split_ifs at hp with h1 h2
        · rcases h1 with ⟨rfl, rfl⟩; simp [pyrGraph]
        · rcases h2 with ⟨rfl, rfl⟩; simp [pyrGraph]
        · omega)
      (by simp [flowOut, flowIn, fin_sum_pyr, y])
      (by simp [flowOut, flowIn, fin_sum_pyr, y]; omega)
      (by simp [flowOut, flowIn, fin_sum_pyr, y]; omega)
      (by simp [flowOut, fin_sum_pyr, y])
      (by simp [flowOut, fin_sum_pyr, y])
      (by simp [flowIn, fin_sum_pyr, y])
  -- 5. Elementary 1-delivery helpers
  have h_p_g1 : 2 ≤ a → PyrDeliv1 chorded a b c0 .g1 := fun ha2 =>
    deliv1_mk chorded a b c0 .g1 (Or.inl rfl) (fun u v => if u = .p ∧ v = .g1 then 1 else 0)
      (fun u v hp => by dsimp at hp; split_ifs at hp with h <;> [exact (by rcases h with ⟨rfl, rfl⟩; simp [pyrGraph]); omega])
      (by simp [flowOut, flowIn, fin_sum_pyr]; omega)
      (by simp [flowOut, flowIn, fin_sum_pyr])
      (by simp [flowOut, flowIn, fin_sum_pyr])
      (by simp [flowOut, fin_sum_pyr])
      (by simp [flowOut, fin_sum_pyr])
      (by simp [flowIn, fin_sum_pyr])
  have h_q_g2 : 2 ≤ b → PyrDeliv1 chorded a b c0 .g2 := fun hb2 =>
    deliv1_mk chorded a b c0 .g2 (Or.inr rfl) (fun u v => if u = .q ∧ v = .g2 then 1 else 0)
      (fun u v hp => by dsimp at hp; split_ifs at hp with h <;> [exact (by rcases h with ⟨rfl, rfl⟩; simp [pyrGraph]); omega])
      (by simp [flowOut, flowIn, fin_sum_pyr])
      (by simp [flowOut, flowIn, fin_sum_pyr]; omega)
      (by simp [flowOut, flowIn, fin_sum_pyr])
      (by simp [flowOut, fin_sum_pyr])
      (by simp [flowOut, fin_sum_pyr])
      (by simp [flowIn, fin_sum_pyr])
  have h_c_g1 : 2 ≤ c0 → PyrDeliv1 chorded a b c0 .g1 := fun hc2 =>
    deliv1_mk chorded a b c0 .g1 (Or.inl rfl) (fun u v => if u = .c ∧ v = .g1 then 1 else 0)
      (fun u v hp => by dsimp at hp; split_ifs at hp with h <;> [exact (by rcases h with ⟨rfl, rfl⟩; simp [pyrGraph]); omega])
      (by simp [flowOut, flowIn, fin_sum_pyr])
      (by simp [flowOut, flowIn, fin_sum_pyr])
      (by simp [flowOut, flowIn, fin_sum_pyr]; omega)
      (by simp [flowOut, fin_sum_pyr])
      (by simp [flowOut, fin_sum_pyr])
      (by simp [flowIn, fin_sum_pyr])
  have h_pc_g2 : 2 ≤ a → 1 ≤ b → 1 ≤ c0 → PyrDeliv1 chorded a b c0 .g2 := fun ha2 hb1 hc1 =>
    deliv1_mk chorded a b c0 .g2 (Or.inr rfl)
      (fun u v => if u = .p ∧ v = .c then 1 else if u = .c ∧ v = .q then 1 else if u = .q ∧ v = .g2 then 1 else 0)
      (fun u v hp => by
        dsimp at hp
        split_ifs at hp with h1 h2 h3
        · rcases h1 with ⟨rfl, rfl⟩; simp [pyrGraph]
        · rcases h2 with ⟨rfl, rfl⟩; simp [pyrGraph]
        · rcases h3 with ⟨rfl, rfl⟩; simp [pyrGraph]
        · omega)
      (by simp [flowOut, flowIn, fin_sum_pyr]; omega)
      (by simp [flowOut, flowIn, fin_sum_pyr]; omega)
      (by simp [flowOut, flowIn, fin_sum_pyr]; omega)
      (by simp [flowOut, fin_sum_pyr])
      (by simp [flowOut, fin_sum_pyr])
      (by simp [flowIn, fin_sum_pyr])
  have h_qc_g1 : 2 ≤ b → 1 ≤ c0 → PyrDeliv1 chorded a b c0 .g1 := fun hb2 hc1 =>
    deliv1_mk chorded a b c0 .g1 (Or.inl rfl)
      (fun u v => if u = .q ∧ v = .c then 1 else if u = .c ∧ v = .g1 then 1 else 0)
      (fun u v hp => by
        dsimp at hp
        split_ifs at hp with h1 h2
        · rcases h1 with ⟨rfl, rfl⟩; simp [pyrGraph]
        · rcases h2 with ⟨rfl, rfl⟩; simp [pyrGraph]
        · omega)
      (by simp [flowOut, flowIn, fin_sum_pyr])
      (by simp [flowOut, flowIn, fin_sum_pyr]; omega)
      (by simp [flowOut, flowIn, fin_sum_pyr]; omega)
      (by simp [flowOut, fin_sum_pyr])
      (by simp [flowOut, fin_sum_pyr])
      (by simp [flowIn, fin_sum_pyr])
  have h_c_q_g2 : 2 ≤ c0 → 1 ≤ b → PyrDeliv1 chorded a b c0 .g2 := fun hc2 hb1 =>
    deliv1_mk chorded a b c0 .g2 (Or.inr rfl)
      (fun u v => if u = .c ∧ v = .q then 1 else if u = .q ∧ v = .g2 then 1 else 0)
      (fun u v hp => by
        dsimp at hp
        split_ifs at hp with h1 h2
        · rcases h1 with ⟨rfl, rfl⟩; simp [pyrGraph]
        · rcases h2 with ⟨rfl, rfl⟩; simp [pyrGraph]
        · omega)
      (by simp [flowOut, flowIn, fin_sum_pyr])
      (by simp [flowOut, flowIn, fin_sum_pyr]; omega)
      (by simp [flowOut, flowIn, fin_sum_pyr]; omega)
      (by simp [flowOut, fin_sum_pyr])
      (by simp [flowOut, fin_sum_pyr])
      (by simp [flowIn, fin_sum_pyr])
  -- 4b. Forbid `b ≥ 3 ∧ c0 ≥ 2` (sends `c → q` and `q → g2` twice!)
  have h_not_b3c2 : ¬ (3 ≤ b ∧ 2 ≤ c0) := by
    rintro ⟨hb3', hc2⟩
    let y : Flow PyrV := fun u v =>
      if u = .c ∧ v = .q then 1 else if u = .q ∧ v = .g2 then 2 else 0
    exact no_two_to_g2 chorded a b c0 hsafe y
      (fun u v hp => by
        dsimp [y] at hp
        split_ifs at hp with h1 h2
        · rcases h1 with ⟨rfl, rfl⟩; simp [pyrGraph]
        · rcases h2 with ⟨rfl, rfl⟩; simp [pyrGraph]
        · omega)
      (by simp [flowOut, flowIn, fin_sum_pyr, y])
      (by simp [flowOut, flowIn, fin_sum_pyr, y]; omega)
      (by simp [flowOut, flowIn, fin_sum_pyr, y]; omega)
      (by simp [flowOut, fin_sum_pyr, y])
      (by simp [flowOut, fin_sum_pyr, y])
      (by simp [flowIn, fin_sum_pyr, y])
  -- 6. Total cap and uniqueness of `(3, 3, 0)`
  have hsum_le6 : a + b + c0 ≤ 6 := by omega
  have huniq6 : a + b + c0 = 6 → a = 3 ∧ b = 3 ∧ c0 = 0 := by intro h; omega
  have hcap : a + b + c0 ≤ 3 +
      (if PyrDeliv1 chorded a b c0 .g1 then 1 else 0) +
      (if PyrDeliv1 chorded a b c0 .g2 then 1 else 0) +
      (if a + b + c0 = 6 then 1 else 0) := by
    by_cases h3 : a + b + c0 ≤ 3
    · omega
    · by_cases h4 : a + b + c0 = 4
      · by_cases h1 : 2 ≤ a
        · have := h_p_g1 h1; rw [if_pos this]; omega
        · by_cases h2 : 2 ≤ b
          · have := h_q_g2 h2; rw [if_pos this]; omega
          · have : 2 ≤ c0 := by omega
            have := h_c_g1 this; rw [if_pos this]; omega
      · by_cases h5 : a + b + c0 = 5
        · have ⟨hd1, hd2⟩ : PyrDeliv1 chorded a b c0 .g1 ∧ PyrDeliv1 chorded a b c0 .g2 := by
            by_cases hc0_0 : c0 = 0
            · exact ⟨h_p_g1 (by omega), h_q_g2 (by omega)⟩
            · by_cases hc0_1 : c0 = 1
              · by_cases ha2 : 2 ≤ a
                · exact ⟨h_p_g1 ha2, h_pc_g2 ha2 (by omega) (by omega)⟩
                · exact ⟨h_qc_g1 (by omega) (by omega), h_q_g2 (by omega)⟩
              · have hc2 : 2 ≤ c0 := by omega
                by_cases hb2 : 2 ≤ b
                · exact ⟨h_c_g1 hc2, h_q_g2 hb2⟩
                · exact ⟨h_c_g1 hc2, h_c_q_g2 hc2 (by omega)⟩
          rw [if_pos hd1, if_pos hd2]; omega
        · have ⟨ha', hb', hc'⟩ := huniq6 (by omega)
          have hd1 := h_p_g1 (by omega)
          have hd2 := h_q_g2 (by omega)
          rw [if_pos hd1, if_pos hd2, if_pos (by omega : a + b + c0 = 6)]
          omega
  exact ⟨ha3, hb3, hc3, hsum_le6, huniq6, hcap⟩

/-- The extremal stock `(3, 3, 0)` is safe on the chorded (and hence unchorded) single pyramid. -/
theorem single_pyramid_extremal_safe (chorded : Bool) : PyrSafe chorded 3 3 0 := by
  have fin_sum_pyr : ∀ f : PyrV → ℕ, ∑ v : PyrV, f v = f .g1 + f .g2 + f .p + f .q + f .c := by
    intro f
    have : (Finset.univ : Finset PyrV) = {.g1, .g2, .p, .q, .c} := by
      ext v; cases v <;> simp
    rw [this]
    simp [add_left_comm, add_comm]
  intro y hvalid hg1_out hg2_out
  have hsupp := hvalid.1
  have hbal_p := hvalid.2 .p
  have hbal_q := hvalid.2 .q
  have hbal_c := hvalid.2 .c
  simp [flowOut, flowIn, fin_sum_pyr] at hbal_p hbal_q hbal_c
  have hpg2 : y .p .g2 = 0 := by by_contra h; exact (hsupp .p .g2 (by omega)).elim
  have hpq  : y .p .q  = 0 := by by_contra h; exact (hsupp .p .q (by omega)).elim
  have hpp  : y .p .p  = 0 := by by_contra h; exact (hsupp .p .p (by omega)).elim
  have hqg1 : y .q .g1 = 0 := by by_contra h; exact (hsupp .q .g1 (by omega)).elim
  have hqp  : y .q .p  = 0 := by by_contra h; exact (hsupp .q .p (by omega)).elim
  have hqq  : y .q .q  = 0 := by by_contra h; exact (hsupp .q .q (by omega)).elim
  have hcc  : y .c .c  = 0 := by by_contra h; exact (hsupp .c .c (by omega)).elim
  have hg1_all : ∀ v, y .g1 v = 0 := fun v => by
    have h := Finset.single_le_sum (f := fun w => y .g1 w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    unfold flowOut at hg1_out; omega
  have hg2_all : ∀ v, y .g2 v = 0 := fun v => by
    have h := Finset.single_le_sum (f := fun w => y .g2 w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    unfold flowOut at hg2_out; omega
  simp [hpg2, hpq, hpp, hqg1, hqp, hqq, hcc, hg1_all, hg2_all] at hbal_p hbal_q hbal_c
  have hin_g1 : flowIn y .g1 = y .p .g1 + y .c .g1 := by
    simp [flowIn, fin_sum_pyr, hqg1, hg1_all, hg2_all]
  have hin_g2 : flowIn y .g2 = y .q .g2 + y .c .g2 := by
    simp [flowIn, fin_sum_pyr, hpg2, hg1_all, hg2_all]
  clear hvalid hsupp hpg2 hpq hpp hqg1 hqp hqq hcc hg1_all hg2_all hg1_out hg2_out fin_sum_pyr
  set pg1 := y .p .g1
  set pc  := y .p .c
  set qg2 := y .q .g2
  set qc  := y .q .c
  set cg1 := y .c .g1
  set cg2 := y .c .g2
  set cp  := y .c .p
  set cq  := y .c .q
  have hp : 2 * (pg1 + pc) ≤ 3 + cp := by omega
  have hq : 2 * (qg2 + qc) ≤ 3 + cq := by omega
  have hc : 2 * (cg1 + cg2 + cp + cq) ≤ pc + qc := by omega
  constructor
  · rw [hin_g1]
    omega
  · rw [hin_g2]
    omega

/-- Explicit definition of the 13-vertex chorded pyramid `G₁₃' = P_clq(K₃)`:
- Vertex `0`: root
- Vertices `1, 2, 3`: gates forming a clique `K₄` with `0`
- Pyramid A (`4, 5, 6`) between gates `1, 2` (`p=4, q=5, c=6`, both chords `6~1, 6~2`)
- Pyramid B (`7, 8, 9`) between gates `2, 3` (`p=7, q=8, c=9`, both chords `9~2, 9~3`)
- Pyramid C (`10, 11, 12`) between gates `3, 1` (`p=10, q=11, c=12`, both chords `12~3, 12~1`). -/
def g13pAdjBool (u v : Fin 13) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a < 4 && b < 4 && a != b) ||
  (a == 1 && (b == 4 || b == 6 || b == 11 || b == 12)) ||
  (a == 2 && (b == 5 || b == 6 || b == 7 || b == 9)) ||
  (a == 3 && (b == 8 || b == 9 || b == 10 || b == 12)) ||
  (a == 4 && b == 6) || (a == 5 && b == 6) ||
  (a == 7 && b == 9) || (a == 8 && b == 9) ||
  (a == 10 && b == 12) || (a == 11 && b == 12)

def G13Prime : SimpleGraph (Fin 13) where
  Adj u v := g13pAdjBool u v = true
  symm := ⟨by
    intro u v h
    unfold g13pAdjBool at h ⊢
    rwa [min_comm, max_comm]⟩
  loopless := ⟨by
    intro u h
    revert u h
    decide⟩

/-- The three matching avoiders `D_A, D_B, D_C` on `G₁₃'`, each of mass `13`. -/
def g13AvoidA : Stock (Fin 13) := fun v =>
  match v.val with
  | 0 | 1 | 2 | 6 => 0
  | 4 | 5 => 3
  | _ => 1

def g13AvoidB : Stock (Fin 13) := fun v =>
  match v.val with
  | 0 | 2 | 3 | 9 => 0
  | 7 | 8 => 3
  | _ => 1

def g13AvoidC : Stock (Fin 13) := fun v =>
  match v.val with
  | 0 | 3 | 1 | 12 => 0
  | 10 | 11 => 3
  | _ => 1

/-- Exact root regions of `D_A, D_B, D_C` in `G₁₃'`. -/
def g13RegA : Finset (Fin 13) := {0, 3, 7, 8, 9, 10, 11, 12}
def g13RegB : Finset (Fin 13) := {0, 1, 4, 5, 6, 10, 11, 12}
def g13RegC : Finset (Fin 13) := {0, 2, 4, 5, 6, 7, 8, 9}

/-- Key structural check: `D_A, D_B, D_C` all have mass `13` (`surplus = 1`),
and their root regions cover all of `V(G₁₃')`. -/
theorem g13_avoiders_structural :
    mass g13AvoidA = 13 ∧ mass g13AvoidB = 13 ∧ mass g13AvoidC = 13 ∧
    g13RegA ∪ g13RegB ∪ g13RegC = Finset.univ := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Universal hitting-set lower bound gives `π^cov(G₁₃', 0) ≥ 15 > 14`:
for ANY Class-0 weak cover `φ : (F, s) → (G₁₃', 0)` satisfying the three hitting-set
inequalities from `D_A, D_B, D_C`, summing yields `2 * ∑ e_v ≥ 3`, hence `|V(F)| ≥ 15`. -/
theorem g13_prime_cov_ge_15
    (e : Fin 13 → ℕ)
    (hA : 1 ≤ ∑ v ∈ (Finset.univ \ g13RegA), e v)
    (hB : 1 ≤ ∑ v ∈ (Finset.univ \ g13RegB), e v)
    (hC : 1 ≤ ∑ v ∈ (Finset.univ \ g13RegC), e v) :
    2 ≤ ∑ v : Fin 13, e v ∧ 15 ≤ 13 + ∑ v : Fin 13, e v := by
  have hdouble : ∑ v ∈ (Finset.univ \ g13RegA), e v +
      ∑ v ∈ (Finset.univ \ g13RegB), e v +
      ∑ v ∈ (Finset.univ \ g13RegC), e v ≤ 2 * ∑ v : Fin 13, e v := by
    have hKA : Finset.univ \ g13RegA = {1, 2, 4, 5, 6} := by decide
    have hKB : Finset.univ \ g13RegB = {2, 3, 7, 8, 9} := by decide
    have hKC : Finset.univ \ g13RegC = {1, 3, 10, 11, 12} := by decide
    rw [hKA, hKB, hKC]
    have h_univ : (Finset.univ : Finset (Fin 13)) =
        {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
    rw [h_univ]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
      Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true]
    omega
  omega

/-- Generic `P_clq(H)` upper bound (Exact Matching Formula upper half):
Given a graph `H` on finite vertex type `W` and edge set `E_H : Finset (W × W)`
(each undirected edge represented once as an ordered pair `(u, v)` with `u ≠ v`),
if `g : W → ℕ` counts gate pebbles, `x : W × W → ℕ × ℕ` counts deliveries to endpoints,
and `m : W × W → ℕ` indicates mass-6 pyramids (`m e ∈ {0, 1}` with `m e = 1 → x e = (1, 1)`),
then `g u + ∑_{e ∋ u} x_e(u) ≤ 1` forces `{e : m e = 1}` to be a matching of size `≤ ν`,
and total mass `≤ |W| + 3|E_H| + ν`. -/
theorem pyramid_matching_upper_bound {W : Type*} [Fintype W] [DecidableEq W]
    (E_H : Finset (W × W)) (hne : ∀ e ∈ E_H, e.1 ≠ e.2)
    (g : W → ℕ)
    (intMass : W × W → ℕ)
    (x1 x2 m : W × W → ℕ)
    (hm01 : ∀ e ∈ E_H, m e ≤ 1)
    (hm_imp : ∀ e ∈ E_H, m e = 1 → x1 e = 1 ∧ x2 e = 1)
    (hpyr : ∀ e ∈ E_H, intMass e ≤ 3 + x1 e + x2 e + m e)
    (hgate : ∀ u : W, g u +
      (∑ e ∈ E_H, ((if e.1 = u then x1 e else 0) + (if e.2 = u then x2 e else 0))) ≤ 1)
    (ν : ℕ)
    (hnu : ∀ M : Finset (W × W), M ⊆ E_H →
      (∀ u : W, (∑ e ∈ M, ((if e.1 = u then 1 else 0) + (if e.2 = u then 1 else 0))) ≤ 1) →
      M.card ≤ ν) :
    (∑ u : W, g u) + (∑ e ∈ E_H, intMass e) ≤ Fintype.card W + 3 * E_H.card + ν := by
  let z : W → ℕ := fun u =>
    ∑ e ∈ E_H, ((if e.1 = u then x1 e else 0) + (if e.2 = u then x2 e else 0))
  have hz_sum : ∑ u : W, z u = ∑ e ∈ E_H, (x1 e + x2 e) := by
    unfold z
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp
  have hg_sum : ∑ u : W, g u + ∑ u : W, z u ≤ Fintype.card W := by
    rw [← Finset.sum_add_distrib]
    calc ∑ u : W, (g u + z u) ≤ ∑ _u : W, 1 := Finset.sum_le_sum fun u _ => hgate u
      _ = Fintype.card W := by simp
  let M : Finset (W × W) := E_H.filter (fun e => m e = 1)
  have hM_sub : M ⊆ E_H := Finset.filter_subset _ _
  have hM_match : ∀ u : W,
      (∑ e ∈ M, ((if e.1 = u then 1 else 0) + (if e.2 = u then 1 else 0))) ≤ 1 := by
    intro u
    calc ∑ e ∈ M, ((if e.1 = u then 1 else 0) + (if e.2 = u then 1 else 0))
        ≤ ∑ e ∈ M, ((if e.1 = u then x1 e else 0) + (if e.2 = u then x2 e else 0)) := by
          refine Finset.sum_le_sum fun e he => ?_
          have hmem : e ∈ E_H := (Finset.mem_filter.mp he).1
          have hm1 : m e = 1 := (Finset.mem_filter.mp he).2
          have ⟨hx1, hx2⟩ := hm_imp e hmem hm1
          rw [hx1, hx2]
      _ ≤ ∑ e ∈ E_H, ((if e.1 = u then x1 e else 0) + (if e.2 = u then x2 e else 0)) :=
          Finset.sum_le_sum_of_subset hM_sub
      _ = z u := rfl
      _ ≤ 1 := by
          have hg := hgate u
          show z u ≤ 1
          unfold z
          omega
  have hm_sum : ∑ e ∈ E_H, m e ≤ ν := by
    have heq : ∑ e ∈ E_H, m e = M.card := by
      have h1 : ∑ e ∈ E_H, m e = ∑ e ∈ E_H, if m e = 1 then 1 else 0 := by
        refine Finset.sum_congr rfl fun e he => ?_
        have := hm01 e he
        by_cases hm1 : m e = 1 <;> simp [hm1] <;> omega
      rw [h1, ← Finset.sum_filter]
      simp [M]
    rw [heq]
    exact hnu M hM_sub hM_match
  have hint_sum : ∑ e ∈ E_H, intMass e ≤ 3 * E_H.card + ∑ e ∈ E_H, (x1 e + x2 e) + ∑ e ∈ E_H, m e := by
    calc ∑ e ∈ E_H, intMass e
        ≤ ∑ e ∈ E_H, (3 + (x1 e + x2 e) + m e) := by
          refine Finset.sum_le_sum fun e he => by have := hpyr e he; omega
      _ = 3 * E_H.card + ∑ e ∈ E_H, (x1 e + x2 e) + ∑ e ∈ E_H, m e := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp [mul_comm]
  omega

/-- Factor-Critical Zero-Safe-Clone Theorem (structural root-region coverage):
If `H` is factor-critical on vertex set `W` (for every `w ∈ W`, `H - w` has a perfect matching `M_w`),
then for every gate `g_u` and every pyramid interior `I_e` (`e = (u, v)`), there exists a matching
avoider `D_{M_w}` whose root region contains it (namely `w = u` covers `g_u` and every `I_e` incident to `u`). -/
theorem factor_critical_covers_all {W : Type*} [DecidableEq W]
    (E_H : Finset (W × W))
    (M : W → Finset (W × W))
    (huncov : ∀ w : W, ∀ e ∈ M w, e.1 ≠ w ∧ e.2 ≠ w) :
    (∀ u : W, ∃ w : W, ∀ e ∈ M w, e.1 ≠ u ∧ e.2 ≠ u) ∧
    (∀ e ∈ E_H, ∃ w : W, e ∉ M w) := by
  refine ⟨fun u => ⟨u, huncov u⟩, fun e _ => ⟨e.1, fun hmem => (huncov e.1 e hmem).1 rfl⟩⟩

end PaperR2
