import Core

open scoped BigOperators

namespace PaperL2.TwoPiles

/-! ## The 15-vertex two-source counterexample

On the connected 15-vertex graph `G15` with target `0` and equidistant sources `13, 14`
at distance `5` (`Q = 32`):
1. The exact Pareto frontier for a single delivery to `0` from `{13, 14}` is
   `[(0,32), (8,30), (14,24), (16,16), (30,8), (32,0)]`.
2. `(24, 46)` delivers `2` pebbles to `0`, yet removing `32 = 2^5` from source `14`
   leaves `(24, 14)`, which fails even a single delivery to `0`.
3. For every `t ≥ 1`, the exact two-source `t`-pebbling price from `{13, 14}` to `0`
   is `32t + 13` (sharp at `(32t - 3, 15)`).
-/

abbrev V15 := Fin 15

def neighbors15 (v : V15) : List V15 :=
  match v.val with
  | 0 => [1, 2]
  | 1 => [0, 3]
  | 2 => [0, 4, 5]
  | 3 => [1, 6]
  | 4 => [2, 7]
  | 5 => [2, 8]
  | 6 => [3, 11]
  | 7 => [4, 10]
  | 8 => [5, 9]
  | 9 => [8, 14]
  | 10 => [7, 12, 13]
  | 11 => [6, 12, 14]
  | 12 => [10, 11]
  | 13 => [10]
  | _ => [9, 11]

def G15 : SimpleGraph V15 where
  Adj u v := v ∈ neighbors15 u
  symm := ⟨by
    have h : ∀ u v : V15, v ∈ neighbors15 u → u ∈ neighbors15 v := by decide
    exact fun {u v} => h u v⟩
  loopless := ⟨by decide⟩

instance (u v : V15) : Decidable (G15.Adj u v) :=
  inferInstanceAs (Decidable (v ∈ neighbors15 u))

def menu15 (v : V15) : List Fee :=
  match v.val with
  | 0 => [(0, 32), (8, 30), (14, 24), (16, 16), (30, 8), (32, 0)]
  | 1 => [(0, 16), (8, 14), (16, 12), (24, 10), (32, 8), (40, 6), (48, 4), (56, 2), (64, 0)]
  | 2 => [(0, 16), (14, 8), (16, 0)]
  | 3 => [(0, 8), (8, 6), (16, 4), (24, 2), (32, 0)]
  | 4 => [(0, 32), (2, 24), (4, 16), (6, 8), (8, 0)]
  | 5 => [(0, 8), (16, 7), (32, 0)]
  | 6 => [(0, 4), (8, 2), (16, 0)]
  | 7 => [(0, 16), (2, 8), (4, 0)]
  | 8 => [(0, 4), (16, 3), (32, 2), (48, 1), (64, 0)]
  | 9 => [(0, 2), (16, 1), (32, 0)]
  | 10 => [(0, 8), (2, 0)]
  | 11 => [(0, 2), (8, 0)]
  | 12 => [(0, 4), (4, 0)]
  | 13 => [(0, 16), (1, 0)]
  | _ => [(0, 1), (16, 0)]

set_option maxHeartbeats 4000000 in
theorem G15_exact : Exact G15 13 14 menu15 where
  left := by decide
  right := by decide
  close := by decide
  make := by decide

theorem G15_rooted (i : V15) : ∃ n, WalkLen G15 i 0 n := by
  have step : ∀ x : V15, x ≠ 0 → ∃ y : V15, G15.Adj x y ∧ y.val < x.val := by decide
  induction hn : i.val using Nat.strongRecOn generalizing i with
  | ind n ih =>
    by_cases p : i = 0
    · subst p; exact ⟨0, .refl 0⟩
    obtain ⟨j, e, k⟩ := step i p
    obtain ⟨_, w⟩ := ih j.val (show j.val < n by omega) j rfl
    exact ⟨_, .step e w⟩

theorem G15_connected : Connected G15 := fun i j => by
  obtain ⟨_, a⟩ := G15_rooted i
  obtain ⟨_, b⟩ := G15_rooted j
  exact ⟨_, walkLen_trans G15 a (walkLen_symm G15 b)⟩

abbrev stock15 (a b : Nat) : Board V15 := supply (13 : V15) 14 (a, b)

theorem G15_single_iff (a b : Nat) :
    Solves G15 (stock15 a b) 0 ↔
      32 ≤ b ∨ (8 ≤ a ∧ 30 ≤ b) ∨ (14 ≤ a ∧ 24 ≤ b) ∨
      (16 ≤ a ∧ 16 ≤ b) ∨ (30 ≤ a ∧ 8 ≤ b) ∨ 32 ≤ a := by
  rw [stock15, exact_one (by decide) G15_exact]
  simp [menu15, fits]

theorem G15_both_distances :
    HasDist G15 13 0 5 ∧ HasDist G15 14 0 5 := by
  have hu : ¬ Solves G15 (stock15 31 0) 0 := by rw [G15_single_iff]; decide
  have hv : ¬ Solves G15 (stock15 0 31) 0 := by rw [G15_single_iff]; decide
  constructor
  · refine ⟨.step (v := 10) (by decide) (.step (v := 7) (by decide) (.step (v := 4) (by decide)
      (.step (v := 2) (by decide) (.step (by decide) (.refl _))))), fun j w => ?_⟩
    by_contra hlt; push_neg at hlt
    apply hu
    apply delivers_of_walkLen G15 w (m := 1)
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ 4 by omega)
    change 1 * 2 ^ j ≤ 31; omega
  · refine ⟨.step (v := 9) (by decide) (.step (v := 8) (by decide) (.step (v := 5) (by decide)
      (.step (v := 2) (by decide) (.step (by decide) (.refl _))))), fun j w => ?_⟩
    by_contra hlt; push_neg at hlt
    apply hv
    apply delivers_of_walkLen G15 w (m := 1)
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ 4 by omega)
    change 1 * 2 ^ j ≤ 31; omega

theorem G15_extract_fails :
    Delivers G15 (stock15 24 46) 0 2 ∧ ¬ Solves G15 (stock15 24 14) 0 := by
  rw [stock15, exact_two (by decide) G15_exact, G15_single_iff]
  decide

theorem G15_stack_split {a b t : Nat} :
    Delivers G15 (stock15 a b) 0 (t + 1) ↔
      ∃ i j u v : Nat, i + u ≤ a ∧ j + v ≤ b ∧
        Delivers G15 (stock15 i j) 0 t ∧ Solves G15 (stock15 u v) 0 := by
  have cmp : ∀ i j u v, i + u ≤ a → j + v ≤ b →
      leBoard (addBoard (stock15 i j) (stock15 u v)) (stock15 a b) := fun i j u v l m => by
    unfold stock15; rw [supply_sum]; exact supply_le 13 14 ⟨l, m⟩
  rw [delivers_split G15]
  constructor
  · rintro ⟨A, B, s, w, q⟩
    have f := s 13; have g := s 14
    change A 13 + B 13 ≤ a at f
    simp [stock15, supply, addBoard, single, show (14 : V15) ≠ 13 by decide] at g
    have k : ∀ C : Board V15, leBoard C (stock15 a b) → leBoard C (stock15 (C 13) (C 14)) := by
      intro C c i
      by_cases p : i = 13
      · subst p; simp [stock15, supply, addBoard, single]
      by_cases e : i = 14
      · subst e; simp [stock15, supply, addBoard, single, show (14 : V15) ≠ 13 by decide]
      simpa [stock15, supply, addBoard, single, p, e] using c i
    refine ⟨A 13, A 14, B 13, B 14, f, g,
      delivers_mono G15 (k A fun i => Nat.le_trans (Nat.le_add_right _ _) (s i)) w,
      solves_mono G15 (k B fun i => Nat.le_trans (Nat.le_add_left _ _) (s i)) q⟩
  · rintro ⟨i, j, u, v, l, m, w, q⟩
    exact ⟨_, _, cmp i j u v l m, w, q⟩

theorem G15_upper {t a b : Nat} (ht : 0 < t) (cash : 32 * t + 13 ≤ a + b) :
    Delivers G15 (stock15 a b) 0 t := by
  induction t generalizing a b with
  | zero => omega
  | succ t ih =>
    by_cases e : t = 0
    · subst e; change Solves G15 (stock15 a b) 0; rw [G15_single_iff]; omega
    rw [G15_stack_split]
    by_cases k : 32 ≤ a
    · exact ⟨a - 32, b, 32, 0, by omega, by omega, ih (by omega) (by omega),
        by rw [G15_single_iff]; decide⟩
    · exact ⟨a, b - 32, 0, 32, by omega, by omega, ih (by omega) (by omega),
        by rw [G15_single_iff]; decide⟩

theorem G15_small_right {t a b : Nat} (w : Delivers G15 (stock15 a b) 0 t) (hb : b ≤ 15) :
    32 * t ≤ a + 2 ∧ (b < 8 → 32 * t ≤ a) := by
  induction t generalizing a b with
  | zero => simp
  | succ t ih =>
    obtain ⟨i, j, u, v, l, m, g, h⟩ := G15_stack_split.mp w
    have := ih g (by omega)
    rw [G15_single_iff] at h
    omega

/-- For every `t ≥ 1`, the exact two-source `t`-pebbling price of `G15` at root `0` from
    sources `{13, 14}` is `32t + 13`. -/
theorem G15_exact_all {t : Nat} (ht : 0 < t) :
    (∀ a b, 32 * t + 13 ≤ a + b → Delivers G15 (stock15 a b) 0 t) ∧
    (∃ a b, a + b = 32 * t + 12 ∧ ¬ Delivers G15 (stock15 a b) 0 t) := by
  refine ⟨fun _ _ => G15_upper ht, 32 * t - 3, 15, by omega, fun w => ?_⟩
  have := (G15_small_right w (by decide)).1; omega

theorem G15_lower_global {t : Nat} (ht : 0 < t) :
    32 * t + 13 ≤ piRooted G15_connected 0 t := by
  obtain ⟨a, b, e, l⟩ := (G15_exact_all ht).2
  have k := piRooted_gt_of_fail G15_connected 0 t l
  unfold stock15 supply at k
  rw [mass_add, mass_single, mass_single] at k
  omega

/-- The witness `(24, 46)` delivers `2` pebbles to `0`, loses after removing `2^5 = 32`
    from source `14`, and has mass `70 < 77 ≤ π_2(G15)`. -/
theorem G15_exchange_cost :
    Delivers G15 (stock15 24 46) 0 2 ∧
    ¬ Solves G15 (stock15 24 (46 - 2 ^ 5)) 0 ∧
    mass (stock15 24 46) < piK G15_connected 2 := by
  refine ⟨G15_extract_fails.1, G15_extract_fails.2, ?_⟩
  have hk := G15_lower_global (t := 2) (by decide)
  have hle := piRooted_le_piK G15_connected 0 2
  unfold stock15 supply
  rw [mass_add, mass_single, mass_single]
  omega

end PaperL2.TwoPiles
