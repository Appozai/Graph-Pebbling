import Adaptive

open scoped BigOperators
open PaperL2.Flux

namespace PaperL2.Separations

/-! ## Exact separations: `G19`, `Q = 16` impossibility, and `Q = 32` abstract menu pair

1. **`G19`** (19 vertices, diameter `5`, `Q = 32`, equidistant sources `17, 18` at distance `5` from `0`):
   - Exact two-source 1-pebble price `R_1 = 39 = 32 + 7` (sharp at `(23, 15)`).
   - For every `t ≥ 2`, exact two-source `t`-pebble price `R_t = 32t + 5` (strictly below `R_1 + 32(t - 1)`).
   - Double-sided replay witness: `(22, 15)` fails `1`, yet both `(54, 15)` and `(22, 47)` deliver `2` to `0`.
   - Global lower bound via `free_sites_price` (`x = 13`, `r = 5`, `8` free singletons): `π_t(G19) ≥ 32t + 8` for all `t ≥ 1`.
   - Every t-stack payable from `{17, 18}` to `0` distributes to any demand of mass `t`, and `{17, 18}` satisfies
     Strong Target unconditionally at the global budget.
2. **Abstract menus:**
   - `Q = 8`: `U, V` cover `17` separately yet `(12, 5)` fails `U + V`.
   - `Q = 16`: `A, B` pass divisibility with pure `37` vs mixed `39`, yet neither is realizable at distance `4` in any graph.
   - `Q = 32`: `LevelFive.A, LevelFive.B` pass divisibility and the numerical two-source flux cone inequality for every
     multiplicity, with pure `79` vs mixed `81` (excluded for distinct sources at distance `5` by dyadic exchange; only other analogous pairs remain open).
-/

/-! ### Part 1: The 19-vertex graph `G19` -/

abbrev V19 := Fin 19

def neighbors19 (v : V19) : List V19 :=
  match v.val with
  | 0 => [1, 7, 12]
  | 1 => [0, 2]
  | 2 => [1, 3, 5]
  | 3 => [2, 4]
  | 4 => [3, 17]
  | 5 => [2, 6]
  | 6 => [5, 18]
  | 7 => [0, 8]
  | 8 => [7, 9]
  | 9 => [8, 10]
  | 10 => [9, 11, 17]
  | 11 => [10, 18]
  | 12 => [0, 13]
  | 13 => [12, 14]
  | 14 => [13, 15]
  | 15 => [14, 16, 18]
  | 16 => [15, 17]
  | 17 => [4, 10, 16]
  | _ => [6, 11, 15]

def G19 : SimpleGraph V19 where
  Adj u v := v ∈ neighbors19 u
  symm := ⟨by
    have h : ∀ u v : V19, v ∈ neighbors19 u → u ∈ neighbors19 v := by decide
    exact fun {u v} => h u v⟩
  loopless := ⟨by decide⟩

instance (u v : V19) : Decidable (G19.Adj u v) :=
  inferInstanceAs (Decidable (v ∈ neighbors19 u))

def menu19 (v : V19) : List Fee :=
  match v.val with
  | 0 => [(0, 32), (4, 30), (8, 24), (16, 16), (24, 8), (30, 4), (32, 0)]
  | 1 => [(0, 16), (8, 8), (16, 0)]
  | 2 => [(0, 8), (8, 0)]
  | 3 => [(0, 16), (3, 8), (4, 0)]
  | 4 => [(0, 16), (1, 8), (2, 0)]
  | 5 => [(0, 4), (8, 3), (16, 0)]
  | 6 => [(0, 2), (8, 1), (16, 0)]
  | 7 => [(0, 32), (2, 28), (4, 24), (6, 20), (8, 16), (10, 12), (12, 8), (14, 4), (16, 0)]
  | 8 => [(0, 16), (2, 12), (4, 8), (6, 4), (8, 0)]
  | 9 => [(0, 8), (2, 4), (4, 0)]
  | 10 => [(0, 4), (2, 0)]
  | 11 => [(0, 2), (4, 0)]
  | 12 => [(0, 16), (4, 14), (8, 12), (12, 10), (16, 8), (20, 6), (24, 4), (28, 2), (32, 0)]
  | 13 => [(0, 8), (4, 6), (8, 4), (12, 2), (16, 0)]
  | 14 => [(0, 4), (4, 2), (8, 0)]
  | 15 => [(0, 2), (4, 0)]
  | 16 => [(0, 4), (2, 0)]
  | 17 => [(0, 8), (1, 0)]
  | _ => [(0, 1), (8, 0)]

def dist19 (u v : V19) : Nat :=
  let row : List Nat := match u.val with
    | 0 => [0, 1, 2, 3, 4, 3, 4, 1, 2, 3, 4, 5, 1, 2, 3, 4, 5, 5, 5]
    | 1 => [1, 0, 1, 2, 3, 2, 3, 2, 3, 4, 5, 5, 2, 3, 4, 5, 5, 4, 4]
    | 2 => [2, 1, 0, 1, 2, 1, 2, 3, 4, 5, 4, 4, 3, 4, 5, 4, 4, 3, 3]
    | 3 => [3, 2, 1, 0, 1, 2, 3, 4, 5, 4, 3, 4, 4, 5, 5, 4, 3, 2, 4]
    | 4 => [4, 3, 2, 1, 0, 3, 4, 5, 4, 3, 2, 3, 5, 5, 4, 3, 2, 1, 4]
    | 5 => [3, 2, 1, 2, 3, 0, 1, 4, 5, 5, 4, 3, 4, 5, 4, 3, 4, 4, 2]
    | 6 => [4, 3, 2, 3, 4, 1, 0, 5, 5, 4, 3, 2, 5, 4, 3, 2, 3, 4, 1]
    | 7 => [1, 2, 3, 4, 5, 4, 5, 0, 1, 2, 3, 4, 2, 3, 4, 5, 5, 4, 5]
    | 8 => [2, 3, 4, 5, 4, 5, 5, 1, 0, 1, 2, 3, 3, 4, 5, 5, 4, 3, 4]
    | 9 => [3, 4, 5, 4, 3, 5, 4, 2, 1, 0, 1, 2, 4, 5, 5, 4, 3, 2, 3]
    | 10 => [4, 5, 4, 3, 2, 4, 3, 3, 2, 1, 0, 1, 5, 5, 4, 3, 2, 1, 2]
    | 11 => [5, 5, 4, 4, 3, 3, 2, 4, 3, 2, 1, 0, 5, 4, 3, 2, 3, 2, 1]
    | 12 => [1, 2, 3, 4, 5, 4, 5, 2, 3, 4, 5, 5, 0, 1, 2, 3, 4, 5, 4]
    | 13 => [2, 3, 4, 5, 5, 5, 4, 3, 4, 5, 5, 4, 1, 0, 1, 2, 3, 4, 3]
    | 14 => [3, 4, 5, 5, 4, 4, 3, 4, 5, 5, 4, 3, 2, 1, 0, 1, 2, 3, 2]
    | 15 => [4, 5, 4, 4, 3, 3, 2, 5, 5, 4, 3, 2, 3, 2, 1, 0, 1, 2, 1]
    | 16 => [5, 5, 4, 3, 2, 4, 3, 5, 4, 3, 2, 3, 4, 3, 2, 1, 0, 1, 2]
    | 17 => [5, 4, 3, 2, 1, 4, 4, 4, 3, 2, 1, 2, 5, 4, 3, 2, 1, 0, 3]
    | _ => [5, 4, 3, 4, 4, 2, 1, 5, 4, 3, 2, 1, 4, 3, 2, 1, 2, 3, 0]
  row.getD v.val 0

set_option maxHeartbeats 4000000 in
theorem G19_exact : Exact G19 17 18 menu19 where
  left := by decide
  right := by decide
  close := by decide
  make := by decide

theorem G19_walk (u v : V19) : WalkLen G19 u v (dist19 u v) := by
  have hzero : ∀ a b : V19, dist19 a b = 0 → a = b := by decide
  have hstep : ∀ a b : V19, 0 < dist19 a b →
      ∃ w : V19, G19.Adj a w ∧ dist19 w b + 1 = dist19 a b := by decide
  induction hk : dist19 u v generalizing u with
  | zero => have := hzero u v hk; subst this; exact .refl _
  | succ k ih => obtain ⟨w, hadj, hw⟩ := hstep u v (by omega); exact .step hadj (ih w (by omega))

theorem G19_connected : Connected G19 := fun u v => ⟨dist19 u v, G19_walk u v⟩

theorem G19_dist_eq (u v : V19) : HasDist G19 u v (dist19 u v) := by
  refine ⟨G19_walk u v, ?_⟩
  have hlip : ∀ a b c : V19, G19.Adj a b → dist19 a c ≤ dist19 b c + 1 := by decide
  have hself : ∀ a : V19, dist19 a a = 0 := by decide
  intro k hw
  induction hw with
  | refl => rw [hself]
  | @step x y z _ e _ ih => have := hlip x y z e; omega

theorem G19_diam_and_sources :
    HasDiam G19 5 ∧ dist G19_connected 0 17 = 5 ∧ dist G19_connected 0 18 = 5 := by
  have hcap : ∀ u v : V19, dist19 u v ≤ 5 := by decide
  have hd17 : HasDist G19 0 17 5 := G19_dist_eq 0 17
  have hd18 : HasDist G19 0 18 5 := G19_dist_eq 0 18
  exact ⟨⟨fun u v => ⟨dist19 u v, hcap u v, G19_walk u v⟩, 0, 17, hd17⟩,
    dist_eq G19_connected hd17, dist_eq G19_connected hd18⟩

abbrev stock19 (a b : Nat) : Board V19 := supply (17 : V19) 18 (a, b)

theorem G19_single_iff (a b : Nat) :
    Solves G19 (stock19 a b) 0 ↔
      32 ≤ b ∨ (4 ≤ a ∧ 30 ≤ b) ∨ (8 ≤ a ∧ 24 ≤ b) ∨ (16 ≤ a ∧ 16 ≤ b) ∨
      (24 ≤ a ∧ 8 ≤ b) ∨ (30 ≤ a ∧ 4 ≤ b) ∨ 32 ≤ a := by
  rw [stock19, exact_one (by decide) G19_exact]; simp [menu19, fits]

theorem G19_stack_split {a b t : Nat} :
    Delivers G19 (stock19 a b) 0 (t + 1) ↔
      ∃ i j u v : Nat, i + u ≤ a ∧ j + v ≤ b ∧
        Delivers G19 (stock19 i j) 0 t ∧ Solves G19 (stock19 u v) 0 := by
  have cmp : ∀ i j u v, i + u ≤ a → j + v ≤ b →
      leBoard (addBoard (stock19 i j) (stock19 u v)) (stock19 a b) := fun i j u v l m => by
    unfold stock19; rw [supply_sum]; exact supply_le 17 18 ⟨l, m⟩
  rw [delivers_split G19]
  constructor
  · rintro ⟨A, B, s, w, q⟩
    have f := s 17; have g := s 18
    change A 17 + B 17 ≤ a at f
    simp [stock19, supply, addBoard, single, show (18 : V19) ≠ 17 by decide] at g
    have k : ∀ C : Board V19, leBoard C (stock19 a b) → leBoard C (stock19 (C 17) (C 18)) := by
      intro C c i
      by_cases p : i = 17
      · subst p; simp [stock19, supply, addBoard, single]
      by_cases e : i = 18
      · subst e; simp [stock19, supply, addBoard, single, show (18 : V19) ≠ 17 by decide]
      simpa [stock19, supply, addBoard, single, p, e] using c i
    refine ⟨A 17, A 18, B 17, B 18, f, g,
      delivers_mono G19 (k A fun i => Nat.le_trans (Nat.le_add_right _ _) (s i)) w,
      solves_mono G19 (k B fun i => Nat.le_trans (Nat.le_add_left _ _) (s i)) q⟩
  · rintro ⟨i, j, u, v, l, m, w, q⟩
    exact ⟨_, _, cmp i j u v l m, w, q⟩

private theorem G19_two_of_pairs {a b u1 v1 u2 v2 : Nat}
    (ha : u1 + u2 ≤ a) (hb : v1 + v2 ≤ b)
    (h1 : Solves G19 (stock19 u1 v1) 0) (h2 : Solves G19 (stock19 u2 v2) 0) :
    Delivers G19 (stock19 a b) 0 2 :=
  G19_stack_split.mpr ⟨u1, v1, u2, v2, ha, hb, h1, h2⟩

theorem G19_double_sided_replay :
    ¬ Solves G19 (stock19 22 15) 0 ∧
    Delivers G19 (stock19 (22 + 32) 15) 0 2 ∧
    Delivers G19 (stock19 22 (15 + 32)) 0 2 := by
  refine ⟨by rw [G19_single_iff]; decide, ?_, ?_⟩
  · exact G19_two_of_pairs (u1 := 24) (v1 := 8) (u2 := 30) (v2 := 4) (by decide) (by decide)
      (by rw [G19_single_iff]; decide) (by rw [G19_single_iff]; decide)
  · exact G19_two_of_pairs (u1 := 16) (v1 := 16) (u2 := 4) (v2 := 30) (by decide) (by decide)
      (by rw [G19_single_iff]; decide) (by rw [G19_single_iff]; decide)

theorem G19_price_one_exact :
    (∀ a b, 39 ≤ a + b → Solves G19 (stock19 a b) 0) ∧
    (∃ a b, a + b = 38 ∧ ¬ Solves G19 (stock19 a b) 0) :=
  ⟨fun _ _ h => by rw [G19_single_iff]; omega, 23, 15, rfl, by rw [G19_single_iff]; decide⟩

theorem G19_two_upper {a b : Nat} (cash : 69 ≤ a + b) : Delivers G19 (stock19 a b) 0 2 := by
  have p0 : Solves G19 (stock19 0 32) 0 := by rw [G19_single_iff]; decide
  have p1 : Solves G19 (stock19 4 30) 0 := by rw [G19_single_iff]; decide
  have p2 : Solves G19 (stock19 8 24) 0 := by rw [G19_single_iff]; decide
  have p3 : Solves G19 (stock19 16 16) 0 := by rw [G19_single_iff]; decide
  have p4 : Solves G19 (stock19 24 8) 0 := by rw [G19_single_iff]; decide
  have p5 : Solves G19 (stock19 30 4) 0 := by rw [G19_single_iff]; decide
  have p6 : Solves G19 (stock19 32 0) 0 := by rw [G19_single_iff]; decide
  by_cases h64 : 64 ≤ a; · exact G19_two_of_pairs (by omega) (by omega) p6 p6
  by_cases h62 : 62 ≤ a; · exact G19_two_of_pairs (by omega) (by omega) p5 p6
  by_cases h56 : 56 ≤ a; · exact G19_two_of_pairs (by omega) (by omega) p4 p6
  by_cases h54 : 54 ≤ a; · exact G19_two_of_pairs (by omega) (by omega) p4 p5
  by_cases h48 : 48 ≤ a; · exact G19_two_of_pairs (by omega) (by omega) p3 p6
  by_cases h46 : 46 ≤ a; · exact G19_two_of_pairs (by omega) (by omega) p3 p5
  by_cases h40 : 40 ≤ a; · exact G19_two_of_pairs (by omega) (by omega) p2 p6
  by_cases h38 : 38 ≤ a; · exact G19_two_of_pairs (by omega) (by omega) p2 p5
  by_cases h36 : 36 ≤ a; · exact G19_two_of_pairs (by omega) (by omega) p1 p6
  by_cases h32 : 32 ≤ a; · exact G19_two_of_pairs (by omega) (by omega) p0 p6
  by_cases h30 : 30 ≤ a; · exact G19_two_of_pairs (by omega) (by omega) p0 p5
  by_cases h28 : 28 ≤ a; · exact G19_two_of_pairs (by omega) (by omega) p1 p4
  by_cases h24 : 24 ≤ a; · exact G19_two_of_pairs (by omega) (by omega) p0 p4
  by_cases h20 : 20 ≤ a; · exact G19_two_of_pairs (by omega) (by omega) p1 p3
  by_cases h16 : 16 ≤ a; · exact G19_two_of_pairs (by omega) (by omega) p0 p3
  by_cases h12 : 12 ≤ a; · exact G19_two_of_pairs (by omega) (by omega) p1 p2
  by_cases h8 : 8 ≤ a;   · exact G19_two_of_pairs (by omega) (by omega) p0 p2
  by_cases h4 : 4 ≤ a;   · exact G19_two_of_pairs (by omega) (by omega) p0 p1
  exact G19_two_of_pairs (by omega) (by omega) p0 p0

theorem G19_upper_all {t a b : Nat} (ht : 2 ≤ t) (cash : 32 * t + 5 ≤ a + b) :
    Delivers G19 (stock19 a b) 0 t := by
  induction t generalizing a b with
  | zero => omega
  | succ t ih =>
    by_cases h1 : t = 1
    · subst h1; exact G19_two_upper cash
    rw [G19_stack_split]
    by_cases ha : 32 ≤ a
    · exact ⟨a - 32, b, 32, 0, by omega, by omega, ih (by omega) (by omega),
        by rw [G19_single_iff]; decide⟩
    · exact ⟨a, b - 32, 0, 32, by omega, by omega, ih (by omega) (by omega),
        by rw [G19_single_iff]; decide⟩

theorem G19_small_right {a b t : Nat} (w : Delivers G19 (stock19 a b) 0 t) (hb : b ≤ 7) :
    32 * t ≤ a + 2 ∧ (b < 4 → 32 * t ≤ a) := by
  induction t generalizing a b with
  | zero => simp
  | succ t ih =>
    obtain ⟨i, j, u, v, hi, hj, hw, hs⟩ := G19_stack_split.mp w
    have hrec := ih hw (by omega)
    rw [G19_single_iff] at hs; omega

/-- **Exact two-source price separation on `G19`:** `R_1 = 39`, while `R_t = 32t + 5`
    for every `t ≥ 2` (`R_t + 2 = R_1 + 32(t - 1)`). -/
theorem G19_price_comparison_false {t : Nat} (ht : 2 ≤ t) :
    (∀ a b, 32 * t + 5 ≤ a + b → Delivers G19 (stock19 a b) 0 t) ∧
    (∃ a b, a + b = 32 * t + 4 ∧ ¬ Delivers G19 (stock19 a b) 0 t) := by
  refine ⟨fun _ _ h => G19_upper_all ht h, 32 * t - 3, 7, by omega, fun w => ?_⟩
  have := (G19_small_right w (by decide)).1; omega

/-- **Global lower bound on `G19`:** taking `x = 13`, `r = 5`, and `8` free singletons
    `{4, 7, 8, 9, 10, 11, 16, 17}` yields `π_t(G19) ≥ 32t + 8` for every `t ≥ 1`. -/
theorem G19_global_lower {t : Nat} (ht : 0 < t) :
    32 * t + 8 ≤ piK G19_connected t := by
  let w : Board V19 := fun v =>
    ([4, 8, 16, 8, 8, 32, 16, 8, 8, 8, 8, 8, 2, 1, 2, 4, 8, 8, 8] : List Nat).getD v.val 0
  let A : Board V19 := fun v =>
    if v.val ∈ [4, 7, 8, 9, 10, 11, 16, 17] then 1 else 0
  have h1 := free_sites_price G19_connected (A := A) (w := w) (x := 13) (r := 5) (t := t)
    (by decide) (by decide) (by decide) (by decide) (by change 0 < t * 32; omega)
  have hm : mass A = 8 := by decide
  have hr : w 5 = 32 := by decide
  have h2 := piRooted_le_piK G19_connected 5 t
  rw [hm, hr] at h1; omega

/-- Every single-delivery payment from `{17, 18}` to `0` dominates a payment to every vertex `z`. -/
theorem G19_redirect {a b : Nat} (sol : Solves G19 (stock19 a b) 0) (z : V19) :
    Solves G19 (stock19 a b) z := by
  have menu : ∀ j : V19, ∀ f ∈ menu19 0, ∃ g ∈ menu19 j, fits g f := by decide
  obtain ⟨f, m, hf⟩ := (exact_one (a := (a, b)) (z := 0) (by decide) G19_exact).mp sol
  obtain ⟨g, k, hg⟩ := menu z f m
  exact (exact_one (a := (a, b)) (z := z) (by decide) G19_exact).mpr
    ⟨g, k, Nat.le_trans hg.1 hf.1, Nat.le_trans hg.2 hf.2⟩

/-- Every `t`-stack delivery from `{17, 18}` to `0` distributes to any demand `D` of mass `t`. -/
theorem G19_stack_distributes {a b : Nat} {D : Board V19}
    (win : Delivers G19 (stock19 a b) 0 (mass D)) :
    CoversDist G19 (stock19 a b) D := by
  induction n : mass D generalizing a b D with
  | zero => exact ⟨_, .refl _, fun v => by have := mass_eq_zero_iff.mp n v; omega⟩
  | succ t ih =>
    obtain ⟨z, hz⟩ := positive_site (B := D) (by omega)
    have eq : mass (decAt D z) = t := by have := mass_decAt hz; omega
    rw [n] at win
    obtain ⟨i, j, u, v, l, k, rest, hit⟩ := G19_stack_split.mp win
    have smaller := ih (a := i) (b := j) (D := decAt D z) (by rw [eq]; exact rest) eq
    have play := coversDist_add G19 smaller
      ((delivers_iff_coversDist_single G19).mp (G19_redirect hit z))
    rw [addBoard_decAt_single hz] at play
    exact coversDist_mono G19 (by unfold stock19; rw [supply_sum]; exact supply_le 17 18 ⟨l, k⟩) play

/-- **Positive Strong Target theorem on `G19` for `{17, 18}`:** arbitrary demand `D`
    (with repetitions and arbitrary support) succeeds at the global Strong Target budget. -/
theorem G19_pair_strong {C D : Board V19} (pos : 0 < mass D)
    (thin : PairStock C 17 18)
    (cash : piK G19_connected (mass D) + 1 ≤ mass C + supportSize D) :
    CoversDist G19 C D := by
  have hpeel : ∀ (n a b : Nat) (E : Board V19),
      mass E = n → 0 < n →
      (n = 1 → 39 ≤ a + b) →
      (2 ≤ n → 32 * n + 9 ≤ a + b + supportSize E) →
      CoversDist G19 (stock19 a b) E := by
    intro n
    induction n with
    | zero => intro _ _ _ _ h0; omega
    | succ n ih =>
      intro a b E hn _ h1 h2
      by_cases h0 : n = 0
      · subst h0
        obtain ⟨z, hz⟩ := positive_site (B := E) (by omega)
        have hE : E = single z 1 := (equal_of_mass (A := single z 1) (B := E)
          (fun v => by by_cases e : v = z <;> simp [single, e]; omega)
          (by rw [mass_single, hn])).symm
        rw [hE, ← delivers_iff_coversDist_single G19]
        exact G19_redirect (G19_price_one_exact.1 a b (h1 rfl)) z
      · have hmass : 32 * (n + 1) + 9 ≤ a + b + supportSize E := h2 (by omega)
        by_cases hsmall : supportSize E ≤ 4
        · exact G19_stack_distributes (G19_upper_all (by omega) (by omega))
        · -- `supportSize E ≥ 5`: since each source `17, 18` has at most `2` vertices at distance `5`,
          -- whichever source holds at least `16` pebbles can peel a near vertex for `16`,
          -- decreasing `n` by `1`, `a + b` by `16`, and `supportSize E` by at most `1`!
          have hbig : 32 ≤ a + b := by
            have := supportSize_le_mass E; omega
          have hpick : ∃ (u z : V19), (u = 17 ∨ u = 18) ∧ 16 ≤ stock19 a b u ∧
              0 < E z ∧ dist19 u z ≤ 4 := by
            by_cases ha : 16 ≤ a
            · have hfar : ∀ z : V19, dist19 17 z = 5 → z = 0 ∨ z = 12 := by decide
              have hex : ∃ z : V19, 0 < E z ∧ dist19 17 z ≤ 4 := by
                by_contra hc; push Not at hc
                have hle : leBoard (marks E) (addBoard (single 0 1) (single 12 1)) := fun z => by
                  by_cases hz : 0 < E z
                  · have h5 : dist19 17 z = 5 := by
                      have := dist_le_diam G19_connected G19_diam_and_sources.1 17 z
                      rw [dist_eq G19_connected (G19_dist_eq 17 z)] at this
                      have := hc z hz; omega
                    rcases hfar z h5 with rfl | rfl <;> simp [marks, addBoard, single, hz]
                  · simp [marks, hz]
                have := mass_mono hle; rw [mass_add, mass_single, mass_single] at this
                change supportSize E ≤ 2 at this; omega
              obtain ⟨z, hz, hd⟩ := hex
              exact ⟨17, z, .inl rfl, by simp [stock19, supply, addBoard, single, ha], hz, hd⟩
            · have hb : 16 ≤ b := by omega
              have hfar : ∀ z : V19, dist19 18 z = 5 → z = 0 ∨ z = 7 := by decide
              have hex : ∃ z : V19, 0 < E z ∧ dist19 18 z ≤ 4 := by
                by_contra hc; push Not at hc
                have hle : leBoard (marks E) (addBoard (single 0 1) (single 7 1)) := fun z => by
                  by_cases hz : 0 < E z
                  · have h5 : dist19 18 z = 5 := by
                      have := dist_le_diam G19_connected G19_diam_and_sources.1 18 z
                      rw [dist_eq G19_connected (G19_dist_eq 18 z)] at this
                      have := hc z hz; omega
                    rcases hfar z h5 with rfl | rfl <;> simp [marks, addBoard, single, hz]
                  · simp [marks, hz]
                have := mass_mono hle; rw [mass_add, mass_single, mass_single] at this
                change supportSize E ≤ 2 at this; omega
              obtain ⟨z, hz, hd⟩ := hex
              exact ⟨18, z, .inr rfl, by simp [stock19, supply, addBoard, single, hb], hz, hd⟩
          obtain ⟨u, z, hu, h16, hz, hd⟩ := hpick
          have hone : Solves G19 (single u 16) z :=
            delivers_of_walkLen G19 (G19_walk u z) (by
              simp only [single, ↓reduceIte, Nat.one_mul]
              exact Nat.pow_le_pow_right (by decide) hd)
          have hds := supportSize_decAt_ge E z
          have hdm := mass_decAt hz
          rcases hu with rfl | rfl
          · have ha16 : 16 ≤ a := by simp [stock19, supply, addBoard, single] at h16; exact h16
            have hrest := ih (a - 16) b (decAt E z) (by omega) (by omega)
              (fun _ => by have := supportSize_le_mass E; omega) (fun _ => by omega)
            have hjoin := coversDist_add G19 hrest ((delivers_iff_coversDist_single G19).mp hone)
            rw [addBoard_decAt_single hz] at hjoin
            exact coversDist_mono G19 (fun v => by
              by_cases e : v = 17
              · subst e; simp [stock19, supply, addBoard, single]; omega
              · simp [stock19, supply, addBoard, single, e]) hjoin
          · have hb16 : 16 ≤ b := by simp [stock19, supply, addBoard, single] at h16; exact h16
            have hrest := ih a (b - 16) (decAt E z) (by omega) (by omega)
              (fun _ => by have := supportSize_le_mass E; omega) (fun _ => by omega)
            have hjoin := coversDist_add G19 hrest ((delivers_iff_coversDist_single G19).mp hone)
            rw [addBoard_decAt_single hz] at hjoin
            exact coversDist_mono G19 (fun v => by
              by_cases e : v = 18
              · subst e; simp [stock19, supply, addBoard, single]; omega
              · simp [stock19, supply, addBoard, single, e]) hjoin
  rw [pair_form (by decide) thin]
  have hsum := pair_sum (by decide) thin
  have hlo := G19_global_lower pos
  exact hpeel (mass D) (C 17) (C 18) D rfl pos
    (fun hm1 => by
      have hsz : supportSize D ≤ 1 := hm1 ▸ supportSize_le_mass D
      omega)
    (fun _ => by omega)

/-! ### Part 2: Abstract payment menus (`Q = 8`, `Q = 16`, `Q = 32`) -/

abbrev Menu := List Fee

abbrev PairPay (A B : Menu) (x y : Nat) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, a.1 + b.1 ≤ x ∧ a.2 + b.2 ≤ y

def Covers (A B : Menu) (n : Nat) : Prop :=
  ∀ x y, n ≤ x + y → PairPay A B x y

def Sharp (A B : Menu) (n : Nat) : Prop :=
  Covers A B n ∧ ∀ k, Covers A B k → n ≤ k

private theorem cover_of_fin {A B : Menu} {n : Nat}
    (h : ∀ i : Fin (n + 1), PairPay A B i.val (n - i.val)) : Covers A B n := by
  intro x y hn
  obtain ⟨a, ha, b, hb, l, r⟩ := h ⟨min x n, by omega⟩
  exact ⟨a, ha, b, hb, by dsimp only at l; omega, by dsimp only at r; omega⟩

private theorem sharp_of_miss {A B : Menu} {n x y : Nat} (upper : Covers A B n)
    (eq : x + y + 1 = n) (miss : ¬ PairPay A B x y) : Sharp A B n :=
  ⟨upper, fun k p => by by_contra h; push Not at h; exact miss (p x y (by omega))⟩

def Feasible : List Menu → Nat → Nat → Prop
  | [], _, _ => True
  | M :: R, x, y => ∃ a ∈ M, a.1 ≤ x ∧ a.2 ≤ y ∧ Feasible R (x - a.1) (y - a.2)

def U8 : Menu := [(0, 8), (1, 7), (2, 6), (5, 5), (6, 2), (8, 0)]
def V8 : Menu := [(0, 8), (1, 7), (2, 6), (5, 4), (7, 1), (8, 0)]

theorem abstract_Q8 :
    (∀ a ∈ U8, 8 ≤ a.1 + a.2) ∧ (∀ a ∈ V8, 8 ≤ a.1 + a.2) ∧
    Covers U8 U8 17 ∧ Covers V8 V8 17 ∧ ¬ PairPay U8 V8 12 5 :=
  ⟨by decide, by decide, cover_of_fin (by decide), cover_of_fin (by decide), by decide⟩

def A16 : Menu := [(0, 16), (4, 14), (10, 10), (12, 6), (16, 0)]
def B16 : Menu := [(0, 16), (4, 14), (10, 8), (14, 4), (16, 0)]

abbrev Regular16 (M : Menu) : Prop :=
  (0, 16) ∈ M ∧ (16, 0) ∈ M ∧ ∀ a ∈ M,
    2 ∣ a.1 ∧ 2 ∣ a.2 ∧ (a = (16, 0) ∨ a = (0, 16) ∨ 18 ≤ a.1 + a.2)

theorem rules16 : Regular16 A16 ∧ Regular16 B16 := by decide

theorem near16 (R : List Menu) (onlyAB : ∀ M ∈ R, M = A16 ∨ M = B16)
    (x y : Nat) (small : x + y ≤ 16 * R.length + 1) :
    Feasible R x y ↔ R.length ≤ x / 16 + y / 16 := by
  induction R generalizing x y with
  | nil => simp [Feasible]
  | cons M R ih =>
    have rule : Regular16 M := by
      rcases onlyAB M (by simp) with h | h <;> [exact h.symm ▸ rules16.1; exact h.symm ▸ rules16.2]
    have tail : ∀ N ∈ R, N = A16 ∨ N = B16 := fun N h => onlyAB N (List.mem_cons_of_mem M h)
    simp only [List.length_cons] at small ⊢
    rw [Feasible]
    constructor
    · rintro ⟨a, ha, l, r, p⟩
      have kind := (rule.2.2 a ha).2.2
      have cost : 16 ≤ a.1 + a.2 := by
        rcases kind with e | e | e
        · subst e; decide
        · subst e; decide
        · omega
      have q := (ih tail (x - a.1) (y - a.2) (by omega)).mp p
      rcases kind with e | e | e
      · subst e; dsimp only at *; omega
      · subst e; dsimp only at *; omega
      · omega
    · intro g
      by_cases hx : 16 ≤ x
      · exact ⟨(16, 0), rule.2.1, hx, Nat.zero_le _, (ih tail _ _ (by omega)).mpr (by omega)⟩
      · exact ⟨(0, 16), rule.1, Nat.zero_le _, by omega, (ih tail _ _ (by omega)).mpr (by omega)⟩

theorem prices16 :
    Sharp A16 A16 37 ∧ Sharp B16 B16 37 ∧ Sharp A16 B16 39 ∧ ¬ PairPay A16 B16 25 13 := by
  refine ⟨sharp_of_miss (x := 31) (y := 5) (cover_of_fin ?_) rfl ?_,
    sharp_of_miss (x := 29) (y := 7) (cover_of_fin ?_) rfl ?_,
    sharp_of_miss (x := 25) (y := 13) (cover_of_fin ?_) rfl ?_, ?_⟩ <;> decide

/-- Neither `A16` nor `B16` is realizable as a graph frontier at common distance `4`. -/
theorem impossible16 {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    (h : Connected G) {r x y : W} (dx : dist h r x = 4) (dy : dist h r y = 4)
    (M : Menu) (which : M = A16 ∨ M = B16) :
    ¬ (∀ a b : Nat, Delivers G (addBoard (single x a) (single y b)) r 1 ↔
      ∃ p ∈ M, p.1 ≤ a ∧ p.2 ≤ b) := by
  intro rep
  obtain ⟨k, le, v, s⟩ := first_meet h dx dy
  have hk : k = 4 := by
    apply Nat.le_antisymm le
    by_contra lt; push Not at lt
    have e : 2 ^ k ∣ 8 := ⟨2 ^ (3 - k), by rw [← Nat.pow_add, show k + (3 - k) = 3 by omega]⟩
    have p := (rep 8 8).mp ((exact_split h dx dy v s (by decide)).mpr e)
    rcases which with rfl | rfl
    · exact (by decide : ¬ ∃ a ∈ A16, a.1 ≤ 8 ∧ a.2 ≤ 8) p
    · exact (by decide : ¬ ∃ a ∈ B16, a.1 ≤ 8 ∧ a.2 ≤ 8) p
  subst hk
  rcases which with rfl | rfl
  · obtain ⟨n, _, l, r'⟩ := two_sources h dx dy (by decide) le s ((rep 12 6).mpr (by decide))
    simp only [show (2 : Nat) ^ 4 = 16 by decide] at l r'; omega
  · obtain ⟨n, _, l, r'⟩ := two_sources h dx dy (by decide) le s ((rep 10 8).mpr (by decide))
    simp only [show (2 : Nat) ^ 4 = 16 by decide] at l r'; omega

def A32 : Menu := [(0, 32), (6, 30), (12, 26), (18, 24), (28, 8), (32, 0)]
def B32 : Menu := [(0, 32), (6, 30), (16, 24), (26, 18), (30, 4), (32, 0)]

abbrev Good32 (M : Menu) : Prop :=
  (0, 32) ∈ M ∧ (32, 0) ∈ M ∧ ∀ a ∈ M,
    2 ∣ a.1 ∧ 2 ∣ a.2 ∧ (a = (32, 0) ∨ a = (0, 32) ∨ 34 ≤ a.1 + a.2) ∧
    (2 * a.1 + a.2 ≥ 64 ∨ a.1 + 2 * a.2 ≥ 64)

theorem rules32 : Good32 A32 ∧ Good32 B32 := by decide

/-- Both `A32` and `B32` satisfy the numerical `two_sources` flux cone bounds at `m = k = 5`
    for every mixed list of requests. -/
theorem flux32 (R : List Menu) (onlyAB : ∀ M ∈ R, M = A32 ∨ M = B32)
    (x y : Nat) (p : Feasible R x y) :
    ∃ n : Nat, n ≤ R.length ∧ 32 * R.length ≤ x + y ∧
      x + 2 * (32 * R.length) ≤ 32 * n + 2 * (x + y) ∧
      32 * n + 32 * R.length ≤ x + (x + y) := by
  induction R generalizing x y with
  | nil => exact ⟨0, by simp, by simp, by simp; omega, by simp⟩
  | cons M R ih =>
    have rule : Good32 M := by
      rcases onlyAB M (by simp) with h | h <;> [exact h.symm ▸ rules32.1; exact h.symm ▸ rules32.2]
    have tail : ∀ N ∈ R, N = A32 ∨ N = B32 := fun N h => onlyAB N (List.mem_cons_of_mem M h)
    rw [Feasible] at p
    obtain ⟨a, ha, l, r, f⟩ := p
    obtain ⟨n, c, k, u, v⟩ := ih tail _ _ f
    simp only [List.length_cons]
    rcases (rule.2.2 a ha).2.2.2 with left | right
    · exact ⟨n + 1, by omega, by omega, by omega, by omega⟩
    · exact ⟨n, by omega, by omega, by omega, by omega⟩

theorem near32 (R : List Menu) (onlyAB : ∀ M ∈ R, M = A32 ∨ M = B32)
    (x y : Nat) (small : x + y ≤ 32 * R.length + 1) :
    Feasible R x y ↔ R.length ≤ x / 32 + y / 32 := by
  induction R generalizing x y with
  | nil => simp [Feasible]
  | cons M R ih =>
    have rule : Good32 M := by
      rcases onlyAB M (by simp) with h | h <;> [exact h.symm ▸ rules32.1; exact h.symm ▸ rules32.2]
    have tail : ∀ N ∈ R, N = A32 ∨ N = B32 := fun N h => onlyAB N (List.mem_cons_of_mem M h)
    simp only [List.length_cons] at small ⊢
    rw [Feasible]
    constructor
    · rintro ⟨a, ha, l, r, p⟩
      have kind := (rule.2.2 a ha).2.2.1
      have cost : 32 ≤ a.1 + a.2 := by
        rcases kind with e | e | e
        · subst e; decide
        · subst e; decide
        · omega
      have q := (ih tail (x - a.1) (y - a.2) (by omega)).mp p
      rcases kind with e | e | e
      · subst e; dsimp only at *; omega
      · subst e; dsimp only at *; omega
      · omega
    · intro g
      by_cases hx : 32 ≤ x
      · exact ⟨(32, 0), rule.2.1, hx, Nat.zero_le _, (ih tail _ _ (by omega)).mpr (by omega)⟩
      · exact ⟨(0, 32), rule.1, Nat.zero_le _, by omega, (ih tail _ _ (by omega)).mpr (by omega)⟩

theorem prices32 :
    Sharp A32 A32 79 ∧ Sharp B32 B32 79 ∧ Sharp A32 B32 81 ∧ ¬ PairPay A32 B32 57 23 := by
  refine ⟨sharp_of_miss (x := 55) (y := 23) (cover_of_fin ?_) rfl ?_,
    sharp_of_miss (x := 57) (y := 21) (cover_of_fin ?_) rfl ?_,
    sharp_of_miss (x := 57) (y := 23) (cover_of_fin ?_) rfl ?_, ?_⟩ <;> decide

/-- **Dyadic exchange excludes both `Q = 32` menus as graph frontiers at distance `5`:**
    `(6, 30)` forces `(8, 28)`, which neither menu admits. -/
theorem impossible32 {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    (h : Connected G) {x y r : W} (hne : x ≠ y) (dy : dist h y r = 5)
    (M : Menu) (which : M = A32 ∨ M = B32) :
    ¬ (∀ a b : Nat, Delivers G (addBoard (single x a) (single y b)) r 1 ↔
      ∃ p ∈ M, p.1 ≤ a ∧ p.2 ≤ b) := by
  intro rep
  have win := (rep 6 30).mpr (by rcases which with rfl | rfl <;> decide)
  have swap := PaperL2.Adaptive.exchange h hne dy (k := 3) (s := 2)
    (by decide) (by decide) (by decide) (by decide) win (by decide)
  have m := (rep 8 28).mp swap
  rcases which with rfl | rfl
  · exact (by decide : ¬ ∃ p ∈ A32, p.1 ≤ 8 ∧ p.2 ≤ 28) m
  · exact (by decide : ¬ ∃ p ∈ B32, p.1 ≤ 8 ∧ p.2 ≤ 28) m

end PaperL2.Separations
