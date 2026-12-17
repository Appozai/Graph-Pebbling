/-
Paper E: Clique & C_4 Block Assemblies (Theorems A & B)
(`PaperE_BlockAssemblies.lean`)

Pure Lean 4.34.1 (no Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Imports `PebblingCore`, `PaperD_TwoPebbling`, `PaperE_SquareCert`.

Contents:
  §1. Harvest function `harvest G a C`, Single-Pebble Removal Lemma (`reach_remove_one`),
      target-token exactness `harvest_add_root`, packet availability `PacketAvailable`,
      partner tests `PassesTestS` (S) & `PassesTestD` (D), and §3 amplifications (5) & (6).
  §2. Mutual-inductive rooted assembly class `BlockTree` / `BranchList` (`leaf`, `join`,
      `clique`, `twoGate`), vertex type `Option (NonRoot T)` (root = `none`), exact affine
      scalar capacity `P_T(t) = T.K + T.W * t` with dyadic `T.W = 2 ^ T.exp`, and
      `HasExactRootedPrice T.graph none 1 (T.K + 1)`.
  §3. **Theorem A (`thm_block_transfer`, `thm_block_transfer_TheoremA`)**:
      composing product transfer `(2)` and `π(G □ H, (a, b)) ≤ π(G, a) * π(H, b)` for every
      oriented two-gate / clique assembly `G` against every `(S)+(D)` partner `(H, b)`.
  §4. **Theorem B (`thm_block_tests_TheoremB`, `thm_clique_c4_product`)**:
      every clique/`C_4` assembly passes `(S)` and `(D)` at its root, using the kernel-verified
      §7 square inequalities (`thm_square_S`, `thm_square_J`), yielding
      `π(G □ H, (a, b)) ≤ π(G, a) * π(H, b)` for any two clique/`C_4` assemblies.
  §5. Companion transfer obstruction and factor certification (in `PaperE_Obstruction.lean`):
      - Literal `L11_Graph` (8 vertices, 11 edges) and `L13_Alt` (13 edges),
      - Explicit `GraphIso L13_Graph L13_Alt` (`swap01`),
      - Global Class-0 certification `π(L13_Graph, r) = 8` for all 8 roots `r : Fin 8`,
      - `π(L11_Graph, 0) = 8` and explicit mass-13 stock `X = 9 e_4 + e_3 + e_5 + e_6 + e_7`
        refuting universal scalar transfer `(2)` on `K_2 □ L11_Graph`.
-/

import PebblingCore
import PaperD_TwoPebbling
import PaperE_SquareCert

open GraphPebbling.Core
open GraphPebbling.PaperD

namespace GraphPebbling.PaperE

/-! ## 1. Harvest, Single-Pebble Removal, Partner Tests (S)/(D), and §3 Amplifications -/

section BlockAssemblyCore

noncomputable local instance (priority := low) classicalDecidable (P : Prop) : Decidable P :=
  Classical.propDecidable P

theorem total_map {α β : Type} (xs : List α) (g : α → β) (f : β → Nat) :
    total (xs.map g) f = total xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp [total, ih]

/-- Any simultaneous delivery `k` is bounded by `mass G C`. -/
theorem delivers_le_mass {V : Type} [DecidableEq V] (G : Graph V) {C : Board V} {a : V} {k : Nat}
    (h : Delivers G C a k) : k ≤ mass G C := by
  rcases h with ⟨E, hr, hEa⟩
  have h1 : E a ≤ mass G E := le_total_of_mem (f := E) (G.complete a)
  have h2 := reach_mass_le G hr
  omega

/-- Auxiliary descending search for maximum simultaneous harvest up to `bound`. -/
noncomputable def maxDeliversAux {V : Type} (G : Graph V) (a : V) (C : Board V) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if Delivers G C a (n + 1) then n + 1
    else maxDeliversAux G a C n

private theorem maxDeliversAux_delivers {V : Type} (G : Graph V) (a : V) (C : Board V) :
    ∀ b, Delivers G C a (maxDeliversAux G a C b) := by
  intro b; induction b with
  | zero => exact ⟨C, .refl C, Nat.zero_le _⟩
  | succ n ih =>
    unfold maxDeliversAux
    by_cases h : Delivers G C a (n + 1)
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]; exact h
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]; exact ih

private theorem maxDeliversAux_ge {V : Type} (G : Graph V) (a : V) (C : Board V) :
    ∀ b k, k ≤ b → Delivers G C a k → k ≤ maxDeliversAux G a C b := by
  intro b; induction b with
  | zero => intro k hk _; omega
  | succ n ih =>
    intro k hk hdel
    unfold maxDeliversAux
    by_cases h : Delivers G C a (n + 1)
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]; omega
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]
      have hne : k ≠ n + 1 := fun heq => h (heq ▸ hdel)
      exact ih k (by omega) hdel

/-- Exact maximum simultaneous harvest `h_a(C)` at target `a` on graph `G`. -/
noncomputable def harvest {V : Type} (G : Graph V) (a : V) (C : Board V) : Nat :=
  maxDeliversAux G a C (mass G C)

theorem harvest_delivers {V : Type} (G : Graph V) (a : V) (C : Board V) :
    Delivers G C a (harvest G a C) :=
  maxDeliversAux_delivers G a C (mass G C)

theorem le_harvest_of_delivers {V : Type} [DecidableEq V] (G : Graph V) {a : V} {C : Board V} {k : Nat}
    (h : Delivers G C a k) : k ≤ harvest G a C :=
  maxDeliversAux_ge G a C (mass G C) k (delivers_le_mass G h) h

theorem harvest_le_iff {V : Type} [DecidableEq V] (G : Graph V) (a : V) (C : Board V) (k : Nat) :
    harvest G a C ≤ k ↔ ¬ Delivers G C a (k + 1) := by
  constructor
  · intro hle hdel; have := le_harvest_of_delivers G hdel; omega
  · intro hnot
    by_cases h : harvest G a C ≤ k
    · exact h
    · exact absurd (delivers_le_k (harvest_delivers G a C) (by omega)) hnot
  where
    delivers_le_k {k1 k2 : Nat} (hd : Delivers G C a k1) (h : k2 ≤ k1) : Delivers G C a k2 := by
      rcases hd with ⟨E, hr, hEa⟩; exact ⟨E, hr, by omega⟩

theorem harvest_mono {V : Type} [DecidableEq V] (G : Graph V) (a : V) {A B : Board V}
    (h : leBoard A B) : harvest G a A ≤ harvest G a B :=
  le_harvest_of_delivers G (delivers_mono G h (harvest_delivers G a A))

theorem harvest_reach_le {V : Type} [DecidableEq V] (G : Graph V) (a : V) {A E : Board V}
    (hr : Reach G A E) : harvest G a E ≤ harvest G a A := by
  rcases harvest_delivers G a E with ⟨E', hr', hE'⟩
  exact le_harvest_of_delivers G ⟨E', reach_trans hr hr', hE'⟩

theorem harvest_add_ge {V : Type} [DecidableEq V] (G : Graph V) (a : V) (A B : Board V) :
    harvest G a A + harvest G a B ≤ harvest G a (addBoard A B) := by
  rcases harvest_delivers G a A with ⟨EA, hrA, hEA⟩
  rcases harvest_delivers G a B with ⟨EB, hrB, hEB⟩
  have hr : Reach G (addBoard A B) (addBoard EA EB) :=
    reach_trans (reach_add_right G B hrA) (reach_add_left G EA hrB)
  exact le_harvest_of_delivers G ⟨addBoard EA EB, hr, by unfold addBoard; omega⟩

/-- **Single-Pebble Removal Lemma:** Removing one pebble from ANY vertex `w` before a legal play
    `Reach G A E` reduces the final configuration by at most one pebble at a single vertex `z`. -/
theorem reach_remove_one {V : Type} [DecidableEq V] (G : Graph V) {A E : Board V}
    (hr : Reach G A E) :
    ∀ w : V, 1 ≤ A w →
      ∃ (z : V) (E' : Board V),
        Reach G (fun x => if x = w then A w - 1 else A x) E' ∧
        ∀ x, E x ≤ E' x + (if x = z then 1 else 0) := by
  induction hr with
  | refl =>
    intro w _
    refine ⟨w, fun x => if x = w then A w - 1 else A x, .refl _, fun x => ?_⟩
    by_cases h : x = w <;> simp [h] <;> omega
  | @tail B C _ hstep ih =>
    intro w hw
    rcases ih w hw with ⟨z, B', hrB', hB'⟩
    rcases hstep with ⟨u, v, huv, hu2, hu_eq, hv_eq, hoth⟩
    have huv_ne : u ≠ v := fun h => G.irrefl u (h ▸ huv)
    by_cases hBu : 2 ≤ B' u
    · -- Execute the same move `u → v` on `B'`!
      let C' : Board V := fun x => if x = u then B' u - 2 else if x = v then B' v + 1 else B' x
      have hst' : Step G B' C' := ⟨u, v, huv, hBu, by simp [C']; omega, by simp [C', Ne.symm huv_ne],
        fun x hxu hxv => by simp [C', hxu, hxv]⟩
      refine ⟨z, C', .tail hrB' hst', fun x => ?_⟩
      have hBx := hB' x
      by_cases hxu : x = u
      · subst hxu; simp only [C', ↓reduceIte]; omega
      · by_cases hxv : x = v
        · subst hxv; simp only [C', hxu, ↓reduceIte, hv_eq]; omega
        · simp only [C', hxu, hxv, ↓reduceIte, hoth x hxu hxv]; omega
    · -- `B' u ≤ 1` while `B u ≥ 2`, forcing `u = z`, `B u = 2`, `B' u = 1`: skip the move, shifting the deficit to `v`!
      have huz : u = z := by
        have := hB' u; by_cases h : u = z; exact h; simp [h] at this; omega
      subst huz
      refine ⟨v, B', hrB', fun x => ?_⟩
      have hBx := hB' x
      by_cases hxu : x = u
      · subst hxu; simp only [huv_ne, ↓reduceIte]; simp only [↓reduceIte] at hBx; omega
      · by_cases hxv : x = v
        · subst hxv; simp only [hv_eq, ↓reduceIte]; simp only [hxu, ↓reduceIte] at hBx; omega
        · simp only [hoth x hxu hxv, hxv, ↓reduceIte]; simp only [hxu, ↓reduceIte] at hBx; omega

/-- Removing one pebble at ANY vertex `w` lowers simultaneous harvest at `a` by at most `1`. -/
theorem harvest_add_single_le {V : Type} [DecidableEq V] (G : Graph V) (a w : V) (C : Board V) :
    harvest G a (addBoard C (single w 1)) ≤ harvest G a C + 1 := by
  rcases harvest_delivers G a (addBoard C (single w 1)) with ⟨E, hr, hEa⟩
  have hw1 : 1 ≤ addBoard C (single w 1) w := by unfold addBoard single; simp
  rcases reach_remove_one G hr w hw1 with ⟨z, E', hr', hE'⟩
  have hCeq : (fun x => if x = w then addBoard C (single w 1) w - 1 else addBoard C (single w 1) x) = C := by
    funext x; unfold addBoard single; by_cases h : x = w <;> simp [h]
  rw [hCeq] at hr'
  have h1 : E a ≤ E' a + 1 := by have := hE' a; split at this <;> omega
  have hdel : Delivers G C a (E' a) := ⟨E', hr', Nat.le_refl _⟩
  have hle := le_harvest_of_delivers G hdel
  omega

/-- **Exact Target-Token Rule (§2):** Adding `k` pebbles directly at root `a` increases `harvest G a` by exactly `k`. -/
theorem harvest_add_root {V : Type} [DecidableEq V] (G : Graph V) (a : V) (C : Board V) (k : Nat) :
    harvest G a (addBoard C (single a k)) = harvest G a C + k := by
  induction k with
  | zero =>
    have heq : addBoard C (single a 0) = C := by
      funext x; unfold addBoard single; by_cases h : x = a <;> simp [h]
    rw [heq]; omega
  | succ k ih =>
    have hsplit : addBoard C (single a (k + 1)) = addBoard (addBoard C (single a k)) (single a 1) := by
      funext x; unfold addBoard single; by_cases h : x = a <;> simp [h] <;> omega
    rw [hsplit]
    have hle := harvest_add_single_le G a a (addBoard C (single a k))
    have hge : harvest G a (addBoard C (single a k)) + 1 ≤ harvest G a (addBoard (addBoard C (single a k)) (single a 1)) := by
      have h1 : 1 ≤ harvest G a (single a 1) := le_harvest_of_delivers G ⟨single a 1, .refl _, by simp [single]⟩
      have := harvest_add_ge G a (addBoard C (single a k)) (single a 1)
      omega
    omega

theorem harvest_single_root {V : Type} [DecidableEq V] (G : Graph V) (a : V) (k : Nat) :
    harvest G a (single a k) = k := by
  have h0 : harvest G a (fun _ => 0) = 0 := by
    have := delivers_le_mass G (harvest_delivers G a (fun _ => 0))
    have hm : mass G (fun _ => 0) = 0 := total_zero_of_all_zero (fun _ _ => rfl)
    omega
  have heq : single a k = addBoard (fun _ => 0) (single a k) := by
    funext x; unfold addBoard; dsimp only; omega
  rw [heq, harvest_add_root, h0]; omega

theorem mass_eq_pairSum_add_ceilHalf {V : Type} (H : Graph V) (B : Board V) :
    mass H B = pairSum H B + ceilHalfMass H B := by
  have h1 := mass_eq_two_pairSum_add_odd H B
  have h2 := mass_add_odd_eq_two_ceilHalf H B
  omega

/-- A packet `F` is available from stock `X` on `H` iff `X` can simultaneously produce `2 * F`. -/
def PacketAvailable {V : Type} (H : Graph V) (X F : Board V) : Prop :=
  CoversDist H X (fun v => 2 * F v)

/-- Packet score `J(X, F) = |F| + 2 * o(X) - s(F)` (with `s(F) ≤ |F|` always). -/
def Jscore {V : Type} (H : Graph V) (X F : Board V) : Nat :=
  mass H F + 2 * oddCount H X - supportSize H F

theorem supportSize_le_mass {V : Type} (H : Graph V) (F : Board V) :
    supportSize H F ≤ mass H F := by
  unfold supportSize support mass
  rw [filter_len_eq_total_prop]
  apply total_le_total; intro v _; split <;> omega

theorem packetAvailable_direct {V : Type} (H : Graph V) (X : Board V) :
    PacketAvailable H X (halfFloor X) :=
  ⟨X, .refl X, fun v => by unfold halfFloor; dsimp only; omega⟩

/-- Every legal move cannot increase `pairSum`! -/
theorem step_pairSum_le {V : Type} [DecidableEq V] (H : Graph V) {A B : Board V}
    (hs : Step H A B) : pairSum H B ≤ pairSum H A := by
  rcases hs with ⟨u, v, huv, hu2, hu_eq, hv_eq, hoth⟩
  have huv_ne : u ≠ v := fun h => H.irrefl u (h ▸ huv)
  unfold pairSum
  have h1 : total H.verts (fun w => B w / 2) + total H.verts (fun w => if w = u then 1 else 0) ≤
      total H.verts (fun w => A w / 2) + total H.verts (fun w => if w = v then 1 else 0) := by
    rw [← total_add, ← total_add]
    apply total_le_total; intro w _
    by_cases hwu : w = u
    · subst hwu; simp only [↓reduceIte, huv_ne]; omega
    · by_cases hwv : w = v
      · subst hwv; simp only [hwu, ↓reduceIte]; omega
      · rw [hoth w hwu hwv]; simp [hwu, hwv]
  rw [total_ite_eq H.nodup (H.complete u) 1, total_ite_eq H.nodup (H.complete v) 1] at h1
  omega

theorem reach_pairSum_le {V : Type} [DecidableEq V] (H : Graph V) {A E : Board V}
    (hr : Reach H A E) : pairSum H E ≤ pairSum H A := by
  induction hr with
  | refl => exact Nat.le_refl _
  | tail _ hs ih => exact Nat.le_trans (step_pairSum_le H hs) ih

theorem packetAvailable_mass_le_pairSum {V : Type} [DecidableEq V] (H : Graph V) {X F : Board V}
    (hp : PacketAvailable H X F) : mass H F ≤ pairSum H X := by
  rcases hp with ⟨E, hr, hE⟩
  have h1 : mass H F ≤ pairSum H E := by
    unfold mass pairSum; apply total_le_total; intro v _; have := hE v; dsimp only at this; omega
  exact Nat.le_trans h1 (reach_pairSum_le H hr)

/-- Partner Test (S) : `h_b(X) ≤ 1 → |X| + s(X) ≤ 2q`. -/
def PassesTestS {V : Type} (H : Graph V) (b : V) (q : Nat) : Prop :=
  ∀ X : Board V, harvest H b X ≤ 1 → mass H X + supportSize H X ≤ 2 * q

/-- Partner Test (D) : `h_b(X) ≤ 3 → ∃ F, PacketAvailable ∧ |F| = f ∧ J(X, F) ≤ 2q`. -/
def PassesTestD {V : Type} (H : Graph V) (b : V) (q : Nat) : Prop :=
  ∀ X : Board V, harvest H b X ≤ 3 →
    ∃ F : Board V, PacketAvailable H X F ∧ mass H F = pairSum H X ∧ Jscore H X F ≤ 2 * q

/-- Helper: peel a board `R ≤ C` of exact mass `m ≤ mass H C`. -/
theorem peel_board_mass {V : Type} [DecidableEq V] (H : Graph V) (C : Board V) (m : Nat)
    (hm : m ≤ mass H C) :
    ∃ R : Board V, leBoard R C ∧ mass H R = m := by
  suffices h : ∀ (l : List V), l.Nodup → ∀ (m : Nat), m ≤ total l C →
      ∃ R : Board V, (∀ v, 0 < R v → v ∈ l) ∧ leBoard R C ∧ total l R = m by
    rcases h H.verts H.nodup m hm with ⟨R, _, hle, htot⟩
    exact ⟨R, hle, htot⟩
  intro l; induction l with
  | nil =>
    intro _ m hm; have hm0 : m = 0 := by simp [total] at hm; exact hm
    subst hm0; exact ⟨fun _ => 0, fun _ h => by dsimp only at h; omega, fun _ => Nat.zero_le _, rfl⟩
  | cons a t ih =>
    intro hnd m hm
    rw [List.nodup_cons] at hnd; rw [total_cons] at hm
    let take := min m (C a)
    have htake : take ≤ m ∧ take ≤ C a := ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩
    rcases ih hnd.2 (m - take) (by omega) with ⟨Rt, hsupp, hle, htot⟩
    let R : Board V := fun v => if v = a then take else Rt v
    refine ⟨R, ?_, ?_, ?_⟩
    · intro v hv; dsimp only [R] at hv
      by_cases hva : v = a
      · subst hva; exact List.mem_cons_self ..
      · simp only [hva, ↓reduceIte] at hv; exact List.mem_cons_of_mem a (hsupp v hv)
    · intro v; dsimp only [R]; by_cases hva : v = a
      · subst hva; simp only [↓reduceIte]; omega
      · simp only [hva, ↓reduceIte]; exact hle v
    · rw [total_cons]; dsimp only [R]; simp only [↓reduceIte]
      have hcon : total t (fun v => if v = a then take else Rt v) = total t Rt :=
        total_congr (fun v hv => by have hne : v ≠ a := fun h => hnd.1 (h ▸ hv); simp [hne])
      rw [hcon]; omega

/-- **§3 Amplification of Test (S) — Equation (5):**
    For EVERY `j ≥ 1`, `PassesTestS H b q` (with `H.order ≤ q` and `HasRootedUpper H b 1 q`)
    implies `harvest H b X ≤ j → mass H X + supportSize H X ≤ (j + 1) * q`! -/
theorem thm_block_amp_S {V : Type} [DecidableEq V] (H : Graph V) (b : V) (q : Nat)
    (hord : H.order ≤ q) (hprice : HasRootedUpper H b 1 q) (hS : PassesTestS H b q) :
    ∀ j : Nat, 1 ≤ j → ∀ X : Board V, harvest H b X ≤ j →
      mass H X + supportSize H X ≤ (j + 1) * q := by
  intro j; induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro _ X hX
    cases j with
    | zero =>
      have := hS X hX; omega
    | succ j' =>
      apply Classical.byContradiction; intro hgt
      -- Set aside 1 per occupied site: `X_base v = min (X v) 1`, `X_rem v = X v - X_base v`.
      let X_base : Board V := fun v => if 0 < X v then 1 else 0
      let X_rem : Board V := fun v => X v - X_base v
      have hbase_mass : mass H X_base = supportSize H X := by
        unfold mass supportSize support; rw [filter_len_eq_total_prop]
      have hsplit_X : ∀ v, X_base v + X_rem v = X v := fun v => by
        dsimp only [X_base, X_rem]; split <;> omega
      have hrem_mass : mass H X_rem + supportSize H X = mass H X := by
        rw [← hbase_mass]; unfold mass; rw [← total_add]
        exact total_congr (fun v _ => by have := hsplit_X v; omega)
      have hs_le : supportSize H X ≤ q := by
        have h1 : supportSize H X ≤ H.order := by
          unfold supportSize support Graph.order; rw [filter_len_eq_total_prop]
          have hle := total_le_total (xs := H.verts) (f := fun v => if 0 < X v then 1 else 0) (g := fun _ => 1) (fun _ _ => by split <;> omega)
          rw [total_const] at hle; omega
        omega
      have hrem_ge_q : q ≤ mass H X_rem := by
        have hmul : (j' + 1 + 1 + 1) * q = (j' + 1) * q + 2 * q := by rw [← Nat.add_mul]
        have hqle : q ≤ (j' + 1) * q := Nat.le_mul_of_pos_left q (by omega)
        omega
      rcases peel_board_mass H X_rem q hrem_ge_q with ⟨G1, hG1_le, hG1_mass⟩
      let X_left : Board V := fun v => X v - G1 v
      have hX_eq : addBoard X_left G1 = X := by
        funext v; unfold addBoard; dsimp only [X_left]
        have h1 := hG1_le v; have h2 := hsplit_X v; omega
      have hG1_win : 1 ≤ harvest H b G1 :=
        le_harvest_of_delivers H (hprice G1 (by omega))
      have hleft_h : harvest H b X_left ≤ j' + 1 := by
        have hge := harvest_add_ge H b X_left G1
        rw [hX_eq] at hge; omega
      have hleft_supp : supportSize H X_left = supportSize H X := by
        unfold supportSize support; rw [filter_len_eq_total_prop, filter_len_eq_total_prop]
        apply total_congr; intro v _
        dsimp only [X_left]
        have h1 := hG1_le v; have h2 := hsplit_X v; dsimp only [X_base, X_rem] at h1 h2
        by_cases h0 : 0 < X v <;> simp [h0] at h1 h2 ⊢ <;> omega
      have hleft_mass : mass H X_left + q = mass H X := by
        rw [← hG1_mass]; unfold mass; rw [← total_add]
        exact total_congr (fun v _ => by have := congrFun hX_eq v; unfold addBoard at this; exact this)
      have hih := ih (by omega) X_left hleft_h
      rw [hleft_supp] at hih
      have hmul : (j' + 1 + 1 + 1) * q = (j' + 1 + 1) * q + q := by rw [Nat.succ_mul]
      omega

/-- Consequence of (5): `Q(X) = ceilHalfMass H X ≤ (harvest H b X / 2 + 1) * q` for ALL `X`! -/
theorem thm_block_Q_bound {V : Type} [DecidableEq V] (H : Graph V) (b : V) (q : Nat)
    (hord : H.order ≤ q) (hprice : HasRootedUpper H b 1 q) (hS : PassesTestS H b q)
    (X : Board V) :
    ceilHalfMass H X ≤ (harvest H b X / 2 + 1) * q := by
  let j := 2 * (harvest H b X / 2) + 1
  have hj1 : 1 ≤ j := by dsimp only [j]; omega
  have hXj : harvest H b X ≤ j := by dsimp only [j]; omega
  have h5 := thm_block_amp_S H b q hord hprice hS j hj1 X hXj
  have h2Q : 2 * ceilHalfMass H X ≤ mass H X + supportSize H X := by
    have hmo := mass_add_odd_eq_two_ceilHalf H X
    have ho := odd_le_support H X
    omega
  have hj2 : (j + 1) * q = 2 * ((harvest H b X / 2 + 1) * q) := by
    dsimp only [j]
    have : (2 * (harvest H b X / 2) + 1 + 1) = 2 * (harvest H b X / 2 + 1) := by omega
    rw [this, Nat.mul_assoc]
  omega

/-- **§3 Amplification of Test (D) — Equation (6):**
    For EVERY `k ≥ 1`, `PassesTestD H b q` (with `H.order ≤ q` and `HasRootedUpper H b 1 q`)
    implies `harvest H b X ≤ 2*k + 1 → ∃ F, PacketAvailable H X F ∧ mass H F = pairSum H X ∧ Jscore H X F ≤ (k + 1) * q`! -/
theorem thm_block_amp_D {V : Type} [DecidableEq V] (H : Graph V) (b : V) (q : Nat)
    (hord : H.order ≤ q) (hprice : HasRootedUpper H b 1 q) (hD : PassesTestD H b q) :
    ∀ k : Nat, 1 ≤ k → ∀ X : Board V, harvest H b X ≤ 2 * k + 1 →
      ∃ F : Board V, PacketAvailable H X F ∧ mass H F = pairSum H X ∧ Jscore H X F ≤ (k + 1) * q := by
  intro k hk X hX
  have ho_le : oddCount H X ≤ q := by
    have h1 : oddCount H X ≤ H.order := by
      unfold oddCount Graph.order; rw [filter_len_eq_total_prop]
      have hle := total_le_total (xs := H.verts) (f := fun v => if X v % 2 = 1 then 1 else 0) (g := fun _ => 1) (fun _ _ => by split <;> omega)
      rw [total_const] at hle; omega
    omega
  by_cases hf : pairSum H X < (k - 1) * q
  · -- Direct half-floor packet suffices since `J ≤ f + 2*o ≤ (k-1)*q - 1 + 2*q ≤ (k+1)*q`!
    refine ⟨halfFloor X, packetAvailable_direct H X, rfl, ?_⟩
    unfold Jscore
    have hm : mass H (halfFloor X) = pairSum H X := rfl
    have hk_eq : (k - 1) * q + 2 * q = (k + 1) * q := by
      have : (k - 1) + 2 = k + 1 := by omega
      rw [← Nat.add_mul, this]
    omega
  · -- Peel `2 * ((k - 1) * q)` pebbles as `(k - 1) * q` pairs (`E2 = 2 * P_rem`)!
    rcases trim_board H (halfFloor X) ((k - 1) * q) (by change (k - 1) * q ≤ pairSum H X; omega) with ⟨P_rem, hP_le, hP_mass⟩
    let E2 : Board V := fun v => 2 * P_rem v
    let X_res : Board V := fun v => X v - E2 v
    have hsplit : addBoard X_res E2 = X := by
      funext v; unfold addBoard; dsimp only [X_res, E2]; have := hP_le v; unfold halfFloor at this; omega
    -- `E2` has mass `2 * (k - 1) * q` so delivers at least `2 * (k - 1)` to `b`!
    have hE2_del : ∀ m : Nat, ∀ B : Board V, m * q ≤ mass H B → m ≤ harvest H b B := by
      intro m; induction m with
      | zero => intro _ _; exact Nat.zero_le _
      | succ m ih =>
        intro B hBm
        have hqle : q ≤ mass H B := by
          have : 1 * q ≤ (m + 1) * q := Nat.mul_le_mul_right q (by omega)
          omega
        rcases peel_board_mass H B q hqle with ⟨B1, hB1_le, hB1_m⟩
        let B2 : Board V := fun v => B v - B1 v
        have hBeq : addBoard B2 B1 = B := by
          funext v; unfold addBoard; dsimp only [B2]; have := hB1_le v; omega
        have hB2_m : mass H B2 + q = mass H B := by
          rw [← hB1_m]; unfold mass; rw [← total_add]
          exact total_congr (fun v _ => by have := congrFun hBeq v; unfold addBoard at this; exact this)
        have h1 : 1 ≤ harvest H b B1 := le_harvest_of_delivers H (hprice B1 (by omega))
        have h2 : m ≤ harvest H b B2 := ih B2 (by rw [Nat.succ_mul] at hBm; omega)
        have hadd := harvest_add_ge H b B2 B1
        rw [hBeq] at hadd; omega
    have hE2_mass : mass H E2 = (2 * (k - 1)) * q := by
      unfold mass; dsimp only [E2]; rw [total_scale_left]
      have : mass H P_rem = (k - 1) * q := hP_mass
      unfold mass at this; rw [this, Nat.mul_assoc]
    have hE2_h : 2 * (k - 1) ≤ harvest H b E2 := hE2_del (2 * (k - 1)) E2 (by omega)
    have hres_h : harvest H b X_res ≤ 3 := by
      have hadd := harvest_add_ge H b X_res E2
      rw [hsplit] at hadd; omega
    rcases hD X_res hres_h with ⟨F_res, hF_avail, hF_mass, hF_J⟩
    -- Restore `P_rem` unchanged: `F := addBoard F_res P_rem`!
    let F : Board V := addBoard F_res P_rem
    have hF_avail' : PacketAvailable H X F := by
      rcases hF_avail with ⟨E_res, hr_res, hE_res⟩
      refine ⟨addBoard E_res E2, ?_, fun v => ?_⟩
      · rw [← hsplit]; exact reach_add_right H E2 hr_res
      · unfold addBoard; dsimp only [F, E2, addBoard]; have := hE_res v; dsimp only at this; omega
    have hodd_eq : oddCount H X_res = oddCount H X := by
      unfold oddCount; rw [filter_len_eq_total_prop, filter_len_eq_total_prop]
      apply total_congr; intro v _
      dsimp only [X_res, E2]; have := hP_le v; unfold halfFloor at this
      have : (X v - 2 * P_rem v) % 2 = X v % 2 := by omega
      simp [this]
    have hpair_split : pairSum H X_res + (k - 1) * q = pairSum H X := by
      rw [← hP_mass]; unfold pairSum mass; rw [← total_add]
      apply total_congr; intro v _; dsimp only [X_res, E2]; have := hP_le v; unfold halfFloor at this; omega
    have hF_mass' : mass H F = pairSum H X := by
      change mass H (addBoard F_res P_rem) = pairSum H X
      rw [mass_add]; omega
    have hsupp_le : supportSize H F_res ≤ supportSize H F := by
      unfold supportSize support; rw [filter_len_eq_total_prop, filter_len_eq_total_prop]
      apply total_le_total; intro v _; dsimp only [F, addBoard]
      by_cases h : 0 < F_res v
      · have h2 : 0 < F_res v + P_rem v := by omega
        simp [h, h2]
      · simp [h]
    refine ⟨F, hF_avail', hF_mass', ?_⟩
    unfold Jscore at hF_J ⊢
    have hsf1 := supportSize_le_mass H F_res
    have hsf2 := supportSize_le_mass H F
    have hk_eq : 2 * q + (k - 1) * q = (k + 1) * q := by
      have : 2 + (k - 1) = k + 1 := by omega
      rw [← Nat.add_mul, this]
    omega

/-! ## 2. Rooted Clique / Two-Gate Assembly AST (`BlockTree` / `BranchList`) -/

mutual
  /-- Rooted assembly built inductively from single vertices (`leaf`), wedges at the root (`join`),
      clique attachments `K_{m+1}` (`clique`), and two-gate blocks `K_{2, m+1}` (`twoGate`).
      Every `twoGate (.one o) g₁ g₂` is a chordless square `C_4`; every `clique (.one c)` is a bridge `K_2`. -/
  inductive BlockTree : Type where
    | leaf : BlockTree
    | join : BlockTree → BlockTree → BlockTree
    | clique : BranchList → BlockTree
    | twoGate : BranchList → BlockTree → BlockTree → BlockTree

  /-- Nonempty list of child assemblies inside a `clique` or opposite side of a `twoGate` block. -/
  inductive BranchList : Type where
    | one : BlockTree → BranchList
    | cons : BlockTree → BranchList → BranchList
end

mutual
  /-- Predicate restricting `BlockTree` to clique (`K_{m+1}`) and square (`C_4`) blocks only. -/
  def IsCliqueC4 : BlockTree → Prop
    | .leaf => True
    | .join T₁ T₂ => IsCliqueC4 T₁ ∧ IsCliqueC4 T₂
    | .clique bs => IsCliqueC4List bs
    | .twoGate (.one o) g₁ g₂ => IsCliqueC4 o ∧ IsCliqueC4 g₁ ∧ IsCliqueC4 g₂
    | .twoGate (.cons _ _) _ _ => False

  def IsCliqueC4List : BranchList → Prop
    | .one T => IsCliqueC4 T
    | .cons T bs => IsCliqueC4 T ∧ IsCliqueC4List bs
end

/-! ### Non-Root Vertex Types `NonRoot T` and `LVert bs` (`Vert T := Option (NonRoot T)`, root = `none`) -/

mutual
  def NonRoot : BlockTree → Type
    | .leaf => Empty
    | .join T₁ T₂ => NonRoot T₁ ⊕ NonRoot T₂
    | .clique bs => LVert bs
    | .twoGate opps g₁ g₂ => LVert opps ⊕ (Option (NonRoot g₁) ⊕ Option (NonRoot g₂))

  def LVert : BranchList → Type
    | .one T => Option (NonRoot T)
    | .cons T bs => Option (NonRoot T) ⊕ LVert bs
end

abbrev BVert (T : BlockTree) : Type := Option (NonRoot T)

private def decEqOpt {α : Type} (d : DecidableEq α) : DecidableEq (Option α)
  | none, none => isTrue rfl
  | none, some _ => isFalse (fun h => by cases h)
  | some _, none => isFalse (fun h => by cases h)
  | some a, some b => match d a b with
    | isTrue h => isTrue (congrArg some h)
    | isFalse h => isFalse (fun hc => h (Option.some.inj hc))

private def decEqSum {α β : Type} (d1 : DecidableEq α) (d2 : DecidableEq β) : DecidableEq (α ⊕ β)
  | Sum.inl a, Sum.inl b => match d1 a b with
    | isTrue h => isTrue (congrArg Sum.inl h)
    | isFalse h => isFalse (fun hc => h (Sum.inl.inj hc))
  | Sum.inr a, Sum.inr b => match d2 a b with
    | isTrue h => isTrue (congrArg Sum.inr h)
    | isFalse h => isFalse (fun hc => h (Sum.inr.inj hc))
  | Sum.inl _, Sum.inr _ => isFalse (fun h => by cases h)
  | Sum.inr _, Sum.inl _ => isFalse (fun h => by cases h)

mutual
  def decEqNonRoot : (T : BlockTree) → (u v : NonRoot T) → Decidable (u = v)
    | .leaf, u, _ => Empty.elim u
    | .join T₁ T₂, u, v => decEqSum (decEqNonRoot T₁) (decEqNonRoot T₂) u v
    | .clique bs, u, v => decEqLVert bs u v
    | .twoGate opps g₁ g₂, u, v =>
      decEqSum (decEqLVert opps) (decEqSum (decEqOpt (decEqNonRoot g₁)) (decEqOpt (decEqNonRoot g₂))) u v

  def decEqLVert : (bs : BranchList) → (u v : LVert bs) → Decidable (u = v)
    | .one T, u, v => decEqOpt (decEqNonRoot T) u v
    | .cons T bs, u, v => decEqSum (decEqOpt (decEqNonRoot T)) (decEqLVert bs) u v
end

instance instDecEqNonRoot (T : BlockTree) : DecidableEq (NonRoot T) := decEqNonRoot T
instance instDecEqLVert (bs : BranchList) : DecidableEq (LVert bs) := decEqLVert bs

/-! ### Exact Dyadic Affine Parameters `(K, exp, W = 2 ^ exp)` -/

mutual
  def BlockTree.exp : BlockTree → Nat
    | .leaf => 0
    | .join T₁ T₂ => max T₁.exp T₂.exp
    | .clique bs => bs.maxExp + 1
    | .twoGate opps g₁ g₂ => max (max g₁.exp g₂.exp + 1) (opps.maxExp + 2)

  def BranchList.maxExp : BranchList → Nat
    | .one T => T.exp
    | .cons T bs => max T.exp bs.maxExp
end

def BlockTree.W (T : BlockTree) : Nat := 2 ^ T.exp

def BranchList.maxW (bs : BranchList) : Nat := 2 ^ bs.maxExp

mutual
  def BranchList.sumW : BranchList → Nat
    | .one T => T.W
    | .cons T bs => T.W + bs.sumW
end

mutual
  def BlockTree.K : BlockTree → Nat
    | .leaf => 0
    | .join T₁ T₂ => T₁.K + T₂.K
    | .clique bs => bs.sumK + bs.sumW
    | .twoGate opps g₁ g₂ =>
        opps.sumK + g₁.K + g₂.K + opps.sumW + max (g₁.W + g₂.W) (2 * opps.maxW)

  def BranchList.sumK : BranchList → Nat
    | .one T => T.K
    | .cons T bs => T.K + bs.sumK
end

def BranchList.len : BranchList → Nat
  | .one _ => 1
  | .cons _ bs => 1 + bs.len

theorem BlockTree.K_leaf : BlockTree.leaf.K = 0 := rfl
theorem BlockTree.K_join (T₁ T₂ : BlockTree) : (BlockTree.join T₁ T₂).K = T₁.K + T₂.K := rfl
theorem BlockTree.K_clique (bs : BranchList) : (BlockTree.clique bs).K = bs.sumK + bs.sumW := rfl
theorem BlockTree.K_twoGate (opps : BranchList) (g₁ g₂ : BlockTree) :
    (BlockTree.twoGate opps g₁ g₂).K =
      opps.sumK + g₁.K + g₂.K + opps.sumW + max (g₁.W + g₂.W) (2 * opps.maxW) := rfl
theorem BlockTree.W_leaf : BlockTree.leaf.W = 1 := rfl
theorem BranchList.sumK_one (T : BlockTree) : (BranchList.one T).sumK = T.K := rfl
theorem BranchList.sumK_cons (T : BlockTree) (bs : BranchList) : (BranchList.cons T bs).sumK = T.K + bs.sumK := rfl
theorem BranchList.sumW_one (T : BlockTree) : (BranchList.one T).sumW = T.W := rfl
theorem BranchList.sumW_cons (T : BlockTree) (bs : BranchList) : (BranchList.cons T bs).sumW = T.W + bs.sumW := rfl
theorem BranchList.maxW_one (T : BlockTree) : (BranchList.one T).maxW = T.W := rfl

theorem BranchList.maxW_eq_max_cons (T : BlockTree) (bs : BranchList) :
    (BranchList.cons T bs).maxW = max T.W bs.maxW := by
  change 2 ^ max T.exp bs.maxExp = max (2 ^ T.exp) (2 ^ bs.maxExp)
  by_cases h : T.exp ≤ bs.maxExp
  · have hp := Nat.pow_le_pow_right (n := 2) (by omega : 1 ≤ 2) h
    rw [Nat.max_eq_right h, Nat.max_eq_right hp]
  · have h2 : bs.maxExp ≤ T.exp := by omega
    have hp := Nat.pow_le_pow_right (n := 2) (by omega : 1 ≤ 2) h2
    rw [Nat.max_eq_left h2, Nat.max_eq_left hp]

theorem BlockTree.W_join (T₁ T₂ : BlockTree) :
    (BlockTree.join T₁ T₂).W = max T₁.W T₂.W := by
  change 2 ^ max T₁.exp T₂.exp = max (2 ^ T₁.exp) (2 ^ T₂.exp)
  by_cases h : T₁.exp ≤ T₂.exp
  · have hp := Nat.pow_le_pow_right (n := 2) (by omega : 1 ≤ 2) h
    rw [Nat.max_eq_right h, Nat.max_eq_right hp]
  · have h2 : T₂.exp ≤ T₁.exp := by omega
    have hp := Nat.pow_le_pow_right (n := 2) (by omega : 1 ≤ 2) h2
    rw [Nat.max_eq_left h2, Nat.max_eq_left hp]

theorem BlockTree.W_clique (bs : BranchList) :
    (BlockTree.clique bs).W = 2 * bs.maxW := by
  change 2 ^ (bs.maxExp + 1) = 2 * 2 ^ bs.maxExp; rw [Nat.pow_succ]; omega

theorem BlockTree.W_twoGate (opps : BranchList) (g₁ g₂ : BlockTree) :
    (BlockTree.twoGate opps g₁ g₂).W = max (max (2 * g₁.W) (2 * g₂.W)) (4 * opps.maxW) := by
  change 2 ^ max (max g₁.exp g₂.exp + 1) (opps.maxExp + 2) = max (max (2 * 2 ^ g₁.exp) (2 * 2 ^ g₂.exp)) (4 * 2 ^ opps.maxExp)
  have h1 : 2 ^ (max g₁.exp g₂.exp + 1) = max (2 * 2 ^ g₁.exp) (2 * 2 ^ g₂.exp) := by
    rw [Nat.pow_succ]
    by_cases h : g₁.exp ≤ g₂.exp
    · rw [Nat.max_eq_right h]
      have hp := Nat.pow_le_pow_right (n := 2) (by omega : 1 ≤ 2) h; omega
    · rw [Nat.max_eq_left (by omega : g₂.exp ≤ g₁.exp)]
      have hp := Nat.pow_le_pow_right (n := 2) (by omega : 1 ≤ 2) (by omega : g₂.exp ≤ g₁.exp); omega
  have h2 : 2 ^ (opps.maxExp + 2) = 4 * 2 ^ opps.maxExp := by rw [Nat.pow_add]; omega
  by_cases h : max g₁.exp g₂.exp + 1 ≤ opps.maxExp + 2
  · rw [Nat.max_eq_right h]
    have hp := Nat.pow_le_pow_right (n := 2) (by omega : 1 ≤ 2) h; omega
  · have hge : opps.maxExp + 2 ≤ max g₁.exp g₂.exp + 1 := by omega
    rw [Nat.max_eq_left hge]
    have hp := Nat.pow_le_pow_right (n := 2) (by omega : 1 ≤ 2) hge; omega

theorem BlockTree.W_pos (T : BlockTree) : 1 ≤ T.W := Nat.one_le_pow _ _ (by omega)
theorem BranchList.maxW_pos (bs : BranchList) : 1 ≤ bs.maxW := Nat.one_le_pow _ _ (by omega)

theorem BranchList.maxW_le_sumW : ∀ bs : BranchList, bs.maxW ≤ bs.sumW
  | .one T => Nat.le_refl _
  | .cons T bs => by
    rw [BranchList.maxW_eq_max_cons]; unfold BranchList.sumW
    have := BranchList.maxW_le_sumW bs; have := T.W_pos; omega

/-! ### Exact Adjacency & Vertex Lists for `BlockTree.graph` -/

mutual
  /-- Predicate recognizing the child root vertex inside `LVert bs`. -/
  def isBranchRoot : (bs : BranchList) → LVert bs → Bool
    | .one _, none => true
    | .one _, some _ => false
    | .cons _ _, Sum.inl none => true
    | .cons _ _, Sum.inl (some _) => false
    | .cons _ bs, Sum.inr v => isBranchRoot bs v

  /-- Internal adjacency inside a `BlockTree` (on `BVert T = Option (NonRoot T)`). -/
  def blockAdj : (T : BlockTree) → BVert T → BVert T → Bool
    | .leaf, _, _ => false
    | .join _ _, none, none => false
    | .join T₁ _, none, some (Sum.inl v) => blockAdj T₁ none (some v)
    | .join _ T₂, none, some (Sum.inr v) => blockAdj T₂ none (some v)
    | .join T₁ _, some (Sum.inl v), none => blockAdj T₁ (some v) none
    | .join _ T₂, some (Sum.inr v), none => blockAdj T₂ (some v) none
    | .join T₁ _, some (Sum.inl u), some (Sum.inl v) => blockAdj T₁ (some u) (some v)
    | .join _ T₂, some (Sum.inr u), some (Sum.inr v) => blockAdj T₂ (some u) (some v)
    | .join _ _, some (Sum.inl _), some (Sum.inr _) => false
    | .join _ _, some (Sum.inr _), some (Sum.inl _) => false
    | .clique _, none, none => false
    | .clique bs, none, some v => isBranchRoot bs v
    | .clique bs, some u, none => isBranchRoot bs u
    | .clique bs, some u, some v => listCliqueAdj bs u v
    | .twoGate _ _ _, none, none => false
    | .twoGate _ _ _, none, some (Sum.inl _) => false
    | .twoGate _ _ _, none, some (Sum.inr (Sum.inl v)) => v.isNone
    | .twoGate _ _ _, none, some (Sum.inr (Sum.inr v)) => v.isNone
    | .twoGate _ _ _, some (Sum.inl _), none => false
    | .twoGate _ _ _, some (Sum.inr (Sum.inl u)), none => u.isNone
    | .twoGate _ _ _, some (Sum.inr (Sum.inr u)), none => u.isNone
    | .twoGate opps _ _, some (Sum.inl u), some (Sum.inl v) => listDisjAdj opps u v
    | .twoGate opps _ _, some (Sum.inl u), some (Sum.inr (Sum.inl v)) => isBranchRoot opps u && v.isNone
    | .twoGate opps _ _, some (Sum.inl u), some (Sum.inr (Sum.inr v)) => isBranchRoot opps u && v.isNone
    | .twoGate opps _ _, some (Sum.inr (Sum.inl u)), some (Sum.inl v) => u.isNone && isBranchRoot opps v
    | .twoGate opps _ _, some (Sum.inr (Sum.inr u)), some (Sum.inl v) => u.isNone && isBranchRoot opps v
    | .twoGate _ g₁ _, some (Sum.inr (Sum.inl u)), some (Sum.inr (Sum.inl v)) => blockAdj g₁ u v
    | .twoGate _ _ g₂, some (Sum.inr (Sum.inr u)), some (Sum.inr (Sum.inr v)) => blockAdj g₂ u v
    | .twoGate _ _ _, some (Sum.inr (Sum.inl _)), some (Sum.inr (Sum.inr _)) => false
    | .twoGate _ _ _, some (Sum.inr (Sum.inr _)), some (Sum.inr (Sum.inl _)) => false

  /-- Adjacency on `LVert bs` with clique edges between distinct child roots! -/
  def listCliqueAdj : (bs : BranchList) → LVert bs → LVert bs → Bool
    | .one T, u, v => blockAdj T u v
    | .cons T _, Sum.inl u, Sum.inl v => blockAdj T u v
    | .cons _ bs, Sum.inr u, Sum.inr v => listCliqueAdj bs u v
    | .cons _ bs, Sum.inl none, Sum.inr v => isBranchRoot bs v
    | .cons _ _, Sum.inl (some _), Sum.inr _ => false
    | .cons _ bs, Sum.inr u, Sum.inl none => isBranchRoot bs u
    | .cons _ _, Sum.inr _, Sum.inl (some _) => false

  /-- Disjoint-union adjacency on `LVert bs` (no cross edges between opposite branches in `twoGate`). -/
  def listDisjAdj : (bs : BranchList) → LVert bs → LVert bs → Bool
    | .one T, u, v => blockAdj T u v
    | .cons T _, Sum.inl u, Sum.inl v => blockAdj T u v
    | .cons _ bs, Sum.inr u, Sum.inr v => listDisjAdj bs u v
    | .cons _ _, Sum.inl _, Sum.inr _ => false
    | .cons _ _, Sum.inr _, Sum.inl _ => false
end

mutual
  theorem blockAdj_irrefl : ∀ (T : BlockTree) (u : BVert T), blockAdj T u u = false
    | .leaf, _ => rfl
    | .join _ _, none => rfl
    | .join T₁ _, some (Sum.inl u) => blockAdj_irrefl T₁ (some u)
    | .join _ T₂, some (Sum.inr u) => blockAdj_irrefl T₂ (some u)
    | .clique _, none => rfl
    | .clique bs, some u => listCliqueAdj_irrefl bs u
    | .twoGate _ _ _, none => rfl
    | .twoGate opps _ _, some (Sum.inl u) => listDisjAdj_irrefl opps u
    | .twoGate _ g₁ _, some (Sum.inr (Sum.inl u)) => blockAdj_irrefl g₁ u
    | .twoGate _ _ g₂, some (Sum.inr (Sum.inr u)) => blockAdj_irrefl g₂ u

  theorem listCliqueAdj_irrefl : ∀ (bs : BranchList) (u : LVert bs), listCliqueAdj bs u u = false
    | .one T, u => blockAdj_irrefl T u
    | .cons T _, Sum.inl u => blockAdj_irrefl T u
    | .cons _ bs, Sum.inr u => listCliqueAdj_irrefl bs u

  theorem listDisjAdj_irrefl : ∀ (bs : BranchList) (u : LVert bs), listDisjAdj bs u u = false
    | .one T, u => blockAdj_irrefl T u
    | .cons T _, Sum.inl u => blockAdj_irrefl T u
    | .cons _ bs, Sum.inr u => listDisjAdj_irrefl bs u
end

mutual
  theorem blockAdj_symm : ∀ (T : BlockTree) (u v : BVert T), blockAdj T u v = blockAdj T v u
    | .leaf, _, _ => rfl
    | .join _ _, none, none => rfl
    | .join T₁ _, none, some (Sum.inl v) => blockAdj_symm T₁ none (some v)
    | .join _ T₂, none, some (Sum.inr v) => blockAdj_symm T₂ none (some v)
    | .join T₁ _, some (Sum.inl u), none => blockAdj_symm T₁ (some u) none
    | .join _ T₂, some (Sum.inr u), none => blockAdj_symm T₂ (some u) none
    | .join T₁ _, some (Sum.inl u), some (Sum.inl v) => blockAdj_symm T₁ (some u) (some v)
    | .join _ T₂, some (Sum.inr u), some (Sum.inr v) => blockAdj_symm T₂ (some u) (some v)
    | .join _ _, some (Sum.inl _), some (Sum.inr _) => rfl
    | .join _ _, some (Sum.inr _), some (Sum.inl _) => rfl
    | .clique _, none, none => rfl
    | .clique _, none, some _ => rfl
    | .clique _, some _, none => rfl
    | .clique bs, some u, some v => listCliqueAdj_symm bs u v
    | .twoGate _ _ _, none, none => rfl
    | .twoGate _ _ _, none, some (Sum.inl _) => rfl
    | .twoGate _ _ _, none, some (Sum.inr (Sum.inl _)) => rfl
    | .twoGate _ _ _, none, some (Sum.inr (Sum.inr _)) => rfl
    | .twoGate _ _ _, some (Sum.inl _), none => rfl
    | .twoGate _ _ _, some (Sum.inr (Sum.inl _)), none => rfl
    | .twoGate _ _ _, some (Sum.inr (Sum.inr _)), none => rfl
    | .twoGate opps _ _, some (Sum.inl u), some (Sum.inl v) => listDisjAdj_symm opps u v
    | .twoGate opps _ _, some (Sum.inl u), some (Sum.inr (Sum.inl v)) => Bool.and_comm (isBranchRoot opps u) v.isNone
    | .twoGate opps _ _, some (Sum.inl u), some (Sum.inr (Sum.inr v)) => Bool.and_comm (isBranchRoot opps u) v.isNone
    | .twoGate opps _ _, some (Sum.inr (Sum.inl u)), some (Sum.inl v) => Bool.and_comm u.isNone (isBranchRoot opps v)
    | .twoGate opps _ _, some (Sum.inr (Sum.inr u)), some (Sum.inl v) => Bool.and_comm u.isNone (isBranchRoot opps v)
    | .twoGate _ g₁ _, some (Sum.inr (Sum.inl u)), some (Sum.inr (Sum.inl v)) => blockAdj_symm g₁ u v
    | .twoGate _ _ g₂, some (Sum.inr (Sum.inr u)), some (Sum.inr (Sum.inr v)) => blockAdj_symm g₂ u v
    | .twoGate _ _ _, some (Sum.inr (Sum.inl _)), some (Sum.inr (Sum.inr _)) => rfl
    | .twoGate _ _ _, some (Sum.inr (Sum.inr _)), some (Sum.inr (Sum.inl _)) => rfl

  theorem listCliqueAdj_symm : ∀ (bs : BranchList) (u v : LVert bs), listCliqueAdj bs u v = listCliqueAdj bs v u
    | .one T, u, v => blockAdj_symm T u v
    | .cons T _, Sum.inl u, Sum.inl v => blockAdj_symm T u v
    | .cons _ bs, Sum.inr u, Sum.inr v => listCliqueAdj_symm bs u v
    | .cons _ _, Sum.inl none, Sum.inr _ => rfl
    | .cons _ _, Sum.inl (some _), Sum.inr _ => rfl
    | .cons _ _, Sum.inr _, Sum.inl none => rfl
    | .cons _ _, Sum.inr _, Sum.inl (some _) => rfl

  theorem listDisjAdj_symm : ∀ (bs : BranchList) (u v : LVert bs), listDisjAdj bs u v = listDisjAdj bs v u
    | .one T, u, v => blockAdj_symm T u v
    | .cons T _, Sum.inl u, Sum.inl v => blockAdj_symm T u v
    | .cons _ bs, Sum.inr u, Sum.inr v => listDisjAdj_symm bs u v
    | .cons _ _, Sum.inl _, Sum.inr _ => rfl
    | .cons _ _, Sum.inr _, Sum.inl _ => rfl
end

private theorem nodup_map_inj' {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact .nil
  | cons a t ih =>
    rcases List.nodup_cons.mp hnd with ⟨hna, hnt⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hnt⟩
    rcases List.mem_map.mp hm with ⟨x, hx, heq⟩
    exact hna (hinj x a heq ▸ hx)

private theorem nodup_append' {α : Type} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hdisj : ∀ x ∈ l₁, x ∉ l₂) : (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => exact h2
  | cons a t ih =>
    rcases List.nodup_cons.mp h1 with ⟨hna, hnt⟩
    rw [List.cons_append, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hnt (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    rcases List.mem_append.mp hm with ht | hl2
    · exact hna ht
    · exact hdisj a (List.mem_cons_self ..) hl2

mutual
  def nonRootVerts : (T : BlockTree) → List (NonRoot T)
    | .leaf => []
    | .join T₁ T₂ => (nonRootVerts T₁).map Sum.inl ++ (nonRootVerts T₂).map Sum.inr
    | .clique bs => listVerts bs
    | .twoGate opps g₁ g₂ =>
        (listVerts opps).map Sum.inl ++
        ((none :: (nonRootVerts g₁).map some).map (fun x => Sum.inr (Sum.inl x)) ++
         (none :: (nonRootVerts g₂).map some).map (fun x => Sum.inr (Sum.inr x)))

  def listVerts : (bs : BranchList) → List (LVert bs)
    | .one T => none :: (nonRootVerts T).map some
    | .cons T bs => (none :: (nonRootVerts T).map some).map Sum.inl ++ (listVerts bs).map Sum.inr
end

def blockVerts (T : BlockTree) : List (BVert T) := none :: (nonRootVerts T).map some

private theorem nodup_opt_map {α : Type} {l : List α} (h : l.Nodup) :
    ((none : Option α) :: l.map some).Nodup := by
  rw [List.nodup_cons]
  refine ⟨fun hm => ?_, nodup_map_inj' (fun _ _ h => Option.some.inj h) h⟩
  rcases List.mem_map.mp hm with ⟨_, _, hc⟩
  cases hc

mutual
  theorem nonRootVerts_nodup : ∀ T : BlockTree, (nonRootVerts T).Nodup
    | .leaf => .nil
    | .join T₁ T₂ =>
      nodup_append'
        (nodup_map_inj' (fun _ _ h => Sum.inl.inj h) (nonRootVerts_nodup T₁))
        (nodup_map_inj' (fun _ _ h => Sum.inr.inj h) (nonRootVerts_nodup T₂))
        (fun _ h1 h2 => by
          rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩
          rcases List.mem_map.mp h2 with ⟨_, _, hc⟩; cases hc)
    | .clique bs => listVerts_nodup bs
    | .twoGate opps g₁ g₂ =>
      nodup_append'
        (nodup_map_inj' (fun _ _ h => Sum.inl.inj h) (listVerts_nodup opps))
        (nodup_append'
          (nodup_map_inj' (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)) (nodup_opt_map (nonRootVerts_nodup g₁)))
          (nodup_map_inj' (fun _ _ h => Sum.inr.inj (Sum.inr.inj h)) (nodup_opt_map (nonRootVerts_nodup g₂)))
          (fun _ h1 h2 => by
            rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩
            rcases List.mem_map.mp h2 with ⟨_, _, hc⟩; cases hc))
        (fun _ h1 h2 => by
          rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩
          rcases List.mem_append.mp h2 with h2a | h2b
          · rcases List.mem_map.mp h2a with ⟨_, _, hc⟩; cases hc
          · rcases List.mem_map.mp h2b with ⟨_, _, hc⟩; cases hc)

  theorem listVerts_nodup : ∀ bs : BranchList, (listVerts bs).Nodup
    | .one T => nodup_opt_map (nonRootVerts_nodup T)
    | .cons T bs =>
      nodup_append'
        (nodup_map_inj' (fun _ _ h => Sum.inl.inj h) (nodup_opt_map (nonRootVerts_nodup T)))
        (nodup_map_inj' (fun _ _ h => Sum.inr.inj h) (listVerts_nodup bs))
        (fun _ h1 h2 => by
          rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩
          rcases List.mem_map.mp h2 with ⟨_, _, hc⟩; cases hc)
end

mutual
  theorem nonRootVerts_complete : ∀ (T : BlockTree) (v : NonRoot T), v ∈ nonRootVerts T
    | .leaf, v => Empty.elim v
    | .join T₁ _, Sum.inl v =>
      List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨v, nonRootVerts_complete T₁ v, rfl⟩))
    | .join _ T₂, Sum.inr v =>
      List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨v, nonRootVerts_complete T₂ v, rfl⟩))
    | .clique bs, v => listVerts_complete bs v
    | .twoGate opps _ _, Sum.inl v =>
      List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨v, listVerts_complete opps v, rfl⟩))
    | .twoGate _ _ _, Sum.inr (Sum.inl none) =>
      List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨none, List.mem_cons_self .., rfl⟩))))
    | .twoGate _ g₁ _, Sum.inr (Sum.inl (some v)) =>
      List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (List.mem_map.mpr
        ⟨some v, List.mem_cons_of_mem none (List.mem_map.mpr ⟨v, nonRootVerts_complete g₁ v, rfl⟩), rfl⟩))))
    | .twoGate _ _ _, Sum.inr (Sum.inr none) =>
      List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨none, List.mem_cons_self .., rfl⟩))))
    | .twoGate _ _ g₂, Sum.inr (Sum.inr (some v)) =>
      List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_map.mpr
        ⟨some v, List.mem_cons_of_mem none (List.mem_map.mpr ⟨v, nonRootVerts_complete g₂ v, rfl⟩), rfl⟩))))

  theorem listVerts_complete : ∀ (bs : BranchList) (v : LVert bs), v ∈ listVerts bs
    | .one _, none => List.mem_cons_self ..
    | .one T, some v => List.mem_cons_of_mem none (List.mem_map.mpr ⟨v, nonRootVerts_complete T v, rfl⟩)
    | .cons _ _, Sum.inl none =>
      List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨none, List.mem_cons_self .., rfl⟩))
    | .cons T _, Sum.inl (some v) =>
      List.mem_append.mpr (Or.inl (List.mem_map.mpr
        ⟨some v, List.mem_cons_of_mem none (List.mem_map.mpr ⟨v, nonRootVerts_complete T v, rfl⟩), rfl⟩))
    | .cons _ bs, Sum.inr v =>
      List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨v, listVerts_complete bs v, rfl⟩))
end

/-- The literal finite simple graph of a rooted `BlockTree` (root vertex = `none`). -/
def BlockTree.graph (T : BlockTree) : Graph (BVert T) where
  verts := blockVerts T
  nodup := nodup_opt_map (nonRootVerts_nodup T)
  complete := fun v => match v with
    | none => List.mem_cons_self ..
    | some x => List.mem_cons_of_mem none (List.mem_map.mpr ⟨x, nonRootVerts_complete T x, rfl⟩)
  adj := fun u v => blockAdj T u v = true
  symm := fun {u v} h => by rw [blockAdj_symm]; exact h
  irrefl := fun u h => by rw [blockAdj_irrefl] at h; cases h

/-- Exact decomposition of `total` over `T.graph.verts`. -/
theorem total_blockVerts (T : BlockTree) (f : BVert T → Nat) :
    total T.graph.verts f = f none + total (nonRootVerts T) (fun x => f (some x)) := by
  unfold BlockTree.graph blockVerts
  rw [total_cons, total_map]

/-! ### Graph Embeddings (Subgraph Lifting of `Reach` and `Delivers`) -/

/-- Embedding `ι : V → W` preserving adjacency (`G.adj u v → H.adj (ι u) (ι v)`) and injective
    lifts any `Reach G A E` directly onto `H` (keeping external vertices untouched)! -/
theorem reach_embed {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : Graph V) (H : Graph W) (ι : V → W)
    (hinj : ∀ x y, ι x = ι y → x = y)
    (hadj : ∀ u v, G.adj u v → H.adj (ι u) (ι v))
    (ext : Board W) (_hext : ∀ v, ext (ι v) = 0)
    {A E : Board V} (hr : Reach G A E) :
    Reach H (fun w => if ∃ v, ι v = w then total G.verts (fun v => if ι v = w then A v else 0) else ext w)
            (fun w => if ∃ v, ι v = w then total G.verts (fun v => if ι v = w then E v else 0) else ext w) := by
  let lift : Board V → Board W := fun B w =>
    if ∃ v, ι v = w then total G.verts (fun v => if ι v = w then B v else 0) else ext w
  have hlift_at : ∀ (B : Board V) (u : V), lift B (ι u) = B u := fun B u => by
    dsimp only [lift]
    have hex : ∃ v, ι v = ι u := ⟨u, rfl⟩
    simp only [hex, ↓reduceIte]
    have hc : total G.verts (fun v => if ι v = ι u then B v else 0) =
        total G.verts (fun v => if v = u then B u else 0) :=
      total_congr (fun v _ => by
        by_cases h : v = u
        · subst h; simp
        · have hne : ι v ≠ ι u := fun heq => h (hinj v u heq)
          simp [h, hne])
    rw [hc, total_ite_eq G.nodup (G.complete u)]
  change Reach H (lift A) (lift E)
  induction hr with
  | refl => exact .refl _
  | @tail B C _ hstep ih =>
    apply Reach.tail ih
    rcases hstep with ⟨u, v, huv, hu2, hu_eq, hv_eq, hoth⟩
    refine ⟨ι u, ι v, hadj u v huv, by rw [hlift_at]; exact hu2,
      by rw [hlift_at, hlift_at]; exact hu_eq,
      by rw [hlift_at, hlift_at]; exact hv_eq,
      fun w hwu hwv => ?_⟩
    by_cases hex : ∃ x, ι x = w
    · rcases hex with ⟨x, rfl⟩
      have hxu : x ≠ u := fun h => hwu (congrArg ι h)
      have hxv : x ≠ v := fun h => hwv (congrArg ι h)
      rw [hlift_at, hlift_at, hoth x hxu hxv]
    · dsimp only [lift]; simp only [hex, ↓reduceIte]

/-- Product-lifting version: an injective adjacency-preserving `ι : V₁ → V₂` lifts moves on
    `Cart G₁ H` directly to `Cart G₂ H` (leaving fibres outside `im ι` untouched)! -/
theorem reach_embed_cart_left {V₁ V₂ W : Type} [DecidableEq V₁] [DecidableEq V₂] [DecidableEq W]
    (G₁ : Graph V₁) (G₂ : Graph V₂) (H : Graph W) (ι : V₁ → V₂)
    (hinj : ∀ x y, ι x = ι y → x = y)
    (hadj : ∀ u v, G₁.adj u v → G₂.adj (ι u) (ι v))
    (ext : Board (V₂ × W)) (hext : ∀ v w, ext (ι v, w) = 0)
    {A E : Board (V₁ × W)} (hr : Reach (Cart G₁ H) A E) :
    Reach (Cart G₂ H)
      (fun p => if ∃ v, ι v = p.1 then total G₁.verts (fun v => if ι v = p.1 then A (v, p.2) else 0) else ext p)
      (fun p => if ∃ v, ι v = p.1 then total G₁.verts (fun v => if ι v = p.1 then E (v, p.2) else 0) else ext p) := by
  let ι' : V₁ × W → V₂ × W := fun p => (ι p.1, p.2)
  have hinj' : ∀ p q : V₁ × W, ι' p = ι' q → p = q := fun p q h =>
    Prod.ext (hinj p.1 q.1 (congrArg (Prod.fst : V₂ × W → V₂) h)) (congrArg (Prod.snd : V₂ × W → W) h)
  have hadj' : ∀ p q : V₁ × W, (Cart G₁ H).adj p q → (Cart G₂ H).adj (ι' p) (ι' q) := fun p q h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg ι h1, h2⟩
    · exact Or.inr ⟨h1, hadj p.1 q.1 h2⟩
  have hraw := reach_embed (Cart G₁ H) (Cart G₂ H) ι' hinj' hadj' ext (fun p => hext p.1 p.2) hr
  have hfun : ∀ B : Board (V₁ × W),
      (fun p : V₂ × W => if ∃ q : V₁ × W, ι' q = p then total (Cart G₁ H).verts (fun q => if ι' q = p then B q else 0) else ext p) =
      (fun p : V₂ × W => if ∃ v : V₁, ι v = p.1 then total G₁.verts (fun v => if ι v = p.1 then B (v, p.2) else 0) else ext p) := by
    intro B; funext p
    by_cases hex : ∃ v : V₁, ι v = p.1
    · rcases hex with ⟨v, hv⟩
      have hex' : ∃ q : V₁ × W, ι' q = p := ⟨(v, p.2), Prod.ext hv rfl⟩
      have hex1 : ∃ v' : V₁, ι v' = p.1 := ⟨v, hv⟩
      simp only [hex1, hex', ↓reduceIte]
      have h1 : total (Cart G₁ H).verts (fun q => if ι' q = p then B q else 0) = B (v, p.2) := by
        have hc : total (Cart G₁ H).verts (fun q => if ι' q = p then B q else 0) =
            total (Cart G₁ H).verts (fun q => if q = (v, p.2) then B (v, p.2) else 0) :=
          total_congr (fun q _ => by
            by_cases hq : q = (v, p.2)
            · subst hq; simp [ι', hv]
            · have hne : ι' q ≠ p := fun heq => hq (hinj' q (v, p.2) (heq.trans (Prod.ext hv.symm rfl)))
              simp [hq, hne])
        rw [hc, total_ite_eq (Cart G₁ H).nodup ((Cart G₁ H).complete (v, p.2))]
      have h2 : total G₁.verts (fun u => if ι u = p.1 then B (u, p.2) else 0) = B (v, p.2) := by
        have hc : total G₁.verts (fun u => if ι u = p.1 then B (u, p.2) else 0) =
            total G₁.verts (fun u => if u = v then B (v, p.2) else 0) :=
          total_congr (fun u _ => by
            by_cases hu : u = v
            · subst hu; simp [hv]
            · have hne : ι u ≠ p.1 := fun heq => hu (hinj u v (heq.trans hv.symm))
              simp [hu, hne])
        rw [hc, total_ite_eq G₁.nodup (G₁.complete v)]
      rw [h1, h2]
    · have hex' : ¬ ∃ q : V₁ × W, ι' q = p := by rintro ⟨q, rfl⟩; exact hex ⟨q.1, rfl⟩
      simp only [hex, hex', ↓reduceIte]
  rw [hfun A, hfun E] at hraw
  exact hraw

/-! ### Clean Board Projections & Direct Child Harvests on `BlockTree` -/

/-- Zero out the root vertex `none` of a board on `BlockTree`. -/
def privBoard {T : BlockTree} (B : Board (BVert T)) : Board (BVert T)
  | none => 0
  | some v => B (some v)

/-- Restrict a board on `join T₁ T₂` to `T₁` (with root 0) and `T₂` (with root 0). -/
def joinLeft {T₁ T₂ : BlockTree} (B : Board (BVert (.join T₁ T₂))) : Board (BVert T₁)
  | none => 0
  | some v => B (some (Sum.inl v))

def joinRight {T₁ T₂ : BlockTree} (B : Board (BVert (.join T₁ T₂))) : Board (BVert T₂)
  | none => 0
  | some v => B (some (Sum.inr v))

/-- Extract child boards from `LVert bs` and compute sum of `harvest / 2` across `bs`. -/
noncomputable def listHalfHarvest : (bs : BranchList) → (LVert bs → Nat) → Nat
  | .one T, f => harvest T.graph none f / 2
  | .cons T bs, f => harvest T.graph none (fun x => f (Sum.inl x)) / 2 + listHalfHarvest bs (fun x => f (Sum.inr x))

/-- Exact scalar harvest decomposition on `join T₁ T₂`, `clique bs`, and `twoGate opps g₁ g₂`! -/
theorem harvest_join (T₁ T₂ : BlockTree) (B : Board (BVert (.join T₁ T₂))) :
    harvest (BlockTree.join T₁ T₂).graph none B =
      B none + harvest T₁.graph none (joinLeft B) + harvest T₂.graph none (joinRight B) := by
  let G := (BlockTree.join T₁ T₂).graph
  -- Upper bound: track `Φ(C) := C none + harvest T₁ (joinLeft C) + harvest T₂ (joinRight C)`!
  have hΦ_step : ∀ {A C : Board (BVert (.join T₁ T₂))}, Step G A C →
      C none + harvest T₁.graph none (joinLeft C) + harvest T₂.graph none (joinRight C) ≤
      A none + harvest T₁.graph none (joinLeft A) + harvest T₂.graph none (joinRight A) := by
    intro A C hst
    rcases hst with ⟨u, v, huv, hu2, hu_eq, hv_eq, hoth⟩
    cases u with
    | none =>
      cases v with
      | none => exact absurd huv (G.irrefl none)
      | some sv =>
        cases sv with
        | inl v₁ =>
          -- `none → some (inl v₁)`: `C none = A none - 2`, `joinLeft C = joinLeft A + e_{some v₁}`, `joinRight C = joinRight A`!
          have hR : joinRight C = joinRight A := by
            funext x; cases x with
            | none => rfl
            | some x₂ => exact hoth (some (Sum.inr x₂)) (fun h => by cases h) (fun h => by cases h)
          have hL : joinLeft C = addBoard (joinLeft A) (single (some v₁) 1) := by
            funext x; unfold addBoard single; cases x with
            | none => simp [joinLeft]
            | some x₁ =>
              by_cases h : x₁ = v₁
              · subst h; simp only [joinLeft, ↓reduceIte]; exact hv_eq
              · have hne : (some (Sum.inl x₁) : BVert (.join T₁ T₂)) ≠ some (Sum.inl v₁) := fun hc => h (Sum.inl.inj (Option.some.inj hc))
                have hne' : (some x₁ : BVert T₁) ≠ some v₁ := fun hc => h (Option.some.inj hc)
                simp only [joinLeft, hne', ↓reduceIte, Nat.add_zero]
                exact hoth (some (Sum.inl x₁)) (fun h => by cases h) hne
          rw [hR, hL]
          have := harvest_add_single_le T₁.graph none (some v₁) (joinLeft A)
          omega
        | inr v₂ =>
          have hL : joinLeft C = joinLeft A := by
            funext x; cases x with
            | none => rfl
            | some x₁ => exact hoth (some (Sum.inl x₁)) (fun h => by cases h) (fun h => by cases h)
          have hR : joinRight C = addBoard (joinRight A) (single (some v₂) 1) := by
            funext x; unfold addBoard single; cases x with
            | none => simp [joinRight]
            | some x₂ =>
              by_cases h : x₂ = v₂
              · subst h; simp only [joinRight, ↓reduceIte]; exact hv_eq
              · have hne : (some (Sum.inr x₂) : BVert (.join T₁ T₂)) ≠ some (Sum.inr v₂) := fun hc => h (Sum.inr.inj (Option.some.inj hc))
                have hne' : (some x₂ : BVert T₂) ≠ some v₂ := fun hc => h (Option.some.inj hc)
                simp only [joinRight, hne', ↓reduceIte, Nat.add_zero]
                exact hoth (some (Sum.inr x₂)) (fun h => by cases h) hne
          rw [hL, hR]
          have := harvest_add_single_le T₂.graph none (some v₂) (joinRight A)
          omega
    | some su =>
      cases su with
      | inl u₁ =>
        cases v with
        | none =>
          -- `some (inl u₁) → none`: `C none = A none + 1`, `joinLeft A` reaches `joinLeft C + e_{none}` in 1 step!
          have hR : joinRight C = joinRight A := by
            funext x; cases x with
            | none => rfl
            | some x₂ => exact hoth (some (Sum.inr x₂)) (fun h => by cases h) (fun h => by cases h)
          have hst1 : Step T₁.graph (joinLeft A) (addBoard (joinLeft C) (single none 1)) := by
            refine ⟨some u₁, none, huv, hu2, ?_, ?_, fun x hxu hxv => ?_⟩
            · unfold addBoard single joinLeft; simp; exact hu_eq
            · unfold addBoard single joinLeft; simp
            · cases x with
              | none => exact absurd rfl hxv
              | some x₁ =>
                have hne : x₁ ≠ u₁ := fun h => hxu (congrArg some h)
                unfold addBoard single joinLeft; simp only [Option.some_ne_none, ↓reduceIte, Nat.add_zero]
                exact hoth (some (Sum.inl x₁)) (fun hc => hne (Sum.inl.inj (Option.some.inj hc))) (fun h => by cases h)
          have hL_drop : harvest T₁.graph none (joinLeft C) + 1 ≤ harvest T₁.graph none (joinLeft A) := by
            rw [← harvest_add_root T₁.graph none (joinLeft C) 1]
            exact harvest_reach_le T₁.graph none (.tail (.refl _) hst1)
          rw [hR, hv_eq]; omega
        | some sv =>
          cases sv with
          | inl v₁ =>
            have hR : joinRight C = joinRight A := by
              funext x; cases x with
              | none => rfl
              | some x₂ => exact hoth (some (Sum.inr x₂)) (fun h => by cases h) (fun h => by cases h)
            have hC0 : C none = A none := hoth none (fun h => by cases h) (fun h => by cases h)
            have hst1 : Step T₁.graph (joinLeft A) (joinLeft C) := by
              refine ⟨some u₁, some v₁, huv, hu2, hu_eq, hv_eq, fun x hxu hxv => ?_⟩
              cases x with
              | none => rfl
              | some x₁ =>
                exact hoth (some (Sum.inl x₁)) (fun hc => hxu (congrArg some (Sum.inl.inj (Option.some.inj hc))))
                  (fun hc => hxv (congrArg some (Sum.inl.inj (Option.some.inj hc))))
            have hL := harvest_reach_le T₁.graph none (.tail (.refl _) hst1)
            rw [hR, hC0]; omega
          | inr v₂ => cases huv
      | inr u₂ =>
        cases v with
        | none =>
          have hL : joinLeft C = joinLeft A := by
            funext x; cases x with
            | none => rfl
            | some x₁ => exact hoth (some (Sum.inl x₁)) (fun h => by cases h) (fun h => by cases h)
          have hst2 : Step T₂.graph (joinRight A) (addBoard (joinRight C) (single none 1)) := by
            refine ⟨some u₂, none, huv, hu2, ?_, ?_, fun x hxu hxv => ?_⟩
            · unfold addBoard single joinRight; simp; exact hu_eq
            · unfold addBoard single joinRight; simp
            · cases x with
              | none => exact absurd rfl hxv
              | some x₂ =>
                have hne : x₂ ≠ u₂ := fun h => hxu (congrArg some h)
                unfold addBoard single joinRight; simp only [Option.some_ne_none, ↓reduceIte, Nat.add_zero]
                exact hoth (some (Sum.inr x₂)) (fun hc => hne (Sum.inr.inj (Option.some.inj hc))) (fun h => by cases h)
          have hR_drop : harvest T₂.graph none (joinRight C) + 1 ≤ harvest T₂.graph none (joinRight A) := by
            rw [← harvest_add_root T₂.graph none (joinRight C) 1]
            exact harvest_reach_le T₂.graph none (.tail (.refl _) hst2)
          rw [hL, hv_eq]; omega
        | some sv =>
          cases sv with
          | inl v₁ => cases huv
          | inr v₂ =>
            have hL : joinLeft C = joinLeft A := by
              funext x; cases x with
              | none => rfl
              | some x₁ => exact hoth (some (Sum.inl x₁)) (fun h => by cases h) (fun h => by cases h)
            have hC0 : C none = A none := hoth none (fun h => by cases h) (fun h => by cases h)
            have hst2 : Step T₂.graph (joinRight A) (joinRight C) := by
              refine ⟨some u₂, some v₂, huv, hu2, hu_eq, hv_eq, fun x hxu hxv => ?_⟩
              cases x with
              | none => rfl
              | some x₂ =>
                exact hoth (some (Sum.inr x₂)) (fun hc => hxu (congrArg some (Sum.inr.inj (Option.some.inj hc))))
                  (fun hc => hxv (congrArg some (Sum.inr.inj (Option.some.inj hc))))
            have hR := harvest_reach_le T₂.graph none (.tail (.refl _) hst2)
            rw [hL, hC0]; omega
  have hΦ_reach : ∀ {A E : Board (BVert (.join T₁ T₂))}, Reach G A E →
      E none + harvest T₁.graph none (joinLeft E) + harvest T₂.graph none (joinRight E) ≤
      A none + harvest T₁.graph none (joinLeft A) + harvest T₂.graph none (joinRight A) := by
    intro A E hr; induction hr with
    | refl => exact Nat.le_refl _
    | tail _ hs ih => exact Nat.le_trans (hΦ_step hs) ih
  have hub : harvest G none B ≤ B none + harvest T₁.graph none (joinLeft B) + harvest T₂.graph none (joinRight B) := by
    rcases harvest_delivers G none B with ⟨E, hr, hE⟩
    have := hΦ_reach hr; omega
  -- Lower bound: compose independent plays on `T₁`, `T₂`, and `single none (B none)`!
  have hlb : B none + harvest T₁.graph none (joinLeft B) + harvest T₂.graph none (joinRight B) ≤ harvest G none B := by
    let ι₁ : BVert T₁ → BVert (.join T₁ T₂) := fun x => match x with | none => none | some v => some (Sum.inl v)
    let ι₂ : BVert T₂ → BVert (.join T₁ T₂) := fun x => match x with | none => none | some v => some (Sum.inr v)
    have h1_inj : ∀ x y, ι₁ x = ι₁ y → x = y := fun x y h => by
      cases x <;> cases y
      · rfl
      · cases h
      · cases h
      · exact congrArg some (Sum.inl.inj (Option.some.inj h))
    have h2_inj : ∀ x y, ι₂ x = ι₂ y → x = y := fun x y h => by
      cases x <;> cases y
      · rfl
      · cases h
      · cases h
      · exact congrArg some (Sum.inr.inj (Option.some.inj h))
    have h1_adj : ∀ u v, T₁.graph.adj u v → G.adj (ι₁ u) (ι₁ v) := fun u v h => by
      cases u <;> cases v
      · exact absurd h (T₁.graph.irrefl none)
      · exact h
      · exact h
      · exact h
    have h2_adj : ∀ u v, T₂.graph.adj u v → G.adj (ι₂ u) (ι₂ v) := fun u v h => by
      cases u <;> cases v
      · exact absurd h (T₂.graph.irrefl none)
      · exact h
      · exact h
      · exact h
    rcases harvest_delivers T₁.graph none (joinLeft B) with ⟨E₁, hr₁, hE₁⟩
    rcases harvest_delivers T₂.graph none (joinRight B) with ⟨E₂, hr₂, hE₂⟩
    have hlift1 := reach_embed T₁.graph G ι₁ h1_inj h1_adj (fun _ => 0) (fun _ => rfl) hr₁
    have hlift2 := reach_embed T₂.graph G ι₂ h2_inj h2_adj (fun _ => 0) (fun _ => rfl) hr₂
    let B₁ : Board (BVert (.join T₁ T₂)) := fun w => if ∃ v, ι₁ v = w then total T₁.graph.verts (fun v => if ι₁ v = w then joinLeft B v else 0) else 0
    let B₂ : Board (BVert (.join T₁ T₂)) := fun w => if ∃ v, ι₂ v = w then total T₂.graph.verts (fun v => if ι₂ v = w then joinRight B v else 0) else 0
    have hB1_val : ∀ w, B₁ w = match w with | some (Sum.inl v) => B (some (Sum.inl v)) | _ => 0 := fun w => by
      cases w with
      | none =>
        dsimp only [B₁]; have hex : ∃ v, ι₁ v = none := ⟨none, rfl⟩; simp only [hex, ↓reduceIte]
        apply total_zero_of_all_zero; intro v _; cases v with
        | none => simp [ι₁, joinLeft]
        | some x =>
          have hne : ι₁ (some x) ≠ none := fun h => by cases h
          rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
      | some sv =>
        cases sv with
        | inl v₁ =>
          dsimp only [B₁]; have hex : ∃ v, ι₁ v = some (Sum.inl v₁) := ⟨some v₁, rfl⟩
          split
          · apply Eq.trans (total_congr (g := fun v => if v = some v₁ then B (some (Sum.inl v₁)) else 0) (fun v _ => by
              by_cases h : v = some v₁
              · subst h; simp [ι₁, joinLeft]
              · have hne : ι₁ v ≠ some (Sum.inl v₁) := fun heq => h (h1_inj v (some v₁) heq)
                split
                · exact absurd ‹_› hne
                · simp))
            exact total_ite_eq T₁.graph.nodup (T₁.graph.complete (some v₁)) (B (some (Sum.inl v₁)))
          · exact absurd hex ‹_›
        | inr v₂ =>
          dsimp only [B₁]; have hnex : ¬ ∃ v, ι₁ v = some (Sum.inr v₂) := by rintro ⟨v, hc⟩; cases v <;> cases hc
          split
          · exact absurd ‹_› hnex
          · rfl
    have hB2_val : ∀ w, B₂ w = match w with | some (Sum.inr v) => B (some (Sum.inr v)) | _ => 0 := fun w => by
      cases w with
      | none =>
        dsimp only [B₂]; have hex : ∃ v, ι₂ v = none := ⟨none, rfl⟩; simp only [hex, ↓reduceIte]
        apply total_zero_of_all_zero; intro v _; cases v with
        | none => simp [ι₂, joinRight]
        | some x =>
          have hne : ι₂ (some x) ≠ none := fun h => by cases h
          rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
      | some sv =>
        cases sv with
        | inl v₁ =>
          dsimp only [B₂]; have hnex : ¬ ∃ v, ι₂ v = some (Sum.inl v₁) := by rintro ⟨v, hc⟩; cases v <;> cases hc
          split
          · exact absurd ‹_› hnex
          · rfl
        | inr v₂ =>
          dsimp only [B₂]; have hex : ∃ v, ι₂ v = some (Sum.inr v₂) := ⟨some v₂, rfl⟩
          split
          · apply Eq.trans (total_congr (g := fun v => if v = some v₂ then B (some (Sum.inr v₂)) else 0) (fun v _ => by
              by_cases h : v = some v₂
              · subst h; simp [ι₂, joinRight]
              · have hne : ι₂ v ≠ some (Sum.inr v₂) := fun heq => h (h2_inj v (some v₂) heq)
                split
                · exact absurd ‹_› hne
                · simp))
            exact total_ite_eq T₂.graph.nodup (T₂.graph.complete (some v₂)) (B (some (Sum.inr v₂)))
          · exact absurd hex ‹_›
    have hsplit : B = addBoard (single none (B none)) (addBoard B₁ B₂) := by
      funext w; unfold addBoard single; rw [hB1_val w, hB2_val w]
      cases w with
      | none => simp
      | some sv => cases sv <;> simp
    have hd1 : Delivers G B₁ none (harvest T₁.graph none (joinLeft B)) := by
      refine ⟨_, hlift1, ?_⟩
      have hex : ∃ v, ι₁ v = none := ⟨none, rfl⟩
      rw [ite_eq_left_iff.mpr (fun hn => absurd hex hn)]
      have hge := le_total_of_mem (f := fun v => if ι₁ v = none then E₁ v else 0) (T₁.graph.complete none)
      have heq : (if ι₁ none = none then E₁ none else 0) = E₁ none := by simp [ι₁]
      rw [heq] at hge; omega
    have hd2 : Delivers G B₂ none (harvest T₂.graph none (joinRight B)) := by
      refine ⟨_, hlift2, ?_⟩
      have hex : ∃ v, ι₂ v = none := ⟨none, rfl⟩
      rw [ite_eq_left_iff.mpr (fun hn => absurd hex hn)]
      have hge := le_total_of_mem (f := fun v => if ι₂ v = none then E₂ v else 0) (T₂.graph.complete none)
      have heq : (if ι₂ none = none then E₂ none else 0) = E₂ none := by simp [ι₂]
      rw [heq] at hge; omega
    have hle1 := le_harvest_of_delivers G hd1
    have hle2 := le_harvest_of_delivers G hd2
    have hsum1 := harvest_add_ge G none B₁ B₂
    have hsum2 := harvest_add_ge G none (single none (B none)) (addBoard B₁ B₂)
    rw [← hsplit, harvest_single_root] at hsum2; omega
  dsimp only [G] at hub hlb; omega

theorem listDisj_imp_clique : ∀ (bs : BranchList) (u v : LVert bs),
    listDisjAdj bs u v = true → listCliqueAdj bs u v = true
  | .one _, _, _, huv => huv
  | .cons _ _, Sum.inl _, Sum.inl _, huv => huv
  | .cons _ _, Sum.inl _, Sum.inr _, huv => by simp [listDisjAdj] at huv
  | .cons _ _, Sum.inr _, Sum.inl _, huv => by simp [listDisjAdj] at huv
  | .cons _ bs, Sum.inr u, Sum.inr v, huv => listDisj_imp_clique bs u v huv

/-- Helper: modifying one entry `u` of `f : LVert bs → Nat` by `-2` (when `u` is a branch root)
    drops `listHalfHarvest bs f` by `1`; modifying by `+1` raises it by at most `1`;
    internal steps inside a branch do not increase `listHalfHarvest bs f`! -/
private theorem listHalfHarvest_sub2_root : ∀ (bs : BranchList) (f f' : LVert bs → Nat) (u : LVert bs),
    isBranchRoot bs u = true → 2 ≤ f u →
    f' u + 2 = f u → (∀ x, x ≠ u → f' x = f x) →
    listHalfHarvest bs f' + 1 = listHalfHarvest bs f
  | .one T, f, f', none, _, _, hu_eq, hoth => by
    let f0 : Board (BVert T) := f
    let f0' : Board (BVert T) := f'
    have hfeq : f0 = addBoard f0' (single none 2) := by
      funext x; unfold addBoard single; dsimp only [f0, f0']
      by_cases h : x = none
      · subst h; simp only [↓reduceIte]; exact hu_eq.symm
      · simp only [h, ↓reduceIte, Nat.add_zero]; exact (hoth x h).symm
    change harvest T.graph none f0' / 2 + 1 = harvest T.graph none f0 / 2
    rw [hfeq, harvest_add_root]; omega
  | .one _, _, _, some _, hru, _, _, _ => by simp [isBranchRoot] at hru
  | .cons T bs, f, f', Sum.inl none, _, _, hu_eq, hoth => by
    unfold listHalfHarvest
    have hR : (fun x => f' (Sum.inr x)) = (fun x => f (Sum.inr x)) :=
      funext (fun x => hoth (Sum.inr x) (fun h => by cases h))
    have hL : (fun x : BVert T => f (Sum.inl x)) = addBoard (fun x : BVert T => f' (Sum.inl x)) (single none 2) := by
      funext x; unfold addBoard single
      cases x with
      | none => rw [ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]; exact hu_eq.symm
      | some v =>
        have hne : (some v : BVert T) ≠ none := fun h => by cases h
        have hne2 : (Sum.inl (some v) : LVert (.cons T bs)) ≠ Sum.inl none := fun hc => hne (Sum.inl.inj hc)
        rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne), Nat.add_zero]; exact (hoth (Sum.inl (some v)) hne2).symm
    rw [hR, hL, harvest_add_root]; omega
  | .cons _ _, _, _, Sum.inl (some _), hru, _, _, _ => by simp [isBranchRoot] at hru
  | .cons T bs, f, f', Sum.inr u2, hru, hu2, hu_eq, hoth => by
    unfold listHalfHarvest
    have hL : (fun x => f' (Sum.inl x)) = (fun x => f (Sum.inl x)) :=
      funext (fun x => hoth (Sum.inl x) (fun h => by cases h))
    have hih := listHalfHarvest_sub2_root bs (fun x => f (Sum.inr x)) (fun x => f' (Sum.inr x)) u2 hru hu2 hu_eq
      (fun x h => hoth (Sum.inr x) (fun hc => h (Sum.inr.inj hc)))
    rw [hL]; change harvest T.graph none (fun x => f (Sum.inl x)) / 2 + listHalfHarvest bs (fun x => f' (Sum.inr x)) + 1 =
      harvest T.graph none (fun x => f (Sum.inl x)) / 2 + listHalfHarvest bs (fun x => f (Sum.inr x))
    omega

private theorem listHalfHarvest_add1_root : ∀ (bs : BranchList) (f f' : LVert bs → Nat) (v : LVert bs),
    isBranchRoot bs v = true →
    f' v = f v + 1 → (∀ x, x ≠ v → f' x = f x) →
    listHalfHarvest bs f' ≤ listHalfHarvest bs f + 1
  | .one T, f, f', none, _, hv_eq, hoth => by
    let f0 : Board (BVert T) := f
    let f0' : Board (BVert T) := f'
    have hfeq : f0' = addBoard f0 (single none 1) := by
      funext x; unfold addBoard single; dsimp only [f0, f0']
      by_cases h : x = none
      · subst h; simp only [↓reduceIte]; exact hv_eq
      · simp only [h, ↓reduceIte, Nat.add_zero]; exact hoth x h
    change harvest T.graph none f0' / 2 ≤ harvest T.graph none f0 / 2 + 1
    rw [hfeq, harvest_add_root]; omega
  | .one _, _, _, some _, hrv, _, _ => by simp [isBranchRoot] at hrv
  | .cons T bs, f, f', Sum.inl none, _, hv_eq, hoth => by
    unfold listHalfHarvest
    have hR : (fun x => f' (Sum.inr x)) = (fun x => f (Sum.inr x)) :=
      funext (fun x => hoth (Sum.inr x) (fun h => by cases h))
    have hL : (fun x : BVert T => f' (Sum.inl x)) = addBoard (fun x : BVert T => f (Sum.inl x)) (single none 1) := by
      funext x; unfold addBoard single
      cases x with
      | none => rw [ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]; exact hv_eq
      | some v =>
        have hne : (some v : BVert T) ≠ none := fun h => by cases h
        have hne2 : (Sum.inl (some v) : LVert (.cons T bs)) ≠ Sum.inl none := fun hc => hne (Sum.inl.inj hc)
        rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne), Nat.add_zero]; exact hoth (Sum.inl (some v)) hne2
    rw [hR, hL, harvest_add_root]; omega
  | .cons _ _, _, _, Sum.inl (some _), hrv, _, _ => by simp [isBranchRoot] at hrv
  | .cons T bs, f, f', Sum.inr v2, hrv, hv_eq, hoth => by
    unfold listHalfHarvest
    have hL : (fun x => f' (Sum.inl x)) = (fun x => f (Sum.inl x)) :=
      funext (fun x => hoth (Sum.inl x) (fun h => by cases h))
    have hih := listHalfHarvest_add1_root bs (fun x => f (Sum.inr x)) (fun x => f' (Sum.inr x)) v2 hrv hv_eq
      (fun x h => hoth (Sum.inr x) (fun hc => h (Sum.inr.inj hc)))
    rw [hL]; change harvest T.graph none (fun x => f (Sum.inl x)) / 2 + listHalfHarvest bs (fun x => f' (Sum.inr x)) ≤
      harvest T.graph none (fun x => f (Sum.inl x)) / 2 + listHalfHarvest bs (fun x => f (Sum.inr x)) + 1
    omega

private theorem listHalfHarvest_clique_step : ∀ (bs : BranchList) (f f' : LVert bs → Nat) (u v : LVert bs),
    listCliqueAdj bs u v = true → 2 ≤ f u →
    f' u + 2 = f u → f' v = f v + 1 →
    (∀ x, x ≠ u → x ≠ v → f' x = f x) →
    listHalfHarvest bs f' ≤ listHalfHarvest bs f
  | .one T, f, f', u, v, huv, hu2, hu_eq, hv_eq, hoth => by
    unfold listHalfHarvest
    have hst : Step T.graph f f' := ⟨u, v, huv, hu2, hu_eq, hv_eq, hoth⟩
    have := harvest_reach_le T.graph none (.tail (.refl _) hst); omega
  | .cons T bs, f, f', Sum.inl u1, Sum.inl v1, huv, hu2, hu_eq, hv_eq, hoth => by
    unfold listHalfHarvest
    have hR : (fun x => f' (Sum.inr x)) = (fun x => f (Sum.inr x)) :=
      funext (fun x => hoth (Sum.inr x) (fun h => by cases h) (fun h => by cases h))
    have hst : Step T.graph (fun x => f (Sum.inl x)) (fun x => f' (Sum.inl x)) :=
      ⟨u1, v1, huv, hu2, hu_eq, hv_eq, fun x h1 h2 =>
        hoth (Sum.inl x) (fun hc => h1 (Sum.inl.inj hc)) (fun hc => h2 (Sum.inl.inj hc))⟩
    have := harvest_reach_le T.graph none (.tail (.refl _) hst)
    rw [hR]; omega
  | .cons T bs, f, f', Sum.inl none, Sum.inr v2, huv, _, hu_eq, hv_eq, hoth => by
    unfold listHalfHarvest
    have hL : (fun x : BVert T => f (Sum.inl x)) = addBoard (fun x : BVert T => f' (Sum.inl x)) (single none 2) := by
      funext x; unfold addBoard single
      cases x with
      | none => rw [ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]; exact hu_eq.symm
      | some v =>
        have hne : (some v : BVert T) ≠ none := fun h => by cases h
        rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne), Nat.add_zero]
        exact (hoth (Sum.inl (some v)) (fun hc => hne (Sum.inl.inj hc)) (fun h => by cases h)).symm
    have hR := listHalfHarvest_add1_root bs (fun x => f (Sum.inr x)) (fun x => f' (Sum.inr x)) v2 huv hv_eq
      (fun x h => hoth (Sum.inr x) (fun hc => by cases hc) (fun hc => h (Sum.inr.inj hc)))
    rw [hL, harvest_add_root]; omega
  | .cons _ _, _, _, Sum.inl (some _), Sum.inr _, huv, _, _, _, _ => by simp [listCliqueAdj] at huv
  | .cons T bs, f, f', Sum.inr u2, Sum.inl none, huv, hu2, hu_eq, hv_eq, hoth => by
    unfold listHalfHarvest
    have hL : (fun x : BVert T => f' (Sum.inl x)) = addBoard (fun x : BVert T => f (Sum.inl x)) (single none 1) := by
      funext x; unfold addBoard single
      cases x with
      | none => rw [ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]; exact hv_eq
      | some v =>
        have hne : (some v : BVert T) ≠ none := fun h => by cases h
        rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne), Nat.add_zero]
        exact hoth (Sum.inl (some v)) (fun h => by cases h) (fun hc => hne (Sum.inl.inj hc))
    have hR := listHalfHarvest_sub2_root bs (fun x => f (Sum.inr x)) (fun x => f' (Sum.inr x)) u2 huv hu2 hu_eq
      (fun x h => hoth (Sum.inr x) (fun hc => h (Sum.inr.inj hc)) (fun hc => by cases hc))
    rw [hL, harvest_add_root]; omega
  | .cons _ _, _, _, Sum.inr _, Sum.inl (some _), huv, _, _, _, _ => by simp [listCliqueAdj] at huv
  | .cons T bs, f, f', Sum.inr u2, Sum.inr v2, huv, hu2, hu_eq, hv_eq, hoth => by
    unfold listHalfHarvest
    have hL : (fun x => f' (Sum.inl x)) = (fun x => f (Sum.inl x)) :=
      funext (fun x => hoth (Sum.inl x) (fun h => by cases h) (fun h => by cases h))
    have hR := listHalfHarvest_clique_step bs (fun x => f (Sum.inr x)) (fun x => f' (Sum.inr x)) u2 v2 huv hu2 hu_eq hv_eq
      (fun x h1 h2 => hoth (Sum.inr x) (fun hc => h1 (Sum.inr.inj hc)) (fun hc => h2 (Sum.inr.inj hc)))
    rw [hL]; change harvest T.graph none (fun x => f (Sum.inl x)) / 2 + listHalfHarvest bs (fun x => f' (Sum.inr x)) ≤
      harvest T.graph none (fun x => f (Sum.inl x)) / 2 + listHalfHarvest bs (fun x => f (Sum.inr x))
    omega

private theorem listHalfHarvest_disj_step (bs : BranchList) (f f' : LVert bs → Nat) (u v : LVert bs)
    (huv : listDisjAdj bs u v = true) (hu2 : 2 ≤ f u)
    (hu_eq : f' u + 2 = f u) (hv_eq : f' v = f v + 1)
    (hoth : ∀ x, x ≠ u → x ≠ v → f' x = f x) :
    listHalfHarvest bs f' ≤ listHalfHarvest bs f :=
  listHalfHarvest_clique_step bs f f' u v (listDisj_imp_clique bs u v huv) hu2 hu_eq hv_eq hoth

/-- Single-branch delivery helper (factored out for structural termination of `deliver_listHalfHarvest`). -/
private theorem deliver_one_branch {W : Type} [DecidableEq W] (H : Graph W) (t : W)
    (T : BlockTree) (ι : BVert T → W)
    (hinj : ∀ x y, ι x = ι y → x = y)
    (hne_t : ∀ x, ι x ≠ t)
    (hadj : ∀ u v, T.graph.adj u v → H.adj (ι u) (ι v))
    (hroot : H.adj (ι none) t)
    (f : Board (BVert T)) (B : Board W) (hB : ∀ x, f x ≤ B (ι x)) :
    Delivers H B t (harvest T.graph none f / 2) := by
  rcases harvest_delivers T.graph none f with ⟨E, hr, hE⟩
  have hlift := reach_embed T.graph H ι hinj hadj (fun _ => 0) (fun _ => rfl) hr
  let B0 : Board W := fun w => if ∃ v, ι v = w then total T.graph.verts (fun v => if ι v = w then f v else 0) else 0
  have hleB : leBoard B0 B := fun w => by
    dsimp only [B0]; by_cases hex : ∃ v, ι v = w
    · rcases hex with ⟨v, rfl⟩
      have hex' : ∃ v', ι v' = ι v := ⟨v, rfl⟩
      rw [ite_eq_left_iff.mpr (fun hn => absurd hex' hn)]
      have hc : total T.graph.verts (fun u => if ι u = ι v then f u else 0) =
          total T.graph.verts (fun u => if u = v then f v else 0) :=
        total_congr (fun u _ => by
          by_cases h : u = v
          · subst h; rw [ite_eq_left_iff.mpr (fun hn => absurd rfl hn), ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
          · have hne : ι u ≠ ι v := fun hc => h (hinj u v hc)
            rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne), ite_eq_right_iff.mpr (fun hc => absurd hc h)])
      rw [hc, total_ite_eq T.graph.nodup (T.graph.complete v)]; exact hB v
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hex)]; exact Nat.zero_le _
  rcases reach_mono H hleB hlift with ⟨E', hr', hE'⟩
  have hE'_root : harvest T.graph none f ≤ E' (ι none) := by
    have h1 := hE' (ι none)
    have hex : ∃ v, ι v = ι none := ⟨none, rfl⟩
    dsimp only at h1; simp only [hex, ↓reduceIte] at h1
    have h2 := le_total_of_mem (f := fun v => if ι v = ι none then E v else 0) (T.graph.complete none)
    have heq : (if ι none = ι none then E none else 0) = E none := by simp
    rw [heq] at h2; omega
  have hfire : ∀ k, ∀ C : Board W, 2 * k ≤ C (ι none) → Delivers H C t k := by
    intro k; induction k with
    | zero => intro C _; exact ⟨C, .refl C, Nat.zero_le _⟩
    | succ k ih =>
      intro C hC
      let C' : Board W := fun w => if w = ι none then C (ι none) - 2 else if w = t then C t + 1 else C w
      have hst : Step H C C' := ⟨ι none, t, hroot, by omega, by simp [C']; omega,
        by simp [C', Ne.symm (hne_t none)], fun w h1 h2 => by simp [C', h1, h2]⟩
      have hC' : leBoard (addBoard (single t 1) (fun w => if w = t then C' t - 1 else C' w)) C' := fun w => by
        unfold addBoard single; by_cases h : w = t
        · subst h; simp only [↓reduceIte]; dsimp only [C']; rw [ite_eq_right_iff.mpr (fun hc => absurd hc (Ne.symm (hne_t none))), ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]; omega
        · simp only [h, ↓reduceIte, Nat.zero_add]; exact Nat.le_refl _
      have h2 : 2 * k ≤ (if ι none = t then C' t - 1 else C' (ι none)) := by
        simp only [hne_t none, ↓reduceIte, C']; omega
      rcases ih (fun w => if w = t then C' t - 1 else C' w) h2 with ⟨Ef, hrf, hEf⟩
      rcases reach_mono H hC' (reach_add_left H (single t 1) hrf) with ⟨Ef', hrf', hEf'⟩
      refine ⟨Ef', reach_trans (.tail (.refl _) hst) hrf', ?_⟩
      have := hEf' t; unfold addBoard single at this; simp at this; omega
  rcases hfire (harvest T.graph none f / 2) E' (by omega) with ⟨Ef, hrf, hEf⟩
  exact ⟨Ef, reach_trans hr' hrf, hEf⟩

/-- Helper: given any `f : LVert bs → Nat`, inside a host graph `H` where every `bs`-branch embeds
    disjointly via `ι : LVert bs → W` (preserving `listDisjAdj`) and every `isBranchRoot bs r` is
    adjacent to a target `t : W`, we can deliver `listHalfHarvest bs f` pebbles to `t`! -/
private theorem deliver_listHalfHarvest {W : Type} [DecidableEq W] (H : Graph W) (t : W) :
    ∀ (bs : BranchList) (ι : LVert bs → W),
      (∀ x y, ι x = ι y → x = y) →
      (∀ x, ι x ≠ t) →
      (∀ u v, listDisjAdj bs u v = true → H.adj (ι u) (ι v)) →
      (∀ r, isBranchRoot bs r = true → H.adj (ι r) t) →
      ∀ (f : LVert bs → Nat) (B : Board W), (∀ x, f x ≤ B (ι x)) →
        Delivers H B t (listHalfHarvest bs f)
  | .one T, ι, hinj, hne_t, hadj, hroot, f, B, hB =>
    deliver_one_branch H t T ι hinj hne_t hadj (hroot none rfl) f B hB
  | .cons T bs, ι, hinj, hne_t, hadj, hroot, f, B, hB => by
    unfold listHalfHarvest
    let B_T : Board W := fun w => if ∃ x, ι (Sum.inl x) = w then B w else 0
    let B_bs : Board W := fun w => if ∃ y, ι (Sum.inr y) = w then B w else 0
    have hle_split : leBoard (addBoard B_T B_bs) B := fun w => by
      unfold addBoard; dsimp only [B_T, B_bs]
      by_cases h1 : ∃ x, ι (Sum.inl x) = w
      · have h2 : ¬ ∃ y, ι (Sum.inr y) = w := by
          rintro ⟨y, hy⟩; rcases h1 with ⟨x, hx⟩; have := hinj (Sum.inl x) (Sum.inr y) (hx.trans hy.symm); cases this
        simp [h1, h2]
      · by_cases h2 : ∃ y, ι (Sum.inr y) = w <;> simp [h1, h2]
    have hd1 : Delivers H B_T t (harvest T.graph none (fun x => f (Sum.inl x)) / 2) :=
      deliver_one_branch H t T (fun x => ι (Sum.inl x)) (fun x y h => Sum.inl.inj (hinj _ _ h))
        (fun x => hne_t (Sum.inl x)) (fun u v huv => hadj (Sum.inl u) (Sum.inl v) huv)
        (hroot (Sum.inl none) rfl) (fun x => f (Sum.inl x)) B_T
        (fun x => by dsimp only [B_T]; have hex : ∃ z, ι (Sum.inl z) = ι (Sum.inl x) := ⟨x, rfl⟩; simp only [hex, ↓reduceIte]; exact hB (Sum.inl x))
    have hd2 : Delivers H B_bs t (listHalfHarvest bs (fun x => f (Sum.inr x))) :=
      deliver_listHalfHarvest H t bs (fun y => ι (Sum.inr y)) (fun x y h => Sum.inr.inj (hinj _ _ h))
        (fun y => hne_t (Sum.inr y)) (fun u v huv => hadj (Sum.inr u) (Sum.inr v) huv)
        (fun r hr => hroot (Sum.inr r) hr) (fun y => f (Sum.inr y)) B_bs
        (fun y => by dsimp only [B_bs]; have hex : ∃ z, ι (Sum.inr z) = ι (Sum.inr y) := ⟨y, rfl⟩; simp only [hex, ↓reduceIte]; exact hB (Sum.inr y))
    rcases hd1 with ⟨E1, hr1, hE1⟩
    rcases hd2 with ⟨E2, hr2, hE2⟩
    have hcomb : Reach H (addBoard B_T B_bs) (addBoard E1 E2) :=
      reach_trans (reach_add_right H B_bs hr1) (reach_add_left H E1 hr2)
    rcases reach_mono H hle_split hcomb with ⟨Ef, hrf, hEf⟩
    refine ⟨Ef, hrf, ?_⟩
    have := hEf t; unfold addBoard at this; omega

/-- **Exact Clique Harvest Formula (§4):** `harvest (clique bs) none B = B none + ∑ ⌊d_i / 2⌋`. -/
theorem harvest_clique (bs : BranchList) (B : Board (BVert (.clique bs))) :
    harvest (BlockTree.clique bs).graph none B =
      B none + listHalfHarvest bs (fun x => B (some x)) := by
  let G := (BlockTree.clique bs).graph
  have hstep : ∀ {A C : Board (BVert (.clique bs))}, Step G A C →
      C none + listHalfHarvest bs (fun x => C (some x)) ≤
      A none + listHalfHarvest bs (fun x => A (some x)) := by
    intro A C hst
    rcases hst with ⟨u, v, huv, hu2, hu_eq, hv_eq, hoth⟩
    cases u with
    | none =>
      cases v with
      | none => exact absurd huv (G.irrefl none)
      | some v1 =>
        have hadd := listHalfHarvest_add1_root bs (fun x => A (some x)) (fun x => C (some x)) v1 huv hv_eq
          (fun x h => hoth (some x) (fun hc => by cases hc) (fun hc => h (Option.some.inj hc)))
        omega
    | some u1 =>
      cases v with
      | none =>
        have hsub := listHalfHarvest_sub2_root bs (fun x => A (some x)) (fun x => C (some x)) u1 huv hu2 hu_eq
          (fun x h => hoth (some x) (fun hc => h (Option.some.inj hc)) (fun hc => by cases hc))
        rw [hv_eq]; omega
      | some v1 =>
        have h0 : C none = A none := hoth none (fun h => by cases h) (fun h => by cases h)
        have hclq := listHalfHarvest_clique_step bs (fun x => A (some x)) (fun x => C (some x)) u1 v1 huv hu2 hu_eq hv_eq
          (fun x h1 h2 => hoth (some x) (fun hc => h1 (Option.some.inj hc)) (fun hc => h2 (Option.some.inj hc)))
        rw [h0]; omega
  have hreach : ∀ {A E : Board (BVert (.clique bs))}, Reach G A E →
      E none + listHalfHarvest bs (fun x => E (some x)) ≤
      A none + listHalfHarvest bs (fun x => A (some x)) := by
    intro A E hr; induction hr with
    | refl => exact Nat.le_refl _
    | tail _ hs ih => exact Nat.le_trans (hstep hs) ih
  have hub : harvest G none B ≤ B none + listHalfHarvest bs (fun x => B (some x)) := by
    rcases harvest_delivers G none B with ⟨E, hr, hE⟩
    have := hreach hr; omega
  have hlb : B none + listHalfHarvest bs (fun x => B (some x)) ≤ harvest G none B := by
    let Bpriv : Board (BVert (.clique bs)) := privBoard B
    have hsplit : B = addBoard Bpriv (single none (B none)) := by
      funext w; unfold addBoard single; dsimp only [Bpriv]; cases w <;> simp [privBoard]
    have hdel : Delivers G Bpriv none (listHalfHarvest bs (fun x => B (some x))) :=
      deliver_listHalfHarvest G none bs some (fun _ _ h => Option.some.inj h) (fun _ h => by cases h)
        (fun u v huv => listDisj_imp_clique bs u v huv)
        (fun r hr => hr) (fun x => B (some x)) Bpriv (fun x => Nat.le_refl _)
    have h1 := le_harvest_of_delivers G hdel
    have hadd := harvest_add_root G none Bpriv (B none)
    rw [← hsplit] at hadd; omega
  dsimp only [G] at hub hlb; omega

private theorem deliver_one_branch_split {W : Type} [DecidableEq W] (H : Graph W) (t₁ t₂ : W)
    (T : BlockTree) (ι : BVert T → W)
    (hinj : ∀ x y, ι x = ι y → x = y)
    (hadj : ∀ u v, T.graph.adj u v → H.adj (ι u) (ι v))
    (hrt : H.adj (ι none) t₁ ∧ H.adj (ι none) t₂)
    (f : Board (BVert T)) (B0 : Board W) (hB0 : ∀ x, f x ≤ B0 (ι x))
    (k1 k2 : Nat) (hk : k1 + k2 = harvest T.graph none f / 2) :
    CoversDist H B0 (addBoard (single t₁ k1) (single t₂ k2)) := by
  rcases harvest_delivers T.graph none f with ⟨E, hr, hE⟩
  have hlift := reach_embed T.graph H ι hinj hadj (fun _ => 0) (fun _ => rfl) hr
  let Bi : Board W := fun w => if ∃ v, ι v = w then total T.graph.verts (fun v => if ι v = w then f v else 0) else 0
  have hle0 : leBoard Bi B0 := fun w => by
    dsimp only [Bi]; by_cases hex : ∃ v, ι v = w
    · rcases hex with ⟨v, rfl⟩
      have hex' : ∃ v', ι v' = ι v := ⟨v, rfl⟩
      rw [ite_eq_left_iff.mpr (fun hn => absurd hex' hn)]
      have hc : total T.graph.verts (fun u => if ι u = ι v then f u else 0) =
          total T.graph.verts (fun u => if u = v then f v else 0) :=
        total_congr (fun u _ => by
          by_cases h : u = v
          · subst h; rw [ite_eq_left_iff.mpr (fun hn => absurd rfl hn), ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
          · have hne : ι u ≠ ι v := fun hc => h (hinj u v hc)
            rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne), ite_eq_right_iff.mpr (fun hc => absurd hc h)])
      rw [hc, total_ite_eq T.graph.nodup (T.graph.complete v)]; exact hB0 v
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hex)]; exact Nat.zero_le _
  rcases reach_mono H hle0 hlift with ⟨E', hr', hE'⟩
  have hE'_r : 2 * k1 + 2 * k2 ≤ E' (ι none) := by
    have h1 := hE' (ι none); have hex : ∃ v, ι v = ι none := ⟨none, rfl⟩
    dsimp only at h1; simp only [hex, ↓reduceIte] at h1
    have h2 := le_total_of_mem (f := fun v => if ι v = ι none then E v else 0) (T.graph.complete none)
    have heq : (if ι none = ι none then E none else 0) = E none := by simp
    rw [heq] at h2; omega
  have hfire_to : ∀ (tgt : W), H.adj (ι none) tgt → ∀ m,
      CoversDist H (single (ι none) (2 * m)) (single tgt m) := by
    intro tgt htgt m; induction m with
    | zero => exact ⟨single (ι none) 0, .refl _, fun w => by simp [single]⟩
    | succ m ihm =>
      have hne' : ι none ≠ tgt := fun h => H.irrefl tgt (h ▸ htgt)
      have hsp : single (ι none) (2 * (m + 1)) = addBoard (single (ι none) (2 * m)) (single (ι none) 2) := by
        funext w; unfold addBoard single; by_cases h : w = ι none <;> simp [h] <;> omega
      have h1 : CoversDist H (single (ι none) 2) (single tgt 1) :=
        ⟨single tgt 1, .tail (.refl _) ⟨ι none, tgt, htgt, by simp [single], by simp [single, hne'],
          by simp [single, Ne.symm hne'], fun w h1 h2 => by simp [single, h1, h2]⟩, fun _ => Nat.le_refl _⟩
      rcases ihm with ⟨Ea, hra, hEa⟩; rcases h1 with ⟨Eb, hrb, hEb⟩
      refine ⟨addBoard Ea Eb, by rw [hsp]; exact reach_trans (reach_add_right H _ hra) (reach_add_left H _ hrb), fun w => ?_⟩
      unfold addBoard single at *; have := hEa w; have := hEb w; by_cases h : w = tgt <;> simp [h] at * <;> omega
  rcases hfire_to t₁ hrt.1 k1 with ⟨Ea, hra, hEa⟩
  rcases hfire_to t₂ hrt.2 k2 with ⟨Eb, hrb, hEb⟩
  have hle_E' : leBoard (addBoard (single (ι none) (2 * k1)) (single (ι none) (2 * k2))) E' := fun w => by
    unfold addBoard single; by_cases h : w = ι none <;> simp [h] <;> omega
  rcases reach_mono H hle_E' (reach_trans (reach_add_right H _ hra) (reach_add_left H _ hrb)) with ⟨Ef, hrf, hEf⟩
  exact ⟨Ef, reach_trans hr' hrf, fun w => by have := hEf w; have := hEa w; have := hEb w; unfold addBoard at *; omega⟩

private theorem deliver_listHalfHarvest_split {W : Type} [DecidableEq W] (H : Graph W) (t₁ t₂ : W) :
    ∀ (bs : BranchList) (ι : LVert bs → W),
      (∀ x y, ι x = ι y → x = y) →
      (∀ x, ι x ≠ t₁ ∧ ι x ≠ t₂) →
      (∀ u v, listDisjAdj bs u v = true → H.adj (ι u) (ι v)) →
      (∀ r, isBranchRoot bs r = true → H.adj (ι r) t₁ ∧ H.adj (ι r) t₂) →
      ∀ (f : LVert bs → Nat) (B0 : Board W),
        (∀ x, f x ≤ B0 (ι x)) →
        ∀ k1 k2, k1 + k2 = listHalfHarvest bs f →
          CoversDist H B0 (addBoard (single t₁ k1) (single t₂ k2))
  | .one T, ι, hinj, _, hadj, hrt, f, B0, hB0, k1, k2, hk =>
    deliver_one_branch_split H t₁ t₂ T ι hinj hadj (hrt none rfl) f B0 hB0 k1 k2 hk
  | .cons T bs, ι, hinj, hne, hadj, hrt, f, B0, hB0, k1, k2, hk => by
    unfold listHalfHarvest at hk
    let hT := harvest T.graph none (fun x => f (Sum.inl x)) / 2
    let k1a := min k1 hT; let k2a := hT - k1a
    let k1b := k1 - k1a; let k2b := k2 - k2a
    let B_L : Board W := fun w => if ∃ x, ι (Sum.inl x) = w then B0 w else 0
    let B_R : Board W := fun w => if ∃ y, ι (Sum.inr y) = w then B0 w else 0
    have hle_sp : leBoard (addBoard B_L B_R) B0 := fun w => by
      unfold addBoard; dsimp only [B_L, B_R]
      by_cases h1 : ∃ x, ι (Sum.inl x) = w
      · have h2 : ¬ ∃ y, ι (Sum.inr y) = w := by rintro ⟨y, hy⟩; rcases h1 with ⟨x, hx⟩; have := hinj (Sum.inl x) (Sum.inr y) (hx.trans hy.symm); cases this
        simp [h1, h2]
      · by_cases h2 : ∃ y, ι (Sum.inr y) = w <;> simp [h1, h2]
    have hcL : CoversDist H B_L (addBoard (single t₁ k1a) (single t₂ k2a)) :=
      deliver_one_branch_split H t₁ t₂ T (fun x => ι (Sum.inl x)) (fun x y h => Sum.inl.inj (hinj _ _ h))
        (fun u v huv => hadj (Sum.inl u) (Sum.inl v) huv)
        (hrt (Sum.inl none) rfl) (fun x => f (Sum.inl x)) B_L
        (fun x => by dsimp only [B_L]; have hex : ∃ z, ι (Sum.inl z) = ι (Sum.inl x) := ⟨x, rfl⟩; simp only [hex, ↓reduceIte]; exact hB0 (Sum.inl x))
        k1a k2a (by dsimp only [k1a, k2a, hT]; omega)
    have hcR : CoversDist H B_R (addBoard (single t₁ k1b) (single t₂ k2b)) :=
      deliver_listHalfHarvest_split H t₁ t₂ bs (fun y => ι (Sum.inr y)) (fun x y h => Sum.inr.inj (hinj _ _ h))
        (fun y => hne (Sum.inr y)) (fun u v huv => hadj (Sum.inr u) (Sum.inr v) huv)
        (fun r hr => hrt (Sum.inr r) hr) (fun y => f (Sum.inr y)) B_R
        (fun y => by dsimp only [B_R]; have hex : ∃ z, ι (Sum.inr z) = ι (Sum.inr y) := ⟨y, rfl⟩; simp only [hex, ↓reduceIte]; exact hB0 (Sum.inr y))
        k1b k2b (by dsimp only [k1a, k2a, k1b, k2b, hT]; omega)
    rcases hcL with ⟨Ea, hra, hEa⟩; rcases hcR with ⟨Eb, hrb, hEb⟩
    rcases reach_mono H hle_sp (reach_trans (reach_add_right H B_R hra) (reach_add_left H Ea hrb)) with ⟨Ef, hrf, hEf⟩
    refine ⟨Ef, hrf, fun w => ?_⟩
    have hf := hEf w; have ha := hEa w; have hb := hEb w
    unfold addBoard at hf; unfold addBoard single at ha hb ⊢; dsimp only [k1a, k2a, k1b, k2b, hT] at ha hb ⊢
    by_cases h1 : w = t₁ <;> by_cases h2 : w = t₂
    · have h12 : t₁ = t₂ := h1.symm.trans h2
      rw [h1, h12] at hf ha hb ⊢; simp at ha hb ⊢; omega
    · have h12 : t₁ ≠ t₂ := fun h => h2 (h1.trans h)
      rw [h1] at hf ha hb ⊢; simp [h12] at ha hb ⊢; omega
    · have h21 : t₂ ≠ t₁ := fun h => h1 (h2.trans h)
      rw [h2] at hf ha hb ⊢; simp [h21] at ha hb ⊢; omega
    · simp [h1, h2] at ha hb ⊢

/-- **Exact Two-Gate Harvest Formula — Equation (7):**
    On `twoGate opps g₁ g₂`, `harvest = B none + twoGateHarvest k y z`,
    where `k = ∑ ⌊x_i / 2⌋`, `y = harvest g₁`, `z = harvest g₂`! -/
theorem harvest_twoGate (opps : BranchList) (g₁ g₂ : BlockTree)
    (B : Board (BVert (.twoGate opps g₁ g₂))) :
    harvest (BlockTree.twoGate opps g₁ g₂).graph none B =
      B none + twoGateHarvest
        (listHalfHarvest opps (fun x => B (some (Sum.inl x))))
        (harvest g₁.graph none (fun x => B (some (Sum.inr (Sum.inl x)))))
        (harvest g₂.graph none (fun x => B (some (Sum.inr (Sum.inr x))))) := by
  let G := (BlockTree.twoGate opps g₁ g₂).graph
  let Φ : Board (BVert (.twoGate opps g₁ g₂)) → Nat := fun C =>
    C none + twoGateHarvest
      (listHalfHarvest opps (fun x => C (some (Sum.inl x))))
      (harvest g₁.graph none (fun x => C (some (Sum.inr (Sum.inl x)))))
      (harvest g₂.graph none (fun x => C (some (Sum.inr (Sum.inr x)))))
  have htgh_mono : ∀ k₁ k₂ y₁ y₂ z₁ z₂, k₁ ≤ k₂ → y₁ ≤ y₂ → z₁ ≤ z₂ →
      twoGateHarvest k₁ y₁ z₁ ≤ twoGateHarvest k₂ y₂ z₂ := fun k₁ k₂ y₁ y₂ z₁ z₂ hk hy hz => by
    unfold twoGateHarvest; split <;> split <;> omega
  -- Upper bound: `Φ` is nonincreasing on EVERY edge of `twoGate opps g₁ g₂`!
  have hstep : ∀ {A C : Board (BVert (.twoGate opps g₁ g₂))}, Step G A C → Φ C ≤ Φ A := by
    intro A C hst
    rcases hst with ⟨u, v, huv, hu2, hu_eq, hv_eq, hoth⟩
    -- Abbreviations for the 3 private parts of A and C:
    let fA := fun x => A (some (Sum.inl x)); let fC := fun x => C (some (Sum.inl x))
    let g1A := fun x => A (some (Sum.inr (Sum.inl x))); let g1C := fun x => C (some (Sum.inr (Sum.inl x)))
    let g2A := fun x => A (some (Sum.inr (Sum.inr x))); let g2C := fun x => C (some (Sum.inr (Sum.inr x)))
    cases u with
    | none =>
      cases v with
      | none => exact absurd huv (G.irrefl none)
      | some sv =>
        cases sv with
        | inl _ => simp [G, BlockTree.graph, blockAdj] at huv
        | inr gv =>
          cases gv with
          | inl v₁ =>
            cases v₁ with
            | none =>
              have hf : fC = fA := funext (fun x => hoth _ (fun h => by cases h) (fun h => by cases h))
              have hg2 : g2C = g2A := funext (fun x => hoth _ (fun h => by cases h) (fun h => by cases h))
              have hg1 : g1C = addBoard g1A (single none 1) := by
                funext x; unfold addBoard single; dsimp only [g1C, g1A]
                by_cases h : x = none
                · subst h; simp only [↓reduceIte]; exact hv_eq
                · simp only [h, ↓reduceIte, Nat.add_zero]; exact hoth _ (fun h => by cases h) (fun hc => h (Sum.inl.inj (Sum.inr.inj (Option.some.inj hc))))
              dsimp only [Φ]; change C none + twoGateHarvest (listHalfHarvest opps fC) (harvest g₁.graph none g1C) (harvest g₂.graph none g2C) ≤
                A none + twoGateHarvest (listHalfHarvest opps fA) (harvest g₁.graph none g1A) (harvest g₂.graph none g2A)
              rw [hf, hg2, hg1, harvest_add_root]; unfold twoGateHarvest; split <;> omega
            | some _ => simp [G, BlockTree.graph, blockAdj] at huv
          | inr v₂ =>
            cases v₂ with
            | none =>
              have hf : fC = fA := funext (fun x => hoth _ (fun h => by cases h) (fun h => by cases h))
              have hg1 : g1C = g1A := funext (fun x => hoth _ (fun h => by cases h) (fun h => by cases h))
              have hg2 : g2C = addBoard g2A (single none 1) := by
                funext x; unfold addBoard single; dsimp only [g2C, g2A]
                by_cases h : x = none
                · subst h; simp only [↓reduceIte]; exact hv_eq
                · simp only [h, ↓reduceIte, Nat.add_zero]; exact hoth _ (fun h => by cases h) (fun hc => h (Sum.inr.inj (Sum.inr.inj (Option.some.inj hc))))
              dsimp only [Φ]; change C none + twoGateHarvest (listHalfHarvest opps fC) (harvest g₁.graph none g1C) (harvest g₂.graph none g2C) ≤
                A none + twoGateHarvest (listHalfHarvest opps fA) (harvest g₁.graph none g1A) (harvest g₂.graph none g2A)
              rw [hf, hg1, hg2, harvest_add_root]; unfold twoGateHarvest; split <;> omega
            | some _ => simp [G, BlockTree.graph, blockAdj] at huv
    | some su =>
      cases su with
      | inl uo =>
        cases v with
        | none => simp [G, BlockTree.graph, blockAdj] at huv
        | some sv =>
          cases sv with
          | inl vo =>
            have h0 : C none = A none := hoth none (fun h => by cases h) (fun h => by cases h)
            have hg1 : g1C = g1A := funext (fun x => hoth _ (fun h => by cases h) (fun h => by cases h))
            have hg2 : g2C = g2A := funext (fun x => hoth _ (fun h => by cases h) (fun h => by cases h))
            have hfl := listHalfHarvest_disj_step opps fA fC uo vo huv hu2 hu_eq hv_eq
              (fun x h1 h2 => hoth _ (fun hc => h1 (Sum.inl.inj (Option.some.inj hc))) (fun hc => h2 (Sum.inl.inj (Option.some.inj hc))))
            dsimp only [Φ]; change C none + twoGateHarvest (listHalfHarvest opps fC) (harvest g₁.graph none g1C) (harvest g₂.graph none g2C) ≤
              A none + twoGateHarvest (listHalfHarvest opps fA) (harvest g₁.graph none g1A) (harvest g₂.graph none g2A)
            rw [h0, hg1, hg2]; have := htgh_mono _ _ _ _ _ _ hfl (Nat.le_refl (harvest g₁.graph none g1A)) (Nat.le_refl (harvest g₂.graph none g2A)); omega
          | inr gv =>
            cases gv with
            | inl v₁ =>
              cases v₁ with
              | none =>
                have h0 : C none = A none := hoth none (fun h => by cases h) (fun h => by cases h)
                have hg2 : g2C = g2A := funext (fun x => hoth _ (fun h => by cases h) (fun h => by cases h))
                have hrt : isBranchRoot opps uo = true := by simp only [G, BlockTree.graph, blockAdj, Option.isNone, Bool.and_true] at huv; exact huv
                have hsub := listHalfHarvest_sub2_root opps fA fC uo hrt hu2 hu_eq
                  (fun x h => hoth _ (fun hc => h (Sum.inl.inj (Option.some.inj hc))) (fun hc => by cases hc))
                have hg1 : g1C = addBoard g1A (single none 1) := by
                  funext x; unfold addBoard single; dsimp only [g1C, g1A]
                  by_cases h : x = none
                  · subst h; simp only [↓reduceIte]; exact hv_eq
                  · simp only [h, ↓reduceIte, Nat.add_zero]; exact hoth _ (fun hc => by cases hc) (fun hc => h (Sum.inl.inj (Sum.inr.inj (Option.some.inj hc))))
                dsimp only [Φ]; change C none + twoGateHarvest (listHalfHarvest opps fC) (harvest g₁.graph none g1C) (harvest g₂.graph none g2C) ≤
                  A none + twoGateHarvest (listHalfHarvest opps fA) (harvest g₁.graph none g1A) (harvest g₂.graph none g2A)
                rw [h0, hg2, hg1, harvest_add_root, ← hsub]; unfold twoGateHarvest; split <;> split <;> omega
              | some _ => simp [G, BlockTree.graph, blockAdj] at huv
            | inr v₂ =>
              cases v₂ with
              | none =>
                have h0 : C none = A none := hoth none (fun h => by cases h) (fun h => by cases h)
                have hg1 : g1C = g1A := funext (fun x => hoth _ (fun h => by cases h) (fun h => by cases h))
                have hrt : isBranchRoot opps uo = true := by simp only [G, BlockTree.graph, blockAdj, Option.isNone, Bool.and_true] at huv; exact huv
                have hsub := listHalfHarvest_sub2_root opps fA fC uo hrt hu2 hu_eq
                  (fun x h => hoth _ (fun hc => h (Sum.inl.inj (Option.some.inj hc))) (fun hc => by cases hc))
                have hg2 : g2C = addBoard g2A (single none 1) := by
                  funext x; unfold addBoard single; dsimp only [g2C, g2A]
                  by_cases h : x = none
                  · subst h; simp only [↓reduceIte]; exact hv_eq
                  · simp only [h, ↓reduceIte, Nat.add_zero]; exact hoth _ (fun hc => by cases hc) (fun hc => h (Sum.inr.inj (Sum.inr.inj (Option.some.inj hc))))
                dsimp only [Φ]; change C none + twoGateHarvest (listHalfHarvest opps fC) (harvest g₁.graph none g1C) (harvest g₂.graph none g2C) ≤
                  A none + twoGateHarvest (listHalfHarvest opps fA) (harvest g₁.graph none g1A) (harvest g₂.graph none g2A)
                rw [h0, hg1, hg2, harvest_add_root, ← hsub]; unfold twoGateHarvest; split <;> split <;> omega
              | some _ => simp [G, BlockTree.graph, blockAdj] at huv
      | inr gu =>
        cases gu with
        | inl u₁ =>
          cases v with
          | none =>
            cases u₁ with
            | none =>
              have hf : fC = fA := funext (fun x => hoth _ (fun h => by cases h) (fun h => by cases h))
              have hg2 : g2C = g2A := funext (fun x => hoth _ (fun h => by cases h) (fun h => by cases h))
              have hg1 : g1A = addBoard g1C (single none 2) := by
                funext x; unfold addBoard single; dsimp only [g1A, g1C]
                by_cases h : x = none
                · subst h; simp only [↓reduceIte]; omega
                · simp only [h, ↓reduceIte, Nat.add_zero]; exact (hoth _ (fun hc => h (Sum.inl.inj (Sum.inr.inj (Option.some.inj hc)))) (fun hc => by cases hc)).symm
              dsimp only [Φ]; change C none + twoGateHarvest (listHalfHarvest opps fC) (harvest g₁.graph none g1C) (harvest g₂.graph none g2C) ≤
                A none + twoGateHarvest (listHalfHarvest opps fA) (harvest g₁.graph none g1A) (harvest g₂.graph none g2A)
              rw [hv_eq, hf, hg2, hg1, harvest_add_root]; unfold twoGateHarvest; split <;> omega
            | some _ => simp [G, BlockTree.graph, blockAdj] at huv
          | some sv =>
            cases sv with
            | inl vo =>
              cases u₁ with
              | none =>
                have h0 : C none = A none := hoth none (fun h => by cases h) (fun h => by cases h)
                have hg2 : g2C = g2A := funext (fun x => hoth _ (fun h => by cases h) (fun h => by cases h))
                have hrt : isBranchRoot opps vo = true := by simp only [G, BlockTree.graph, blockAdj, Option.isNone, Bool.true_and] at huv; exact huv
                have hadd := listHalfHarvest_add1_root opps fA fC vo hrt hv_eq
                  (fun x h => hoth _ (fun hc => by cases hc) (fun hc => h (Sum.inl.inj (Option.some.inj hc))))
                have hg1 : g1A = addBoard g1C (single none 2) := by
                  funext x; unfold addBoard single; dsimp only [g1A, g1C]
                  by_cases h : x = none
                  · subst h; simp only [↓reduceIte]; omega
                  · simp only [h, ↓reduceIte, Nat.add_zero]; exact (hoth _ (fun hc => h (Sum.inl.inj (Sum.inr.inj (Option.some.inj hc)))) (fun hc => by cases hc)).symm
                dsimp only [Φ]; change C none + twoGateHarvest (listHalfHarvest opps fC) (harvest g₁.graph none g1C) (harvest g₂.graph none g2C) ≤
                  A none + twoGateHarvest (listHalfHarvest opps fA) (harvest g₁.graph none g1A) (harvest g₂.graph none g2A)
                rw [h0, hg2, hg1, harvest_add_root]; unfold twoGateHarvest; split <;> split <;> omega
              | some _ => simp [G, BlockTree.graph, blockAdj] at huv
            | inr gv =>
              cases gv with
              | inl v₁ =>
                have h0 : C none = A none := hoth none (fun h => by cases h) (fun h => by cases h)
                have hf : fC = fA := funext (fun x => hoth _ (fun h => by cases h) (fun h => by cases h))
                have hg2 : g2C = g2A := funext (fun x => hoth _ (fun h => by cases h) (fun h => by cases h))
                have hst1 : Step g₁.graph g1A g1C := ⟨u₁, v₁, huv, hu2, hu_eq, hv_eq, fun x h1 h2 =>
                  hoth _ (fun hc => h1 (Sum.inl.inj (Sum.inr.inj (Option.some.inj hc))))
                         (fun hc => h2 (Sum.inl.inj (Sum.inr.inj (Option.some.inj hc))))⟩
                have hg1 := harvest_reach_le g₁.graph none (.tail (.refl _) hst1)
                dsimp only [Φ]; change C none + twoGateHarvest (listHalfHarvest opps fC) (harvest g₁.graph none g1C) (harvest g₂.graph none g2C) ≤
                  A none + twoGateHarvest (listHalfHarvest opps fA) (harvest g₁.graph none g1A) (harvest g₂.graph none g2A)
                rw [h0, hf, hg2]; have := htgh_mono _ _ _ _ _ _ (Nat.le_refl (listHalfHarvest opps fA)) hg1 (Nat.le_refl (harvest g₂.graph none g2A)); omega
              | inr _ => simp [G, BlockTree.graph, blockAdj] at huv
        | inr u₂ =>
          cases v with
          | none =>
            cases u₂ with
            | none =>
              have hf : fC = fA := funext (fun x => hoth _ (fun h => by cases h) (fun h => by cases h))
              have hg1 : g1C = g1A := funext (fun x => hoth _ (fun h => by cases h) (fun h => by cases h))
              have hg2 : g2A = addBoard g2C (single none 2) := by
                funext x; unfold addBoard single; dsimp only [g2A, g2C]
                by_cases h : x = none
                · subst h; simp only [↓reduceIte]; omega
                · simp only [h, ↓reduceIte, Nat.add_zero]; exact (hoth _ (fun hc => h (Sum.inr.inj (Sum.inr.inj (Option.some.inj hc)))) (fun hc => by cases hc)).symm
              dsimp only [Φ]; change C none + twoGateHarvest (listHalfHarvest opps fC) (harvest g₁.graph none g1C) (harvest g₂.graph none g2C) ≤
                A none + twoGateHarvest (listHalfHarvest opps fA) (harvest g₁.graph none g1A) (harvest g₂.graph none g2A)
              rw [hv_eq, hf, hg1, hg2, harvest_add_root]; unfold twoGateHarvest; split <;> omega
            | some _ => simp [G, BlockTree.graph, blockAdj] at huv
          | some sv =>
            cases sv with
            | inl vo =>
              cases u₂ with
              | none =>
                have h0 : C none = A none := hoth none (fun h => by cases h) (fun h => by cases h)
                have hg1 : g1C = g1A := funext (fun x => hoth _ (fun h => by cases h) (fun h => by cases h))
                have hrt : isBranchRoot opps vo = true := by simp only [G, BlockTree.graph, blockAdj, Option.isNone, Bool.true_and] at huv; exact huv
                have hadd := listHalfHarvest_add1_root opps fA fC vo hrt hv_eq
                  (fun x h => hoth _ (fun hc => by cases hc) (fun hc => h (Sum.inl.inj (Option.some.inj hc))))
                have hg2 : g2A = addBoard g2C (single none 2) := by
                  funext x; unfold addBoard single; dsimp only [g2A, g2C]
                  by_cases h : x = none
                  · subst h; simp only [↓reduceIte]; omega
                  · simp only [h, ↓reduceIte, Nat.add_zero]; exact (hoth _ (fun hc => h (Sum.inr.inj (Sum.inr.inj (Option.some.inj hc)))) (fun hc => by cases hc)).symm
                dsimp only [Φ]; change C none + twoGateHarvest (listHalfHarvest opps fC) (harvest g₁.graph none g1C) (harvest g₂.graph none g2C) ≤
                  A none + twoGateHarvest (listHalfHarvest opps fA) (harvest g₁.graph none g1A) (harvest g₂.graph none g2A)
                rw [h0, hg1, hg2, harvest_add_root]; unfold twoGateHarvest; split <;> split <;> omega
              | some _ => simp [G, BlockTree.graph, blockAdj] at huv
            | inr gv =>
              cases gv with
              | inl _ => simp [G, BlockTree.graph, blockAdj] at huv
              | inr v₂ =>
                have h0 : C none = A none := hoth none (fun h => by cases h) (fun h => by cases h)
                have hf : fC = fA := funext (fun x => hoth _ (fun h => by cases h) (fun h => by cases h))
                have hg1 : g1C = g1A := funext (fun x => hoth _ (fun h => by cases h) (fun h => by cases h))
                have hst2 : Step g₂.graph g2A g2C := ⟨u₂, v₂, huv, hu2, hu_eq, hv_eq, fun x h1 h2 =>
                  hoth _ (fun hc => h1 (Sum.inr.inj (Sum.inr.inj (Option.some.inj hc))))
                         (fun hc => h2 (Sum.inr.inj (Sum.inr.inj (Option.some.inj hc))))⟩
                have hg2 := harvest_reach_le g₂.graph none (.tail (.refl _) hst2)
                dsimp only [Φ]; change C none + twoGateHarvest (listHalfHarvest opps fC) (harvest g₁.graph none g1C) (harvest g₂.graph none g2C) ≤
                  A none + twoGateHarvest (listHalfHarvest opps fA) (harvest g₁.graph none g1A) (harvest g₂.graph none g2A)
                rw [h0, hf, hg1]; have := htgh_mono _ _ _ _ _ _ (Nat.le_refl (listHalfHarvest opps fA)) (Nat.le_refl (harvest g₁.graph none g1A)) hg2; omega
  have hreach : ∀ {A E : Board (BVert (.twoGate opps g₁ g₂))}, Reach G A E → Φ E ≤ Φ A := by
    intro A E hr; induction hr with
    | refl => exact Nat.le_refl _
    | tail _ hs ih => exact Nat.le_trans (hstep hs) ih
  have hub : harvest G none B ≤ Φ B := by
    rcases harvest_delivers G none B with ⟨E, hr, hE⟩
    have := hreach hr; dsimp only [Φ] at this ⊢; omega
  -- Lower bound: harvest `y` at `g₁.root`, `z` at `g₂.root`, and distribute `k` pairs from `opps` to `g₁.root` and `g₂.root`!
  have hlb : Φ B ≤ harvest G none B := by
    let g1Root : BVert (.twoGate opps g₁ g₂) := some (Sum.inr (Sum.inl none))
    let g2Root : BVert (.twoGate opps g₁ g₂) := some (Sum.inr (Sum.inr none))
    let k := listHalfHarvest opps (fun x => B (some (Sum.inl x)))
    let y := harvest g₁.graph none (fun x => B (some (Sum.inr (Sum.inl x))))
    let z := harvest g₂.graph none (fun x => B (some (Sum.inr (Sum.inr x))))
    -- Step A: split `privBoard B = B_opp + B_g1 + B_g2`, harvest `y` at `g1Root` and `z` at `g2Root`,
    -- and deliver `k1` to `g1Root` + `k2` to `g2Root` (`k1 + k2 = k`, with `k1 = 1` if `k > 0 ∧ y % 2 = 1`, else `0`)!
    let B_opp : Board (BVert (.twoGate opps g₁ g₂)) := fun w => match w with | some (Sum.inl x) => B (some (Sum.inl x)) | _ => 0
    let B_g1 : Board (BVert (.twoGate opps g₁ g₂)) := fun w => match w with | some (Sum.inr (Sum.inl x)) => B (some (Sum.inr (Sum.inl x))) | _ => 0
    let B_g2 : Board (BVert (.twoGate opps g₁ g₂)) := fun w => match w with | some (Sum.inr (Sum.inr x)) => B (some (Sum.inr (Sum.inr x))) | _ => 0
    have hsplit : B = addBoard (single none (B none)) (addBoard B_opp (addBoard B_g1 B_g2)) := by
      funext w; unfold addBoard single; dsimp only [B_opp, B_g1, B_g2]
      cases w with
      | none => simp
      | some sv => cases sv with | inl _ => simp | inr gv => cases gv <;> simp
    have hdel_g1 : Delivers G B_g1 g1Root y := by
      rcases harvest_delivers g₁.graph none (fun x => B (some (Sum.inr (Sum.inl x)))) with ⟨E1, hr1, hE1⟩
      let ι1 : BVert g₁ → BVert (.twoGate opps g₁ g₂) := fun x => some (Sum.inr (Sum.inl x))
      have hlift := reach_embed g₁.graph G ι1 (fun _ _ h => Sum.inl.inj (Sum.inr.inj (Option.some.inj h)))
        (fun _ _ h => h) (fun _ => 0) (fun _ => rfl) hr1
      have hinit : leBoard (fun w => if ∃ v, ι1 v = w then total g₁.graph.verts (fun v => if ι1 v = w then B (some (Sum.inr (Sum.inl v))) else 0) else 0) B_g1 := fun w => by
        by_cases hex : ∃ v, ι1 v = w
        · rcases hex with ⟨v, rfl⟩
          have hex' : ∃ v', ι1 v' = ι1 v := ⟨v, rfl⟩; simp only [hex', ↓reduceIte]
          have hc : total g₁.graph.verts (fun u => if ι1 u = ι1 v then B (some (Sum.inr (Sum.inl u))) else 0) =
              total g₁.graph.verts (fun u => if u = v then B (some (Sum.inr (Sum.inl v))) else 0) :=
            total_congr (fun u _ => by
              by_cases h : u = v
              · subst h; simp
              · have hne : ι1 u ≠ ι1 v := fun hc => h (Sum.inl.inj (Sum.inr.inj (Option.some.inj hc)))
                simp [h, hne])
          rw [hc, total_ite_eq g₁.graph.nodup (g₁.graph.complete v)]; exact Nat.le_refl _
        · simp only [hex, ↓reduceIte]; exact Nat.zero_le _
      rcases reach_mono G hinit hlift with ⟨E', hr', hE'⟩
      refine ⟨E', hr', ?_⟩
      have h1 := hE' g1Root; have hex : ∃ v, ι1 v = g1Root := ⟨none, rfl⟩
      dsimp only at h1; simp only [hex, ↓reduceIte] at h1
      have h2 := le_total_of_mem (f := fun v => if ι1 v = g1Root then E1 v else 0) (g₁.graph.complete none)
      have heq : (if ι1 none = g1Root then E1 none else 0) = E1 none := by simp [ι1, g1Root]
      rw [heq] at h2; omega
    have hdel_g2 : Delivers G B_g2 g2Root z := by
      rcases harvest_delivers g₂.graph none (fun x => B (some (Sum.inr (Sum.inr x)))) with ⟨E2, hr2, hE2⟩
      let ι2 : BVert g₂ → BVert (.twoGate opps g₁ g₂) := fun x => some (Sum.inr (Sum.inr x))
      have hlift := reach_embed g₂.graph G ι2 (fun _ _ h => Sum.inr.inj (Sum.inr.inj (Option.some.inj h)))
        (fun _ _ h => h) (fun _ => 0) (fun _ => rfl) hr2
      have hinit : leBoard (fun w => if ∃ v, ι2 v = w then total g₂.graph.verts (fun v => if ι2 v = w then B (some (Sum.inr (Sum.inr v))) else 0) else 0) B_g2 := fun w => by
        by_cases hex : ∃ v, ι2 v = w
        · rcases hex with ⟨v, rfl⟩
          have hex' : ∃ v', ι2 v' = ι2 v := ⟨v, rfl⟩; simp only [hex', ↓reduceIte]
          have hc : total g₂.graph.verts (fun u => if ι2 u = ι2 v then B (some (Sum.inr (Sum.inr u))) else 0) =
              total g₂.graph.verts (fun u => if u = v then B (some (Sum.inr (Sum.inr v))) else 0) :=
            total_congr (fun u _ => by
              by_cases h : u = v
              · subst h; simp
              · have hne : ι2 u ≠ ι2 v := fun hc => h (Sum.inr.inj (Sum.inr.inj (Option.some.inj hc)))
                simp [h, hne])
          rw [hc, total_ite_eq g₂.graph.nodup (g₂.graph.complete v)]; exact Nat.le_refl _
        · simp only [hex, ↓reduceIte]; exact Nat.zero_le _
      rcases reach_mono G hinit hlift with ⟨E', hr', hE'⟩
      refine ⟨E', hr', ?_⟩
      have h1 := hE' g2Root; have hex : ∃ v, ι2 v = g2Root := ⟨none, rfl⟩
      dsimp only at h1; simp only [hex, ↓reduceIte] at h1
      have h2 := le_total_of_mem (f := fun v => if ι2 v = g2Root then E2 v else 0) (g₂.graph.complete none)
      have heq : (if ι2 none = g2Root then E2 none else 0) = E2 none := by simp [ι2, g2Root]
      rw [heq] at h2; omega
    -- From `addBoard (single g1Root y') (single g2Root z')`, fire `y'/2 + z'/2` directly to `none`!
    have hfire_gate : ∀ (u : BVert (.twoGate opps g₁ g₂)), G.adj u none → ∀ m, Delivers G (single u (2 * m)) none m := by
      intro u hu m; induction m with
      | zero => exact ⟨single u 0, .refl _, Nat.zero_le _⟩
      | succ m ih =>
        have hne : u ≠ none := fun h => G.irrefl none (h ▸ hu)
        have hsp : single u (2 * (m + 1)) = addBoard (single u (2 * m)) (single u 2) := by
          funext w; unfold addBoard single; by_cases h : w = u <;> simp [h] <;> omega
        have h1 : Delivers G (single u 2) none 1 := by
          let E1 : Board (BVert (.twoGate opps g₁ g₂)) := single none 1
          refine ⟨E1, .tail (.refl _) ⟨u, none, hu, by simp [single], by simp [E1, single, hne],
            by simp [E1, single, Ne.symm hne], fun w h1 h2 => by simp [E1, single, h1, h2]⟩, by simp [E1, single]⟩
        rcases ih with ⟨Ea, hra, hEa⟩; rcases h1 with ⟨Eb, hrb, hEb⟩
        refine ⟨addBoard Ea Eb, by rw [hsp]; exact reach_trans (reach_add_right G _ hra) (reach_add_left G _ hrb), by unfold addBoard; omega⟩
    have hdel_gates : ∀ y' z', Delivers G (addBoard (single g1Root y') (single g2Root z')) none (y' / 2 + z' / 2) := by
      intro y' z'
      have h1 : Delivers G (single g1Root y') none (y' / 2) :=
        delivers_mono G (fun w => by unfold single; split <;> omega) (hfire_gate g1Root rfl (y' / 2))
      have h2 : Delivers G (single g2Root z') none (z' / 2) :=
        delivers_mono G (fun w => by unfold single; split <;> omega) (hfire_gate g2Root rfl (z' / 2))
      rcases h1 with ⟨Ea, hra, hEa⟩; rcases h2 with ⟨Eb, hrb, hEb⟩
      exact ⟨addBoard Ea Eb, reach_trans (reach_add_right G _ hra) (reach_add_left G _ hrb), by unfold addBoard; omega⟩
    have hopp_split : ∀ k1 k2, k1 + k2 = k →
        CoversDist G B_opp (addBoard (single g1Root k1) (single g2Root k2)) :=
      deliver_listHalfHarvest_split G g1Root g2Root opps (fun x => some (Sum.inl x))
        (fun _ _ h => Sum.inl.inj (Option.some.inj h))
        (fun _ => ⟨(fun h => by dsimp only [g1Root] at h; cases (Option.some.inj h)),
                   (fun h => by dsimp only [g2Root] at h; cases (Option.some.inj h))⟩) (fun _ _ h => h)
        (fun _ hr => ⟨by change (isBranchRoot opps _ && true) = true; simp [hr],
                      by change (isBranchRoot opps _ && true) = true; simp [hr]⟩)
        (fun x => B (some (Sum.inl x))) B_opp (fun _ => Nat.le_refl _)
    let k1 := if k = 0 then 0 else if y % 2 = 1 then 1 else 0
    let k2 := k - k1
    have hsum_target : (y + k1) / 2 + (z + k2) / 2 = twoGateHarvest k y z := by
      unfold twoGateHarvest; dsimp only [k1, k2]
      by_cases hk0 : k = 0
      · simp [hk0]
      · by_cases hy1 : y % 2 = 1 <;> simp [hk0, hy1] <;> omega
    have hk12 : k1 + k2 = k := by
      dsimp only [k1, k2]
      by_cases hk0 : k = 0
      · simp [hk0]
      · by_cases hy1 : y % 2 = 1 <;> simp [hk0, hy1] <;> omega
    rcases hopp_split k1 k2 hk12 with ⟨Eo, hro, hEo⟩
    rcases hdel_g1 with ⟨E1, hr1, hE1⟩
    rcases hdel_g2 with ⟨E2, hr2, hE2⟩
    have hreach_mid : Reach G (addBoard B_opp (addBoard B_g1 B_g2)) (addBoard Eo (addBoard E1 E2)) :=
      reach_trans (reach_add_right G _ hro)
        (reach_add_left G Eo (reach_trans (reach_add_right G _ hr1) (reach_add_left G E1 hr2)))
    have hge_mid : leBoard (addBoard (single g1Root (y + k1)) (single g2Root (z + k2))) (addBoard Eo (addBoard E1 E2)) := fun w => by
      have ho := hEo w
      unfold addBoard single at ho ⊢
      by_cases h1 : w = g1Root
      · subst h1; have hne : g1Root ≠ g2Root := fun h => by cases (Sum.inr.inj (Option.some.inj h))
        simp only [↓reduceIte, hne, Nat.add_zero] at ho ⊢; omega
      · by_cases h2 : w = g2Root
        · subst h2; simp only [h1, ↓reduceIte, Nat.zero_add] at ho ⊢; omega
        · simp [h1, h2]
    rcases hdel_gates (y + k1) (z + k2) with ⟨Ef, hrf, hEf⟩
    rcases reach_mono G hge_mid hrf with ⟨Ef', hrf', hEf'⟩
    have hpriv_del : Delivers G (addBoard B_opp (addBoard B_g1 B_g2)) none (twoGateHarvest k y z) :=
      ⟨Ef', reach_trans hreach_mid hrf', by have := hEf' none; omega⟩
    have h1 := le_harvest_of_delivers G hpriv_del
    have h2 := harvest_add_ge G none (single none (B none)) (addBoard B_opp (addBoard B_g1 B_g2))
    rw [← hsplit, harvest_single_root] at h2
    dsimp only [Φ, k, y, z] at *; omega
  dsimp only [G, Φ] at hub hlb; omega

/-! ### Exact Dyadic Affine Capacity `P_T(t) = T.K + T.W * t` & Exact Rooted Price `T.K + 1` -/

private theorem mul_eq_add_pred_mul (W r : Nat) (h : 1 ≤ W) : W * r = r + (W - 1) * r := by
  have h1 : W = 1 + (W - 1) := by omega
  calc W * r = (1 + (W - 1)) * r := congrArg (· * r) h1
    _ = 1 * r + (W - 1) * r := Nat.add_mul 1 (W - 1) r
    _ = r + (W - 1) * r := by rw [Nat.one_mul]

theorem mass_join_eq (T₁ T₂ : BlockTree) (B : Board (BVert (.join T₁ T₂))) :
    mass (BlockTree.join T₁ T₂).graph B =
      B none + total (nonRootVerts T₁) (fun x => B (some (Sum.inl x))) +
        total (nonRootVerts T₂) (fun x => B (some (Sum.inr x))) := by
  unfold mass; rw [total_blockVerts]
  change B none + total ((nonRootVerts T₁).map Sum.inl ++ (nonRootVerts T₂).map Sum.inr)
    (fun x : NonRoot T₁ ⊕ NonRoot T₂ => B (some x)) = _
  rw [total_append, total_map, total_map]; omega

theorem mass_twoGate_eq (opps : BranchList) (g₁ g₂ : BlockTree)
    (B : Board (BVert (.twoGate opps g₁ g₂))) :
    mass (BlockTree.twoGate opps g₁ g₂).graph B =
      B none + total (listVerts opps) (fun x => B (some (Sum.inl x))) +
        mass g₁.graph (fun x => B (some (Sum.inr (Sum.inl x)))) +
        mass g₂.graph (fun x => B (some (Sum.inr (Sum.inr x)))) := by
  unfold mass; rw [total_blockVerts, total_blockVerts, total_blockVerts]
  change B none + total ((listVerts opps).map Sum.inl ++
      ((none :: (nonRootVerts g₁).map some).map (fun x => Sum.inr (Sum.inl x)) ++
       (none :: (nonRootVerts g₂).map some).map (fun x => Sum.inr (Sum.inr x))))
    (fun x : LVert opps ⊕ (BVert g₁ ⊕ BVert g₂) => B (some x)) = _
  rw [total_append, total_append, total_map, total_map, total_map, total_cons, total_cons, total_map, total_map]; omega

theorem total_listVerts_cons (T : BlockTree) (bs : BranchList) (f : LVert (.cons T bs) → Nat) :
    total (listVerts (.cons T bs)) f =
      mass T.graph (fun x => f (Sum.inl x)) + total (listVerts bs) (fun x => f (Sum.inr x)) := by
  change total ((none :: (nonRootVerts T).map some).map Sum.inl ++ (listVerts bs).map Sum.inr)
    (fun x : BVert T ⊕ LVert bs => f x) = _
  rw [total_append, total_map, total_map]; rfl

mutual
  theorem blockTree_cap_upper : ∀ (T : BlockTree) (B : Board (BVert T)),
      mass T.graph B ≤ T.K + T.W * harvest T.graph none B
    | .leaf, B => by
      have hm : mass BlockTree.leaf.graph B = B none := by
        unfold mass; rw [total_blockVerts]; simp [nonRootVerts]
      have hh : harvest BlockTree.leaf.graph none B = B none := by
        have h1 : B none ≤ harvest BlockTree.leaf.graph none B :=
          le_harvest_of_delivers _ ⟨B, .refl B, Nat.le_refl _⟩
        have h2 := delivers_le_mass _ (harvest_delivers BlockTree.leaf.graph none B)
        omega
      rw [hm, hh, BlockTree.K_leaf, BlockTree.W_leaf]; omega
    | .join T₁ T₂, B => by
      have h1 := blockTree_cap_upper T₁ (joinLeft B)
      have h2 := blockTree_cap_upper T₂ (joinRight B)
      have hm : mass (BlockTree.join T₁ T₂).graph B = B none + mass T₁.graph (joinLeft B) + mass T₂.graph (joinRight B) := by
        rw [mass_join_eq]; unfold mass; rw [total_blockVerts, total_blockVerts]
        change (B none + total (nonRootVerts T₁) (fun x => B (some (Sum.inl x)))) +
          total (nonRootVerts T₂) (fun x => B (some (Sum.inr x))) =
          B none + (0 + total (nonRootVerts T₁) (fun x => B (some (Sum.inl x)))) +
          (0 + total (nonRootVerts T₂) (fun x => B (some (Sum.inr x))))
        omega
      have hh := harvest_join T₁ T₂ B
      have hW := BlockTree.W_join T₁ T₂
      have hW1 : T₁.W ≤ (BlockTree.join T₁ T₂).W := by rw [hW]; omega
      have hW2 : T₂.W ≤ (BlockTree.join T₁ T₂).W := by rw [hW]; omega
      have hWpos : 1 ≤ (BlockTree.join T₁ T₂).W := (BlockTree.join T₁ T₂).W_pos
      have hm1 : T₁.W * harvest T₁.graph none (joinLeft B) ≤ (BlockTree.join T₁ T₂).W * harvest T₁.graph none (joinLeft B) :=
        Nat.mul_le_mul_right _ hW1
      have hm2 : T₂.W * harvest T₂.graph none (joinRight B) ≤ (BlockTree.join T₁ T₂).W * harvest T₂.graph none (joinRight B) :=
        Nat.mul_le_mul_right _ hW2
      have hm0 : B none ≤ (BlockTree.join T₁ T₂).W * B none := Nat.le_mul_of_pos_left _ hWpos
      rw [hm, hh, Nat.mul_add, Nat.mul_add, BlockTree.K_join]; omega
    | .clique bs, B => by
      have hL := branchList_cap_upper bs (fun x => B (some x))
      have hm : mass (BlockTree.clique bs).graph B = B none + total (listVerts bs) (fun x => B (some x)) := by
        unfold mass; rw [total_blockVerts]; rfl
      have hh := harvest_clique bs B
      have hW := BlockTree.W_clique bs
      have hWpos : 1 ≤ (BlockTree.clique bs).W := (BlockTree.clique bs).W_pos
      have hm0 : B none ≤ (BlockTree.clique bs).W * B none := Nat.le_mul_of_pos_left _ hWpos
      rw [hm, hh, Nat.mul_add, hW, BlockTree.K_clique]
      have : 2 * bs.maxW * listHalfHarvest bs (fun x => B (some x)) =
          bs.maxW * (2 * listHalfHarvest bs (fun x => B (some x))) := by
        rw [Nat.mul_comm 2 bs.maxW, Nat.mul_assoc]
      have hL' : total (listVerts bs) (fun x => B (some x)) ≤ bs.sumK + bs.sumW + 2 * bs.maxW * listHalfHarvest bs (fun x => B (some x)) := by
        rw [this]; exact hL
      rw [hW] at hm0; omega
    | .twoGate opps g₁ g₂, B => by
      let f := fun x => B (some (Sum.inl x))
      let g1 := fun x => B (some (Sum.inr (Sum.inl x)))
      let g2 := fun x => B (some (Sum.inr (Sum.inr x)))
      have ho := branchList_cap_upper opps f
      have h1 := blockTree_cap_upper g₁ g1
      have h2 := blockTree_cap_upper g₂ g2
      have hm : mass (BlockTree.twoGate opps g₁ g₂).graph B =
          B none + total (listVerts opps) f + mass g₁.graph g1 + mass g₂.graph g2 :=
        mass_twoGate_eq opps g₁ g₂ B
      have hh := harvest_twoGate opps g₁ g₂ B
      have hW := BlockTree.W_twoGate opps g₁ g₂
      have hWpos : 1 ≤ (BlockTree.twoGate opps g₁ g₂).W := (BlockTree.twoGate opps g₁ g₂).W_pos
      have hm0 : B none ≤ (BlockTree.twoGate opps g₁ g₂).W * B none := Nat.le_mul_of_pos_left _ hWpos
      let k := listHalfHarvest opps f
      let y := harvest g₁.graph none g1
      let z := harvest g₂.graph none g2
      let r := twoGateHarvest k y z
      have hkey : 2 * opps.maxW * k + g₁.W * y + g₂.W * z ≤
          max (g₁.W + g₂.W) (2 * opps.maxW) + (BlockTree.twoGate opps g₁ g₂).W * r := by
        let L := max (max g₁.W g₂.W) (2 * opps.maxW)
        have hW2L : (BlockTree.twoGate opps g₁ g₂).W = 2 * L := by rw [hW]; dsimp only [L]; omega
        by_cases hk0 : k = 0
        · have hr : r = y / 2 + z / 2 := by dsimp only [r]; unfold twoGateHarvest; simp [hk0]
          have hy_le : g₁.W * y ≤ g₁.W + 2 * g₁.W * (y / 2) := by
            have : y ≤ 1 + 2 * (y / 2) := by omega
            calc g₁.W * y ≤ g₁.W * (1 + 2 * (y / 2)) := Nat.mul_le_mul_left _ this
              _ = g₁.W + 2 * g₁.W * (y / 2) := by rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm g₁.W 2]
          have hz_le : g₂.W * z ≤ g₂.W + 2 * g₂.W * (z / 2) := by
            have : z ≤ 1 + 2 * (z / 2) := by omega
            calc g₂.W * z ≤ g₂.W * (1 + 2 * (z / 2)) := Nat.mul_le_mul_left _ this
              _ = g₂.W + 2 * g₂.W * (z / 2) := by rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm g₂.W 2]
          have h2g1 : 2 * g₁.W * (y / 2) ≤ (BlockTree.twoGate opps g₁ g₂).W * (y / 2) := Nat.mul_le_mul_right _ (by rw [hW]; omega)
          have h2g2 : 2 * g₂.W * (z / 2) ≤ (BlockTree.twoGate opps g₁ g₂).W * (z / 2) := Nat.mul_le_mul_right _ (by rw [hW]; omega)
          rw [hk0, Nat.mul_zero, Nat.zero_add, hr, Nat.mul_add]; omega
        · have hr : r = (k + y + z) / 2 := by dsimp only [r]; unfold twoGateHarvest; simp [hk0]
          have hsum_le : k + y + z ≤ 2 * r + 1 := by omega
          have hA : 2 * opps.maxW * k ≤ L * k := Nat.mul_le_mul_right k (by dsimp only [L]; omega)
          have hB : g₁.W * y ≤ L * y := Nat.mul_le_mul_right y (by dsimp only [L]; omega)
          have hC : g₂.W * z ≤ L * z := Nat.mul_le_mul_right z (by dsimp only [L]; omega)
          have hcomb : L * k + L * y + L * z ≤ L * (2 * r + 1) := by
            rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left L hsum_le
          have hL_le : L ≤ max (g₁.W + g₂.W) (2 * opps.maxW) := by dsimp only [L]; omega
          have h2Lr : L * (2 * r + 1) = 2 * L * r + L := by
            rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm L 2]
          rw [hW2L]; omega
      have hh' : harvest (BlockTree.twoGate opps g₁ g₂).graph none B = B none + r := hh
      have h1' : mass g₁.graph g1 ≤ g₁.K + g₁.W * y := h1
      have h2' : mass g₂.graph g2 ≤ g₂.K + g₂.W * z := h2
      rw [hm, hh', Nat.mul_add, BlockTree.K_twoGate]
      have heqA : opps.maxW * (2 * k) = 2 * opps.maxW * k := by rw [← Nat.mul_assoc, Nat.mul_comm opps.maxW 2]
      have ho' : total (listVerts opps) f ≤ opps.sumK + opps.sumW + 2 * opps.maxW * k := by rw [← heqA]; exact ho
      omega

  theorem branchList_cap_upper : ∀ (bs : BranchList) (f : LVert bs → Nat),
      total (listVerts bs) f ≤ bs.sumK + bs.sumW + bs.maxW * (2 * listHalfHarvest bs f)
    | .one T, f => by
      have h := blockTree_cap_upper T f
      have hdiv : harvest T.graph none f ≤ 1 + 2 * (harvest T.graph none f / 2) := by omega
      have hm : T.W * harvest T.graph none f ≤ T.W + T.W * (2 * (harvest T.graph none f / 2)) := by
        calc T.W * harvest T.graph none f ≤ T.W * (1 + 2 * (harvest T.graph none f / 2)) := Nat.mul_le_mul_left _ hdiv
          _ = T.W + T.W * (2 * (harvest T.graph none f / 2)) := by rw [Nat.mul_add, Nat.mul_one]
      change mass T.graph f ≤ T.K + T.W + T.W * (2 * (harvest T.graph none f / 2))
      omega
    | .cons T bs, f => by
      have h1 := blockTree_cap_upper T (fun x => f (Sum.inl x))
      have h2 := branchList_cap_upper bs (fun x => f (Sum.inr x))
      have htot := total_listVerts_cons T bs f
      have hdiv : harvest T.graph none (fun x => f (Sum.inl x)) ≤ 1 + 2 * (harvest T.graph none (fun x => f (Sum.inl x)) / 2) := by omega
      have hm1 : T.W * harvest T.graph none (fun x => f (Sum.inl x)) ≤
          T.W + (BranchList.cons T bs).maxW * (2 * (harvest T.graph none (fun x => f (Sum.inl x)) / 2)) := by
        have hW : T.W ≤ (BranchList.cons T bs).maxW := by rw [BranchList.maxW_eq_max_cons]; omega
        calc T.W * harvest T.graph none (fun x => f (Sum.inl x))
            ≤ T.W * (1 + 2 * (harvest T.graph none (fun x => f (Sum.inl x)) / 2)) := Nat.mul_le_mul_left _ hdiv
          _ = T.W + T.W * (2 * (harvest T.graph none (fun x => f (Sum.inl x)) / 2)) := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ T.W + (BranchList.cons T bs).maxW * (2 * (harvest T.graph none (fun x => f (Sum.inl x)) / 2)) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hW) T.W
      have hm2 : bs.maxW * (2 * listHalfHarvest bs (fun x => f (Sum.inr x))) ≤
          (BranchList.cons T bs).maxW * (2 * listHalfHarvest bs (fun x => f (Sum.inr x))) :=
        Nat.mul_le_mul_right _ (by rw [BranchList.maxW_eq_max_cons]; omega)
      rw [htot]; unfold BranchList.sumK BranchList.sumW listHalfHarvest
      have hdist : (BranchList.cons T bs).maxW * (2 * (harvest T.graph none (fun x => f (Sum.inl x)) / 2 + listHalfHarvest bs (fun x => f (Sum.inr x)))) =
          (BranchList.cons T bs).maxW * (2 * (harvest T.graph none (fun x => f (Sum.inl x)) / 2)) +
          (BranchList.cons T bs).maxW * (2 * listHalfHarvest bs (fun x => f (Sum.inr x))) := by
        rw [Nat.mul_add, Nat.mul_add]
      omega
end

/-- **Exact Rooted Price Upper Bound (`π(T, none) ≤ T.K + 1`)** from `blockTree_cap_upper`! -/
theorem blockTree_price_upper (T : BlockTree) : HasRootedUpper T.graph none 1 (T.K + 1) := by
  intro B hBm
  have hcap := blockTree_cap_upper T B
  have hh : 1 ≤ harvest T.graph none B := by
    by_cases h0 : harvest T.graph none B = 0
    · rw [h0, Nat.mul_zero, Nat.add_zero] at hcap; omega
    · omega
  rcases harvest_delivers T.graph none B with ⟨E, hr, hE⟩
  exact ⟨E, hr, by omega⟩

/-- Every `BlockTree` satisfies `T.graph.order ≤ T.K + 1` (since `all_ones_except none` has harvest 0!). -/
theorem blockTree_order_le_K_succ (T : BlockTree) : T.graph.order ≤ T.K + 1 := by
  let B0 : Board (BVert T) := fun v => if v = none then 0 else 1
  have hstay : ∀ A C : Board (BVert T), Reach T.graph A C → (∀ v, A v ≤ 1) → C = A := by
    intro A C hr; induction hr with
    | refl => intro _; rfl
    | tail _ hs ih => intro hle; rcases hs with ⟨u, _, _, hu2, _, _, _⟩; have heq := ih hle; subst heq; have := hle u; omega
  have hh0 : harvest T.graph none B0 = 0 := by
    rcases harvest_delivers T.graph none B0 with ⟨E, hr, hE⟩
    have heq := hstay B0 E hr (fun v => by dsimp only [B0]; split <;> omega)
    subst heq; simp [B0] at hE; omega
  have hcap := blockTree_cap_upper T B0
  rw [hh0, Nat.mul_zero, Nat.add_zero] at hcap
  have hm : mass T.graph B0 = T.graph.order - 1 := mass_all_ones_except T.graph none
  have hord : 1 ≤ T.graph.order := by
    unfold Graph.order BlockTree.graph blockVerts; simp
  omega

/-- Helper: for powers of two, `2^a < 2^b → 2 * 2^a ≤ 2^b`. -/
private theorem pow2_lt_imp_double_le {a b : Nat} (h : 2 ^ a < 2 ^ b) : 2 * 2 ^ a ≤ 2 ^ b := by
  have hab : a + 1 ≤ b := by
    by_cases hle : b ≤ a
    · have := Nat.pow_le_pow_right (n := 2) (by omega : 1 ≤ 2) hle; omega
    · omega
  have hp := Nat.pow_le_pow_right (n := 2) (by omega : 1 ≤ 2) hab
  rw [Nat.pow_succ] at hp; omega

/-- Helper: `harvest T.graph none B = B none + harvest T.graph none (privBoard B)`. -/
theorem harvest_split_priv (T : BlockTree) (B : Board (BVert T)) :
    harvest T.graph none B = B none + harvest T.graph none (privBoard B) := by
  have hsp : B = addBoard (privBoard B) (single none (B none)) := by
    funext w; unfold addBoard single privBoard; cases w <;> simp
  have hadd := harvest_add_root T.graph none (privBoard B) (B none)
  rw [← hsp] at hadd; omega

/- Exact attainment of `T.K + T.W * t` (in particular at `t = 0`, `HasExactRootedPrice T.graph none 1 (T.K + 1)`!). -/
mutual
  theorem blockTree_cap_tight : ∀ (T : BlockTree) (t : Nat),
      ∃ B : Board (BVert T), harvest T.graph none B ≤ t ∧ mass T.graph B = T.K + T.W * t
    | .leaf, t => by
      refine ⟨single none t, ?_, ?_⟩
      · rw [harvest_single_root]; exact Nat.le_refl _
      · rw [mass_single]; unfold BlockTree.K BlockTree.W BlockTree.exp; omega
    | .join T₁ T₂, t => by
      have hW := BlockTree.W_join T₁ T₂
      by_cases hcmp : T₂.W ≤ T₁.W
      · rcases blockTree_cap_tight T₁ t with ⟨B₁, hh₁, hm₁⟩
        rcases blockTree_cap_tight T₂ 0 with ⟨B₂, hh₂, hm₂⟩
        have hB20 : B₂ none = 0 := by
          have := harvest_split_priv T₂ B₂; omega
        let B : Board (BVert (.join T₁ T₂)) := fun w => match w with
          | none => B₁ none
          | some (Sum.inl v) => B₁ (some v)
          | some (Sum.inr v) => B₂ (some v)
        have hJL : joinLeft B = privBoard B₁ := by funext x; cases x <;> rfl
        have hJR : joinRight B = privBoard B₂ := by funext x; cases x <;> rfl
        have hsp1 := harvest_split_priv T₁ B₁
        have hsp2 := harvest_split_priv T₂ B₂
        have hhB : harvest (BlockTree.join T₁ T₂).graph none B ≤ t := by
          rw [harvest_join, hJL, hJR]; change B₁ none + harvest T₁.graph none (privBoard B₁) + harvest T₂.graph none (privBoard B₂) ≤ t
          omega
        have hmB : mass (BlockTree.join T₁ T₂).graph B = (BlockTree.join T₁ T₂).K + (BlockTree.join T₁ T₂).W * t := by
          rw [mass_join_eq]
          unfold mass at hm₁ hm₂; rw [total_blockVerts] at hm₁ hm₂
          rw [hW, Nat.max_eq_left hcmp]; unfold BlockTree.K; dsimp only [B]; omega
        exact ⟨B, hhB, hmB⟩
      · rcases blockTree_cap_tight T₁ 0 with ⟨B₁, hh₁, hm₁⟩
        rcases blockTree_cap_tight T₂ t with ⟨B₂, hh₂, hm₂⟩
        have hB10 : B₁ none = 0 := by
          have := harvest_split_priv T₁ B₁; omega
        let B : Board (BVert (.join T₁ T₂)) := fun w => match w with
          | none => B₂ none
          | some (Sum.inl v) => B₁ (some v)
          | some (Sum.inr v) => B₂ (some v)
        have hJL : joinLeft B = privBoard B₁ := by funext x; cases x <;> rfl
        have hJR : joinRight B = privBoard B₂ := by funext x; cases x <;> rfl
        have hsp1 := harvest_split_priv T₁ B₁
        have hsp2 := harvest_split_priv T₂ B₂
        have hhB : harvest (BlockTree.join T₁ T₂).graph none B ≤ t := by
          rw [harvest_join, hJL, hJR]; change B₂ none + harvest T₁.graph none (privBoard B₁) + harvest T₂.graph none (privBoard B₂) ≤ t
          omega
        have hmB : mass (BlockTree.join T₁ T₂).graph B = (BlockTree.join T₁ T₂).K + (BlockTree.join T₁ T₂).W * t := by
          rw [mass_join_eq]
          unfold mass at hm₁ hm₂; rw [total_blockVerts] at hm₁ hm₂
          rw [hW, Nat.max_eq_right (by omega : T₁.W ≤ T₂.W)]; unfold BlockTree.K; dsimp only [B]; omega
        exact ⟨B, hhB, hmB⟩
    | .clique bs, t => by
      rcases branchList_cap_tight bs t with ⟨f, hf_h, hf_m⟩
      let B : Board (BVert (.clique bs)) := fun w => match w with | none => 0 | some x => f x
      have hhB : harvest (BlockTree.clique bs).graph none B ≤ t := by
        rw [harvest_clique]; change 0 + listHalfHarvest bs f ≤ t; omega
      have hmB : mass (BlockTree.clique bs).graph B = (BlockTree.clique bs).K + (BlockTree.clique bs).W * t := by
        unfold mass; rw [total_blockVerts]; change 0 + total (listVerts bs) f = _
        rw [hf_m, BlockTree.W_clique]; unfold BlockTree.K
        have : bs.maxW * (2 * t) = 2 * bs.maxW * t := by rw [← Nat.mul_assoc, Nat.mul_comm bs.maxW 2]
        omega
      exact ⟨B, hhB, hmB⟩
    | .twoGate opps g₁ g₂, t => by
      have hW := BlockTree.W_twoGate opps g₁ g₂
      by_cases hAdom : g₁.W ≤ opps.maxW ∧ g₂.W ≤ opps.maxW
      · rcases branchList_cap_tight opps (2 * t + 1) with ⟨fo, hfo_h, hfo_m⟩
        rcases blockTree_cap_tight g₁ 0 with ⟨B1, hB1_h, hB1_m⟩
        rcases blockTree_cap_tight g₂ 0 with ⟨B2, hB2_h, hB2_m⟩
        let B : Board (BVert (.twoGate opps g₁ g₂)) := fun w => match w with
          | none => 0
          | some (Sum.inl x) => fo x
          | some (Sum.inr (Sum.inl x)) => B1 x
          | some (Sum.inr (Sum.inr x)) => B2 x
        have hhB : harvest (BlockTree.twoGate opps g₁ g₂).graph none B ≤ t := by
          rw [harvest_twoGate]; change 0 + twoGateHarvest (listHalfHarvest opps fo) (harvest g₁.graph none B1) (harvest g₂.graph none B2) ≤ t
          unfold twoGateHarvest; split <;> omega
        have hmB : mass (BlockTree.twoGate opps g₁ g₂).graph B = (BlockTree.twoGate opps g₁ g₂).K + (BlockTree.twoGate opps g₁ g₂).W * t := by
          have hm : mass (BlockTree.twoGate opps g₁ g₂).graph B = total (listVerts opps) fo + mass g₁.graph B1 + mass g₂.graph B2 := by
            rw [mass_twoGate_eq]; change 0 + total (listVerts opps) fo + mass g₁.graph B1 + mass g₂.graph B2 = _; omega
          rw [hm, hfo_m, hB1_m, hB2_m, hW, BlockTree.K_twoGate]
          have hW4 : max (max (2 * g₁.W) (2 * g₂.W)) (4 * opps.maxW) = 4 * opps.maxW := by omega
          have hM2 : max (g₁.W + g₂.W) (2 * opps.maxW) = 2 * opps.maxW := by omega
          rw [hW4, hM2]
          have hmul : opps.maxW * (2 * (2 * t + 1)) = 2 * opps.maxW + 4 * opps.maxW * t := by
            have h1 : 2 * (2 * t + 1) = 2 + 4 * t := by omega
            rw [h1, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm opps.maxW 2, Nat.mul_comm opps.maxW 4]
          rw [hmul, Nat.mul_zero, Nat.mul_zero]; omega
        exact ⟨B, hhB, hmB⟩
      · by_cases hBC : g₂.W ≤ g₁.W
        · have hB2A : 2 * opps.maxW ≤ g₁.W :=
            pow2_lt_imp_double_le (a := opps.maxExp) (b := g₁.exp) (by
              have hlt : opps.maxW < g₁.W := by omega
              exact hlt)
          rcases branchList_cap_tight opps 0 with ⟨fo, hfo_h, hfo_m⟩
          rcases blockTree_cap_tight g₁ (2 * t + 1) with ⟨B1, hB1_h, hB1_m⟩
          rcases blockTree_cap_tight g₂ 1 with ⟨B2, hB2_h, hB2_m⟩
          let B : Board (BVert (.twoGate opps g₁ g₂)) := fun w => match w with
            | none => 0
            | some (Sum.inl x) => fo x
            | some (Sum.inr (Sum.inl x)) => B1 x
            | some (Sum.inr (Sum.inr x)) => B2 x
          have hhB : harvest (BlockTree.twoGate opps g₁ g₂).graph none B ≤ t := by
            rw [harvest_twoGate]; change 0 + twoGateHarvest (listHalfHarvest opps fo) (harvest g₁.graph none B1) (harvest g₂.graph none B2) ≤ t
            unfold twoGateHarvest; split <;> omega
          have hmB : mass (BlockTree.twoGate opps g₁ g₂).graph B = (BlockTree.twoGate opps g₁ g₂).K + (BlockTree.twoGate opps g₁ g₂).W * t := by
            have hm : mass (BlockTree.twoGate opps g₁ g₂).graph B = total (listVerts opps) fo + mass g₁.graph B1 + mass g₂.graph B2 := by
              rw [mass_twoGate_eq]; change 0 + total (listVerts opps) fo + mass g₁.graph B1 + mass g₂.graph B2 = _; omega
            rw [hm, hfo_m, hB1_m, hB2_m, hW, BlockTree.K_twoGate]
            have hW2B : max (max (2 * g₁.W) (2 * g₂.W)) (4 * opps.maxW) = 2 * g₁.W := by omega
            have hMBC : max (g₁.W + g₂.W) (2 * opps.maxW) = g₁.W + g₂.W := by omega
            rw [hW2B, hMBC]
            have hmul : g₁.W * (2 * t + 1) = g₁.W + 2 * g₁.W * t := by
              rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm g₁.W 2]; omega
            rw [hmul, Nat.mul_zero, Nat.mul_one]; omega
          exact ⟨B, hhB, hmB⟩
        · have hC2A : 2 * opps.maxW ≤ g₂.W :=
            pow2_lt_imp_double_le (a := opps.maxExp) (b := g₂.exp) (by
              have hlt : opps.maxW < g₂.W := by omega
              exact hlt)
          rcases branchList_cap_tight opps 0 with ⟨fo, hfo_h, hfo_m⟩
          rcases blockTree_cap_tight g₁ 1 with ⟨B1, hB1_h, hB1_m⟩
          rcases blockTree_cap_tight g₂ (2 * t + 1) with ⟨B2, hB2_h, hB2_m⟩
          let B : Board (BVert (.twoGate opps g₁ g₂)) := fun w => match w with
            | none => 0
            | some (Sum.inl x) => fo x
            | some (Sum.inr (Sum.inl x)) => B1 x
            | some (Sum.inr (Sum.inr x)) => B2 x
          have hhB : harvest (BlockTree.twoGate opps g₁ g₂).graph none B ≤ t := by
            rw [harvest_twoGate]; change 0 + twoGateHarvest (listHalfHarvest opps fo) (harvest g₁.graph none B1) (harvest g₂.graph none B2) ≤ t
            unfold twoGateHarvest; split <;> omega
          have hmB : mass (BlockTree.twoGate opps g₁ g₂).graph B = (BlockTree.twoGate opps g₁ g₂).K + (BlockTree.twoGate opps g₁ g₂).W * t := by
            have hm : mass (BlockTree.twoGate opps g₁ g₂).graph B = total (listVerts opps) fo + mass g₁.graph B1 + mass g₂.graph B2 := by
              rw [mass_twoGate_eq]; change 0 + total (listVerts opps) fo + mass g₁.graph B1 + mass g₂.graph B2 = _; omega
            rw [hm, hfo_m, hB1_m, hB2_m, hW, BlockTree.K_twoGate]
            have hW2C : max (max (2 * g₁.W) (2 * g₂.W)) (4 * opps.maxW) = 2 * g₂.W := by omega
            have hMBC : max (g₁.W + g₂.W) (2 * opps.maxW) = g₁.W + g₂.W := by omega
            rw [hW2C, hMBC]
            have hmul : g₂.W * (2 * t + 1) = g₂.W + 2 * g₂.W * t := by
              rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm g₂.W 2]; omega
            rw [hmul, Nat.mul_zero, Nat.mul_one]; omega
          exact ⟨B, hhB, hmB⟩

  theorem branchList_cap_tight : ∀ (bs : BranchList) (k : Nat),
      ∃ f : LVert bs → Nat, listHalfHarvest bs f ≤ k ∧ total (listVerts bs) f = bs.sumK + bs.sumW + bs.maxW * (2 * k)
    | .one T, k => by
      rcases blockTree_cap_tight T (2 * k + 1) with ⟨B, hh, hm⟩
      refine ⟨B, by change harvest T.graph none B / 2 ≤ k; omega, ?_⟩
      change mass T.graph B = T.K + T.W + T.W * (2 * k)
      rw [hm, Nat.mul_add, Nat.mul_one]; omega
    | .cons T bs, k => by
      by_cases hcmp : bs.maxW ≤ T.W
      · rcases blockTree_cap_tight T (2 * k + 1) with ⟨B1, hh1, hm1⟩
        rcases branchList_cap_tight bs 0 with ⟨f2, hh2, hm2⟩
        let f : LVert (.cons T bs) → Nat := fun x => match x with | Sum.inl v => B1 v | Sum.inr v => f2 v
        refine ⟨f, by change harvest T.graph none B1 / 2 + listHalfHarvest bs f2 ≤ k; omega, ?_⟩
        have htot : total (listVerts (.cons T bs)) f = mass T.graph B1 + total (listVerts bs) f2 :=
          total_listVerts_cons T bs f
        rw [htot, hm1, hm2, BranchList.maxW_eq_max_cons, Nat.max_eq_left hcmp,
            BranchList.sumK_cons, BranchList.sumW_cons, Nat.mul_add, Nat.mul_one, Nat.mul_zero]; omega
      · rcases blockTree_cap_tight T 1 with ⟨B1, hh1, hm1⟩
        rcases branchList_cap_tight bs k with ⟨f2, hh2, hm2⟩
        let f : LVert (.cons T bs) → Nat := fun x => match x with | Sum.inl v => B1 v | Sum.inr v => f2 v
        refine ⟨f, by change harvest T.graph none B1 / 2 + listHalfHarvest bs f2 ≤ k; omega, ?_⟩
        have htot : total (listVerts (.cons T bs)) f = mass T.graph B1 + total (listVerts bs) f2 :=
          total_listVerts_cons T bs f
        rw [htot, hm1, hm2, BranchList.maxW_eq_max_cons, Nat.max_eq_right (by omega : T.W ≤ bs.maxW),
            BranchList.sumK_cons, BranchList.sumW_cons, Nat.mul_one]; omega
end

/-- **Exact Rooted Price of Every `BlockTree` (`π(T, none) = T.K + 1`).** -/
theorem blockTree_exact_price (T : BlockTree) : HasExactRootedPrice T.graph none 1 (T.K + 1) := by
  refine ⟨blockTree_price_upper T, fun _ => ?_⟩
  rcases blockTree_cap_tight T 0 with ⟨B, hh, hm⟩
  refine ⟨B, by rw [hm, Nat.mul_zero, Nat.add_zero]; omega, fun hdel => ?_⟩
  have := le_harvest_of_delivers T.graph hdel
  omega

/-! ## 3. Theorem A (Composing Transfer on `BlockTree □ H`) -/

/-- Row fibre `fibre C u : Board W` of a product board `C : Board (V × W)`. -/
def fibre {V W : Type} (C : Board (V × W)) (u : V) : Board W := fun w => C (u, w)

/-- Lift a single-row board `Y : Board W` onto fibre `u` of `V × W`. -/
def liftFibre {V W : Type} [DecidableEq V] (u : V) (Y : Board W) : Board (V × W) :=
  fun p => if p.1 = u then Y p.2 else 0

theorem fibre_addBoard {V W : Type} (A B : Board (V × W)) (u : V) :
    fibre (addBoard A B) u = addBoard (fibre A u) (fibre B u) := rfl

theorem mass_cart_eq_sum_fibres {V W : Type} (G : Graph V) (H : Graph W) (C : Board (V × W)) :
    mass (Cart G H) C = total G.verts (fun u => mass H (fibre C u)) := by
  unfold mass Cart fibre
  change total (G.verts.flatMap (fun u => H.verts.map (fun w => (u, w)))) C =
    total G.verts (fun u => total H.verts (fun w => C (u, w)))
  induction G.verts with
  | nil => rfl
  | cons a t ih =>
    rw [List.flatMap_cons, total_append, total_map, total_cons, ih]

theorem mass_liftFibre {V W : Type} [DecidableEq V] (G : Graph V) (H : Graph W) (u : V) (Y : Board W) :
    mass (Cart G H) (liftFibre u Y) = mass H Y := by
  rw [mass_cart_eq_sum_fibres]
  have hc : total G.verts (fun v => mass H (fibre (liftFibre u Y) v)) =
      total G.verts (fun v => if v = u then mass H Y else 0) :=
    total_congr (fun v _ => by
      by_cases h : v = u
      · subst h
        have hfeq : fibre (liftFibre v Y) v = Y := funext (fun _ => by simp [fibre, liftFibre])
        rw [hfeq, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      · simp only [h, ↓reduceIte]; exact total_zero_of_all_zero (fun w _ => by simp [fibre, liftFibre, h]))
  rw [hc, total_ite_eq G.nodup (G.complete u)]

/-- Lift any `Reach H Y E` inside a single fibre `{u} × H` of `Cart G H`. -/
theorem reach_in_fibre {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : Graph V) (H : Graph W) (u : V) {Y E : Board W} (hr : Reach H Y E) :
    Reach (Cart G H) (liftFibre u Y) (liftFibre u E) := by
  induction hr with
  | refl => exact .refl _
  | @tail A C _ hst ih =>
    apply Reach.tail ih
    rcases hst with ⟨w1, w2, hw, h2, h1eq, h2eq, hoth⟩
    refine ⟨(u, w1), (u, w2), Or.inl ⟨rfl, hw⟩, by simp [liftFibre, h2],
      by simp [liftFibre, h1eq], by simp [liftFibre, h2eq], fun p hp1 hp2 => ?_⟩
    by_cases hu : p.1 = u
    · have hne1 : p.2 ≠ w1 := fun h => hp1 (Prod.ext hu h)
      have hne2 : p.2 ≠ w2 := fun h => hp2 (Prod.ext hu h)
      simp [liftFibre, hu, hoth p.2 hne1 hne2]
    · simp [liftFibre, hu]

/-- Cross an entire packet `F` from fibre `u` to an adjacent fibre `v` (using `2 * F` on `u`). -/
theorem reach_cross_packet {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : Graph V) (H : Graph W) {u v : V} (huv : G.adj u v) (F : Board W) :
    Reach (Cart G H) (liftFibre u (fun w => 2 * F w)) (liftFibre v F) := by
  have huv_ne : u ≠ v := fun h => G.irrefl u (h ▸ huv)
  have hsingle : ∀ (w : W) (m : Nat),
      Reach (Cart G H) (single (u, w) (2 * m)) (single (v, w) m) := by
    intro w m; induction m with
    | zero =>
      have h0 : single (u, w) (2 * 0) = single (v, w) 0 := by
        funext p; unfold single; split <;> split <;> simp
      rw [h0]; exact .refl _
    | succ m ih =>
      have hsp1 : single (u, w) (2 * (m + 1)) = addBoard (single (u, w) (2 * m)) (single (u, w) 2) := by
        funext p; unfold addBoard single; by_cases h : p = (u, w) <;> simp [h] <;> omega
      have hsp2 : single (v, w) (m + 1) = addBoard (single (v, w) m) (single (v, w) 1) := by
        funext p; unfold addBoard single; by_cases h : p = (v, w) <;> simp [h] <;> omega
      have h1 : Step (Cart G H) (single (u, w) 2) (single (v, w) 1) :=
        ⟨(u, w), (v, w), Or.inr ⟨rfl, huv⟩, by simp [single],
          by simp [single, huv_ne], by simp [single, Ne.symm huv_ne],
          fun p h1 h2 => by simp [single, h1, h2]⟩
      rw [hsp1, hsp2]
      exact reach_trans (reach_add_right _ _ ih) (reach_add_left _ _ (.tail (.refl _) h1))
  -- Build by induction over `l : List W` with `l.Nodup`!
  suffices hlist : ∀ (l : List W), l.Nodup →
      Reach (Cart G H)
        (liftFibre u (fun w => if w ∈ l then 2 * F w else 0))
        (liftFibre v (fun w => if w ∈ l then F w else 0)) by
    have hA : liftFibre u (fun w => if w ∈ H.verts then 2 * F w else 0) = liftFibre u (fun w => 2 * F w) := by
      funext p; unfold liftFibre; simp [H.complete p.2]
    have hE : liftFibre v (fun w => if w ∈ H.verts then F w else 0) = liftFibre v F := by
      funext p; unfold liftFibre; simp [H.complete p.2]
    rw [← hA, ← hE]; exact hlist H.verts H.nodup
  intro l; induction l with
  | nil =>
    intro _
    have h0 : liftFibre u (fun w => if w ∈ ([] : List W) then 2 * F w else 0) =
        liftFibre v (fun w => if w ∈ ([] : List W) then F w else 0) := by
      funext p; simp [liftFibre]
    rw [h0]; exact .refl _
  | cons a t ih =>
    intro hnd; rw [List.nodup_cons] at hnd
    have hspL : liftFibre u (fun w => if w ∈ a :: t then 2 * F w else 0) =
        addBoard (single (u, a) (2 * F a)) (liftFibre u (fun w => if w ∈ t then 2 * F w else 0)) := by
      funext p; unfold addBoard single liftFibre
      by_cases h1 : p.1 = u
      · by_cases h2 : p.2 = a
        · have hp : p = (u, a) := Prod.ext h1 h2
          simp [hp, hnd.1]
        · have hp : p ≠ (u, a) := fun h => h2 (congrArg Prod.snd h)
          simp [hp, h1, h2]
      · have hp : p ≠ (u, a) := fun h => h1 (congrArg Prod.fst h)
        simp [hp, h1]
    have hspR : liftFibre v (fun w => if w ∈ a :: t then F w else 0) =
        addBoard (single (v, a) (F a)) (liftFibre v (fun w => if w ∈ t then F w else 0)) := by
      funext p; unfold addBoard single liftFibre
      by_cases h1 : p.1 = v
      · by_cases h2 : p.2 = a
        · have hp : p = (v, a) := Prod.ext h1 h2
          simp [hp, hnd.1]
        · have hp : p ≠ (v, a) := fun h => h2 (congrArg Prod.snd h)
          simp [hp, h1, h2]
      · have hp : p ≠ (v, a) := fun h => h1 (congrArg Prod.fst h)
        simp [hp, h1]
    rw [hspL, hspR]
    exact reach_trans (reach_add_right _ _ (hsingle a (F a))) (reach_add_left _ _ (ih hnd.2))

/-- Cross `halfFloor X` from fibre `u` to adjacent fibre `v` starting from `liftFibre u X`! -/
theorem reach_cross_halfFloor {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : Graph V) (H : Graph W) {u v : V} (huv : G.adj u v) (X : Board W) :
    ∃ E, Reach (Cart G H) (liftFibre u X) E ∧ leBoard (liftFibre v (halfFloor X)) E := by
  have hle : leBoard (liftFibre u (fun w => 2 * halfFloor X w)) (liftFibre u X) := fun p => by
    unfold liftFibre halfFloor
    by_cases h : p.1 = u
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; exact Nat.zero_le _
  exact reach_mono (Cart G H) hle (reach_cross_packet G H huv (halfFloor X))

/-- Cross an available packet `F` (`PacketAvailable H X F`) from `u` to `v` starting from `liftFibre u X`! -/
theorem reach_cross_avail {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : Graph V) (H : Graph W) {u v : V} (huv : G.adj u v) {X F : Board W}
    (hp : PacketAvailable H X F) :
    ∃ E, Reach (Cart G H) (liftFibre u X) E ∧ leBoard (liftFibre v F) E := by
  rcases hp with ⟨E1, hr1, hE1⟩
  have h1 := reach_in_fibre G H u hr1
  have hle : leBoard (liftFibre u (fun w => 2 * F w)) (liftFibre u E1) := fun p => by
    unfold liftFibre; split
    · exact hE1 p.2
    · exact Nat.zero_le _
  rcases reach_mono (Cart G H) hle (reach_cross_packet G H huv F) with ⟨E2, hr2, hE2⟩
  exact ⟨E2, reach_trans h1 hr2, hE2⟩

/-- Split an available packet `F = F₁ + F₂` from `u` simultaneously to two neighbors `v₁, v₂`! -/
theorem reach_cross_split_avail {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : Graph V) (H : Graph W) {u v₁ v₂ : V} (h1 : G.adj u v₁) (h2 : G.adj u v₂)
    {X F F₁ F₂ : Board W} (hp : PacketAvailable H X F) (hsp : ∀ w, F₁ w + F₂ w = F w) :
    ∃ E, Reach (Cart G H) (liftFibre u X) E ∧
      leBoard (addBoard (liftFibre v₁ F₁) (liftFibre v₂ F₂)) E := by
  rcases hp with ⟨E1, hr1, hE1⟩
  have hlift := reach_in_fibre G H u hr1
  have hle : leBoard (addBoard (liftFibre u (fun w => 2 * F₁ w)) (liftFibre u (fun w => 2 * F₂ w))) (liftFibre u E1) := fun p => by
    unfold addBoard liftFibre
    by_cases h : p.1 = u
    · simp only [h, ↓reduceIte]; have hE := hE1 p.2; dsimp only at hE; have hs := hsp p.2; omega
    · simp only [h, ↓reduceIte]; omega
  have hr_pair := reach_trans (reach_add_right _ _ (reach_cross_packet G H h1 F₁))
    (reach_add_left _ _ (reach_cross_packet G H h2 F₂))
  rcases reach_mono (Cart G H) hle hr_pair with ⟨E2, hr2, hE2⟩
  exact ⟨E2, reach_trans hlift hr2, hE2⟩

private theorem leBoard_liftFibre_of_point {V W : Type} [DecidableEq V]
    (u : V) (Y : Board W) (E : Board (V × W)) (h : ∀ w, Y w ≤ E (u, w)) :
    leBoard (liftFibre u Y) E := fun p => by
  cases p with
  | mk p1 p2 =>
    unfold liftFibre; by_cases hp : p1 = u
    · subst hp; simp only [↓reduceIte]; exact h p2
    · simp only [hp, ↓reduceIte]; exact Nat.zero_le _

/-- From `liftFibre u Y` (with `G.adj u v`), we can deliver `harvest H b Y / 2` pebbles to `(v, b)`! -/
theorem delivers_half_harvest_across {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : Graph V) (H : Graph W) {u v : V} (huv : G.adj u v) (b : W) (Y : Board W) :
    Delivers (Cart G H) (liftFibre u Y) (v, b) (harvest H b Y / 2) := by
  rcases harvest_delivers H b Y with ⟨E1, hr1, hE1⟩
  have hlift := reach_in_fibre G H u hr1
  have hle : leBoard (liftFibre u (fun w => 2 * (single b (harvest H b Y / 2) w))) (liftFibre u E1) := fun p => by
    cases p with
    | mk p1 p2 =>
      unfold liftFibre single; by_cases hp : p1 = u
      · subst hp; simp only [↓reduceIte]
        by_cases hw : p2 = b
        · subst hw; simp only [↓reduceIte]; omega
        · simp only [hw, ↓reduceIte, Nat.mul_zero]; exact Nat.zero_le _
      · simp only [hp, ↓reduceIte]; exact Nat.zero_le _
  rcases reach_mono (Cart G H) hle (reach_cross_packet G H huv (single b (harvest H b Y / 2))) with ⟨E2, hr2, hE2⟩
  refine ⟨E2, reach_trans hlift hr2, ?_⟩
  have := hE2 (v, b); simp [liftFibre, single] at this; exact this

/-- Helper: harvest inside a single fibre `{u} × H` is bounded by full product harvest! -/
theorem harvest_fibre_le_product {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : Graph V) (H : Graph W) (u : V) (b : W) (C : Board (V × W)) :
    harvest H b (fibre C u) ≤ harvest (Cart G H) (u, b) C := by
  rcases harvest_delivers H b (fibre C u) with ⟨E, hr, hE⟩
  have hle : leBoard (liftFibre u (fibre C u)) C := leBoard_liftFibre_of_point u (fibre C u) C (fun _ => Nat.le_refl _)
  rcases reach_mono (Cart G H) hle (reach_in_fibre G H u hr) with ⟨E', hr', hE'⟩
  apply le_harvest_of_delivers (Cart G H)
  refine ⟨E', hr', ?_⟩
  have := hE' (u, b); simp [liftFibre] at this; omega

/-- Helper: if `C` can reach `E` with `leBoard (liftFibre u Y) E`, then `harvest H b Y ≤ harvest (Cart G H) (u, b) C`! -/
theorem harvest_of_reached_fibre {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : Graph V) (H : Graph W) (u : V) (b : W) {C E : Board (V × W)} {Y : Board W}
    (hr : Reach (Cart G H) C E) (hY : leBoard (liftFibre u Y) E) :
    harvest H b Y ≤ harvest (Cart G H) (u, b) C := by
  have h1 : harvest H b Y ≤ harvest H b (fibre E u) :=
    harvest_mono H b (fun w => by have := hY (u, w); simp [liftFibre] at this; exact this)
  have h2 := harvest_fibre_le_product G H u b E
  have h3 := harvest_reach_le (Cart G H) (u, b) hr
  omega

/-- Helper: lift a `Reach (Cart T.graph H)` via an injective adjacency-preserving `ι : BVert T → V₂`,
    keeping external fibres at 0, yielding a board `E'` reachable from any `C` dominating the embedded board! -/
private theorem reach_embed_cart_sub {V₁ V₂ W : Type} [DecidableEq V₁] [DecidableEq V₂] [DecidableEq W]
    (G₁ : Graph V₁) (G₂ : Graph V₂) (H : Graph W) (ι : V₁ → V₂)
    (hinj : ∀ x y, ι x = ι y → x = y)
    (hadj : ∀ u v, G₁.adj u v → G₂.adj (ι u) (ι v))
    (C : Board (V₂ × W)) {E₁ : Board (V₁ × W)}
    (hr : Reach (Cart G₁ H) (fun p => C (ι p.1, p.2)) E₁) :
    ∃ E₂ : Board (V₂ × W),
      Reach (Cart G₂ H) (fun p => if ∃ v, ι v = p.1 then C p else 0) E₂ ∧
      ∀ v w, E₁ (v, w) ≤ E₂ (ι v, w) := by
  have hlift := reach_embed_cart_left G₁ G₂ H ι hinj hadj (fun _ => 0) (fun _ _ => rfl) hr
  have hA : (fun p : V₂ × W => if ∃ v, ι v = p.1 then total G₁.verts (fun v => if ι v = p.1 then C (ι v, p.2) else 0) else 0) =
      (fun p : V₂ × W => if ∃ v, ι v = p.1 then C p else 0) := by
    funext p; cases p with
    | mk p1 p2 =>
      by_cases hex : ∃ v, ι v = p1
      · rcases hex with ⟨v, hv⟩
        have hex' : ∃ v', ι v' = p1 := ⟨v, hv⟩
        rw [ite_eq_left_iff.mpr (fun hn => absurd hex' hn), ite_eq_left_iff.mpr (fun hn => absurd hex' hn)]
        have hc : total G₁.verts (fun u => if ι u = p1 then C (ι u, p2) else 0) =
            total G₁.verts (fun u => if u = v then C (p1, p2) else 0) :=
          total_congr (fun u _ => by
            by_cases h : u = v
            · subst h; rw [hv, ite_eq_left_iff.mpr (fun hn => absurd rfl hn), ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
            · have hne : ι u ≠ p1 := fun heq => h (hinj u v (heq.trans hv.symm))
              rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne), ite_eq_right_iff.mpr (fun hc => absurd hc h)])
        rw [hc, total_ite_eq G₁.nodup (G₁.complete v)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hex), ite_eq_right_iff.mpr (fun h => absurd h hex)]
  rw [hA] at hlift
  refine ⟨_, hlift, fun v w => ?_⟩
  have hex : ∃ u, ι u = ι v := ⟨v, rfl⟩
  rw [ite_eq_left_iff.mpr (fun hn => absurd hex hn)]
  have hge := le_total_of_mem (f := fun u => if ι u = ι v then E₁ (u, w) else 0) (G₁.complete v)
  have heq : (if ι v = ι v then E₁ (v, w) else 0) = E₁ (v, w) := by simp
  rw [heq] at hge; exact hge

/-- Helper: extract a board on `Cart G H` supported only on a predicate `P : V → Prop`. -/
def restrictCart {V W : Type} (P : V → Prop) [DecidablePred P] (C : Board (V × W)) : Board (V × W) :=
  fun p => if P p.1 then C p else 0

/-- Helper: given a list of disjoint embedded `BlockTree`s (`BranchList`) all whose roots are adjacent
    to target(s) in `G`, we can:
    (A) directly cross all half-packets to any common neighbor `tgt`,
    (B) deliver any split `(k1, k2)` with `k1 + k2 = k` to `(tgt₁, b)` and `(tgt₂, b)`, and
    (C) whenever `k` is odd, peel out a distinguished branch `i*` with odd `l = k_{i*}`! -/
private def BranchTransferResult {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : Graph V) (H : Graph W) (b : W) (q : Nat)
    (bs : BranchList) (ι : LVert bs → V) (C : Board (V × W)) (k : Nat) : Prop :=
  (∀ tgt : V, (∀ r, isBranchRoot bs r = true → G.adj (ι r) tgt) →
    ∃ Y : Board W, ∃ E : Board (V × W),
      Reach (Cart G H) (fun p => if ∃ x, ι x = p.1 then C p else 0) E ∧
      leBoard (liftFibre tgt Y) E ∧
      total (listVerts bs) (fun x => mass H (fibre C (ι x))) ≤
        mass H Y + q * (bs.sumK + bs.sumW + (2 * bs.maxW - 1) * k)) ∧
  (∀ tgt₁ tgt₂ : V, (∀ r, isBranchRoot bs r = true → G.adj (ι r) tgt₁ ∧ G.adj (ι r) tgt₂) →
    ∀ k1 k2 : Nat, k1 + k2 = k →
      CoversDist (Cart G H) (fun p => if ∃ x, ι x = p.1 then C p else 0)
        (addBoard (single (tgt₁, b) k1) (single (tgt₂, b) k2))) ∧
  (k % 2 = 1 →
    ∃ (l : Nat) (uStar : V) (C_star C_rest : Board (V × W)) (X_star : Board W),
      l % 2 = 1 ∧ l ≤ k ∧
      (∃ r, isBranchRoot bs r = true ∧ ι r = uStar) ∧
      leBoard (addBoard C_star C_rest) (fun p => if ∃ x, ι x = p.1 then C p else 0) ∧
      harvest H b X_star ≤ 2 * l + 1 ∧
      (∃ E_s, Reach (Cart G H) C_star E_s ∧ leBoard (liftFibre uStar X_star) E_s) ∧
      (∀ tgt : V, (∀ r, isBranchRoot bs r = true → G.adj (ι r) tgt) →
        Delivers (Cart G H) C_rest (tgt, b) (k - l)) ∧
      (∀ tgt : V, (∀ r, isBranchRoot bs r = true → G.adj (ι r) tgt) →
        ∃ Y_rest : Board W, ∃ E_r : Board (V × W),
          Reach (Cart G H) C_rest E_r ∧ leBoard (liftFibre tgt Y_rest) E_r ∧
          total (listVerts bs) (fun x => mass H (fibre C (ι x))) + q * (2 * l + 1) ≤
            mass H X_star + mass H Y_rest + q * (bs.sumK + bs.sumW + (2 * bs.maxW - 1) * (k - l) + bs.maxW * (2 * l))))

/-- Helper: fire `m` pebbles across a single product edge `(u, b) → (v, b)` from `single (u, b) (2 * m)`. -/
private theorem coversDist_push_b {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : Graph V) (H : Graph W) {u v : V} (huv : G.adj u v) (b : W) (m : Nat) :
    CoversDist (Cart G H) (single (u, b) (2 * m)) (single (v, b) m) := by
  have h1 : single (u, b) (2 * m) = liftFibre u (fun w => 2 * (single b m w)) := by
    funext p; unfold single liftFibre
    by_cases h1 : p.1 = u
    · by_cases h2 : p.2 = b
      · have hp : p = (u, b) := Prod.ext h1 h2; simp [hp]
      · have hp : p ≠ (u, b) := fun h => h2 (congrArg Prod.snd h); simp [hp, h1, h2]
    · have hp : p ≠ (u, b) := fun h => h1 (congrArg Prod.fst h); simp [hp, h1]
  have h2 : single (v, b) m = liftFibre v (single b m) := by
    funext p; unfold single liftFibre
    by_cases h1 : p.1 = v
    · by_cases h2 : p.2 = b
      · have hp : p = (v, b) := Prod.ext h1 h2; simp [hp]
      · have hp : p ≠ (v, b) := fun h => h2 (congrArg Prod.snd h); simp [hp, h1, h2]
    · have hp : p ≠ (v, b) := fun h => h1 (congrArg Prod.fst h); simp [hp, h1]
  rw [h1, h2]
  exact ⟨liftFibre v (single b m), reach_cross_packet G H huv (single b m), fun _ => Nat.le_refl _⟩

/- **Theorem A (`thm_block_transfer`):**
    Mutual structural recursion on `BlockTree` and `BranchList` proving Transfer Inequality `(2)`:
    `mass (Cart T.graph H) C + q * t ≤ mass H (fibre E none) + q * (T.K + T.W * t)`
    for EVERY oriented assembly `T : BlockTree` and EVERY `(S)+(D)` partner `(H, b)`! -/
set_option maxHeartbeats 600000 in
mutual
  theorem thm_block_transfer {W : Type} [DecidableEq W] (H : Graph W) (b : W) (q : Nat)
      (hord : H.order ≤ q) (hprice : HasRootedUpper H b 1 q)
      (hS : PassesTestS H b q) (hD : PassesTestD H b q) :
      ∀ (T : BlockTree) (C : Board (BVert T × W)),
        ∃ E : Board (BVert T × W), Reach (Cart T.graph H) C E ∧
          mass (Cart T.graph H) C + q * harvest (Cart T.graph H) (none, b) C ≤
            mass H (fibre E none) + q * (T.K + T.W * harvest (Cart T.graph H) (none, b) C)
    | .leaf, C => by
      refine ⟨C, .refl C, ?_⟩
      have hm : mass (Cart BlockTree.leaf.graph H) C = mass H (fibre C none) := by
        rw [mass_cart_eq_sum_fibres]; change total [none] (fun u => mass H (fibre C u)) = _
        simp [total]
      rw [hm, BlockTree.K_leaf, BlockTree.W_leaf, Nat.zero_add, Nat.one_mul]; omega
    | .join T₁ T₂, C => by
      let G := (BlockTree.join T₁ T₂).graph
      let ι₁ : BVert T₁ → BVert (.join T₁ T₂) := fun x => match x with | none => none | some v => some (Sum.inl v)
      let ι₂ : BVert T₂ → BVert (.join T₁ T₂) := fun x => match x with | none => none | some v => some (Sum.inr v)
      have hinj1 : ∀ x y, ι₁ x = ι₁ y → x = y := fun x y h => by
        cases x <;> cases y
        · rfl
        · cases h
        · cases h
        · exact congrArg some (Sum.inl.inj (Option.some.inj h))
      have hinj2 : ∀ x y, ι₂ x = ι₂ y → x = y := fun x y h => by
        cases x <;> cases y
        · rfl
        · cases h
        · cases h
        · exact congrArg some (Sum.inr.inj (Option.some.inj h))
      have hadj1 : ∀ u v, T₁.graph.adj u v → G.adj (ι₁ u) (ι₁ v) := fun u v h => by
        cases u <;> cases v
        · exact absurd h (T₁.graph.irrefl none)
        · exact h
        · exact h
        · exact h
      have hadj2 : ∀ u v, T₂.graph.adj u v → G.adj (ι₂ u) (ι₂ v) := fun u v h => by
        cases u <;> cases v
        · exact absurd h (T₂.graph.irrefl none)
        · exact h
        · exact h
        · exact h
      let C0 : Board (BVert (.join T₁ T₂) × W) := liftFibre none (fibre C none)
      let C1_priv : Board (BVert (.join T₁ T₂) × W) := fun p => match p.1 with | some (Sum.inl _) => C p | _ => 0
      let C2_priv : Board (BVert (.join T₁ T₂) × W) := fun p => match p.1 with | some (Sum.inr _) => C p | _ => 0
      let C1 : Board (BVert T₁ × W) := fun p => match p.1 with | none => 0 | some v => C (some (Sum.inl v), p.2)
      let C2 : Board (BVert T₂ × W) := fun p => match p.1 with | none => 0 | some v => C (some (Sum.inr v), p.2)
      have hspC : C = addBoard C0 (addBoard C1_priv C2_priv) := by
        funext p; cases p with
        | mk p1 p2 =>
          unfold addBoard; dsimp only [C0, C1_priv, C2_priv, liftFibre, fibre]
          cases p1 with
          | none => simp
          | some s =>
            have hne : (some s : BVert (.join T₁ T₂)) ≠ none := fun h => by cases h
            cases s <;> simp [hne]
      have hC1_eq : (fun p : BVert T₁ × W => C1_priv (ι₁ p.1, p.2)) = C1 := by
        funext p; cases p with | mk p1 p2 => cases p1 <;> rfl
      have hC2_eq : (fun p : BVert T₂ × W => C2_priv (ι₂ p.1, p.2)) = C2 := by
        funext p; cases p with | mk p1 p2 => cases p1 <;> rfl
      have hC1_dom : (fun p : BVert (.join T₁ T₂) × W => if ∃ v, ι₁ v = p.1 then C1_priv p else 0) = C1_priv := by
        funext p; cases p with
        | mk p1 p2 =>
          cases p1 with
          | none => dsimp only [C1_priv]; split <;> rfl
          | some s => cases s with
            | inl v => have hex : ∃ x, ι₁ x = some (Sum.inl v) := ⟨some v, rfl⟩; exact ite_eq_left_iff.mpr (fun hn => absurd hex hn)
            | inr v => dsimp only [C1_priv]; split <;> rfl
      have hC2_dom : (fun p : BVert (.join T₁ T₂) × W => if ∃ v, ι₂ v = p.1 then C2_priv p else 0) = C2_priv := by
        funext p; cases p with
        | mk p1 p2 =>
          cases p1 with
          | none => dsimp only [C2_priv]; split <;> rfl
          | some s => cases s with
            | inl v => dsimp only [C2_priv]; split <;> rfl
            | inr v => have hex : ∃ x, ι₂ x = some (Sum.inr v) := ⟨some v, rfl⟩; exact ite_eq_left_iff.mpr (fun hn => absurd hex hn)
      rcases thm_block_transfer H b q hord hprice hS hD T₁ C1 with ⟨E1, hr1, hE1⟩
      rcases thm_block_transfer H b q hord hprice hS hD T₂ C2 with ⟨E2, hr2, hE2⟩
      rw [← hC1_eq] at hr1; rw [← hC2_eq] at hr2
      rcases reach_embed_cart_sub T₁.graph G H ι₁ hinj1 hadj1 C1_priv hr1 with ⟨E1', hr1', hE1'⟩
      rcases reach_embed_cart_sub T₂.graph G H ι₂ hinj2 hadj2 C2_priv hr2 with ⟨E2', hr2', hE2'⟩
      rw [hC1_dom] at hr1'; rw [hC2_dom] at hr2'
      let r1 := harvest (Cart T₁.graph H) (none, b) C1
      let r2 := harvest (Cart T₂.graph H) (none, b) C2
      let t := harvest (Cart G H) (none, b) C
      have hr12_le : r1 + r2 ≤ t := by
        rcases harvest_delivers (Cart T₁.graph H) (none, b) C1 with ⟨D1, hd1, hD1⟩
        rcases harvest_delivers (Cart T₂.graph H) (none, b) C2 with ⟨D2, hd2, hD2⟩
        rw [← hC1_eq] at hd1; rw [← hC2_eq] at hd2
        rcases reach_embed_cart_sub T₁.graph G H ι₁ hinj1 hadj1 C1_priv hd1 with ⟨D1', hd1', hD1'⟩
        rcases reach_embed_cart_sub T₂.graph G H ι₂ hinj2 hadj2 C2_priv hd2 with ⟨D2', hd2', hD2'⟩
        rw [hC1_dom] at hd1'; rw [hC2_dom] at hd2'
        have hdel : Delivers (Cart G H) C (none, b) (r1 + r2) := by
          refine ⟨addBoard C0 (addBoard D1' D2'), ?_, ?_⟩
          · rw [hspC]
            exact reach_add_left _ C0 (reach_trans (reach_add_right _ _ hd1') (reach_add_left _ _ hd2'))
          · unfold addBoard; have h1 := hD1' none b; have h2 := hD2' none b; dsimp only [ι₁, ι₂] at h1 h2; omega
        exact le_harvest_of_delivers (Cart G H) hdel
      refine ⟨addBoard C0 (addBoard E1' E2'), ?_, ?_⟩
      · rw [hspC]
        exact reach_add_left _ C0 (reach_trans (reach_add_right _ _ hr1') (reach_add_left _ _ hr2'))
      · have hmC : mass (Cart G H) C = mass H (fibre C none) + mass (Cart T₁.graph H) C1 + mass (Cart T₂.graph H) C2 := by
          rw [mass_cart_eq_sum_fibres, mass_cart_eq_sum_fibres, mass_cart_eq_sum_fibres]
          have hmG : total G.verts (fun u => mass H (fibre C u)) =
              mass H (fibre C none) + total (nonRootVerts T₁) (fun x => mass H (fibre C (some (Sum.inl x)))) +
                total (nonRootVerts T₂) (fun x => mass H (fibre C (some (Sum.inr x)))) :=
            mass_join_eq T₁ T₂ (fun u => mass H (fibre C u))
          rw [hmG, total_blockVerts, total_blockVerts]
          have h0_1 : mass H (fibre C1 none) = 0 := total_zero_of_all_zero (fun _ _ => rfl)
          have h0_2 : mass H (fibre C2 none) = 0 := total_zero_of_all_zero (fun _ _ => rfl)
          rw [h0_1, h0_2]
          change (mass H (fibre C none) + total (nonRootVerts T₁) (fun x => mass H (fibre C (some (Sum.inl x))))) +
            total (nonRootVerts T₂) (fun x => mass H (fibre C (some (Sum.inr x)))) =
            mass H (fibre C none) + (0 + total (nonRootVerts T₁) (fun x => mass H (fibre C (some (Sum.inl x))))) +
            (0 + total (nonRootVerts T₂) (fun x => mass H (fibre C (some (Sum.inr x)))))
          omega
        have hmY : mass H (fibre C none) + mass H (fibre E1 none) + mass H (fibre E2 none) ≤
            mass H (fibre (addBoard C0 (addBoard E1' E2')) none) := by
          have h1 : mass H (fibre E1 none) ≤ mass H (fibre E1' none) :=
            total_le_total (fun w _ => hE1' none w)
          have h2 : mass H (fibre E2 none) ≤ mass H (fibre E2' none) :=
            total_le_total (fun w _ => hE2' none w)
          have h3 : mass H (fibre (addBoard C0 (addBoard E1' E2')) none) =
              mass H (fibre C none) + (mass H (fibre E1' none) + mass H (fibre E2' none)) := by
            unfold mass; rw [← total_add, ← total_add]
            exact total_congr (fun w _ => by dsimp only [C0]; unfold fibre addBoard liftFibre; simp)
          omega
        have hW := BlockTree.W_join T₁ T₂
        have hW1 : T₁.W ≤ (BlockTree.join T₁ T₂).W := by rw [hW]; omega
        have hW2 : T₂.W ≤ (BlockTree.join T₁ T₂).W := by rw [hW]; omega
        have hWpos : 1 ≤ (BlockTree.join T₁ T₂).W := (BlockTree.join T₁ T₂).W_pos
        have hW1pos : 1 ≤ T₁.W := T₁.W_pos
        have hW2pos : 1 ≤ T₂.W := T₂.W_pos
        have hE1' : mass (Cart T₁.graph H) C1 ≤ mass H (fibre E1 none) + q * (T₁.K + (T₁.W - 1) * r1) := by
          have hTW := mul_eq_add_pred_mul T₁.W r1 hW1pos
          change mass (Cart T₁.graph H) C1 + q * r1 ≤ mass H (fibre E1 none) + q * (T₁.K + T₁.W * r1) at hE1
          rw [hTW, Nat.mul_add, Nat.mul_add] at hE1; rw [Nat.mul_add]; omega
        have hE2' : mass (Cart T₂.graph H) C2 ≤ mass H (fibre E2 none) + q * (T₂.K + (T₂.W - 1) * r2) := by
          have hTW := mul_eq_add_pred_mul T₂.W r2 hW2pos
          change mass (Cart T₂.graph H) C2 + q * r2 ≤ mass H (fibre E2 none) + q * (T₂.K + T₂.W * r2) at hE2
          rw [hTW, Nat.mul_add, Nat.mul_add] at hE2; rw [Nat.mul_add]; omega
        have hcomb : (T₁.W - 1) * r1 + (T₂.W - 1) * r2 ≤ ((BlockTree.join T₁ T₂).W - 1) * t := by
          have h1 : (T₁.W - 1) * r1 ≤ ((BlockTree.join T₁ T₂).W - 1) * r1 := Nat.mul_le_mul_right r1 (by omega)
          have h2 : (T₂.W - 1) * r2 ≤ ((BlockTree.join T₁ T₂).W - 1) * r2 := Nat.mul_le_mul_right r2 (by omega)
          have h3 : ((BlockTree.join T₁ T₂).W - 1) * (r1 + r2) ≤ ((BlockTree.join T₁ T₂).W - 1) * t :=
            Nat.mul_le_mul_left _ hr12_le
          rw [Nat.mul_add] at h3; omega
        have hTW_tot := mul_eq_add_pred_mul (BlockTree.join T₁ T₂).W t hWpos
        have hq_le : q * (T₁.K + (T₁.W - 1) * r1) + q * (T₂.K + (T₂.W - 1) * r2) ≤
            q * ((BlockTree.join T₁ T₂).K + ((BlockTree.join T₁ T₂).W - 1) * t) := by
          rw [← Nat.mul_add]; apply Nat.mul_le_mul_left; rw [BlockTree.K_join]; omega
        have hq_exp : q * ((BlockTree.join T₁ T₂).K + (BlockTree.join T₁ T₂).W * t) =
            q * t + q * ((BlockTree.join T₁ T₂).K + ((BlockTree.join T₁ T₂).W - 1) * t) := by
          rw [hTW_tot, ← Nat.mul_add]; congr 1; omega
        change mass (Cart G H) C + q * t ≤ mass H (fibre (addBoard C0 (addBoard E1' E2')) none) + q * ((BlockTree.join T₁ T₂).K + (BlockTree.join T₁ T₂).W * t)
        rw [hmC, hq_exp]; omega
    | .clique bs, C => by
      let G := (BlockTree.clique bs).graph
      have hadj_bs : ∀ u v, listDisjAdj bs u v = true → G.adj (some u) (some v) :=
        fun u v huv => listDisj_imp_clique bs u v huv
      rcases thm_block_branchTransfer H b q hord hprice hS hD bs G some (fun _ _ h => Option.some.inj h) hadj_bs C with
        ⟨k, hA, hB, _⟩
      let C0 : Board (BVert (.clique bs) × W) := liftFibre none (fibre C none)
      let Cpriv : Board (BVert (.clique bs) × W) := fun p => if ∃ x, some x = p.1 then C p else 0
      have hspC : C = addBoard C0 Cpriv := by
        funext p; cases p with
        | mk p1 p2 =>
          unfold addBoard; dsimp only [C0, Cpriv, liftFibre, fibre]
          cases p1 with
          | none => simp
          | some x =>
            have hne : (some x : BVert (.clique bs)) ≠ none := fun h => by cases h
            simp [hne]
      have hk_le_t : k ≤ harvest (Cart G H) (none, b) C := by
        rcases hB none none (fun _ hr => ⟨hr, hr⟩) k 0 (Nat.add_zero k) with ⟨Ed, hrd, hEd⟩
        have hle_p : leBoard Cpriv C := fun p => by rw [hspC]; unfold addBoard; omega
        rcases reach_mono (Cart G H) hle_p hrd with ⟨Ed', hrd', hEd'⟩
        apply le_harvest_of_delivers (Cart G H)
        refine ⟨Ed', hrd', ?_⟩
        have h1 := hEd (none, b); have h2 := hEd' (none, b); unfold addBoard single at h1; simp at h1; omega
      rcases hA none (fun _ hr => hr) with ⟨Y, Ep, hrp, hEp, hloss⟩
      refine ⟨addBoard C0 Ep, by rw [hspC]; exact reach_add_left _ C0 hrp, ?_⟩
      have hmC : mass (Cart G H) C = mass H (fibre C none) + total (listVerts bs) (fun x : LVert bs => mass H (fibre C (some x))) := by
        rw [mass_cart_eq_sum_fibres, total_blockVerts]; rfl
      have hmY : mass H (fibre C none) + mass H Y ≤ mass H (fibre (addBoard C0 Ep) none) := by
        have h1 : mass H Y ≤ mass H (fibre Ep none) := total_le_total (fun w _ => by have := hEp (none, w); simp [liftFibre] at this; exact this)
        have h2 : mass H (fibre (addBoard C0 Ep) none) = mass H (fibre C none) + mass H (fibre Ep none) := by
          unfold mass; rw [← total_add]
          exact total_congr (fun w _ => by dsimp only [C0]; unfold fibre addBoard liftFibre; simp)
        omega
      let t := harvest (Cart G H) (none, b) C
      have hW := BlockTree.W_clique bs
      have hWpos : 1 ≤ (BlockTree.clique bs).W := (BlockTree.clique bs).W_pos
      have hTW_tot : (BlockTree.clique bs).W * t = t + (2 * bs.maxW - 1) * t := by
        rw [hW]; exact mul_eq_add_pred_mul (2 * bs.maxW) t (by have := bs.maxW_pos; omega)
      have hkmul : (2 * bs.maxW - 1) * k ≤ (2 * bs.maxW - 1) * t := Nat.mul_le_mul_left _ hk_le_t
      have hq_le : q * (bs.sumK + bs.sumW + (2 * bs.maxW - 1) * k) ≤ q * ((BlockTree.clique bs).K + (2 * bs.maxW - 1) * t) := by
        apply Nat.mul_le_mul_left; rw [BlockTree.K_clique]; omega
      have hq_exp : q * ((BlockTree.clique bs).K + (BlockTree.clique bs).W * t) =
          q * t + q * ((BlockTree.clique bs).K + (2 * bs.maxW - 1) * t) := by
        rw [hTW_tot, ← Nat.mul_add]; congr 1; omega
      have hloss' : total (listVerts bs) (fun x : LVert bs => mass H (fibre C (some x))) ≤
          mass H Y + q * (bs.sumK + bs.sumW + (2 * bs.maxW - 1) * k) := hloss
      change mass (Cart G H) C + q * t ≤ mass H (fibre (addBoard C0 Ep) none) + q * ((BlockTree.clique bs).K + (BlockTree.clique bs).W * t)
      rw [hmC, hq_exp]; omega
    | .twoGate opps g₁ g₂, C => by
      let G := (BlockTree.twoGate opps g₁ g₂).graph
      let g1Root : BVert (.twoGate opps g₁ g₂) := some (Sum.inr (Sum.inl none))
      let g2Root : BVert (.twoGate opps g₁ g₂) := some (Sum.inr (Sum.inr none))
      let ιO : LVert opps → BVert (.twoGate opps g₁ g₂) := fun x => some (Sum.inl x)
      let ι1 : BVert g₁ → BVert (.twoGate opps g₁ g₂) := fun x => some (Sum.inr (Sum.inl x))
      let ι2 : BVert g₂ → BVert (.twoGate opps g₁ g₂) := fun x => some (Sum.inr (Sum.inr x))
      have hinjO : ∀ x y, ιO x = ιO y → x = y := fun _ _ h => Sum.inl.inj (Option.some.inj h)
      have hinj1 : ∀ x y, ι1 x = ι1 y → x = y := fun _ _ h => Sum.inl.inj (Sum.inr.inj (Option.some.inj h))
      have hinj2 : ∀ x y, ι2 x = ι2 y → x = y := fun _ _ h => Sum.inr.inj (Sum.inr.inj (Option.some.inj h))
      let C0 : Board (BVert (.twoGate opps g₁ g₂) × W) := liftFibre none (fibre C none)
      let Copp : Board (BVert (.twoGate opps g₁ g₂) × W) := fun p => if ∃ x, ιO x = p.1 then C p else 0
      let Cg1 : Board (BVert (.twoGate opps g₁ g₂) × W) := fun p => if ∃ x, ι1 x = p.1 then C p else 0
      let Cg2 : Board (BVert (.twoGate opps g₁ g₂) × W) := fun p => if ∃ x, ι2 x = p.1 then C p else 0
      let Cpriv : Board (BVert (.twoGate opps g₁ g₂) × W) := addBoard Copp (addBoard Cg1 Cg2)
      have hspC : C = addBoard C0 Cpriv := by
        funext p; cases p with
        | mk p1 p2 =>
          dsimp only [C0, Cpriv]; unfold addBoard; dsimp only [Copp, Cg1, Cg2, liftFibre, fibre]
          cases p1 with
          | none =>
            have h0 : ¬ ∃ x, ιO x = none := by rintro ⟨_, h⟩; cases h
            have h1 : ¬ ∃ x, ι1 x = none := by rintro ⟨_, h⟩; cases h
            have h2 : ¬ ∃ x, ι2 x = none := by rintro ⟨_, h⟩; cases h
            simp only [↓reduceIte, h0, h1, h2]; omega
          | some s =>
            have hne : (some s : BVert (.twoGate opps g₁ g₂)) ≠ none := fun h => by cases h
            cases s with
            | inl x =>
              have h0 : ∃ y, ιO y = some (Sum.inl x) := ⟨x, rfl⟩
              have h1 : ¬ ∃ y, ι1 y = some (Sum.inl x) := by rintro ⟨_, h⟩; cases (Option.some.inj h)
              have h2 : ¬ ∃ y, ι2 y = some (Sum.inl x) := by rintro ⟨_, h⟩; cases (Option.some.inj h)
              simp only [hne, ↓reduceIte]
              split
              · split
                · exact absurd ‹_› h1
                · split
                  · exact absurd ‹_› h2
                  · omega
              · exact absurd h0 ‹_›
            | inr g => cases g with
              | inl x =>
                have h0 : ¬ ∃ y, ιO y = some (Sum.inr (Sum.inl x)) := by rintro ⟨_, h⟩; cases (Option.some.inj h)
                have h1 : ∃ y, ι1 y = some (Sum.inr (Sum.inl x)) := ⟨x, rfl⟩
                have h2 : ¬ ∃ y, ι2 y = some (Sum.inr (Sum.inl x)) := by rintro ⟨_, h⟩; cases (Sum.inr.inj (Option.some.inj h))
                simp only [hne, ↓reduceIte]
                split
                · exact absurd ‹_› h0
                · split
                  · split
                    · exact absurd ‹_› h2
                    · omega
                  · exact absurd h1 ‹_›
              | inr x =>
                have h0 : ¬ ∃ y, ιO y = some (Sum.inr (Sum.inr x)) := by rintro ⟨_, h⟩; cases (Option.some.inj h)
                have h1 : ¬ ∃ y, ι1 y = some (Sum.inr (Sum.inr x)) := by rintro ⟨_, h⟩; cases (Sum.inr.inj (Option.some.inj h))
                have h2 : ∃ y, ι2 y = some (Sum.inr (Sum.inr x)) := ⟨x, rfl⟩
                simp only [hne, ↓reduceIte]
                split
                · exact absurd ‹_› h0
                · split
                  · exact absurd ‹_› h1
                  · split
                    · omega
                    · exact absurd h2 ‹_›
      have hC_mass : mass (Cart G H) C = mass H (fibre C none) +
          total (listVerts opps) (fun x => mass H (fibre C (ιO x))) +
          mass (Cart g₁.graph H) (fun p => C (ι1 p.1, p.2)) +
          mass (Cart g₂.graph H) (fun p => C (ι2 p.1, p.2)) := by
        rw [mass_cart_eq_sum_fibres, mass_cart_eq_sum_fibres, mass_cart_eq_sum_fibres]
        exact mass_twoGate_eq opps g₁ g₂ (fun u => mass H (fibre C u))
      let r := harvest (Cart G H) (none, b) Cpriv
      let t := harvest (Cart G H) (none, b) C
      have hr_le_t : r ≤ t := harvest_mono (Cart G H) (none, b) (fun p => by rw [hspC]; unfold addBoard; omega)
      rcases thm_block_branchTransfer H b q hord hprice hS hD opps G ιO hinjO (fun _ _ h => h) C with
        ⟨k, hOppA, hOppB, hOppC⟩
      let C1_loc : Board (BVert g₁ × W) := fun p => C (ι1 p.1, p.2)
      let C2_loc : Board (BVert g₂ × W) := fun p => C (ι2 p.1, p.2)
      let y := harvest (Cart g₁.graph H) (none, b) C1_loc
      let z := harvest (Cart g₂.graph H) (none, b) C2_loc
      rcases thm_block_transfer H b q hord hprice hS hD g₁ C1_loc with ⟨E1, hr1, hE1⟩
      rcases thm_block_transfer H b q hord hprice hS hD g₂ C2_loc with ⟨E2, hr2, hE2⟩
      let Y0 : Board W := fibre E1 none
      let Z0 : Board W := fibre E2 none
      have hCg1_lift : ∃ E, Reach (Cart G H) Cg1 E ∧ leBoard (liftFibre g1Root Y0) E := by
        rcases reach_embed_cart_sub g₁.graph G H ι1 hinj1 (fun _ _ h => h) C hr1 with ⟨E, hr, hE⟩
        exact ⟨E, hr, leBoard_liftFibre_of_point g1Root Y0 E (fun w => hE none w)⟩
      have hCg2_lift : ∃ E, Reach (Cart G H) Cg2 E ∧ leBoard (liftFibre g2Root Z0) E := by
        rcases reach_embed_cart_sub g₂.graph G H ι2 hinj2 (fun _ _ h => h) C hr2 with ⟨E, hr, hE⟩
        exact ⟨E, hr, leBoard_liftFibre_of_point g2Root Z0 E (fun w => hE none w)⟩
      have hopp_adj_g1 : ∀ r, isBranchRoot opps r = true → G.adj (ιO r) g1Root := fun _ hr => by
        change (isBranchRoot opps _ && true) = true; simp [hr]
      have hopp_adj_g2 : ∀ r, isBranchRoot opps r = true → G.adj (ιO r) g2Root := fun _ hr => by
        change (isBranchRoot opps _ && true) = true; simp [hr]
      have htgh_le_r : twoGateHarvest k y z ≤ r := by
        rcases harvest_delivers (Cart g₁.graph H) (none, b) C1_loc with ⟨D1, hd1, hD1⟩
        rcases harvest_delivers (Cart g₂.graph H) (none, b) C2_loc with ⟨D2, hd2, hD2⟩
        rcases reach_embed_cart_sub g₁.graph G H ι1 hinj1 (fun _ _ h => h) C hd1 with ⟨D1', hd1', hD1'⟩
        rcases reach_embed_cart_sub g₂.graph G H ι2 hinj2 (fun _ _ h => h) C hd2 with ⟨D2', hd2', hD2'⟩
        let k1 := if k = 0 then 0 else if y % 2 = 1 then 1 else 0
        let k2 := k - k1
        have hsum_t : (y + k1) / 2 + (z + k2) / 2 = twoGateHarvest k y z := by
          unfold twoGateHarvest; dsimp only [k1, k2]
          by_cases hk0 : k = 0
          · simp [hk0]
          · by_cases hy1 : y % 2 = 1 <;> simp [hk0, hy1] <;> omega
        have hk12 : k1 + k2 = k := by
          dsimp only [k1, k2]
          by_cases hk0 : k = 0
          · simp [hk0]
          · by_cases hy1 : y % 2 = 1 <;> simp [hk0, hy1] <;> omega
        rcases hOppB g1Root g2Root (fun r hr => ⟨hopp_adj_g1 r hr, hopp_adj_g2 r hr⟩) k1 k2 hk12 with ⟨Do, hdo, hDo⟩
        have hmid : Reach (Cart G H) Cpriv (addBoard Do (addBoard D1' D2')) :=
          reach_trans (reach_add_right _ _ hdo)
            (reach_add_left _ Do (reach_trans (reach_add_right _ _ hd1') (reach_add_left _ D1' hd2')))
        have hge_mid : leBoard (addBoard (single (g1Root, b) (2 * ((y + k1) / 2))) (single (g2Root, b) (2 * ((z + k2) / 2))))
            (addBoard Do (addBoard D1' D2')) := fun p => by
          have ho := hDo p; unfold addBoard single at ho ⊢
          by_cases h1 : p = (g1Root, b)
          · subst h1; have hne : (g1Root, b) ≠ (g2Root, b) := fun h => by cases (Sum.inr.inj (Option.some.inj (congrArg Prod.fst h)))
            simp only [↓reduceIte, hne, Nat.add_zero] at ho ⊢
            have hd1' : D1 (none, b) ≤ D1' (g1Root, b) := hD1' none b
            omega
          · by_cases h2 : p = (g2Root, b)
            · subst h2; simp only [h1, ↓reduceIte, Nat.zero_add] at ho ⊢
              have hd2' : D2 (none, b) ≤ D2' (g2Root, b) := hD2' none b
              omega
            · simp [h1, h2]
        rcases coversDist_push_b G H (u := g1Root) (v := none) rfl b ((y + k1) / 2) with ⟨P1, hp1, hP1⟩
        rcases coversDist_push_b G H (u := g2Root) (v := none) rfl b ((z + k2) / 2) with ⟨P2, hp2, hP2⟩
        rcases reach_mono (Cart G H) hge_mid (reach_trans (reach_add_right _ _ hp1) (reach_add_left _ _ hp2)) with ⟨Pf, hpf, hPf⟩
        apply le_harvest_of_delivers (Cart G H)
        refine ⟨Pf, reach_trans hmid hpf, ?_⟩
        have hpf1 := hPf (none, b); have hp1b := hP1 (none, b); have hp2b := hP2 (none, b)
        unfold addBoard at hpf1; unfold single at hp1b hp2b; simp at hpf1 hp1b hp2b; omega
      let A := opps.maxW; let B := g₁.W; let Cw := g₂.W
      let Wtot := (BlockTree.twoGate opps g₁ g₂).W
      have hW_eq : Wtot = max (max (2 * B) (2 * Cw)) (4 * A) := BlockTree.W_twoGate opps g₁ g₂
      have hA_pos : 1 ≤ A := opps.maxW_pos
      have hB_pos : 1 ≤ B := g₁.W_pos
      have hC_pos : 1 ≤ Cw := g₂.W_pos
      have hW_pos : 1 ≤ Wtot := (BlockTree.twoGate opps g₁ g₂).W_pos
      have finish_priv : ∀ (D : Board W) (Ep : Board (BVert (.twoGate opps g₁ g₂) × W)),
          Reach (Cart G H) Cpriv Ep → leBoard (liftFibre none D) Ep →
          total (listVerts opps) (fun x => mass H (fibre C (ιO x))) + mass (Cart g₁.graph H) C1_loc + mass (Cart g₂.graph H) C2_loc ≤
            mass H D + q * ((BlockTree.twoGate opps g₁ g₂).K + (Wtot - 1) * r) →
          ∃ E : Board (BVert (.twoGate opps g₁ g₂) × W), Reach (Cart G H) C E ∧
            mass (Cart G H) C + q * t ≤ mass H (fibre E none) + q * ((BlockTree.twoGate opps g₁ g₂).K + Wtot * t) := by
        intro D Ep hrp hEp hloss
        refine ⟨addBoard C0 Ep, by rw [hspC]; exact reach_add_left _ C0 hrp, ?_⟩
        have hmY : mass H (fibre C none) + mass H D ≤ mass H (fibre (addBoard C0 Ep) none) := by
          have h1 : mass H D ≤ mass H (fibre Ep none) := total_le_total (fun w _ => by have := hEp (none, w); simp [liftFibre] at this; exact this)
          have h2 : mass H (fibre (addBoard C0 Ep) none) = mass H (fibre C none) + mass H (fibre Ep none) := by
            unfold mass; rw [← total_add]
            exact total_congr (fun w _ => by dsimp only [C0]; unfold fibre addBoard liftFibre; simp)
          omega
        have hTW := mul_eq_add_pred_mul Wtot t hW_pos
        have hrt : (Wtot - 1) * r ≤ (Wtot - 1) * t := Nat.mul_le_mul_left _ hr_le_t
        have hqle : q * ((BlockTree.twoGate opps g₁ g₂).K + (Wtot - 1) * r) ≤ q * ((BlockTree.twoGate opps g₁ g₂).K + (Wtot - 1) * t) :=
          Nat.mul_le_mul_left _ (by omega)
        have hq_exp : q * ((BlockTree.twoGate opps g₁ g₂).K + Wtot * t) =
            q * t + q * ((BlockTree.twoGate opps g₁ g₂).K + (Wtot - 1) * t) := by
          rw [hTW, ← Nat.mul_add]; congr 1; omega
        dsimp only [C1_loc, C2_loc] at hloss
        rw [hC_mass, hq_exp]; omega
      by_cases hlast : k = 2 * r + 1 ∧ y = 0 ∧ z = 0 ∧ B ≤ A ∧ Cw ≤ A
      · rcases hlast with ⟨hk_eq, hy0, hz0, hBA, hCA⟩
        have hk_odd : k % 2 = 1 := by omega
        rcases hOppC hk_odd with ⟨l, uStar, Cs, Cr, Xs, hl_odd, hl_le, ⟨r0, hr0, hu0⟩, hle_opp, hXs_h, hCs_r, hCr_del, hCr_cross⟩
        have hl_pos : 1 ≤ l := by omega
        have hu_g1 : G.adj uStar g1Root := by rw [← hu0]; exact hopp_adj_g1 r0 hr0
        have hu_g2 : G.adj uStar g2Root := by rw [← hu0]; exact hopp_adj_g2 r0 hr0
        rcases hCr_cross g1Root hopp_adj_g1 with ⟨Yr, Er, hr_r, hEr, hCr_loss⟩
        rcases hCg1_lift with ⟨Eg1, hr_g1, hEg1⟩
        rcases hCg2_lift with ⟨Eg2, hr_g2, hEg2⟩
        rcases hCs_r with ⟨Es, hr_s, hEs⟩
        let Y : Board W := addBoard Y0 Yr
        let Z : Board W := Z0
        -- Apply §3 eq. (6) (`thm_block_amp_D`) to `Xs` with parameter `l ≥ 1`!
        rcases thm_block_amp_D H b q hord hprice hD l hl_pos Xs hXs_h with ⟨Fp, hFp_avail, hFp_mass, hFp_J⟩
        -- Comparison (i): `harvest H b (addBoard Y Fp) ≤ 2 * r + 1`!
        have hYF_h : harvest H b (addBoard Y Fp) ≤ 2 * r + 1 := by
          rcases reach_cross_avail G H hu_g1 hFp_avail with ⟨Efp, hr_fp, hEfp⟩
          rcases reach_mono (Cart G H) hEs hr_fp with ⟨Es', hr_s', hEs'⟩
          have hr_1 : Reach (Cart G H) (addBoard (addBoard Cs Cr) Cg1) (addBoard (addBoard Es' Er) Eg1) :=
            reach_trans (reach_add_right _ _ (reach_trans (reach_add_right _ _ (reach_trans hr_s hr_s')) (reach_add_left _ _ hr_r)))
              (reach_add_left _ _ hr_g1)
          have hle_1 : leBoard (addBoard (addBoard Cs Cr) Cg1) Cpriv := fun p => by
            have := hle_opp p; dsimp only [Cpriv, Copp]; unfold addBoard at this ⊢; omega
          rcases reach_mono (Cart G H) hle_1 hr_1 with ⟨Em1, hrm1, hEm1⟩
          have hge_YF : leBoard (liftFibre g1Root (addBoard Y Fp)) Em1 := fun p => by
            have h1 := hEm1 p; have h2 := hEfp p; have h3 := hEs' p; have h4 := hEr p; have h5 := hEg1 p
            dsimp only [Y, addBoard, liftFibre] at h1 h2 h3 h4 h5 ⊢
            by_cases hp : p.1 = g1Root <;> simp only [hp, ↓reduceIte] at h2 h4 h5 ⊢ <;> omega
          rcases delivers_half_harvest_across G H (u := g1Root) (v := none) rfl b (addBoard Y Fp) with ⟨Ed, hrd, hEd⟩
          rcases reach_mono (Cart G H) hge_YF hrd with ⟨Ed', hrd', hEd'⟩
          have hle := le_harvest_of_delivers (Cart G H) ⟨Ed', reach_trans hrm1 hrd', by have := hEd' (none, b); omega⟩
          omega
        -- Comparison (ii): `harvest H b (addBoard Z Fp) ≤ l`!
        have hZF_h : harvest H b (addBoard Z Fp) ≤ l := by
          rcases hCr_del g1Root hopp_adj_g1 with ⟨Dr, hdr, hDr⟩
          have hkl_even : 2 * ((k - l) / 2) = k - l := by omega
          have hge_Dr : leBoard (single (g1Root, b) (2 * ((k - l) / 2))) Dr := fun p => by
            unfold single; by_cases h : p = (g1Root, b)
            · subst h; simp only [↓reduceIte]; omega
            · simp [h]
          rcases coversDist_push_b G H (u := g1Root) (v := none) rfl b ((k - l) / 2) with ⟨Pr, hpr, hPr⟩
          rcases reach_mono (Cart G H) hge_Dr hpr with ⟨Pr', hpr', hPr'⟩
          -- Disjointly on `Cs + Cg2`, put `Z + Fp` on `g2Root` and push `harvest H b (Z + Fp) / 2` to `(none, b)`!
          rcases reach_cross_avail G H hu_g2 hFp_avail with ⟨Efp, hr_fp, hEfp⟩
          rcases reach_mono (Cart G H) hEs hr_fp with ⟨Es', hr_s', hEs'⟩
          have hr_2 : Reach (Cart G H) (addBoard Cs Cg2) (addBoard Es' Eg2) :=
            reach_trans (reach_add_right _ _ (reach_trans hr_s hr_s')) (reach_add_left _ _ hr_g2)
          have hge_ZF : leBoard (liftFibre g2Root (addBoard Z Fp)) (addBoard Es' Eg2) := fun p => by
            have h1 := hEfp p; have h2 := hEs' p; have h3 := hEg2 p
            dsimp only [Z, addBoard, liftFibre] at h1 h2 h3 ⊢
            by_cases hp : p.1 = g2Root <;> simp only [hp, ↓reduceIte] at h1 h3 ⊢ <;> omega
          rcases delivers_half_harvest_across G H (u := g2Root) (v := none) rfl b (addBoard Z Fp) with ⟨Ez, hrz, hEz⟩
          rcases reach_mono (Cart G H) hge_ZF hrz with ⟨Ez', hrz', hEz'⟩
          -- Combine disjointly (`Cr + (Cs + Cg2) ≤ Cpriv`)!
          have hle_2 : leBoard (addBoard Cr (addBoard Cs Cg2)) Cpriv := fun p => by
            have := hle_opp p; dsimp only [Cpriv, Copp]; unfold addBoard at this ⊢; omega
          have hr_tot : Reach (Cart G H) (addBoard Cr (addBoard Cs Cg2)) (addBoard Pr' Ez') :=
            reach_trans (reach_add_right _ _ (reach_trans hdr hpr')) (reach_add_left _ _ (reach_trans hr_2 hrz'))
          rcases reach_mono (Cart G H) hle_2 hr_tot with ⟨Ef, hrf, hEf⟩
          have hdel_sum : (k - l) / 2 + harvest H b (addBoard Z Fp) / 2 ≤ r := by
            apply le_harvest_of_delivers (Cart G H)
            refine ⟨Ef, hrf, ?_⟩
            have h1 := hEf (none, b); have h2 := hPr' (none, b); have h3 := hPr (none, b); have h4 := hEz' (none, b)
            unfold addBoard single at *; simp at *; omega
          omega
        -- Split `Fp = F1 + F2` choosing parity to kill every odd entry of `Y + F1` on `supp Fp`!
        let F1 : Board W := fun w => if 0 < Fp w ∧ Y w % 2 = 1 then 1 else 0
        let F2 : Board W := fun w => Fp w - F1 w
        have hF_split : ∀ w, F1 w + F2 w = Fp w := fun w => by
          dsimp only [F1, F2]; split <;> omega
        -- Pointwise support-odd inequality: `s(Y+Fp) + s(Z+Fp) ≥ o(Y+F1) + o(Z+F2) + s(Fp)`!
        have hsupp_odd : oddCount H (addBoard Y F1) + oddCount H (addBoard Z F2) + supportSize H Fp ≤
            supportSize H (addBoard Y Fp) + supportSize H (addBoard Z Fp) := by
          unfold oddCount supportSize support
          rw [filter_len_eq_total_prop, filter_len_eq_total_prop, filter_len_eq_total_prop, filter_len_eq_total_prop, filter_len_eq_total_prop]
          rw [← total_add, ← total_add, ← total_add]
          apply total_le_total; intro w _
          dsimp only [addBoard, F1, F2]
          by_cases hfp : 0 < Fp w
          · by_cases hy : Y w % 2 = 1
            · simp only [hfp, hy, and_self, ↓reduceIte]
              have h1 : (Y w + 1) % 2 ≠ 1 := by omega
              have h2 : 0 < Y w + Fp w := by omega
              have h3 : 0 < Z w + Fp w := by omega
              simp only [h1, h2, h3, ↓reduceIte]; split <;> omega
            · simp only [hfp, hy, and_false, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
              have h2 : 0 < Y w + Fp w := by omega
              have h3 : 0 < Z w + Fp w := by omega
              simp only [h2, h3, ↓reduceIte]; split <;> omega
          · have hfp0 : Fp w = 0 := by omega
            simp only [hfp0, Nat.lt_irrefl, false_and, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
            by_cases hy : 0 < Y w <;> by_cases hz : 0 < Z w <;> by_cases hyo : Y w % 2 = 1 <;> by_cases hzo : Z w % 2 = 1 <;>
              simp only [hy, hz, hyo, hzo, ↓reduceIte] <;> omega
        -- Execute the actual transfer: split `Fp` from `uStar` to `(g1Root, g2Root)`, then cross both gates to `none`!
        rcases reach_cross_split_avail G H hu_g1 hu_g2 hFp_avail hF_split with ⟨Esp, hr_sp, hEsp⟩
        rcases reach_mono (Cart G H) hEs hr_sp with ⟨Es', hr_s', hEs'⟩
        have hle_all : leBoard (addBoard (addBoard Cs Cr) (addBoard Cg1 Cg2)) Cpriv := fun p => by
          have := hle_opp p; dsimp only [Cpriv, Copp]; unfold addBoard at this ⊢; omega
        have hr_mid : Reach (Cart G H) (addBoard (addBoard Cs Cr) (addBoard Cg1 Cg2))
            (addBoard (addBoard Es' Er) (addBoard Eg1 Eg2)) :=
          reach_trans (reach_add_right _ _ (reach_trans (reach_add_right _ _ (reach_trans hr_s hr_s')) (reach_add_left _ _ hr_r)))
            (reach_add_left _ _ (reach_trans (reach_add_right _ _ hr_g1) (reach_add_left _ _ hr_g2)))
        rcases reach_mono (Cart G H) hle_all hr_mid with ⟨Em, hrm, hEm⟩
        have hge_gates : leBoard (addBoard (liftFibre g1Root (addBoard Y F1)) (liftFibre g2Root (addBoard Z F2))) Em := fun p => by
          have h1 := hEm p; have h2 := hEsp p; have h3 := hEs' p; have h4 := hEr p; have h5 := hEg1 p; have h6 := hEg2 p
          dsimp only [Y, Z, addBoard, liftFibre] at h1 h2 h3 h4 h5 h6 ⊢
          have hne12 : g1Root ≠ g2Root := fun h => by cases (Sum.inr.inj (Option.some.inj h))
          by_cases hg1 : p.1 = g1Root
          · rw [hg1] at h2 h4 h5 h6 ⊢; simp only [hne12, ↓reduceIte] at h2 h4 h5 h6 ⊢; omega
          · by_cases hg2 : p.1 = g2Root
            · rw [hg2] at h2 h4 h5 h6 ⊢; simp only [Ne.symm hne12, ↓reduceIte] at h2 h4 h5 h6 ⊢; omega
            · simp only [hg1, hg2, ↓reduceIte] at h2 h4 h5 h6 ⊢; omega
        rcases reach_cross_halfFloor G H (u := g1Root) (v := none) rfl (addBoard Y F1) with ⟨P1, hp1, hP1⟩
        rcases reach_cross_halfFloor G H (u := g2Root) (v := none) rfl (addBoard Z F2) with ⟨P2, hp2, hP2⟩
        rcases reach_mono (Cart G H) hge_gates (reach_trans (reach_add_right _ _ hp1) (reach_add_left _ _ hp2)) with ⟨Ef, hrf, hEf⟩
        let D : Board W := addBoard (halfFloor (addBoard Y F1)) (halfFloor (addBoard Z F2))
        have hD_le : leBoard (liftFibre none D) Ef := fun p => by
          have h1 := hEf p; have h2 := hP1 p; have h3 := hP2 p
          dsimp only [D, addBoard, liftFibre] at h1 h2 h3 ⊢
          by_cases hp : p.1 = none <;> simp only [hp, ↓reduceIte] at h2 h3 ⊢ <;> omega
        -- Exact §4 last-unit arithmetic!
        have hS1 := thm_block_amp_S H b q hord hprice hS (2 * r + 1) (by omega) (addBoard Y Fp) hYF_h
        have hS2 := thm_block_amp_S H b q hord hprice hS l hl_pos (addBoard Z Fp) hZF_h
        have hmYF : mass H (addBoard Y Fp) = mass H Y + mass H Fp := by unfold mass addBoard; rw [total_add]
        have hmZF : mass H (addBoard Z Fp) = mass H Z + mass H Fp := by unfold mass addBoard; rw [total_add]
        have hmF12 : mass H F1 + mass H F2 = mass H Fp := by
          unfold mass; rw [← total_add]; exact total_congr (fun w _ => hF_split w)
        have h2D : 2 * mass H D + oddCount H (addBoard Y F1) + oddCount H (addBoard Z F2) =
            mass H Y + mass H Z + mass H Fp := by
          have h1 := mass_eq_two_pairSum_add_odd H (addBoard Y F1)
          have h2 := mass_eq_two_pairSum_add_odd H (addBoard Z F2)
          have hmD : mass H D = pairSum H (addBoard Y F1) + pairSum H (addBoard Z F2) := by
            unfold mass D addBoard pairSum halfFloor; rw [total_add]
          have hm1 : mass H (addBoard Y F1) = mass H Y + mass H F1 := by unfold mass addBoard; rw [total_add]
          have hm2 : mass H (addBoard Z F2) = mass H Z + mass H F2 := by unfold mass addBoard; rw [total_add]
          omega
        have hmXs : mass H Xs = 2 * mass H Fp + oddCount H Xs := by
          have := mass_eq_two_pairSum_add_odd H Xs; omega
        have hFp_supp_le : supportSize H Fp ≤ mass H Fp := supportSize_le_mass H Fp
        unfold Jscore at hFp_J
        have hcross_loss : mass H Y + mass H Z + mass H Xs ≤ mass H D + q * (r + l + 2) := by
          have h2q : (2 * r + 1 + 1) * q + (l + 1) * q + (l + 1) * q = 2 * (q * (r + l + 2)) := by
            rw [← Nat.add_mul, ← Nat.add_mul, Nat.mul_comm _ q, ← Nat.mul_assoc, Nat.mul_comm 2 q, Nat.mul_assoc]
            congr 1; omega
          omega
        -- Combine `hCr_loss`, `hE1` (`y = 0`), `hE2` (`z = 0`), and `hcross_loss`!
        have hmY_eq : mass H Y = mass H Y0 + mass H Yr := by unfold mass Y addBoard; rw [total_add]
        have hE1_0 : mass (Cart g₁.graph H) C1_loc ≤ mass H Y0 + q * g₁.K := by
          change mass (Cart g₁.graph H) C1_loc + q * y ≤ mass H Y0 + q * (g₁.K + g₁.W * y) at hE1
          rw [hy0, Nat.mul_zero, Nat.add_zero, Nat.mul_zero, Nat.add_zero] at hE1; omega
        have hE2_0 : mass (Cart g₂.graph H) C2_loc ≤ mass H Z + q * g₂.K := by
          change mass (Cart g₂.graph H) C2_loc + q * z ≤ mass H Z + q * (g₂.K + g₂.W * z) at hE2
          rw [hz0, Nat.mul_zero, Nat.add_zero, Nat.mul_zero, Nat.add_zero] at hE2; omega
        apply finish_priv D Ef (reach_trans hrm hrf) hD_le
        have hW4A : Wtot = 4 * A := by omega
        have hM2A : max (B + Cw) (2 * A) = 2 * A := by omega
        -- Check the exact `q`-coefficient identity!
        have hcoeff : opps.sumK + opps.sumW + (2 * A - 1) * (k - l) + A * (2 * l) + g₁.K + g₂.K + (r + l + 2) =
            (BlockTree.twoGate opps g₁ g₂).K + (Wtot - 1) * r + (2 * l + 1) := by
          rw [BlockTree.K_twoGate, hW4A]; dsimp only [A, B, Cw] at hM2A ⊢; rw [hM2A]
          have h1 : (2 * A - 1) * (k - l) + A * (2 * l) = (2 * A - 1) * k + l := by
            have ha : (2 * A - 1) * k = (2 * A - 1) * (k - l) + (2 * A - 1) * l := by
              rw [← Nat.mul_add]; congr 1; omega
            have hb : A * (2 * l) = (2 * A - 1) * l + l := by
              have h2A : 2 * A = (2 * A - 1) + 1 := by omega
              calc A * (2 * l) = (2 * A) * l := by rw [← Nat.mul_assoc, Nat.mul_comm A 2]
                _ = ((2 * A - 1) + 1) * l := congrArg (· * l) h2A
                _ = (2 * A - 1) * l + 1 * l := Nat.add_mul _ _ _
                _ = (2 * A - 1) * l + l := by rw [Nat.one_mul]
            omega
          have h2 : (2 * A - 1) * (2 * r + 1) + r + 1 = 2 * A + (4 * A - 1) * r := by
            have ha : (2 * A - 1) * (2 * r + 1) = (2 * A - 1) * (2 * r) + (2 * A - 1) := by rw [Nat.mul_add, Nat.mul_one]
            have hb : (2 * A - 1) * (2 * r) = (4 * A - 2) * r := by rw [← Nat.mul_assoc]; congr 1; omega
            have hc : (4 * A - 2) * r + r = (4 * A - 1) * r := by
              have h4A : (4 * A - 2) + 1 = 4 * A - 1 := by omega
              calc (4 * A - 2) * r + r = (4 * A - 2) * r + 1 * r := by rw [Nat.one_mul]
                _ = ((4 * A - 2) + 1) * r := (Nat.add_mul _ _ _).symm
                _ = (4 * A - 1) * r := congrArg (· * r) h4A
            omega
          have h1' : (2 * opps.maxW - 1) * (k - l) + opps.maxW * (2 * l) = (2 * opps.maxW - 1) * (2 * r + 1) + l := by
            calc (2 * opps.maxW - 1) * (k - l) + opps.maxW * (2 * l)
                = (2 * A - 1) * k + l := h1
              _ = (2 * opps.maxW - 1) * (2 * r + 1) + l := by rw [hk_eq]
          dsimp only [A] at h2; omega
        have hqsum : q * (opps.sumK + opps.sumW + (2 * A - 1) * (k - l) + A * (2 * l)) +
            q * g₁.K + q * g₂.K + q * (r + l + 2) =
            q * ((BlockTree.twoGate opps g₁ g₂).K + (Wtot - 1) * r) + q * (2 * l + 1) := by
          rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, hcoeff]
        dsimp only [A] at hqsum; omega
      · -- **Direct Crossing Method** (covers ALL cases except the Last-Unit Case!):
        rcases hOppA g1Root hopp_adj_g1 with ⟨Yopp, Eopp, hr_opp, hEopp, hOpp_loss⟩
        rcases hCg1_lift with ⟨Eg1, hr_g1, hEg1⟩
        rcases hCg2_lift with ⟨Eg2, hr_g2, hEg2⟩
        let Y1 : Board W := addBoard Y0 Yopp
        -- Disjoint plays give `harvest H b Y1 / 2 + harvest H b Z0 / 2 ≤ r`!
        have hY1Z0_r : harvest H b Y1 / 2 + harvest H b Z0 / 2 ≤ r := by
          have hr_1 : Reach (Cart G H) (addBoard Copp Cg1) (addBoard Eopp Eg1) :=
            reach_trans (reach_add_right _ _ hr_opp) (reach_add_left _ _ hr_g1)
          have hge1 : leBoard (liftFibre g1Root Y1) (addBoard Eopp Eg1) := fun p => by
            have h1 := hEopp p; have h2 := hEg1 p; dsimp only [Y1]; unfold addBoard liftFibre at h1 h2 ⊢
            by_cases hp : p.1 = g1Root <;> simp only [hp, ↓reduceIte] at h1 h2 ⊢ <;> omega
          rcases delivers_half_harvest_across G H (u := g1Root) (v := none) rfl b Y1 with ⟨P1, hp1, hP1⟩
          rcases delivers_half_harvest_across G H (u := g2Root) (v := none) rfl b Z0 with ⟨P2, hp2, hP2⟩
          rcases reach_mono (Cart G H) hge1 hp1 with ⟨P1', hp1', hP1'⟩
          rcases reach_mono (Cart G H) hEg2 hp2 with ⟨P2', hp2', hP2'⟩
          have hsp_p : Cpriv = addBoard (addBoard Copp Cg1) Cg2 := by
            funext p; dsimp only [Cpriv]; unfold addBoard; omega
          apply le_harvest_of_delivers (Cart G H)
          refine ⟨addBoard P1' P2', ?_, ?_⟩
          · rw [hsp_p]
            exact reach_trans (reach_add_right _ _ (reach_trans hr_1 hp1'))
              (reach_add_left _ _ (reach_trans hr_g2 hp2'))
          · unfold addBoard; have h1 := hP1' (none, b); have h2 := hP2' (none, b); omega
        -- Push `halfFloor Y1` from `g1Root → none` and `halfFloor Z0` from `g2Root → none`!
        have hhr_mid : Reach (Cart G H) Cpriv (addBoard Eopp (addBoard Eg1 Eg2)) :=
          reach_trans (reach_add_right _ _ hr_opp)
            (reach_add_left _ _ (reach_trans (reach_add_right _ _ hr_g1) (reach_add_left _ _ hr_g2)))
        have hge_gates : leBoard (addBoard (liftFibre g1Root Y1) (liftFibre g2Root Z0)) (addBoard Eopp (addBoard Eg1 Eg2)) := fun p => by
          have h1 := hEopp p; have h2 := hEg1 p; have h3 := hEg2 p
          dsimp only [Y1, addBoard, liftFibre] at h1 h2 h3 ⊢
          have hne12 : g1Root ≠ g2Root := fun h => by cases (Sum.inr.inj (Option.some.inj h))
          by_cases hg1 : p.1 = g1Root
          · rw [hg1] at h1 h2 h3 ⊢; simp only [hne12, ↓reduceIte] at h1 h2 h3 ⊢; omega
          · by_cases hg2 : p.1 = g2Root
            · rw [hg2] at h1 h2 h3 ⊢; simp only [Ne.symm hne12, ↓reduceIte] at h1 h2 h3 ⊢; omega
            · simp only [hg1, hg2, ↓reduceIte] at h1 h2 h3 ⊢; omega
        rcases reach_cross_halfFloor G H (u := g1Root) (v := none) rfl Y1 with ⟨P1, hp1, hP1⟩
        rcases reach_cross_halfFloor G H (u := g2Root) (v := none) rfl Z0 with ⟨P2, hp2, hP2⟩
        rcases reach_mono (Cart G H) hge_gates (reach_trans (reach_add_right _ _ hp1) (reach_add_left _ _ hp2)) with ⟨Ef, hrf, hEf⟩
        let D : Board W := addBoard (halfFloor Y1) (halfFloor Z0)
        have hD_le : leBoard (liftFibre none D) Ef := fun p => by
          have h1 := hEf p; have h2 := hP1 p; have h3 := hP2 p
          dsimp only [D, addBoard, liftFibre] at h1 h2 h3 ⊢
          by_cases hp : p.1 = none <;> simp only [hp, ↓reduceIte] at h2 h3 ⊢ <;> omega
        have hQ1 := thm_block_Q_bound H b q hord hprice hS Y1
        have hQ2 := thm_block_Q_bound H b q hord hprice hS Z0
        have hm1 := mass_eq_pairSum_add_ceilHalf H Y1
        have hm2 := mass_eq_pairSum_add_ceilHalf H Z0
        have hmD : mass H D = pairSum H Y1 + pairSum H Z0 := by
          unfold mass D addBoard pairSum halfFloor; rw [total_add]
        have hmY1 : mass H Y1 = mass H Y0 + mass H Yopp := by unfold mass Y1 addBoard; rw [total_add]
        have hgate_cross : mass H Y0 + mass H Yopp + mass H Z0 ≤ mass H D + q * (r + 2) := by
          have h1 : (harvest H b Y1 / 2 + 1) * q + (harvest H b Z0 / 2 + 1) * q ≤ q * (r + 2) := by
            rw [← Nat.add_mul, Nat.mul_comm _ q]; apply Nat.mul_le_mul_left; omega
          omega
        have hE1' : mass (Cart g₁.graph H) C1_loc ≤ mass H Y0 + q * (g₁.K + (B - 1) * y) := by
          have hTW := mul_eq_add_pred_mul B y hB_pos
          change mass (Cart g₁.graph H) C1_loc + q * y ≤ mass H Y0 + q * (g₁.K + B * y) at hE1
          rw [hTW, Nat.mul_add, Nat.mul_add] at hE1; rw [Nat.mul_add]; omega
        have hE2' : mass (Cart g₂.graph H) C2_loc ≤ mass H Z0 + q * (g₂.K + (Cw - 1) * z) := by
          have hTW := mul_eq_add_pred_mul Cw z hC_pos
          change mass (Cart g₂.graph H) C2_loc + q * z ≤ mass H Z0 + q * (g₂.K + Cw * z) at hE2
          rw [hTW, Nat.mul_add, Nat.mul_add] at hE2; rw [Nat.mul_add]; omega
        -- Show the pure arithmetic inequality `(2*A-1)*k + (B-1)*y + (Cw-1)*z + r + 2 ≤ max (B+Cw) (2*A) + (Wtot-1)*r`!
        have harith : (2 * A - 1) * k + (B - 1) * y + (Cw - 1) * z + r + 2 ≤
            max (B + Cw) (2 * A) + (Wtot - 1) * r := by
          by_cases hk0 : k = 0
          · -- Case 1: `k = 0`, `y / 2 + z / 2 ≤ r`!
            unfold twoGateHarvest at htgh_le_r; simp only [hk0, ↓reduceIte] at htgh_le_r
            have hy_le : (B - 1) * y ≤ (B - 1) + (2 * B - 2) * (y / 2) := by
              have h1 : y ≤ 1 + 2 * (y / 2) := by omega
              calc (B - 1) * y ≤ (B - 1) * (1 + 2 * (y / 2)) := Nat.mul_le_mul_left _ h1
                _ = (B - 1) + (B - 1) * (2 * (y / 2)) := by rw [Nat.mul_add, Nat.mul_one]
                _ = (B - 1) + (2 * B - 2) * (y / 2) := by congr 1; rw [← Nat.mul_assoc]; congr 1; omega
            have hz_le : (Cw - 1) * z ≤ (Cw - 1) + (2 * Cw - 2) * (z / 2) := by
              have h1 : z ≤ 1 + 2 * (z / 2) := by omega
              calc (Cw - 1) * z ≤ (Cw - 1) * (1 + 2 * (z / 2)) := Nat.mul_le_mul_left _ h1
                _ = (Cw - 1) + (Cw - 1) * (2 * (z / 2)) := by rw [Nat.mul_add, Nat.mul_one]
                _ = (Cw - 1) + (2 * Cw - 2) * (z / 2) := by congr 1; rw [← Nat.mul_assoc]; congr 1; omega
            have hW_y : (2 * B - 2) * (y / 2) ≤ (Wtot - 2) * (y / 2) := Nat.mul_le_mul_right _ (by omega)
            have hW_z : (2 * Cw - 2) * (z / 2) ≤ (Wtot - 2) * (z / 2) := Nat.mul_le_mul_right _ (by omega)
            have hW_yz : (Wtot - 2) * (y / 2 + z / 2) ≤ (Wtot - 2) * r := Nat.mul_le_mul_left _ htgh_le_r
            rw [Nat.mul_add] at hW_yz
            have hW1 : (Wtot - 2) * r + r = (Wtot - 1) * r := by
              have : (Wtot - 2) + 1 = Wtot - 1 := by omega
              calc (Wtot - 2) * r + r = (Wtot - 2) * r + 1 * r := by rw [Nat.one_mul]
                _ = ((Wtot - 2) + 1) * r := (Nat.add_mul _ _ _).symm
                _ = (Wtot - 1) * r := by rw [this]
            rw [hk0, Nat.mul_zero, Nat.zero_add]; omega
          · -- Case 2: `k > 0`, so `k + y + z ≤ 2 * r + 1`!
            unfold twoGateHarvest at htgh_le_r; simp only [hk0, ↓reduceIte] at htgh_le_r
            let L := max (max B Cw) (2 * A)
            have hW2L : Wtot = 2 * L := by dsimp only [L]; omega
            have hLpos : 2 ≤ L := by dsimp only [L]; omega
            by_cases he : k + y + z ≤ 2 * r
            · -- Subcase 2a (`e ≥ 1`): `(L - 1) * (2*r) + r + 2 = 2 + (2*L - 1)*r ≤ max(B+Cw, 2*A) + (Wtot - 1)*r`!
              have h1 : (2 * A - 1) * k ≤ (L - 1) * k := Nat.mul_le_mul_right _ (by dsimp only [L]; omega)
              have h2 : (B - 1) * y ≤ (L - 1) * y := Nat.mul_le_mul_right _ (by dsimp only [L]; omega)
              have h3 : (Cw - 1) * z ≤ (L - 1) * z := Nat.mul_le_mul_right _ (by dsimp only [L]; omega)
              have hsum : (L - 1) * (k + y + z) ≤ (L - 1) * (2 * r) := Nat.mul_le_mul_left _ he
              rw [Nat.mul_add, Nat.mul_add] at hsum
              have h2Lr : (L - 1) * (2 * r) + r = (2 * L - 1) * r := by
                have ha : (L - 1) * (2 * r) = (2 * L - 2) * r := by rw [← Nat.mul_assoc]; congr 1; omega
                have hb : (2 * L - 2) + 1 = 2 * L - 1 := by omega
                calc (L - 1) * (2 * r) + r = (2 * L - 2) * r + 1 * r := by rw [ha, Nat.one_mul]
                  _ = ((2 * L - 2) + 1) * r := (Nat.add_mul _ _ _).symm
                  _ = (2 * L - 1) * r := by rw [hb]
              rw [hW2L]; omega
            · -- Subcase 2b (`e = 0`, `k + y + z = 2 * r + 1`):
              have hkyz : k + y + z = 2 * r + 1 := by omega
              by_cases hdom : B ≤ A ∧ Cw ≤ A
              · -- `B ≤ A ∧ Cw ≤ A`: since `¬ hlast`, we MUST have `y + z ≥ 1`!
                have hyz1 : 1 ≤ y + z := by omega
                have hB_le : (B - 1) * y + y ≤ (2 * A - 1) * y := by
                  have h1 : (B - 1) + 1 ≤ 2 * A - 1 := by omega
                  calc (B - 1) * y + y = (B - 1) * y + 1 * y := by rw [Nat.one_mul]
                    _ = ((B - 1) + 1) * y := (Nat.add_mul _ _ _).symm
                    _ ≤ (2 * A - 1) * y := Nat.mul_le_mul_right y h1
                have hC_le : (Cw - 1) * z + z ≤ (2 * A - 1) * z := by
                  have h1 : (Cw - 1) + 1 ≤ 2 * A - 1 := by omega
                  calc (Cw - 1) * z + z = (Cw - 1) * z + 1 * z := by rw [Nat.one_mul]
                    _ = ((Cw - 1) + 1) * z := (Nat.add_mul _ _ _).symm
                    _ ≤ (2 * A - 1) * z := Nat.mul_le_mul_right z h1
                have htot : (2 * A - 1) * k + (2 * A - 1) * y + (2 * A - 1) * z = (2 * A - 1) * (2 * r + 1) := by
                  rw [← Nat.mul_add, ← Nat.mul_add, hkyz]
                have hW4A : Wtot = 4 * A := by omega
                have hexp : (2 * A - 1) * (2 * r + 1) + r + 1 = 2 * A + (4 * A - 1) * r := by
                  have ha : (2 * A - 1) * (2 * r + 1) = (4 * A - 2) * r + (2 * A - 1) := by
                    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]; congr 2; omega
                  have hb : (4 * A - 2) + 1 = 4 * A - 1 := by omega
                  have hc : (4 * A - 2) * r + r = (4 * A - 1) * r := by
                    calc (4 * A - 2) * r + r = (4 * A - 2) * r + 1 * r := by rw [Nat.one_mul]
                      _ = ((4 * A - 2) + 1) * r := (Nat.add_mul _ _ _).symm
                      _ = (4 * A - 1) * r := by rw [hb]
                  omega
                rw [hW4A]; omega
              · -- Either `B > A` (so `B ≥ 2*A`) or `Cw > A` (so `Cw ≥ 2*A`)! Thus `L = max B Cw` and `L + 1 ≤ B + Cw`!
                have hL_eq : L = max B Cw := by
                  by_cases hBA : A < B
                  · have h2A : 2 * A ≤ B := pow2_lt_imp_double_le (a := opps.maxExp) (b := g₁.exp) hBA
                    dsimp only [L]; omega
                  · have hCA : A < Cw := by omega
                    have h2A : 2 * A ≤ Cw := pow2_lt_imp_double_le (a := opps.maxExp) (b := g₂.exp) hCA
                    dsimp only [L]; omega
                have h1 : (2 * A - 1) * k ≤ (L - 1) * k := Nat.mul_le_mul_right _ (by dsimp only [L]; omega)
                have h2 : (B - 1) * y ≤ (L - 1) * y := Nat.mul_le_mul_right _ (by dsimp only [L]; omega)
                have h3 : (Cw - 1) * z ≤ (L - 1) * z := Nat.mul_le_mul_right _ (by dsimp only [L]; omega)
                have htot : (L - 1) * k + (L - 1) * y + (L - 1) * z = (L - 1) * (2 * r + 1) := by
                  rw [← Nat.mul_add, ← Nat.mul_add, hkyz]
                have hexp : (L - 1) * (2 * r + 1) + r + 2 = (L + 1) + (2 * L - 1) * r := by
                  have ha : (L - 1) * (2 * r + 1) = (2 * L - 2) * r + (L - 1) := by
                    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]; congr 2; omega
                  have hb : (2 * L - 2) + 1 = 2 * L - 1 := by omega
                  have hc : (2 * L - 2) * r + r = (2 * L - 1) * r := by
                    calc (2 * L - 2) * r + r = (2 * L - 2) * r + 1 * r := by rw [Nat.one_mul]
                      _ = ((2 * L - 2) + 1) * r := (Nat.add_mul _ _ _).symm
                      _ = (2 * L - 1) * r := by rw [hb]
                  omega
                rw [hW2L]; omega
        apply finish_priv D Ef (reach_trans hhr_mid hrf) hD_le
        have hq_comb : q * (opps.sumK + opps.sumW + (2 * A - 1) * k) +
            q * (g₁.K + (B - 1) * y) + q * (g₂.K + (Cw - 1) * z) + q * (r + 2) ≤
            q * ((BlockTree.twoGate opps g₁ g₂).K + (Wtot - 1) * r) := by
          rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
          apply Nat.mul_le_mul_left; rw [BlockTree.K_twoGate]; dsimp only [A, B, Cw] at harith ⊢; omega
        dsimp only [A] at hq_comb; omega

  theorem thm_block_branchTransfer {W : Type} [DecidableEq W] (H : Graph W) (b : W) (q : Nat)
      (hord : H.order ≤ q) (hprice : HasRootedUpper H b 1 q)
      (hS : PassesTestS H b q) (hD : PassesTestD H b q) :
      ∀ (bs : BranchList) {V : Type} [DecidableEq V] (G : Graph V) (ι : LVert bs → V),
        (∀ x y, ι x = ι y → x = y) →
        (∀ u v, listDisjAdj bs u v = true → G.adj (ι u) (ι v)) →
        ∀ (C : Board (V × W)),
          ∃ k : Nat, BranchTransferResult G H b q bs ι C k
    | .one T, V, _, G, ι, hinj, hadj, C => by
      let CT : Board (BVert T × W) := fun p => C (ι p.1, p.2)
      let d := harvest (Cart T.graph H) (none, b) CT
      let k := d / 2
      have hmass_T : total (listVerts (.one T)) (fun x => mass H (fibre C (ι x))) = mass (Cart T.graph H) CT := by
        rw [mass_cart_eq_sum_fibres]; rfl
      rcases thm_block_transfer H b q hord hprice hS hD T CT with ⟨ET, hrT, hET⟩
      let XT : Board W := fibre ET none
      have hXT_h : harvest H b XT ≤ d := harvest_of_reached_fibre T.graph H none b hrT
        (leBoard_liftFibre_of_point none XT ET (fun _ => Nat.le_refl _))
      have hXT_loss : mass H XT ≤ mass H (halfFloor XT) + (k + 1) * q := by
        have h1 := thm_block_Q_bound H b q hord hprice hS XT
        have h2 : harvest H b XT / 2 ≤ k := by dsimp only [k]; omega
        have h3 : (harvest H b XT / 2 + 1) * q ≤ (k + 1) * q := Nat.mul_le_mul_right q (by omega)
        have h4 := mass_eq_pairSum_add_ceilHalf H XT
        change mass H XT = mass H (halfFloor XT) + ceilHalfMass H XT at h4; omega
      have hliftT := reach_embed_cart_sub T.graph G H ι hinj hadj C hrT
      refine ⟨k, ?_, ?_, ?_⟩
      · intro tgt htgt
        rcases hliftT with ⟨E1, hr1, hE1⟩
        have hle_XT : leBoard (liftFibre (ι none) XT) E1 :=
          leBoard_liftFibre_of_point (ι none) XT E1 (fun w => hE1 none w)
        rcases reach_cross_halfFloor G H (htgt none rfl) XT with ⟨E2, hr2, hE2⟩
        rcases reach_mono (Cart G H) hle_XT hr2 with ⟨E3, hr3, hE3⟩
        refine ⟨halfFloor XT, E3, reach_trans hr1 hr3, fun p => Nat.le_trans (hE2 p) (hE3 p), ?_⟩
        rw [hmass_T]
        have hd_le : d ≤ 2 * k + 1 := by dsimp only [k]; omega
        have hWpos : 1 ≤ T.W := T.W_pos
        have hTW : (T.W - 1) * d ≤ (T.W - 1) * (2 * k + 1) := Nat.mul_le_mul_left _ hd_le
        have hTW_eq := mul_eq_add_pred_mul T.W d hWpos
        have hmul_id : (T.W - 1) * (2 * k + 1) + (k + 1) = T.W + (2 * T.W - 1) * k := by
          have h1 : (T.W - 1) * (2 * k + 1) = (T.W - 1) * (2 * k) + (T.W - 1) := by rw [Nat.mul_add, Nat.mul_one]
          have h2 : (T.W - 1) * (2 * k) = (2 * T.W - 2) * k := by rw [← Nat.mul_assoc]; congr 1; omega
          have h3 : (2 * T.W - 2) * k + k = (2 * T.W - 1) * k := by
            have : (2 * T.W - 2) + 1 = 2 * T.W - 1 := by omega
            calc (2 * T.W - 2) * k + k = (2 * T.W - 2) * k + 1 * k := by rw [Nat.one_mul]
              _ = ((2 * T.W - 2) + 1) * k := (Nat.add_mul _ _ _).symm
              _ = (2 * T.W - 1) * k := by rw [this]
          omega
        change mass (Cart T.graph H) CT ≤ mass H (halfFloor XT) + q * (T.K + T.W + (2 * T.W - 1) * k)
        have hcomb : q * (T.K + (T.W - 1) * d) + (k + 1) * q ≤ q * (T.K + T.W + (2 * T.W - 1) * k) := by
          rw [Nat.mul_comm (k + 1) q, ← Nat.mul_add]; apply Nat.mul_le_mul_left; omega
        have hET' : mass (Cart T.graph H) CT ≤ mass H XT + q * (T.K + (T.W - 1) * d) := by
          change mass (Cart T.graph H) CT + q * d ≤ mass H XT + q * (T.K + T.W * d) at hET
          rw [hTW_eq, Nat.mul_add, Nat.mul_add] at hET; rw [Nat.mul_add]; omega
        omega
      · intro tgt₁ tgt₂ htgt k1 k2 hk
        rcases harvest_delivers (Cart T.graph H) (none, b) CT with ⟨E_h, hr_h, hE_h⟩
        rcases reach_embed_cart_sub T.graph G H ι hinj hadj C hr_h with ⟨E1, hr1, hE1⟩
        have hle_split : leBoard (addBoard (single (ι none, b) (2 * k1)) (single (ι none, b) (2 * k2))) E1 := fun p => by
          unfold addBoard single; by_cases hp : p = (ι none, b)
          · subst hp; simp only [↓reduceIte]; have := hE1 none b; dsimp only [k] at hk; omega
          · simp [hp]
        rcases coversDist_push_b G H (htgt none rfl).1 b k1 with ⟨Pa, hpa, hPa⟩
        rcases coversDist_push_b G H (htgt none rfl).2 b k2 with ⟨Pb, hpb, hPb⟩
        rcases reach_mono (Cart G H) hle_split (reach_trans (reach_add_right _ _ hpa) (reach_add_left _ _ hpb)) with ⟨Ef, hrf, hEf⟩
        exact ⟨Ef, reach_trans hr1 hrf, fun p => by have := hEf p; have := hPa p; have := hPb p; unfold addBoard at *; omega⟩
      · intro hkodd
        refine ⟨k, ι none, (fun p => if ∃ x, ι x = p.1 then C p else 0), (fun _ => 0), XT,
          hkodd, Nat.le_refl k, ⟨none, rfl, rfl⟩, fun p => by simp [addBoard],
          by dsimp only [k] at hXT_h ⊢; omega, ?_, ?_, ?_⟩
        · rcases hliftT with ⟨E1, hr1, hE1⟩
          exact ⟨E1, hr1, leBoard_liftFibre_of_point (ι none) XT E1 (fun w => hE1 none w)⟩
        · intro tgt _; rw [Nat.sub_self]; exact ⟨fun _ => 0, .refl _, Nat.zero_le _⟩
        · intro tgt _
          refine ⟨fun _ => 0, fun _ => 0, .refl _, fun _ => by simp [liftFibre], ?_⟩
          rw [hmass_T, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
          have hm0 : mass H (fun _ => 0) = 0 := total_zero_of_all_zero (fun _ _ => rfl)
          rw [hm0, Nat.add_zero]
          change mass (Cart T.graph H) CT + q * (2 * k + 1) ≤ mass H XT + q * (T.K + T.W + T.W * (2 * k))
          have hWpos : 1 ≤ T.W := T.W_pos
          have hdiff : q * (2 * k + 1) + q * (T.W * d) ≤ q * d + q * (T.W + T.W * (2 * k)) := by
            rw [← Nat.mul_add, ← Nat.mul_add]; apply Nat.mul_le_mul_left
            have hW1 : T.W * (2 * k + 1) = T.W + T.W * (2 * k) := by rw [Nat.mul_add, Nat.mul_one]; omega
            rw [← hW1]
            have : (2 * k + 1) - d ≤ T.W * ((2 * k + 1) - d) := Nat.le_mul_of_pos_left _ hWpos
            have hsub : T.W * (2 * k + 1) = T.W * d + T.W * ((2 * k + 1) - d) := by
              rw [← Nat.mul_add]; congr 1; dsimp only [k]; omega
            omega
          have hq1 : q * (T.K + T.W + T.W * (2 * k)) = q * T.K + q * (T.W + T.W * (2 * k)) := by
            rw [← Nat.mul_add]; congr 1; omega
          change mass (Cart T.graph H) CT + q * d ≤ mass H XT + q * (T.K + T.W * d) at hET
          rw [Nat.mul_add] at hET; rw [hq1]; omega
    | .cons T bs, V, _, G, ι, hinj, hadj, C => by
      let ιL : BVert T → V := fun x => ι (Sum.inl x)
      let ιR : LVert bs → V := fun x => ι (Sum.inr x)
      have hinjL : ∀ x y, ιL x = ιL y → x = y := fun x y h => Sum.inl.inj (hinj _ _ h)
      have hinjR : ∀ x y, ιR x = ιR y → x = y := fun x y h => Sum.inr.inj (hinj _ _ h)
      have hadjL : ∀ u v, T.graph.adj u v → G.adj (ιL u) (ιL v) := fun u v h => hadj (Sum.inl u) (Sum.inl v) h
      have hadjR : ∀ u v, listDisjAdj bs u v = true → G.adj (ιR u) (ιR v) := fun u v h => hadj (Sum.inr u) (Sum.inr v) h
      let CL : Board (V × W) := fun p => if ∃ x, ιL x = p.1 then C p else 0
      let CR : Board (V × W) := fun p => if ∃ y, ιR y = p.1 then C p else 0
      let Call : Board (V × W) := fun p => if ∃ x, ι x = p.1 then C p else 0
      have hsplit : addBoard CL CR = Call := by
        funext p; unfold addBoard; dsimp only [CL, CR, Call]
        by_cases hL : ∃ x, ιL x = p.1
        · have hR : ¬ ∃ y, ιR y = p.1 := by rintro ⟨y, hy⟩; rcases hL with ⟨x, hx⟩; have := hinj (Sum.inl x) (Sum.inr y) (hx.trans hy.symm); cases this
          have hA : ∃ z, ι z = p.1 := by rcases hL with ⟨x, hx⟩; exact ⟨Sum.inl x, hx⟩
          simp [hL, hR, hA]
        · by_cases hR : ∃ y, ιR y = p.1
          · have hA : ∃ z, ι z = p.1 := by rcases hR with ⟨y, hy⟩; exact ⟨Sum.inr y, hy⟩
            simp [hL, hR, hA]
          · have hA : ¬ ∃ z, ι z = p.1 := by rintro ⟨z, hz⟩; cases z with | inl x => exact hL ⟨x, hz⟩ | inr y => exact hR ⟨y, hz⟩
            simp [hL, hR, hA]
      let CT : Board (BVert T × W) := fun p => C (ιL p.1, p.2)
      have htot_eq : total (listVerts (.cons T bs)) (fun x => mass H (fibre C (ι x))) =
          mass (Cart T.graph H) CT + total (listVerts bs) (fun y => mass H (fibre C (ιR y))) := by
        rw [total_listVerts_cons, mass_cart_eq_sum_fibres]; rfl
      rcases thm_block_branchTransfer H b q hord hprice hS hD bs G ιR hinjR hadjR C with ⟨kR, hRA, hRB, hRC⟩
      let dL := harvest (Cart T.graph H) (none, b) CT
      let kL := dL / 2
      rcases thm_block_transfer H b q hord hprice hS hD T CT with ⟨ET, hrT, hET⟩
      let XT : Board W := fibre ET none
      have hXT_h : harvest H b XT ≤ dL := harvest_of_reached_fibre T.graph H none b hrT
        (leBoard_liftFibre_of_point none XT ET (fun _ => Nat.le_refl _))
      have hXT_loss : mass H XT ≤ mass H (halfFloor XT) + (kL + 1) * q := by
        have h1 := thm_block_Q_bound H b q hord hprice hS XT
        have h2 : harvest H b XT / 2 ≤ kL := by dsimp only [kL]; omega
        have h3 : (harvest H b XT / 2 + 1) * q ≤ (kL + 1) * q := Nat.mul_le_mul_right q (by omega)
        have h4 := mass_eq_pairSum_add_ceilHalf H XT
        change mass H XT = mass H (halfFloor XT) + ceilHalfMass H XT at h4; omega
      have hT_direct_loss : mass (Cart T.graph H) CT ≤ mass H (halfFloor XT) + q * (T.K + T.W + (2 * T.W - 1) * kL) := by
        have hd_le : dL ≤ 2 * kL + 1 := by dsimp only [kL]; omega
        have hWpos : 1 ≤ T.W := T.W_pos
        have hTW : (T.W - 1) * dL ≤ (T.W - 1) * (2 * kL + 1) := Nat.mul_le_mul_left _ hd_le
        have hTW_eq := mul_eq_add_pred_mul T.W dL hWpos
        have hmul_id : (T.W - 1) * (2 * kL + 1) + (kL + 1) = T.W + (2 * T.W - 1) * kL := by
          have h1 : (T.W - 1) * (2 * kL + 1) = (T.W - 1) * (2 * kL) + (T.W - 1) := by rw [Nat.mul_add, Nat.mul_one]
          have h2 : (T.W - 1) * (2 * kL) = (2 * T.W - 2) * kL := by rw [← Nat.mul_assoc]; congr 1; omega
          have h3 : (2 * T.W - 2) * kL + kL = (2 * T.W - 1) * kL := by
            have : (2 * T.W - 2) + 1 = 2 * T.W - 1 := by omega
            calc (2 * T.W - 2) * kL + kL = (2 * T.W - 2) * kL + 1 * kL := by rw [Nat.one_mul]
              _ = ((2 * T.W - 2) + 1) * kL := (Nat.add_mul _ _ _).symm
              _ = (2 * T.W - 1) * kL := by rw [this]
          omega
        have hcomb : q * (T.K + (T.W - 1) * dL) + (kL + 1) * q ≤ q * (T.K + T.W + (2 * T.W - 1) * kL) := by
          rw [Nat.mul_comm (kL + 1) q, ← Nat.mul_add]; apply Nat.mul_le_mul_left; omega
        have hET' : mass (Cart T.graph H) CT ≤ mass H XT + q * (T.K + (T.W - 1) * dL) := by
          change mass (Cart T.graph H) CT + q * dL ≤ mass H XT + q * (T.K + T.W * dL) at hET
          rw [hTW_eq, Nat.mul_add, Nat.mul_add] at hET; rw [Nat.mul_add]; omega
        omega
      have hliftL := reach_embed_cart_sub T.graph G H ιL hinjL hadjL C hrT
      have hT_split : ∀ tgt₁ tgt₂ : V, G.adj (ιL none) tgt₁ → G.adj (ιL none) tgt₂ →
          ∀ k1a k2a : Nat, k1a + k2a = kL →
            CoversDist (Cart G H) CL (addBoard (single (tgt₁, b) k1a) (single (tgt₂, b) k2a)) := by
        intro tgt₁ tgt₂ h1 h2 k1a k2a hk
        rcases harvest_delivers (Cart T.graph H) (none, b) CT with ⟨E_h, hr_h, hE_h⟩
        rcases reach_embed_cart_sub T.graph G H ιL hinjL hadjL C hr_h with ⟨E1, hr1, hE1⟩
        have hle_sp : leBoard (addBoard (single (ιL none, b) (2 * k1a)) (single (ιL none, b) (2 * k2a))) E1 := fun p => by
          unfold addBoard single; by_cases hp : p = (ιL none, b)
          · subst hp; simp only [↓reduceIte]; have := hE1 none b; dsimp only [kL] at hk; omega
          · simp [hp]
        rcases coversDist_push_b G H h1 b k1a with ⟨Pa, hpa, hPa⟩
        rcases coversDist_push_b G H h2 b k2a with ⟨Pb, hpb, hPb⟩
        rcases reach_mono (Cart G H) hle_sp (reach_trans (reach_add_right _ _ hpa) (reach_add_left _ _ hpb)) with ⟨Ef, hrf, hEf⟩
        exact ⟨Ef, reach_trans hr1 hrf, fun p => by have := hEf p; have := hPa p; have := hPb p; unfold addBoard at *; omega⟩
      have hT_del : ∀ tgt : V, G.adj (ιL none) tgt → Delivers (Cart G H) CL (tgt, b) kL := by
        intro tgt htgt
        rcases hT_split tgt tgt htgt htgt kL 0 (Nat.add_zero kL) with ⟨Ef, hrf, hEf⟩
        exact ⟨Ef, hrf, by have := hEf (tgt, b); unfold addBoard single at this; simp at this; omega⟩
      have hT_cross : ∀ tgt : V, G.adj (ιL none) tgt →
          ∃ E : Board (V × W), Reach (Cart G H) CL E ∧ leBoard (liftFibre tgt (halfFloor XT)) E := by
        intro tgt htgt
        rcases hliftL with ⟨E1, hr1, hE1⟩
        have hle_XT : leBoard (liftFibre (ιL none) XT) E1 :=
          leBoard_liftFibre_of_point (ιL none) XT E1 (fun w => hE1 none w)
        rcases reach_cross_halfFloor G H htgt XT with ⟨E2, hr2, hE2⟩
        rcases reach_mono (Cart G H) hle_XT hr2 with ⟨E3, hr3, hE3⟩
        exact ⟨E3, reach_trans hr1 hr3, fun p => Nat.le_trans (hE2 p) (hE3 p)⟩
      have hmaxW := BranchList.maxW_eq_max_cons T bs
      have hWL_le : T.W ≤ (BranchList.cons T bs).maxW := by rw [hmaxW]; omega
      have hWR_le : bs.maxW ≤ (BranchList.cons T bs).maxW := by rw [hmaxW]; omega
      refine ⟨kL + kR, ?_, ?_, ?_⟩
      · intro tgt htgt
        rcases hT_cross tgt (htgt (Sum.inl none) rfl) with ⟨EL, hrL, hEL⟩
        rcases hRA tgt (fun r hr => htgt (Sum.inr r) hr) with ⟨YR, ER, hrR, hER, hR_loss⟩
        refine ⟨addBoard (halfFloor XT) YR, addBoard EL ER,
          by change Reach (Cart G H) Call _; rw [← hsplit]; exact reach_trans (reach_add_right _ _ hrL) (reach_add_left _ _ hrR),
          fun p => by
            have h1 := hEL p; have h2 := hER p; dsimp only [addBoard, liftFibre] at h1 h2 ⊢
            by_cases hp : p.1 = tgt <;> simp only [hp, ↓reduceIte] at h1 h2 ⊢ <;> omega, ?_⟩
        rw [htot_eq]
        have hm_add : mass H (addBoard (halfFloor XT) YR) = mass H (halfFloor XT) + mass H YR := by
          unfold mass addBoard; rw [total_add]
        rw [hm_add, BranchList.sumK_cons, BranchList.sumW_cons]
        have h1 : (2 * T.W - 1) * kL ≤ (2 * (BranchList.cons T bs).maxW - 1) * kL :=
          Nat.mul_le_mul_right kL (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hWL_le) 1)
        have h2 : (2 * bs.maxW - 1) * kR ≤ (2 * (BranchList.cons T bs).maxW - 1) * kR :=
          Nat.mul_le_mul_right kR (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hWR_le) 1)
        have hcomb : q * (T.K + T.W + (2 * T.W - 1) * kL) + q * (bs.sumK + bs.sumW + (2 * bs.maxW - 1) * kR) ≤
            q * (T.K + bs.sumK + (T.W + bs.sumW) + (2 * (BranchList.cons T bs).maxW - 1) * (kL + kR)) := by
          rw [← Nat.mul_add]; apply Nat.mul_le_mul_left; rw [Nat.mul_add]; omega
        omega
      · intro tgt₁ tgt₂ htgt k1 k2 hk
        let k1a := min k1 kL; let k2a := kL - k1a
        let k1b := k1 - k1a; let k2b := k2 - k2a
        rcases hT_split tgt₁ tgt₂ (htgt (Sum.inl none) rfl).1 (htgt (Sum.inl none) rfl).2 k1a k2a (by dsimp only [k1a, k2a]; omega) with ⟨EL, hrL, hEL⟩
        rcases hRB tgt₁ tgt₂ (fun r hr => htgt (Sum.inr r) hr) k1b k2b (by dsimp only [k1a, k2a, k1b, k2b]; omega) with ⟨ER, hrR, hER⟩
        refine ⟨addBoard EL ER, by change Reach (Cart G H) Call _; rw [← hsplit]; exact reach_trans (reach_add_right _ _ hrL) (reach_add_left _ _ hrR), fun p => ?_⟩
        have hL' := hEL p; have hR' := hER p
        dsimp only [addBoard, single, k1a, k2a, k1b, k2b] at hL' hR' ⊢
        by_cases h1 : p = (tgt₁, b) <;> by_cases h2 : p = (tgt₂, b)
        · have h12 : (tgt₁, b) = (tgt₂, b) := h1.symm.trans h2
          rw [h1, h12] at hL' hR' ⊢; simp at hL' hR' ⊢; omega
        · have h12 : (tgt₁, b) ≠ (tgt₂, b) := fun h => h2 (h1.trans h)
          rw [h1] at hL' hR' ⊢; simp [h12] at hL' hR' ⊢; omega
        · have h21 : (tgt₂, b) ≠ (tgt₁, b) := fun h => h1 (h2.trans h)
          rw [h2] at hL' hR' ⊢; simp [h21] at hL' hR' ⊢; omega
        · simp [h1, h2] at hL' hR' ⊢
      · intro hodd
        by_cases hkL : kL % 2 = 1
        · refine ⟨kL, ιL none, CL, CR, XT, hkL, by omega, ⟨Sum.inl none, rfl, rfl⟩,
            by rw [hsplit]; exact fun _ => Nat.le_refl _, by dsimp only [kL] at hXT_h ⊢; omega, ?_, ?_, ?_⟩
          · rcases hliftL with ⟨E1, hr1, hE1⟩
            exact ⟨E1, hr1, leBoard_liftFibre_of_point (ιL none) XT E1 (fun w => hE1 none w)⟩
          · intro tgt htgt
            have : kL + kR - kL = kR := by omega
            rw [this]
            rcases hRB tgt tgt (fun r hr => ⟨htgt (Sum.inr r) hr, htgt (Sum.inr r) hr⟩) kR 0 (Nat.add_zero kR) with ⟨Er, hrr, hEr⟩
            exact ⟨Er, hrr, by have := hEr (tgt, b); unfold addBoard single at this; simp at this; omega⟩
          · intro tgt htgt
            rcases hRA tgt (fun r hr => htgt (Sum.inr r) hr) with ⟨YR, ER, hrR, hER, hR_loss⟩
            refine ⟨YR, ER, hrR, hER, ?_⟩
            have hsub : kL + kR - kL = kR := by omega
            rw [hsub, htot_eq, BranchList.sumK_cons, BranchList.sumW_cons]
            have hWpos : 1 ≤ T.W := T.W_pos
            have hT_int : mass (Cart T.graph H) CT + q * (2 * kL + 1) ≤ mass H XT + q * (T.K + T.W + T.W * (2 * kL)) := by
              have hdiff : q * (2 * kL + 1) + q * (T.W * dL) ≤ q * dL + q * (T.W + T.W * (2 * kL)) := by
                rw [← Nat.mul_add, ← Nat.mul_add]; apply Nat.mul_le_mul_left
                have hW1 : T.W * (2 * kL + 1) = T.W + T.W * (2 * kL) := by rw [Nat.mul_add, Nat.mul_one]; omega
                rw [← hW1]
                have : (2 * kL + 1) - dL ≤ T.W * ((2 * kL + 1) - dL) := Nat.le_mul_of_pos_left _ hWpos
                have hsub2 : T.W * (2 * kL + 1) = T.W * dL + T.W * ((2 * kL + 1) - dL) := by
                  rw [← Nat.mul_add]; congr 1; dsimp only [kL]; omega
                omega
              have hq1 : q * (T.K + T.W + T.W * (2 * kL)) = q * T.K + q * (T.W + T.W * (2 * kL)) := by
                rw [← Nat.mul_add]; congr 1; omega
              change mass (Cart T.graph H) CT + q * dL ≤ mass H XT + q * (T.K + T.W * dL) at hET
              rw [Nat.mul_add] at hET; rw [hq1]; omega
            have h1 : T.W * (2 * kL) ≤ (BranchList.cons T bs).maxW * (2 * kL) := Nat.mul_le_mul_right _ hWL_le
            have h2 : (2 * bs.maxW - 1) * kR ≤ (2 * (BranchList.cons T bs).maxW - 1) * kR :=
              Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hWR_le) 1)
            have hcomb : q * (T.K + T.W + T.W * (2 * kL)) + q * (bs.sumK + bs.sumW + (2 * bs.maxW - 1) * kR) ≤
                q * (T.K + bs.sumK + (T.W + bs.sumW) + (2 * (BranchList.cons T bs).maxW - 1) * kR + (BranchList.cons T bs).maxW * (2 * kL)) := by
              rw [← Nat.mul_add]; apply Nat.mul_le_mul_left; omega
            omega
        · rcases hRC (by omega) with ⟨l, uStar, Cs, Cr, Xs, hl_odd, hl_le, ⟨r0, hr0, hu0⟩, hle_R, hXs_h, hCs_r, hCr_del, hCr_cross⟩
          refine ⟨l, uStar, Cs, addBoard CL Cr, Xs, hl_odd, by omega, ⟨Sum.inr r0, hr0, hu0⟩, ?_, hXs_h, hCs_r, ?_, ?_⟩
          · intro p; have h1 := hle_R p; have h2 := congrFun hsplit p; dsimp only [addBoard, Call, CR] at h1 h2 ⊢; omega
          · intro tgt htgt
            have hsub : kL + kR - l = kL + (kR - l) := by omega
            rw [hsub]
            rcases hT_del tgt (htgt (Sum.inl none) rfl) with ⟨EL, hrL, hEL⟩
            rcases hCr_del tgt (fun r hr => htgt (Sum.inr r) hr) with ⟨ER, hrR, hER⟩
            exact ⟨addBoard EL ER, reach_trans (reach_add_right _ _ hrL) (reach_add_left _ _ hrR), by unfold addBoard; omega⟩
          · intro tgt htgt
            rcases hT_cross tgt (htgt (Sum.inl none) rfl) with ⟨EL, hrL, hEL⟩
            rcases hCr_cross tgt (fun r hr => htgt (Sum.inr r) hr) with ⟨Yr, ER, hrR, hER, hR_loss⟩
            refine ⟨addBoard (halfFloor XT) Yr, addBoard EL ER,
              reach_trans (reach_add_right _ _ hrL) (reach_add_left _ _ hrR),
              fun p => by
                have h1 := hEL p; have h2 := hER p; dsimp only [addBoard, liftFibre] at h1 h2 ⊢
                by_cases hp : p.1 = tgt <;> simp only [hp, ↓reduceIte] at h1 h2 ⊢ <;> omega, ?_⟩
            have hsub : kL + kR - l = kL + (kR - l) := by omega
            rw [hsub, htot_eq]
            have hm_add : mass H (addBoard (halfFloor XT) Yr) = mass H (halfFloor XT) + mass H Yr := by
              unfold mass addBoard; rw [total_add]
            rw [hm_add, BranchList.sumK_cons, BranchList.sumW_cons]
            have h1 : (2 * T.W - 1) * kL ≤ (2 * (BranchList.cons T bs).maxW - 1) * kL :=
              Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hWL_le) 1)
            have h2 : (2 * bs.maxW - 1) * (kR - l) ≤ (2 * (BranchList.cons T bs).maxW - 1) * (kR - l) :=
              Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hWR_le) 1)
            have h3 : bs.maxW * (2 * l) ≤ (BranchList.cons T bs).maxW * (2 * l) := Nat.mul_le_mul_right _ hWR_le
            have hcomb : q * (T.K + T.W + (2 * T.W - 1) * kL) +
                q * (bs.sumK + bs.sumW + (2 * bs.maxW - 1) * (kR - l) + bs.maxW * (2 * l)) ≤
                q * (T.K + bs.sumK + (T.W + bs.sumW) + (2 * (BranchList.cons T bs).maxW - 1) * (kL + (kR - l)) + (BranchList.cons T bs).maxW * (2 * l)) := by
              rw [← Nat.mul_add]; apply Nat.mul_le_mul_left; rw [Nat.mul_add]; omega
            omega
end

/-- **Theorem A (`thm_block_transfer_TheoremA`):**
    If `(H, b)` passes `(S)` and `(D)` at rooted price `q ≥ H.order`, then EVERY oriented
    two-gate / clique assembly `T : BlockTree` satisfies `π(T □ H, (none, b)) ≤ (T.K + 1) * q`! -/
theorem thm_block_transfer_TheoremA {W : Type} [DecidableEq W] (T : BlockTree) (H : Graph W) (b : W) (q : Nat)
    (hord : H.order ≤ q) (hprice : HasRootedUpper H b 1 q)
    (hS : PassesTestS H b q) (hD : PassesTestD H b q) :
    HasRootedUpper (Cart T.graph H) (none, b) 1 ((T.K + 1) * q) := by
  intro C hCm
  apply Classical.byContradiction; intro hns
  have ht0 : harvest (Cart T.graph H) (none, b) C = 0 := by
    have := (harvest_le_iff (Cart T.graph H) (none, b) C 0).mpr hns; omega
  rcases thm_block_transfer H b q hord hprice hS hD T C with ⟨E, hr, hE⟩
  rw [ht0, Nat.mul_zero, Nat.add_zero, Nat.mul_zero, Nat.add_zero] at hE
  have hY_lt : mass H (fibre E none) < q := by
    apply Classical.byContradiction; intro hge
    rcases hprice (fibre E none) (by omega) with ⟨Ef, hrf, hEf⟩
    have hle : leBoard (liftFibre none (fibre E none)) E :=
      leBoard_liftFibre_of_point none (fibre E none) E (fun _ => Nat.le_refl _)
    rcases reach_mono (Cart T.graph H) hle (reach_in_fibre T.graph H none hrf) with ⟨Ef', hrf', hEf'⟩
    apply hns; refine ⟨Ef', reach_trans hr hrf', ?_⟩
    have := hEf' (none, b); simp [liftFibre] at this; omega
  have hmul : (T.K + 1) * q = q * T.K + q := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  omega

end BlockAssemblyCore

end GraphPebbling.PaperE
