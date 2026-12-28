/-
Paper E: Positive Cartesian Products — Part 1 (`PaperE_PositiveProducts_Part1.lean`)

Proves:
  1. Surjective weak-homomorphism (`IsWeakCover`) pebbling monotonicity for rooted/global prices,
     Cartesian products, and arbitrary Cartesian powers `CartPow`.
  2. Partial-fibre push primitive (`reach_push_fibre_sub`) and exact odd/pair/ceilHalf identities.
  3. Odd-2PP closure under `□ K_2` and `□ Q_d` (`thm_odd2pp_K2_closure`, `thm_odd2pp_Qd_closure`)
     and Chung's Hypercube Theorem (`thm_chung_hypercube_exact`).
  4. Literal 10-edge `L10_Graph`:
     - `thm_L10_powers`: `∀ k, HasExactGlobalKPrice (CartPow L10_Graph k) 1 (16 ^ k)`
       and `thm_L10_sq_256`: `HasExactGlobalKPrice (Cart L10_Graph L10_Graph) 1 256`;
     - `thm_L10_root0_exact`: `HasExactRootedPrice L10_Graph 0 1 10 ∧ HasExactRootedPrice L10_Graph 0 2 18`.
  5. Rectangular Grids `P_m □ P_n` (`thm_grids_exact`):
     exact rooted `(0, 0)` and global pebbling number `2 ^ (m + n - 2)` for all `m, n ≥ 1`.

Pure Lean 4.34.1 (no Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Imports `PebblingCore` and `PaperD_TwoPebbling`.
-/

import PebblingCore
import PaperD_TwoPebbling

open GraphPebbling.Core
open GraphPebbling.PaperD

namespace GraphPebbling.PaperE

section PositiveProductsPart1

noncomputable local instance (priority := low) classicalDecidableP1 (P : Prop) : Decidable P :=
  Classical.propDecidable P

/-! ## 1. Weak-Cover Pushforward & Cartesian Powers -/

/-- A surjective weak graph homomorphism `f : G → H`: every edge of `G` maps to an edge of `H`
    or collapses to a single vertex. -/
structure IsWeakCover {V W : Type} (G : Graph V) (H : Graph W) (f : V → W) : Prop where
  surj : ∀ w : W, ∃ v : V, f v = w
  map_adj : ∀ {u v : V}, G.adj u v → f u = f v ∨ H.adj (f u) (f v)

/-- Pushforward of a single pebbling step along a weak homomorphism `f : G → H`. -/
theorem weakHom_step {V W : Type} [DecidableEq V] [DecidableEq W]
    {G : Graph V} {H : Graph W} {f : V → W}
    (hf : ∀ {u v : V}, G.adj u v → f u = f v ∨ H.adj (f u) (f v))
    {A B : Board V} (hs : Step G A B) :
    ∃ E : Board W, Reach H (pushBoard G f A) E ∧ leBoard (pushBoard G f B) E := by
  rcases hs with ⟨u, v, hadj, hu2, hu_eq, hv_eq, hoth⟩
  have huv : u ≠ v := fun h => G.irrefl v (h ▸ hadj)
  rcases hf hadj with heq | hadj'
  · -- Edge contracts to `f u = f v`: `pushBoard G f B ≤ pushBoard G f A` pointwise!
    refine ⟨pushBoard G f A, .refl _, fun w => ?_⟩
    unfold pushBoard
    by_cases hw : f u = w
    · have h1 : total G.verts (fun x => (if f x = w then B x else 0) + if x = u then 2 else 0) =
          total G.verts (fun x => (if f x = w then A x else 0) + if x = v then 1 else 0) :=
        total_congr (fun x _ => by
          by_cases hxu : x = u
          · subst hxu; simp only [hw, huv, ↓reduceIte]; exact hu_eq
          · by_cases hxv : x = v
            · subst hxv; simp only [heq.symm, hw, hxu, ↓reduceIte, Nat.add_zero]; exact hv_eq
            · simp only [hxu, hxv, ↓reduceIte, Nat.add_zero]
              by_cases hfx : f x = w
              · simp only [hfx, ↓reduceIte]; exact hoth x hxu hxv
              · simp only [hfx, ↓reduceIte])
      rw [total_add, total_add, total_ite_eq G.nodup (G.complete u),
          total_ite_eq G.nodup (G.complete v)] at h1
      omega
    · have h1 : total G.verts (fun x => if f x = w then B x else 0) =
          total G.verts (fun x => if f x = w then A x else 0) :=
        total_congr (fun x _ => by
          by_cases hxu : x = u
          · subst hxu; simp [hw]
          · by_cases hxv : x = v
            · subst hxv; rw [← heq]; simp [hw]
            · by_cases hfx : f x = w
              · simp only [hfx, ↓reduceIte]; exact hoth x hxu hxv
              · simp only [hfx, ↓reduceIte])
      rw [h1]; exact Nat.le_refl _
  · -- Edge maps to an edge `H.adj (f u) (f v)`: pushforward executes ONE step `f u → f v`!
    have hfne : f u ≠ f v := fun h => H.irrefl (f v) (h ▸ hadj')
    have hge2 : 2 ≤ pushBoard G f A (f u) := Nat.le_trans hu2 (pushBoard_ge_point G f A u)
    refine ⟨pushBoard G f B, .tail (.refl _) ⟨f u, f v, hadj', hge2, ?_, ?_, ?_⟩, fun _ => Nat.le_refl _⟩
    · unfold pushBoard
      have h1 : total G.verts (fun x => (if f x = f u then B x else 0) + if x = u then 2 else 0) =
          total G.verts (fun x => if f x = f u then A x else 0) :=
        total_congr (fun x _ => by
          by_cases hxu : x = u
          · subst hxu; simp only [↓reduceIte]; exact hu_eq
          · by_cases hxv : x = v
            · subst hxv; simp only [Ne.symm hfne, hxu, ↓reduceIte, Nat.add_zero]
            · simp only [hxu, ↓reduceIte, Nat.add_zero]
              by_cases hfx : f x = f u
              · simp only [hfx, ↓reduceIte]; exact hoth x hxu hxv
              · simp only [hfx, ↓reduceIte])
      rw [total_add, total_ite_eq G.nodup (G.complete u)] at h1; exact h1
    · unfold pushBoard
      have h1 : total G.verts (fun x => if f x = f v then B x else 0) =
          total G.verts (fun x => (if f x = f v then A x else 0) + if x = v then 1 else 0) :=
        total_congr (fun x _ => by
          by_cases hxv : x = v
          · subst hxv; simp only [↓reduceIte]; exact hv_eq
          · by_cases hxu : x = u
            · subst hxu; simp only [hfne, hxv, ↓reduceIte, Nat.add_zero]
            · simp only [hxv, ↓reduceIte, Nat.add_zero]
              by_cases hfx : f x = f v
              · simp only [hfx, ↓reduceIte]; exact hoth x hxu hxv
              · simp only [hfx, ↓reduceIte])
      rw [h1, total_add, total_ite_eq G.nodup (G.complete v)]
    · intro w hw1 hw2; unfold pushBoard
      exact total_congr (fun x _ => by
        by_cases hxu : x = u
        · subst hxu; simp [Ne.symm hw1]
        · by_cases hxv : x = v
          · subst hxv; simp [Ne.symm hw2]
          · by_cases hfx : f x = w
            · simp only [hfx, ↓reduceIte]; exact hoth x hxu hxv
            · simp only [hfx, ↓reduceIte])

theorem weakHom_reach {V W : Type} [DecidableEq V] [DecidableEq W]
    {G : Graph V} {H : Graph W} {f : V → W}
    (hf : ∀ {u v : V}, G.adj u v → f u = f v ∨ H.adj (f u) (f v))
    {A E : Board V} (hr : Reach G A E) :
    ∃ E' : Board W, Reach H (pushBoard G f A) E' ∧ leBoard (pushBoard G f E) E' := by
  induction hr with
  | refl => exact ⟨pushBoard G f A, .refl _, fun _ => Nat.le_refl _⟩
  | tail _ hs ih =>
    rcases ih with ⟨E1, hr1, hle1⟩
    rcases weakHom_step hf hs with ⟨E2, hr2, hle2⟩
    rcases reach_mono H hle1 hr2 with ⟨E3, hr3, hle3⟩
    exact ⟨E3, reach_trans hr1 hr3, fun w => Nat.le_trans (hle2 w) (hle3 w)⟩

/-- Lift a board `B` on `H` to `G` along a chosen right inverse of a surjective map `f : V → W`. -/
theorem weakCover_lift_board {V W : Type} [DecidableEq V] [DecidableEq W]
    {G : Graph V} {H : Graph W} {f : V → W} (hsurj : ∀ w : W, ∃ v : V, f v = w)
    (B : Board W) :
    ∃ A : Board V, mass G A = mass H B ∧ pushBoard G f A = B := by
  let s : W → V := fun w => Classical.choose (hsurj w)
  have hs : ∀ w, f (s w) = w := fun w => Classical.choose_spec (hsurj w)
  let A : Board V := fun v => if v = s (f v) then B (f v) else 0
  have hpush : pushBoard G f A = B := funext (fun w => by
    unfold pushBoard
    have hc : total G.verts (fun v => if f v = w then A v else 0) =
        total G.verts (fun v => if v = s w then B w else 0) :=
      total_congr (fun v _ => by
        by_cases hv : v = s w
        · subst hv; simp [A, hs w]
        · by_cases hfv : f v = w
          · simp only [hfv, ↓reduceIte, A, hv]
          · simp [hfv, hv])
    rw [hc, total_ite_eq G.nodup (G.complete (s w))])
  refine ⟨A, ?_, hpush⟩
  rw [← pushBoard_mass G H f A, hpush]

/-- **Weak-Cover Rooted Price Monotonicity (`thm_weakCover_rooted_upper`):**
    If `f : G → H` is a surjective weak homomorphism, then `HasRootedUpper G r k P` implies
    `HasRootedUpper H (f r) k P`. -/
theorem thm_weakCover_rooted_upper {V W : Type} [DecidableEq V] [DecidableEq W]
    {G : Graph V} {H : Graph W} {f : V → W} (hc : IsWeakCover G H f)
    {r : V} {k P : Nat} (hup : HasRootedUpper G r k P) :
    HasRootedUpper H (f r) k P := by
  intro B hBm
  rcases weakCover_lift_board (G := G) (H := H) hc.surj B with ⟨A, hAm, hpush⟩
  rcases hup A (by omega) with ⟨E, hrE, hEr⟩
  rcases weakHom_reach hc.map_adj hrE with ⟨E', hrE', hle'⟩
  rw [hpush] at hrE'
  exact ⟨E', hrE', Nat.le_trans hEr (Nat.le_trans (pushBoard_ge_point G f E r) (hle' (f r)))⟩

/-- **Weak-Cover Global Price Monotonicity (`thm_weakCover_global_upper`):**
    If `f : G → H` is a surjective weak homomorphism, then `HasGlobalKUpper G k P` implies
    `HasGlobalKUpper H k P`. -/
theorem thm_weakCover_global_upper {V W : Type} [DecidableEq V] [DecidableEq W]
    {G : Graph V} {H : Graph W} {f : V → W} (hc : IsWeakCover G H f)
    {k P : Nat} (hup : HasGlobalKUpper G k P) :
    HasGlobalKUpper H k P := by
  intro w
  rcases hc.surj w with ⟨r, rfl⟩
  exact thm_weakCover_rooted_upper hc (hup r)

theorem IsWeakCover.cart {V₁ V₂ W₁ W₂ : Type}
    {G₁ : Graph V₁} {G₂ : Graph V₂} {H₁ : Graph W₁} {H₂ : Graph W₂}
    {f₁ : V₁ → W₁} {f₂ : V₂ → W₂}
    (hc₁ : IsWeakCover G₁ H₁ f₁) (hc₂ : IsWeakCover G₂ H₂ f₂) :
    IsWeakCover (Cart G₁ G₂) (Cart H₁ H₂) (fun p => (f₁ p.1, f₂ p.2)) where
  surj := fun ⟨w₁, w₂⟩ => by
    rcases hc₁.surj w₁ with ⟨v₁, hv₁⟩
    rcases hc₂.surj w₂ with ⟨v₂, hv₂⟩
    exact ⟨(v₁, v₂), by simp [hv₁, hv₂]⟩
  map_adj := fun {p q} hadj => by
    rcases hadj with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · rcases hc₂.map_adj h2 with heq | ha
      · exact Or.inl (by simp [h1, heq])
      · exact Or.inr (Or.inl ⟨by simp [h1], ha⟩)
    · rcases hc₁.map_adj h1 with heq | ha
      · exact Or.inl (by simp [h2, heq])
      · exact Or.inr (Or.inr ⟨by simp [h2], ha⟩)

/-- Singleton graph `K_1` on `Unit`. -/
def UnitGraph : Graph Unit where
  verts := [()]
  nodup := by decide
  complete := fun u => by cases u; exact List.Mem.head _
  adj := fun _ _ => False
  irrefl := fun _ h => h
  symm := fun h => h

/-- Vertex type and graph of the `k`-fold Cartesian power `G^{□k}`. -/
def PowVert (V : Type) : Nat → Type
  | 0 => Unit
  | k + 1 => V × PowVert V k

instance instDecEqPowVert {V : Type} [DecidableEq V] : ∀ k : Nat, DecidableEq (PowVert V k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 => @instDecidableEqProd V (PowVert V k) _ (instDecEqPowVert k)

def CartPow {V : Type} (G : Graph V) : (k : Nat) → Graph (PowVert V k)
  | 0 => UnitGraph
  | k + 1 => Cart G (CartPow G k)

def mapPow {V W : Type} (f : V → W) : (k : Nat) → PowVert V k → PowVert W k
  | 0, u => u
  | k + 1, (v, rest) => (f v, mapPow f k rest)

def constPow {V : Type} (v : V) : (k : Nat) → PowVert V k
  | 0 => ()
  | k + 1 => (v, constPow v k)

theorem IsWeakCover.cartPow {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
    (hc : IsWeakCover G H f) : ∀ k : Nat, IsWeakCover (CartPow G k) (CartPow H k) (mapPow f k)
  | 0 => ⟨fun u => ⟨u, rfl⟩, fun h => False.elim h⟩
  | k + 1 => hc.cart (hc.cartPow k)

theorem CartPow_connected {V : Type} {G : Graph V} (hconn : Connected G) :
    ∀ k : Nat, Connected (CartPow G k)
  | 0 => fun u v => by cases u; cases v; exact ⟨0, .refl ()⟩
  | k + 1 => Cart_connected hconn (CartPow_connected hconn k)

/-- Sum of a 1-Lipschitz potential over `CartPow G k` is `1`-Lipschitz and bounded by `k * M`. -/
def sumPotPow {V : Type} (phi : V → Nat) : (k : Nat) → PowVert V k → Nat
  | 0, _ => 0
  | k + 1, (v, rest) => phi v + sumPotPow phi k rest

theorem sumPotPow_le {V : Type} (phi : V → Nat) (M : Nat) (hM : ∀ v, phi v ≤ M) :
    ∀ (k : Nat) (x : PowVert V k), sumPotPow phi k x ≤ k * M
  | 0, _ => by simp [sumPotPow]
  | k + 1, (v, rest) => by
    have h1 := hM v; have h2 := sumPotPow_le phi M hM k rest
    simp only [sumPotPow, Nat.add_mul, Nat.one_mul]; omega

theorem sumPotPow_lip {V : Type} {G : Graph V} (phi : V → Nat)
    (hlip : ∀ {u v : V}, G.adj u v → phi u ≤ phi v + 1) :
    ∀ (k : Nat) {x y : PowVert V k}, (CartPow G k).adj x y →
      sumPotPow phi k x ≤ sumPotPow phi k y + 1
  | 0, _, _, h => False.elim h
  | k + 1, (u1, r1), (u2, r2), hadj => by
    rcases hadj with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · dsimp only at h1 h2; subst h1
      have := sumPotPow_lip phi hlip k h2; simp only [sumPotPow]; omega
    · dsimp only at h1 h2; subst h2
      have := hlip h1; simp only [sumPotPow]; omega

theorem sumPotPow_const {V : Type} (phi : V → Nat) (v : V) :
    ∀ k : Nat, sumPotPow phi k (constPow v k) = k * phi v
  | 0 => by simp [sumPotPow]
  | k + 1 => by
    simp only [sumPotPow, constPow, sumPotPow_const phi v k, Nat.add_mul, Nat.one_mul]; omega

/-- General lower bound for `CartPow G k` from a single pair at distance `D` via dyadic potential! -/
theorem cartPow_lower_of_potential {V : Type} [DecidableEq V] (G : Graph V) (D : Nat)
    (phi : V → Nat) (src tgt : V)
    (hbound : ∀ v, phi v ≤ D)
    (hlip : ∀ {u v : V}, G.adj u v → phi u ≤ phi v + 1)
    (htgt : phi tgt = 0) (hsrc : phi src = D) (k : Nat) :
    ∃ B : Board (PowVert V k),
      mass (CartPow G k) B = (2 ^ D) ^ k - 1 ∧
      ¬ Delivers (CartPow G k) B (constPow tgt k) 1 := by
  let B : Board (PowVert V k) := single (constPow src k) ((2 ^ D) ^ k - 1)
  have hpow : 2 ^ (k * D) = (2 ^ D) ^ k := by rw [Nat.mul_comm, Nat.pow_mul]
  refine ⟨B, mass_single (CartPow G k) _ _, ?_⟩
  rintro ⟨E, hr, hEt⟩
  have hpot := dyadic_potential_reach (CartPow G k) (k * D) (sumPotPow phi k)
    (sumPotPow_le phi D hbound k) (fun hadj => sumPotPow_lip phi hlip k hadj) hr
  have hlhs : 2 ^ (k * D) ≤ total (CartPow G k).verts (fun w => E w * 2 ^ (k * D - sumPotPow phi k w)) := by
    have hmem := le_total_of_mem (f := fun w => E w * 2 ^ (k * D - sumPotPow phi k w))
      ((CartPow G k).complete (constPow tgt k))
    have h0 : sumPotPow phi k (constPow tgt k) = 0 := by rw [sumPotPow_const, htgt, Nat.mul_zero]
    rw [h0, Nat.sub_zero] at hmem
    have h1 : 1 * 2 ^ (k * D) ≤ E (constPow tgt k) * 2 ^ (k * D) := Nat.mul_le_mul_right _ hEt
    rw [Nat.one_mul] at h1; exact Nat.le_trans h1 hmem
  have hrhs : total (CartPow G k).verts (fun w => B w * 2 ^ (k * D - sumPotPow phi k w)) = (2 ^ D) ^ k - 1 := by
    have hc : total (CartPow G k).verts (fun w => B w * 2 ^ (k * D - sumPotPow phi k w)) =
        total (CartPow G k).verts (fun w => if w = constPow src k then (2 ^ D) ^ k - 1 else 0) :=
      total_congr (fun w _ => by
        dsimp only [B]; unfold single
        by_cases hw : w = constPow src k
        · subst hw; rw [sumPotPow_const, hsrc, Nat.sub_self]; simp
        · simp [hw])
    rw [hc, total_ite_eq (CartPow G k).nodup ((CartPow G k).complete (constPow src k))]
  have hpos : 1 ≤ (2 ^ D) ^ k := Nat.one_le_pow k (2 ^ D) (Nat.one_le_pow D 2 (by decide))
  omega

/-! ## 2. Partial-Fibre Push Primitive & Exact Odd/Pair/CeilHalf Identities -/

/-- Exact floor-halving board `halfFloor B v = B v / 2`. -/
def halfBoard {V : Type} (B : Board V) : Board V := fun v => B v / 2

theorem mass_halfBoard {V : Type} (G : Graph V) (B : Board V) :
    mass G (halfBoard B) = pairSum G B := rfl

theorem oddCount_sub_two_mul {V : Type} (G : Graph V) (B A : Board V)
    (hle : ∀ v, 2 * A v ≤ B v) :
    oddCount G (fun v => B v - 2 * A v) = oddCount G B := by
  unfold oddCount
  congr 1
  have haux : ∀ l : List V,
      l.filter (fun v => decide ((B v - 2 * A v) % 2 = 1)) =
      l.filter (fun v => decide (B v % 2 = 1)) := by
    intro l; induction l with
    | nil => rfl
    | cons x rest ih =>
      have hpar : (B x - 2 * A x) % 2 = B x % 2 := by have := hle x; omega
      simp [List.filter_cons, hpar, ih]
  exact haux G.verts

theorem mass_sub_two_mul {V : Type} (G : Graph V) (B A : Board V)
    (hle : ∀ v, 2 * A v ≤ B v) :
    mass G (fun v => B v - 2 * A v) + 2 * mass G A = mass G B := by
  unfold mass
  have h1 : total G.verts (fun v => (B v - 2 * A v) + 2 * A v) = total G.verts B :=
    total_congr (fun v _ => by have := hle v; omega)
  rw [total_add, total_scale_left] at h1; exact h1

theorem ceilHalfMass_sub_two_mul {V : Type} (G : Graph V) (B A : Board V)
    (hle : ∀ v, 2 * A v ≤ B v) :
    ceilHalfMass G (fun v => B v - 2 * A v) + mass G A = ceilHalfMass G B := by
  have h1 := mass_add_odd_eq_two_ceilHalf G (fun v => B v - 2 * A v)
  have h2 := mass_add_odd_eq_two_ceilHalf G B
  have h3 := mass_sub_two_mul G B A hle
  have h4 := oddCount_sub_two_mul G B A hle
  omega

/-- Push an arbitrary sub-board `A` (with `2 * A w ≤ C (u, w)` for all `w`) across an edge `G.adj u v`
    in `Cart G H` (i.e., `A w` vertical steps `(u, w) → (v, w)` for each `w ∈ H.verts`). -/
theorem reach_push_fibre_sub {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : Graph V) (H : Graph W) {u v : V} (hadj : G.adj u v)
    (C : Board (V × W)) (A : Board W) (hle : ∀ w, 2 * A w ≤ C (u, w)) :
    ∃ C' : Board (V × W),
      Reach (Cart G H) C C' ∧
      (∀ w, C' (u, w) = C (u, w) - 2 * A w) ∧
      (∀ w, C' (v, w) = C (v, w) + A w) ∧
      (∀ x w, x ≠ u → x ≠ v → C' (x, w) = C (x, w)) := by
  have huv : u ≠ v := fun h => G.irrefl v (h ▸ hadj)
  have haux : ∀ l : List W, l.Nodup →
      ∃ C' : Board (V × W),
        Reach (Cart G H) C C' ∧
        (∀ w, C' (u, w) = if w ∈ l then C (u, w) - 2 * A w else C (u, w)) ∧
        (∀ w, C' (v, w) = if w ∈ l then C (v, w) + A w else C (v, w)) ∧
        (∀ x w, x ≠ u → x ≠ v → C' (x, w) = C (x, w)) := by
    intro l hnd; induction l with
    | nil =>
      refine ⟨C, .refl C, fun _ => by simp, fun _ => by simp, fun _ _ _ _ => rfl⟩
    | cons w₀ rest ih =>
      rw [List.nodup_cons] at hnd
      rcases ih hnd.2 with ⟨C1, hr1, hu1, hv1, ho1⟩
      have hadj_w : (Cart G H).adj (u, w₀) (v, w₀) := Or.inr ⟨rfl, hadj⟩
      have hC1_u : C1 (u, w₀) = C (u, w₀) := by rw [hu1 w₀]; simp only [hnd.1, ↓reduceIte]
      have hC1_v : C1 (v, w₀) = C (v, w₀) := by rw [hv1 w₀]; simp only [hnd.1, ↓reduceIte]
      have hge : 2 * A w₀ ≤ C1 (u, w₀) := hC1_u ▸ hle w₀
      -- Execute `A w₀` steps `(u, w₀) → (v, w₀)` cleanly via `reach_edge_push` + `reach_add_left`!
      let rem : Board (V × W) := fun p => if p = (u, w₀) then C1 (u, w₀) - 2 * A w₀ else C1 p
      have hsplit : C1 = addBoard rem (single (u, w₀) (2 * A w₀)) := funext (fun p => by
        unfold addBoard single rem
        by_cases hp : p = (u, w₀)
        · subst hp; simp only [↓reduceIte]; omega
        · simp only [hp, ↓reduceIte, Nat.add_zero])
      have hstep := reach_add_left (Cart G H) rem (reach_edge_push (Cart G H) hadj_w (A w₀))
      rw [← hsplit] at hstep
      refine ⟨addBoard rem (single (v, w₀) (A w₀)), reach_trans hr1 hstep, ?_, ?_, ?_⟩
      · intro w; unfold addBoard rem single
        by_cases hw : w = w₀
        · subst hw
          have hne : (u, w) ≠ (v, w) := fun h => huv (congrArg Prod.fst h)
          simp only [List.mem_cons, true_or, ↓reduceIte, hne, Nat.add_zero, hC1_u]
        · have hne1 : (u, w) ≠ (u, w₀) := fun h => hw (congrArg Prod.snd h)
          have hne2 : (u, w) ≠ (v, w₀) := fun h => huv (congrArg Prod.fst h)
          simp only [List.mem_cons, hw, false_or, hne1, hne2, ↓reduceIte, Nat.add_zero, hu1 w]
      · intro w; unfold addBoard rem single
        by_cases hw : w = w₀
        · subst hw
          have hne : (v, w) ≠ (u, w) := fun h => huv (congrArg Prod.fst h).symm
          simp only [List.mem_cons, true_or, ↓reduceIte, hne, hC1_v]
        · have hne1 : (v, w) ≠ (u, w₀) := fun h => huv (congrArg Prod.fst h).symm
          have hne2 : (v, w) ≠ (v, w₀) := fun h => hw (congrArg Prod.snd h)
          simp only [List.mem_cons, hw, false_or, hne1, hne2, ↓reduceIte, Nat.add_zero, hv1 w]
      · intro x w hxu hxv; unfold addBoard rem single
        have hne1 : (x, w) ≠ (u, w₀) := fun h => hxu (congrArg Prod.fst h)
        have hne2 : (x, w) ≠ (v, w₀) := fun h => hxv (congrArg Prod.fst h)
        simp only [hne1, hne2, ↓reduceIte, Nat.add_zero]; exact ho1 x w hxu hxv
  rcases haux H.verts H.nodup with ⟨C', hr, hu, hv, ho⟩
  refine ⟨C', hr, fun w => ?_, fun w => ?_, ho⟩
  · rw [hu w]; simp only [H.complete w, ↓reduceIte]
  · rw [hv w]; simp only [H.complete w, ↓reduceIte]

/-- Lifting a `Delivers` from a single fibre `i` in `Cart G H` to `Cart G H` (general `k`). -/
theorem delivers_lift_fibre_right {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : Graph V) (H : Graph W) (u : V) (b : W) (k : Nat) (C : Board (V × W))
    (hd : Delivers H (fun w => C (u, w)) b k) :
    Delivers (Cart G H) C (u, b) k := by
  rcases hd with ⟨E, hr, hEb⟩
  -- Lift `Reach H` into fibre `u` of `Cart G H`
  have hlift : ∀ {A B : Board W}, Reach H A B →
      ∀ (X : Board (V × W)), (∀ w, X (u, w) = A w) →
      ∃ Y : Board (V × W), Reach (Cart G H) X Y ∧ (∀ w, Y (u, w) = B w) ∧
        (∀ x w, x ≠ u → Y (x, w) = X (x, w)) := by
    intro A B hr'; induction hr' with
    | refl => intro X hX; exact ⟨X, .refl X, hX, fun _ _ _ => rfl⟩
    | tail _ hs ih =>
      intro X hX
      rcases ih X hX with ⟨Y1, hrY1, hY1u, hY1o⟩
      rcases hs with ⟨w1, w2, hadj, hw2, hw1_eq, hw2_eq, hoth⟩
      have hne : w1 ≠ w2 := fun h => H.irrefl w2 (h ▸ hadj)
      let Y2 : Board (V × W) := fun p =>
        if p = (u, w1) then Y1 (u, w1) - 2 else if p = (u, w2) then Y1 (u, w2) + 1 else Y1 p
      have hst : Step (Cart G H) Y1 Y2 := by
        refine ⟨(u, w1), (u, w2), Or.inl ⟨rfl, hadj⟩, by rw [hY1u]; exact hw2, ?_, ?_, ?_⟩
        · dsimp only [Y2]; simp only [↓reduceIte]; rw [hY1u]; omega
        · dsimp only [Y2]; simp only [show (u, w2) ≠ (u, w1) from fun h => hne (congrArg Prod.snd h).symm, ↓reduceIte]
        · intro p hp1 hp2; dsimp only [Y2]; simp only [hp1, hp2, ↓reduceIte]
      refine ⟨Y2, .tail hrY1 hst, fun w => ?_, fun x w hxu => ?_⟩
      · dsimp only [Y2]
        by_cases h1 : w = w1
        · subst h1; simp only [↓reduceIte]; rw [hY1u]; omega
        · by_cases h2 : w = w2
          · subst h2
            simp only [show (u, w) ≠ (u, w1) from fun h => h1 (congrArg Prod.snd h), ↓reduceIte]
            rw [hY1u, hw2_eq]
          · simp only [show (u, w) ≠ (u, w1) from fun h => h1 (congrArg Prod.snd h),
                       show (u, w) ≠ (u, w2) from fun h => h2 (congrArg Prod.snd h), ↓reduceIte]
            rw [hY1u, hoth w h1 h2]
      · dsimp only [Y2]
        simp only [show (x, w) ≠ (u, w1) from fun h => hxu (congrArg Prod.fst h),
                   show (x, w) ≠ (u, w2) from fun h => hxu (congrArg Prod.fst h), ↓reduceIte]
        exact hY1o x w hxu
  rcases hlift hr C (fun _ => rfl) with ⟨Y, hrY, hYu, _⟩
  exact ⟨Y, hrY, by rw [hYu]; exact hEb⟩

/-- Symmetric `Cart` isomorphism `Cart G H ≅ Cart H G`. -/
def cartSwapIso {V W : Type} (G : Graph V) (H : Graph W) : GraphIso (Cart G H) (Cart H G) where
  toFun := fun p => (p.2, p.1)
  invFun := fun q => (q.2, q.1)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_adj := fun h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
  inv_adj := fun h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩

theorem hasRootedUpper_cart_symm {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : Graph V) (H : Graph W) (a : V) (b : W) (k P : Nat)
    (h : HasRootedUpper (Cart G H) (a, b) k P) :
    HasRootedUpper (Cart H G) (b, a) k P := by
  intro C hCm
  let e := cartSwapIso G H
  have hm : mass (Cart G H) (e.symm.mapBoard C) = mass (Cart H G) C := e.symm.mapBoard_mass C
  have hd := h (e.symm.mapBoard C) (by omega)
  have hd2 := e.map_delivers hd
  have heq : e.mapBoard (e.symm.mapBoard C) = C := funext (fun _ => rfl)
  rw [heq] at hd2; exact hd2

theorem hasRootedOddTPP_cart_symm {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : Graph V) (H : Graph W) (a : V) (b : W) (P : Nat)
    (h : HasRootedOddTPP (Cart G H) (a, b) P 2) :
    HasRootedOddTPP (Cart H G) (b, a) P 2 := by
  intro C hC
  let e := cartSwapIso G H
  have hodd : oddCount (Cart G H) (e.symm.mapBoard C) = oddCount (Cart H G) C := by
    have h1 := e.symm.mapBoard_mass (fun p => if C p % 2 = 1 then 1 else 0)
    unfold mass at h1; unfold oddCount
    rw [filter_len_eq_total_prop, filter_len_eq_total_prop]
    exact h1
  have hm : mass (Cart G H) (e.symm.mapBoard C) = mass (Cart H G) C := e.symm.mapBoard_mass C
  have hd := h (e.symm.mapBoard C) (by omega)
  have hd2 := e.map_delivers hd
  have heq : e.mapBoard (e.symm.mapBoard C) = C := funext (fun _ => rfl)
  rw [heq] at hd2; exact hd2

/-- `Cart` associativity isomorphism `Cart (Cart A B) C ≅ Cart A (Cart B C)`. -/
def cartAssocIso {U V W : Type} (A : Graph U) (B : Graph V) (C : Graph W) :
    GraphIso (Cart (Cart A B) C) (Cart A (Cart B C)) where
  toFun := fun p => (p.1.1, (p.1.2, p.2))
  invFun := fun q => ((q.1, q.2.1), q.2.2)
  left_inv := fun ((_, _), _) => rfl
  right_inv := fun (_, (_, _)) => rfl
  map_adj := fun {p q} h => by
    rcases p with ⟨⟨u1, v1⟩, w1⟩; rcases q with ⟨⟨u2, v2⟩, w2⟩
    rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · cases h1; exact Or.inl ⟨rfl, Or.inl ⟨rfl, h2⟩⟩
    · rcases h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · dsimp only at h2 h3 h4; subst h2; subst h3; exact Or.inl ⟨rfl, Or.inr ⟨rfl, h4⟩⟩
      · dsimp only at h2 h3 h4; subst h2; subst h3; exact Or.inr ⟨rfl, h4⟩
  inv_adj := fun {p q} h => by
    rcases p with ⟨u1, ⟨v1, w1⟩⟩; rcases q with ⟨u2, ⟨v2, w2⟩⟩
    rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · dsimp only at h1 h3 h4; subst h1; subst h3; exact Or.inl ⟨rfl, h4⟩
      · dsimp only at h1 h3 h4; subst h1; subst h3; exact Or.inr ⟨rfl, Or.inl ⟨rfl, h4⟩⟩
    · cases h2; exact Or.inr ⟨rfl, Or.inr ⟨rfl, h1⟩⟩

/-- `K2Graph` flip isomorphism swapping `0` and `1`. -/
def k2FlipIso : GraphIso K2Graph K2Graph where
  toFun := fun i => if i = 0 then 1 else 0
  invFun := fun i => if i = 0 then 1 else 0
  left_inv := fun i => by revert i; decide
  right_inv := fun i => by revert i; decide
  map_adj := fun {u v} h => by
    change u ≠ v at h
    change (if u = 0 then (1 : Fin 2) else 0) ≠ (if v = 0 then (1 : Fin 2) else 0)
    revert u v h; decide
  inv_adj := fun {u v} h => by
    change u ≠ v at h
    change (if u = 0 then (1 : Fin 2) else 0) ≠ (if v = 0 then (1 : Fin 2) else 0)
    revert u v h; decide

/-- Helper: combine two independent deliveries `Delivers H B1 b k1` and `Delivers H B2 b k2`
    in disjoint fibres `u1 ≠ u2` (or from `u` to `v` across `G.adj u v`)! -/
theorem delivers_push_across_edge {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : Graph V) (H : Graph W) {u v : V} (hadj : G.adj u v) (b : W) (C : Board (V × W))
    (k : Nat) (hdel : Delivers H (fun w => C (u, w)) b (2 * k)) :
    ∃ C' : Board (V × W),
      Reach (Cart G H) C C' ∧
      C' (v, b) = C (v, b) + k ∧
      (∀ x w, x ≠ u → (x, w) ≠ (v, b) → C' (x, w) = C (x, w)) := by
  have huv : u ≠ v := fun h => G.irrefl v (h ▸ hadj)
  rcases hdel with ⟨E, hrE, hEb⟩
  -- Lift `hrE` into fibre `u` without touching any other fibre
  have hlift : ∀ {A B : Board W}, Reach H A B →
      ∀ (X : Board (V × W)), (∀ w, X (u, w) = A w) →
      ∃ Y : Board (V × W), Reach (Cart G H) X Y ∧ (∀ w, Y (u, w) = B w) ∧
        (∀ x w, x ≠ u → Y (x, w) = X (x, w)) := by
    intro A B hr'; induction hr' with
    | refl => intro X hX; exact ⟨X, .refl X, hX, fun _ _ _ => rfl⟩
    | tail _ hs ih =>
      intro X hX
      rcases ih X hX with ⟨Y1, hrY1, hY1u, hY1o⟩
      rcases hs with ⟨w1, w2, hadjH, hw2, hw1_eq, hw2_eq, hoth⟩
      have hne : w1 ≠ w2 := fun h => H.irrefl w2 (h ▸ hadjH)
      let Y2 : Board (V × W) := fun p =>
        if p = (u, w1) then Y1 (u, w1) - 2 else if p = (u, w2) then Y1 (u, w2) + 1 else Y1 p
      have hst : Step (Cart G H) Y1 Y2 := by
        refine ⟨(u, w1), (u, w2), Or.inl ⟨rfl, hadjH⟩, by rw [hY1u]; exact hw2, ?_, ?_, ?_⟩
        · dsimp only [Y2]; simp only [↓reduceIte]; rw [hY1u]; omega
        · dsimp only [Y2]; simp only [show (u, w2) ≠ (u, w1) from fun h => hne (congrArg Prod.snd h).symm, ↓reduceIte]
        · intro p hp1 hp2; dsimp only [Y2]; simp only [hp1, hp2, ↓reduceIte]
      refine ⟨Y2, .tail hrY1 hst, fun w => ?_, fun x w hxu => ?_⟩
      · dsimp only [Y2]
        by_cases h1 : w = w1
        · subst h1; simp only [↓reduceIte]; rw [hY1u]; omega
        · by_cases h2 : w = w2
          · subst h2
            simp only [show (u, w) ≠ (u, w1) from fun h => h1 (congrArg Prod.snd h), ↓reduceIte]
            rw [hY1u, hw2_eq]
          · simp only [show (u, w) ≠ (u, w1) from fun h => h1 (congrArg Prod.snd h),
                       show (u, w) ≠ (u, w2) from fun h => h2 (congrArg Prod.snd h), ↓reduceIte]
            rw [hY1u, hoth w h1 h2]
      · dsimp only [Y2]
        simp only [show (x, w) ≠ (u, w1) from fun h => hxu (congrArg Prod.fst h),
                   show (x, w) ≠ (u, w2) from fun h => hxu (congrArg Prod.fst h), ↓reduceIte]
        exact hY1o x w hxu
  rcases hlift hrE C (fun _ => rfl) with ⟨Y1, hrY1, hY1u, hY1o⟩
  have hge : 2 * k ≤ Y1 (u, b) := by rw [hY1u]; exact hEb
  let rem : Board (V × W) := fun p => if p = (u, b) then Y1 (u, b) - 2 * k else Y1 p
  have hsplit : Y1 = addBoard rem (single (u, b) (2 * k)) := funext (fun p => by
    unfold addBoard rem single
    by_cases hp : p = (u, b)
    · subst hp; simp only [↓reduceIte]; omega
    · simp only [hp, ↓reduceIte, Nat.add_zero])
  have hpush := reach_add_left (Cart G H) rem (reach_edge_push (Cart G H) (Or.inr ⟨rfl, hadj⟩ : (Cart G H).adj (u, b) (v, b)) k)
  rw [← hsplit] at hpush
  refine ⟨addBoard rem (single (v, b) k), reach_trans hrY1 hpush, ?_, ?_⟩
  · unfold addBoard rem single
    have hne : (v, b) ≠ (u, b) := fun h => huv (congrArg Prod.fst h).symm
    simp only [hne, ↓reduceIte]; rw [hY1o v b (Ne.symm huv)]
  · intro x w hxu hnevb; unfold addBoard rem single
    have hneub : (x, w) ≠ (u, b) := fun h => hxu (congrArg Prod.fst h)
    simp only [hneub, hnevb, ↓reduceIte, Nat.add_zero]; exact hY1o x w hxu

/-- `oddCount G B ≤ G.order` for every board `B`. -/
theorem oddCount_le_order {V : Type} (G : Graph V) (B : Board V) : oddCount G B ≤ G.order := by
  unfold oddCount Graph.order; exact List.length_filter_le _ _

/-- `G.order ≤ p` whenever `Connected G` and `HasRootedUpper G a 1 p`. -/
theorem order_le_of_rootedUpper {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (a : V) (p : Nat) (hup : HasRootedUpper G a 1 p) : G.order ≤ p := by
  have h1 := piRooted_ge_order G hconn a
  have h2 := piRooted_le_of_upper G hconn a 1 hup
  omega

/-- `ceilHalfMass G B ≤ mass G B` always. -/
theorem ceilHalfMass_le_mass {V : Type} (G : Graph V) (B : Board V) :
    ceilHalfMass G B ≤ mass G B := by
  have h1 := mass_eq_two_pairSum_add_odd G B
  have h2 := ceilHalfMass_eq_pairSum_add_odd G B
  omega

/-- `ceilHalfMass` of `Cart G K2Graph` splits as the sum over fibres `0` and `1`. -/
theorem ceilHalfMass_cart_K2 {V : Type} (G : Graph V) (C : Board (V × Fin 2)) :
    ceilHalfMass (Cart G K2Graph) C =
      ceilHalfMass G (fibre C 0) + ceilHalfMass G (fibre C 1) := by
  have hm := mass_cart_K2 G C
  have hodd : oddCount (Cart G K2Graph) C =
      oddCount G (fibre C 0) + oddCount G (fibre C 1) := by
    have h := mass_cart_K2 G (fun p => if C p % 2 = 1 then 1 else 0)
    unfold mass at h; unfold oddCount
    rw [filter_len_eq_total_prop, filter_len_eq_total_prop, filter_len_eq_total_prop]
    exact h
  have a0 := mass_add_odd_eq_two_ceilHalf (Cart G K2Graph) C
  have a1 := mass_add_odd_eq_two_ceilHalf G (fibre C 0)
  have a2 := mass_add_odd_eq_two_ceilHalf G (fibre C 1)
  omega

/-- Convenience bridge: `HasRootedOddTPP G a p 2` implies `p + 1 ≤ ceilHalfMass G B → Delivers G B a 2`. -/
theorem oddTPP2_of_ceilHalf {V : Type} {G : Graph V} {a : V} {p : Nat}
    (hodd : HasRootedOddTPP G a p 2) {B : Board V} (h : p + 1 ≤ ceilHalfMass G B) :
    Delivers G B a 2 :=
  hodd B ((odd2PP_threshold_iff G p B).mpr h)

/-! ## 3. Odd-2PP Closure under `□ K_2` & `□ Q_d` and Chung's Hypercube Theorem -/

/-- **Odd-2PP Closure under `□ K_2` (`thm_odd2pp_K2_closure`):**
    If `(G, a)` is connected with `HasRootedUpper G a 1 p` and `HasRootedOddTPP G a p 2`, then
    for BOTH roots `i ∈ {0, 1}` of `K2Graph`, `(Cart G K2Graph, (a, i))` satisfies BOTH
    `HasRootedUpper ... 1 (2 * p)` AND `HasRootedOddTPP ... (2 * p) 2`! -/
theorem thm_odd2pp_K2_closure {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (a : V) (p : Nat) (hup : HasRootedUpper G a 1 p) (hodd : HasRootedOddTPP G a p 2) :
    HasRootedUpper (Cart G K2Graph) (a, 0) 1 (2 * p) ∧
    HasRootedOddTPP (Cart G K2Graph) (a, 0) (2 * p) 2 ∧
    HasRootedUpper (Cart G K2Graph) (a, 1) 1 (2 * p) ∧
    HasRootedOddTPP (Cart G K2Graph) (a, 1) (2 * p) 2 := by
  have hord : G.order ≤ p := order_le_of_rootedUpper G hconn a p hup
  have hpi : piRooted G hconn a 1 ≤ p := piRooted_le_of_upper G hconn a 1 hup
  -- Part 1: `HasRootedUpper (Cart G K2Graph) (a, 0) 1 (2 * p)` via `PaperD`'s `thm_pzl_hierarchy`!
  have hh := thm_pzl_hierarchy G hconn a p hpi
  have hup0 : HasRootedUpper (Cart G K2Graph) (a, 0) 1 (2 * p) :=
    hh.2.2.2 (hh.2.2.1 (hh.2.1 1 (hh.1 hodd)))
  -- Part 2: `HasRootedOddTPP (Cart G K2Graph) (a, 0) (2 * p) 2` via the unified partial-push proof!
  have hodd0 : HasRootedOddTPP (Cart G K2Graph) (a, 0) (2 * p) 2 := by
    intro C hC_raw
    have hC : 2 * p + 1 ≤ ceilHalfMass (Cart G K2Graph) C := (odd2PP_threshold_iff (Cart G K2Graph) (2 * p) C).mp hC_raw
    rw [ceilHalfMass_cart_K2] at hC
    by_cases h0 : p + 1 ≤ ceilHalfMass G (fibre C 0)
    · rcases oddTPP2_of_ceilHalf hodd h0 with ⟨E0, hr0, hE0⟩
      rcases reach_lift_fibre G K2Graph 0 hr0 C rfl with ⟨C1, hr1, hC1, _⟩
      exact ⟨C1, hr1, by have := congrFun hC1 a; dsimp only [fibre] at this; omega⟩
    · let e := cartSwapIso K2Graph G
      let D : Board (Fin 2 × V) := e.symm.mapBoard C
      have hD1 : (fun w => D (1, w)) = fibre C 1 := funext (fun _ => rfl)
      suffices hdelD : Delivers (Cart K2Graph G) D (0, a) 2 by
        have h1 := e.map_delivers hdelD
        have heq : e.mapBoard D = C := funext (fun _ => rfl)
        rw [heq] at h1; exact h1
      have hadj10 : K2Graph.adj 1 0 := show (1 : Fin 2) ≠ 0 by decide
      by_cases hm0 : p ≤ mass G (fibre C 0)
      · have hd1 : Delivers G (fun w => D (1, w)) a 2 := by rw [hD1]; exact oddTPP2_of_ceilHalf hodd (by omega)
        rcases delivers_push_across_edge K2Graph G hadj10 a D 1 hd1 with ⟨D1, hr1, hD10a, hD1o⟩
        have h0_del : Delivers G (fibre C 0) a 1 := hup (fibre C 0) hm0
        rcases h0_del with ⟨E0, hrE0, hE0a⟩
        have hD1_split : leBoard (addBoard (fun p => if p.1 = 0 then fibre C 0 p.2 else 0) (single (0, a) 1)) D1 := fun p => by
          unfold addBoard single; rcases p with ⟨i, w⟩
          by_cases hi : i = 0
          · subst i; simp only [↓reduceIte]
            by_cases hw : w = a
            · subst w; simp only [↓reduceIte]; rw [hD10a]; exact Nat.le_refl _
            · have hne : ((0 : Fin 2), w) ≠ (0, a) := fun h => hw (congrArg Prod.snd h)
              simp only [hne, ↓reduceIte, Nat.add_zero]
              rw [hD1o 0 w (by decide) hne]; exact Nat.le_refl _
          · have hne : (i, w) ≠ (0, a) := fun h => hi (congrArg Prod.fst h)
            simp only [hi, hne, ↓reduceIte, Nat.zero_add]; exact Nat.zero_le _
        have hlift0 := delivers_lift_fibre_right K2Graph G 0 a 1 (fun p => if p.1 = 0 then fibre C 0 p.2 else 0)
          (by change Delivers G (fun w => if (0 : Fin 2) = 0 then fibre C 0 w else 0) a 1
              have hfeq : (fun w => if (0 : Fin 2) = 0 then fibre C 0 w else 0) = fibre C 0 := funext (fun _ => rfl)
              rw [hfeq]; exact ⟨E0, hrE0, hE0a⟩)
        rcases hlift0 with ⟨E0', hrE0', hE0'a⟩
        have hcomb := reach_add_right (Cart K2Graph G) (single (0, a) 1) hrE0'
        rcases reach_mono (Cart K2Graph G) hD1_split hcomb with ⟨Ef, hrEf, hEf⟩
        exact ⟨Ef, reach_trans hr1 hrEf, by have := hEf (0, a); unfold addBoard single at this; simp at this; omega⟩
      · let t := p - mass G (fibre C 0)
        have hce0_le : ceilHalfMass G (fibre C 0) ≤ mass G (fibre C 0) := ceilHalfMass_le_mass G (fibre C 0)
        have hodd1_le : oddCount G (fibre C 1) ≤ p := Nat.le_trans (oddCount_le_order G (fibre C 1)) hord
        have hps1 : pairSum G (fibre C 1) + oddCount G (fibre C 1) = ceilHalfMass G (fibre C 1) :=
          (ceilHalfMass_eq_pairSum_add_odd G (fibre C 1)).symm
        have ht_le : t ≤ mass G (halfBoard (fibre C 1)) := by
          rw [mass_halfBoard]; dsimp only [t]; omega
        rcases trim_board G (halfBoard (fibre C 1)) t ht_le with ⟨A, hAle, hAm⟩
        have h2Ale : ∀ w, 2 * A w ≤ D (1, w) := fun w => by
          have := hAle w; unfold halfBoard at this; rw [show D (1, w) = fibre C 1 w from rfl]; omega
        rcases reach_push_fibre_sub K2Graph G hadj10 D A h2Ale with ⟨D1, hr1, hD1_1, hD1_0, _⟩
        have hce1' : p + 1 ≤ ceilHalfMass G (fun w => D1 (1, w)) := by
          have heq : (fun w => D1 (1, w)) = (fun w => fibre C 1 w - 2 * A w) := funext hD1_1
          rw [heq]
          have hsub := ceilHalfMass_sub_two_mul G (fibre C 1) A (fun w => h2Ale w)
          dsimp only [t] at hAm; omega
        have hd1' : Delivers G (fun w => D1 (1, w)) a 2 := oddTPP2_of_ceilHalf hodd hce1'
        rcases delivers_push_across_edge K2Graph G hadj10 a D1 1 hd1' with ⟨D2, hr2, hD2_0a, hD2_o⟩
        let B0 : Board V := fun w => fibre C 0 w + A w
        have hB0_mass : mass G B0 = p := by
          have := mass_add G (fibre C 0) A; unfold addBoard at this; dsimp only [B0, t] at hAm ⊢; omega
        have hB0_del : Delivers G B0 a 1 := hup B0 (by omega)
        have hD2_split : leBoard (addBoard (fun p => if p.1 = 0 then B0 p.2 else 0) (single (0, a) 1)) D2 := fun p => by
          unfold addBoard single; rcases p with ⟨i, w⟩
          by_cases hi : i = 0
          · subst i; simp only [↓reduceIte]
            by_cases hw : w = a
            · subst w; simp only [↓reduceIte]; rw [hD2_0a, hD1_0 a]; exact Nat.le_refl _
            · have hne : ((0 : Fin 2), w) ≠ (0, a) := fun h => hw (congrArg Prod.snd h)
              simp only [hne, ↓reduceIte, Nat.add_zero]
              rw [hD2_o 0 w (by decide) hne, hD1_0 w]; exact Nat.le_refl _
          · have hne : (i, w) ≠ (0, a) := fun h => hi (congrArg Prod.fst h)
            simp only [hi, hne, ↓reduceIte, Nat.zero_add]; exact Nat.zero_le _
        rcases delivers_lift_fibre_right K2Graph G 0 a 1 (fun p => if p.1 = 0 then B0 p.2 else 0)
          (by change Delivers G (fun w => if (0 : Fin 2) = 0 then B0 w else 0) a 1
              have hfeq : (fun w => if (0 : Fin 2) = 0 then B0 w else 0) = B0 := funext (fun _ => rfl)
              rw [hfeq]; exact hB0_del) with ⟨E0', hrE0', hE0'a⟩
        have hcomb := reach_add_right (Cart K2Graph G) (single (0, a) 1) hrE0'
        rcases reach_mono (Cart K2Graph G) hD2_split hcomb with ⟨Ef, hrEf, hEf⟩
        exact ⟨Ef, reach_trans (reach_trans hr1 hr2) hrEf,
          by have := hEf (0, a); unfold addBoard single at this; simp at this; omega⟩
  -- Part 3 & 4: Root `(a, 1)` by swapping `0 ↔ 1` via `k2FlipIso`!
  let flip : GraphIso (Cart G K2Graph) (Cart G K2Graph) := {
    toFun := fun (v, i) => (v, k2FlipIso.toFun i)
    invFun := fun (v, i) => (v, k2FlipIso.invFun i)
    left_inv := fun (v, i) => by simp [k2FlipIso.left_inv]
    right_inv := fun (v, i) => by simp [k2FlipIso.right_inv]
    map_adj := fun h => by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, k2FlipIso.map_adj h2⟩
      · exact Or.inr ⟨congrArg k2FlipIso.toFun h1, h2⟩
    inv_adj := fun h => by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, k2FlipIso.inv_adj h2⟩
      · exact Or.inr ⟨congrArg k2FlipIso.invFun h1, h2⟩
  }
  have hup1 : HasRootedUpper (Cart G K2Graph) (a, 1) 1 (2 * p) := by
    intro C hCm
    have hm := flip.symm.mapBoard_mass C
    have hd := flip.map_delivers (hup0 (flip.symm.mapBoard C) (by omega))
    have heq : flip.mapBoard (flip.symm.mapBoard C) = C := funext (fun (v, i) => by
      unfold GraphIso.mapBoard GraphIso.symm; dsimp only [flip]; rw [k2FlipIso.right_inv])
    have hr : flip.toFun (a, 0) = (a, 1) := rfl
    rw [heq, hr] at hd; exact hd
  have hodd1 : HasRootedOddTPP (Cart G K2Graph) (a, 1) (2 * p) 2 := by
    intro C hC
    have hm := flip.symm.mapBoard_mass C
    have hodd_eq : oddCount (Cart G K2Graph) (flip.symm.mapBoard C) = oddCount (Cart G K2Graph) C := by
      have h1 := flip.symm.mapBoard_mass (fun p => if C p % 2 = 1 then 1 else 0)
      unfold mass at h1; unfold oddCount
      rw [filter_len_eq_total_prop, filter_len_eq_total_prop]
      exact h1
    have hd := flip.map_delivers (hodd0 (flip.symm.mapBoard C) (by omega))
    have heq : flip.mapBoard (flip.symm.mapBoard C) = C := funext (fun (v, i) => by
      unfold GraphIso.mapBoard GraphIso.symm; dsimp only [flip]; rw [k2FlipIso.right_inv])
    have hr : flip.toFun (a, 0) = (a, 1) := rfl
    rw [heq, hr] at hd; exact hd
  exact ⟨hup0, hodd0, hup1, hodd1⟩

/-- The `d`-dimensional hypercube `Q_d = K_2^{□d}`. -/
abbrev HypercubeGraph (d : Nat) : Graph (PowVert (Fin 2) d) := CartPow K2Graph d

theorem HypercubeGraph_connected (d : Nat) : Connected (HypercubeGraph d) :=
  CartPow_connected (CompleteGraph_connected 2) d

/-- **Hypercube All-Root Odd-2PP & Upper Bound (`thm_chung_hypercube_odd2pp`):**
    For every dimension `d` and every root `r` of `Q_d`, `π(Q_d, r) ≤ 2^d` AND `(Q_d, r)` has
    rooted odd-2PP at `2^d`! -/
theorem thm_chung_hypercube_odd2pp :
    ∀ (d : Nat) (r : PowVert (Fin 2) d),
      HasRootedUpper (HypercubeGraph d) r 1 (2 ^ d) ∧
      HasRootedOddTPP (HypercubeGraph d) r (2 ^ d) 2
  | 0, () => by
    refine ⟨fun B hBm => ⟨B, .refl B, ?_⟩, fun B hB => ⟨B, .refl B, ?_⟩⟩
    · change 1 ≤ total [()] B at hBm; simp [total] at hBm; exact hBm
    · have h2 := oddCount_le_order UnitGraph B
      change 2 * 1 + 1 ≤ total [()] B + oddCount UnitGraph B at hB
      have hord : UnitGraph.order = 1 := rfl
      simp [total] at hB; omega
  | d + 1, (i, r') => by
    rcases thm_chung_hypercube_odd2pp d r' with ⟨hup, hodd⟩
    have hcl := thm_odd2pp_K2_closure (HypercubeGraph d) (HypercubeGraph_connected d) r' (2 ^ d) hup hodd
    have hpow : 2 * 2 ^ d = 2 ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hi : i = 0 ∨ i = 1 := match i with | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl
    rcases hi with rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [← hpow]; exact hasRootedUpper_cart_symm (HypercubeGraph d) K2Graph r' 0 1 (2 * 2 ^ d) hcl.1
      · rw [← hpow]; exact hasRootedOddTPP_cart_symm (HypercubeGraph d) K2Graph r' 0 (2 * 2 ^ d) hcl.2.1
    · refine ⟨?_, ?_⟩
      · rw [← hpow]; exact hasRootedUpper_cart_symm (HypercubeGraph d) K2Graph r' 1 1 (2 * 2 ^ d) hcl.2.2.1
      · rw [← hpow]; exact hasRootedOddTPP_cart_symm (HypercubeGraph d) K2Graph r' 1 (2 * 2 ^ d) hcl.2.2.2

/-- **Chung's Hypercube Theorem (`thm_chung_hypercube_exact`):**
    `π(Q_d) = 2 ^ d` for every `d : Nat`! -/
theorem thm_chung_hypercube_exact (d : Nat) :
    HasExactGlobalKPrice (HypercubeGraph d) 1 (2 ^ d) := by
  refine ⟨fun r => (thm_chung_hypercube_odd2pp d r).1, fun _ => ?_⟩
  let phi : Fin 2 → Nat := fun i => i.val
  have hlb := cartPow_lower_of_potential K2Graph 1 phi 1 0
    (fun v => by dsimp only [phi]; omega) (fun {_ _} _ => by dsimp only [phi]; omega) rfl rfl d
  rcases hlb with ⟨B, hBm, hnd⟩
  have h2 : (2 ^ 1) ^ d = 2 ^ d := by simp
  rw [h2] at hBm
  exact ⟨constPow 0 d, B, hBm, hnd⟩

/-- **Odd-2PP Closure under `□ Q_d` (`thm_odd2pp_Qd_closure`):**
    For EVERY connected rooted odd-2PP `(G, a)` at `p` and EVERY `d` and root `r` of `Q_d`,
    `(Cart G (HypercubeGraph d), (a, r))` has rooted price `≤ 2^d * p` AND rooted odd-2PP at `2^d * p`! -/
theorem thm_odd2pp_Qd_closure {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (a : V) (p : Nat) (hup : HasRootedUpper G a 1 p) (hodd : HasRootedOddTPP G a p 2) :
    ∀ (d : Nat) (r : PowVert (Fin 2) d),
      HasRootedUpper (Cart G (HypercubeGraph d)) (a, r) 1 (2 ^ d * p) ∧
      HasRootedOddTPP (Cart G (HypercubeGraph d)) (a, r) (2 ^ d * p) 2
  | 0, () => by
    let e : GraphIso G (Cart G UnitGraph) := {
      toFun := fun v => (v, ())
      invFun := fun p => p.1
      left_inv := fun _ => rfl
      right_inv := fun (_, ()) => rfl
      map_adj := fun h => Or.inr ⟨rfl, h⟩
      inv_adj := fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩; exact False.elim h; exact h
    }
    simp only [Nat.pow_zero, Nat.one_mul]
    refine ⟨fun C hCm => ?_, fun C hC => ?_⟩
    · have hm : mass G (e.symm.mapBoard C) = mass (Cart G (HypercubeGraph 0)) C := e.symm.mapBoard_mass C
      have hd := e.map_delivers (hup (e.symm.mapBoard C) (by omega))
      have heq : e.mapBoard (e.symm.mapBoard C) = C := funext (fun (_, ()) => rfl)
      rw [heq] at hd; exact hd
    · have hm : mass G (e.symm.mapBoard C) = mass (Cart G (HypercubeGraph 0)) C := e.symm.mapBoard_mass C
      have ho : oddCount G (e.symm.mapBoard C) = oddCount (Cart G (HypercubeGraph 0)) C := by
        have h1 := e.symm.mapBoard_mass (fun p => if C p % 2 = 1 then 1 else 0)
        unfold mass at h1; unfold oddCount
        rw [filter_len_eq_total_prop, filter_len_eq_total_prop]; exact h1
      have hd := e.map_delivers (hodd (e.symm.mapBoard C) (by omega))
      have heq : e.mapBoard (e.symm.mapBoard C) = C := funext (fun (_, ()) => rfl)
      rw [heq] at hd; exact hd
  | d + 1, (i, r') => by
    rcases thm_odd2pp_Qd_closure G hconn a p hup hodd d r' with ⟨hup_d, hodd_d⟩
    have hcl := thm_odd2pp_K2_closure (Cart G (HypercubeGraph d))
      (Cart_connected hconn (HypercubeGraph_connected d)) (a, r') (2 ^ d * p) hup_d hodd_d
    have hpow : 2 * (2 ^ d * p) = 2 ^ (d + 1) * p := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ d), Nat.mul_assoc]
    let e : GraphIso (Cart (Cart G (HypercubeGraph d)) K2Graph) (Cart G (Cart K2Graph (HypercubeGraph d))) := {
      toFun := fun p => (p.1.1, (p.2, p.1.2))
      invFun := fun q => ((q.1, q.2.2), q.2.1)
      left_inv := fun ((_, _), _) => rfl
      right_inv := fun (_, (_, _)) => rfl
      map_adj := fun {p q} h => by
        rcases p with ⟨⟨u1, x1⟩, j1⟩; rcases q with ⟨⟨u2, x2⟩, j2⟩
        rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · cases h1; exact Or.inl ⟨rfl, Or.inr ⟨rfl, h2⟩⟩
        · rcases h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · dsimp only at h2 h3 h4; subst h2; subst h3; exact Or.inl ⟨rfl, Or.inl ⟨rfl, h4⟩⟩
          · dsimp only at h2 h3 h4; subst h2; subst h3; exact Or.inr ⟨rfl, h4⟩
      inv_adj := fun {p q} h => by
        rcases p with ⟨u1, ⟨j1, x1⟩⟩; rcases q with ⟨u2, ⟨j2, x2⟩⟩
        rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · dsimp only at h1 h3 h4; subst h1; subst h3; exact Or.inr ⟨rfl, Or.inl ⟨rfl, h4⟩⟩
          · dsimp only at h1 h3 h4; subst h1; subst h3; exact Or.inl ⟨rfl, h4⟩
        · cases h2; exact Or.inr ⟨rfl, Or.inr ⟨rfl, h1⟩⟩
    }
    have hi : i = 0 ∨ i = 1 := match i with | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl
    have hpair : HasRootedUpper (Cart (Cart G (HypercubeGraph d)) K2Graph) ((a, r'), i) 1 (2 ^ (d + 1) * p) ∧
        HasRootedOddTPP (Cart (Cart G (HypercubeGraph d)) K2Graph) ((a, r'), i) (2 ^ (d + 1) * p) 2 := by
      rcases hi with rfl | rfl
      · exact ⟨hpow ▸ hcl.1, hpow ▸ hcl.2.1⟩
      · exact ⟨hpow ▸ hcl.2.2.1, hpow ▸ hcl.2.2.2⟩
    refine ⟨fun C hCm => ?_, fun C hC => ?_⟩
    · have hm : mass (Cart (Cart G (HypercubeGraph d)) K2Graph) (e.symm.mapBoard C) =
          mass (Cart G (HypercubeGraph (d + 1))) C := e.symm.mapBoard_mass C
      have hd := e.map_delivers (hpair.1 (e.symm.mapBoard C) (by omega))
      have heq : e.mapBoard (e.symm.mapBoard C) = C := funext (fun (_, (_, _)) => rfl)
      rw [heq] at hd; exact hd
    · have hm : mass (Cart (Cart G (HypercubeGraph d)) K2Graph) (e.symm.mapBoard C) =
          mass (Cart G (HypercubeGraph (d + 1))) C := e.symm.mapBoard_mass C
      have ho : oddCount (Cart (Cart G (HypercubeGraph d)) K2Graph) (e.symm.mapBoard C) =
          oddCount (Cart G (HypercubeGraph (d + 1))) C := by
        have h1 := e.symm.mapBoard_mass (fun p => if C p % 2 = 1 then 1 else 0)
        unfold mass at h1; unfold oddCount
        rw [filter_len_eq_total_prop, filter_len_eq_total_prop]; exact h1
      have hd := e.map_delivers (hpair.2 (e.symm.mapBoard C) (by omega))
      have heq : e.mapBoard (e.symm.mapBoard C) = C := funext (fun (_, (_, _)) => rfl)
      rw [heq] at hd; exact hd

/-! ## 4. Literal 10-Edge `L10_Graph`: `π(L_{10}^{□k}) = 16^k` and `π(L_{10}, 0) = 10, π_2 = 18` -/

/-- Literal 10-edge bipartite Lemke graph `L_{10}` (`01, 02, 13, 14, 24, 25, 36, 46, 47, 57`). -/
def l10AdjBool (u v : Fin 8) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && b == 1) || (a == 0 && b == 2) ||
  (a == 1 && b == 3) || (a == 1 && b == 4) ||
  (a == 2 && b == 4) || (a == 2 && b == 5) ||
  (a == 3 && b == 6) || (a == 4 && b == 6) ||
  (a == 4 && b == 7) || (a == 5 && b == 7)

def L10_Graph : Graph (Fin 8) where
  verts := List.finRange 8
  nodup := List.nodup_finRange 8
  complete := List.mem_finRange
  adj := fun u v => l10AdjBool u v = true
  irrefl := fun u => by revert u; decide
  symm := fun {u v} => by revert u v; decide

instance (u v : Fin 8) : Decidable (L10_Graph.adj u v) :=
  inferInstanceAs (Decidable (l10AdjBool u v = true))

theorem L10_Graph_order : L10_Graph.order = 8 := by decide

theorem L10_Graph_edge_count :
    ((List.finRange 8).flatMap (fun u =>
      (List.finRange 8).filter (fun v => u.val < v.val && l10AdjBool u v))).length = 10 := by
  decide

/-- Explicit strict surjective graph homomorphism `Q_4 → L_{10}` (folding `(00, 11)` onto `4`). -/
def f_Q4_L10 : PowVert (Fin 2) 4 → Fin 8
  | (b0, (b1, (b2, (b3, ())))) =>
    let x := b0.val + b1.val
    let y := b2.val + b3.val
    match x, y with
    | 0, 0 => 3
    | 1, 0 => 1
    | 2, 0 => 0
    | 0, 1 => 6
    | 1, 1 => 4
    | 2, 1 => 2
    | 0, 2 => 4
    | 1, 2 => 7
    | 2, 2 => 5
    | _, _ => 4

theorem f_Q4_L10_weakCover : IsWeakCover (HypercubeGraph 4) L10_Graph f_Q4_L10 where
  surj := fun w => by
    match w with
    | ⟨0, _⟩ => exact ⟨(1, (1, (0, (0, ())))), rfl⟩
    | ⟨1, _⟩ => exact ⟨(1, (0, (0, (0, ())))), rfl⟩
    | ⟨2, _⟩ => exact ⟨(1, (1, (1, (0, ())))), rfl⟩
    | ⟨3, _⟩ => exact ⟨(0, (0, (0, (0, ())))), rfl⟩
    | ⟨4, _⟩ => exact ⟨(1, (0, (1, (0, ())))), rfl⟩
    | ⟨5, _⟩ => exact ⟨(1, (1, (1, (1, ())))), rfl⟩
    | ⟨6, _⟩ => exact ⟨(0, (0, (1, (0, ())))), rfl⟩
    | ⟨7, _⟩ => exact ⟨(1, (0, (1, (1, ())))), rfl⟩
  map_adj := fun {p q} hadj => by
    rcases p with ⟨a0, ⟨a1, ⟨a2, ⟨a3, ⟨⟩⟩⟩⟩⟩
    rcases q with ⟨b0, ⟨b1, ⟨b2, ⟨b3, ⟨⟩⟩⟩⟩⟩
    have hstep : (a0 ≠ b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3) ∨
                 (a0 = b0 ∧ a1 ≠ b1 ∧ a2 = b2 ∧ a3 = b3) ∨
                 (a0 = b0 ∧ a1 = b1 ∧ a2 ≠ b2 ∧ a3 = b3) ∨
                 (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 ≠ b3) := by
      rcases hadj with ⟨h0, hadj1⟩ | ⟨hrest, hne0⟩
      · rcases hadj1 with ⟨h1, hadj2⟩ | ⟨hrest, hne1⟩
        · rcases hadj2 with ⟨h2, hadj3⟩ | ⟨hrest, hne2⟩
          · rcases hadj3 with ⟨_, hbot⟩ | ⟨_, hne3⟩
            · exact False.elim hbot
            · exact Or.inr (Or.inr (Or.inr ⟨h0, h1, h2, hne3⟩))
          · cases hrest; exact Or.inr (Or.inr (Or.inl ⟨h0, h1, hne2, rfl⟩))
        · cases hrest; exact Or.inr (Or.inl ⟨h0, hne1, rfl, rfl⟩)
      · cases hrest; exact Or.inl ⟨hne0, rfl, rfl, rfl⟩
    have hcheck : ∀ (x0 x1 x2 x3 y0 y1 y2 y3 : Fin 2),
        ((x0 ≠ y0 ∧ x1 = y1 ∧ x2 = y2 ∧ x3 = y3) ∨
         (x0 = y0 ∧ x1 ≠ y1 ∧ x2 = y2 ∧ x3 = y3) ∨
         (x0 = y0 ∧ x1 = y1 ∧ x2 ≠ y2 ∧ x3 = y3) ∨
         (x0 = y0 ∧ x1 = y1 ∧ x2 = y2 ∧ x3 ≠ y3)) →
        L10_Graph.adj (f_Q4_L10 (x0, (x1, (x2, (x3, ()))))) (f_Q4_L10 (y0, (y1, (y2, (y3, ()))))) := by
      intro x0 x1 x2 x3 y0 y1 y2 y3
      revert x0 x1 x2 x3 y0 y1 y2 y3
      decide
    exact Or.inr (hcheck a0 a1 a2 a3 b0 b1 b2 b3 hstep)

/-- Isomorphism `CartPow (HypercubeGraph 4) k ≅ HypercubeGraph (4 * k)` (or direct `Q_{4k}` upper bound). -/
theorem cartPow_Q4_upper : ∀ k : Nat, HasGlobalKUpper (CartPow (HypercubeGraph 4) k) 1 (16 ^ k)
  | 0 => fun () B hBm => by
    change 1 ≤ total [()] B at hBm; simp [total] at hBm
    exact ⟨B, .refl B, hBm⟩
  | k + 1 => by
    have haux : ∀ m : Nat, ∀ r : PowVert (PowVert (Fin 2) 4) m,
        HasRootedUpper (CartPow (HypercubeGraph 4) m) r 1 (16 ^ m) ∧
        HasRootedOddTPP (CartPow (HypercubeGraph 4) m) r (16 ^ m) 2 := by
      intro m; induction m with
      | zero =>
        intro ()
        refine ⟨fun B hBm => ⟨B, .refl B, ?_⟩, fun B hB => ⟨B, .refl B, ?_⟩⟩
        · change 1 ≤ total [()] B at hBm; simp [total] at hBm; exact hBm
        · have h2 := oddCount_le_order UnitGraph B
          change 2 * 1 + 1 ≤ total [()] B + oddCount UnitGraph B at hB
          have hord : UnitGraph.order = 1 := rfl
          simp [total] at hB; omega
      | succ j ih =>
        intro ⟨r4, rj⟩
        rcases ih rj with ⟨hup_j, hodd_j⟩
        have hconn_j : Connected (CartPow (HypercubeGraph 4) j) :=
          CartPow_connected (HypercubeGraph_connected 4) j
        have hcl := thm_odd2pp_Qd_closure (CartPow (HypercubeGraph 4) j) hconn_j rj (16 ^ j) hup_j hodd_j 4 r4
        have hpow : 2 ^ 4 * 16 ^ j = 16 ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_comm]; rfl
        rw [hpow] at hcl
        exact ⟨hasRootedUpper_cart_symm _ _ rj r4 1 (16 ^ (j + 1)) hcl.1,
               hasRootedOddTPP_cart_symm _ _ rj r4 (16 ^ (j + 1)) hcl.2⟩
    intro r; exact (haux (k + 1) r).1

/-- Distance potential from vertex `3` on `L_{10}` (`d(3, 5) = 4`). -/
def phi_L10_from3 : Fin 8 → Nat
  | ⟨3, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨6, _⟩ => 1
  | ⟨0, _⟩ => 2
  | ⟨4, _⟩ => 2
  | ⟨2, _⟩ => 3
  | ⟨7, _⟩ => 3
  | ⟨5, _⟩ => 4

/-- **`L10_Graph` Cartesian Powers (`thm_L10_powers`):**
    For EVERY `k : Nat`, `π(L_{10}^{□k}) = 16 ^ k`! -/
theorem thm_L10_powers (k : Nat) :
    HasExactGlobalKPrice (CartPow L10_Graph k) 1 (16 ^ k) := by
  refine ⟨thm_weakCover_global_upper (f_Q4_L10_weakCover.cartPow k) (cartPow_Q4_upper k), fun _ => ?_⟩
  have hbd : ∀ v : Fin 8, phi_L10_from3 v ≤ 4 := by intro v; revert v; decide
  have hlip : ∀ {u v : Fin 8}, L10_Graph.adj u v → phi_L10_from3 u ≤ phi_L10_from3 v + 1 := by
    intro u v; revert u v; decide
  rcases cartPow_lower_of_potential L10_Graph 4 phi_L10_from3 5 3 hbd hlip rfl rfl k with ⟨B, hBm, hnd⟩
  exact ⟨constPow 3 k, B, hBm, hnd⟩

/-- Explicit `L_{10} □ L_{10}` specialization (`π(L_{10} □ L_{10}) = 256`). -/
theorem thm_L10_sq_256 : HasExactGlobalKPrice (Cart L10_Graph L10_Graph) 1 256 := by
  let e : GraphIso (CartPow L10_Graph 2) (Cart L10_Graph L10_Graph) := {
    toFun := fun (u, (v, ())) => (u, v)
    invFun := fun (u, v) => (u, (v, ()))
    left_inv := fun (_, (_, ())) => rfl
    right_inv := fun (_, _) => rfl
    map_adj := fun h => by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases h2 with ⟨_, h3⟩ | ⟨_, h3⟩
        · exact False.elim h3
        · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr ⟨congrArg Prod.fst h1, h2⟩
    inv_adj := fun {p q} h => by
      rcases p with ⟨u1, v1⟩; rcases q with ⟨u2, v2⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · dsimp only at h1 h2; subst h1; exact Or.inl ⟨rfl, Or.inr ⟨rfl, h2⟩⟩
      · dsimp only at h1 h2; subst h1; exact Or.inr ⟨rfl, h2⟩
  }
  rcases thm_L10_powers 2 with ⟨hup, hlb⟩
  refine ⟨fun r B hBm => ?_, fun _ => ?_⟩
  · have hm := e.symm.mapBoard_mass B
    have hd := e.map_delivers (hup (e.symm.toFun r) (e.symm.mapBoard B) (by omega))
    have heq : e.mapBoard (e.symm.mapBoard B) = B := funext (fun (_, _) => rfl)
    have hr : e.toFun (e.symm.toFun r) = r := e.right_inv r
    rw [heq, hr] at hd; exact hd
  · rcases hlb (by decide) with ⟨r0, B0, hBm0, hnd0⟩
    refine ⟨e.toFun r0, e.mapBoard B0, by rw [e.mapBoard_mass]; exact hBm0, fun hd => ?_⟩
    have hd' := e.symm.map_delivers hd
    have heq : e.symm.mapBoard (e.mapBoard B0) = B0 := funext (fun (_, (_, ())) => rfl)
    have hr : e.symm.toFun (e.toFun r0) = r0 := e.left_inv r0
    rw [heq, hr] at hd'; exact hnd0 hd'

/-- Multi-step edge firing helper on `L10_Graph` for `thm_L10_root0_exact`. -/
private def fireK8 (B : Board (Fin 8)) (u v : Fin 8) (k : Nat) : Board (Fin 8) :=
  fun w => if w = u then B u - 2 * k else if w = v then B v + k else B w

private theorem reach_fireK8 {u v : Fin 8} (hadj : L10_Graph.adj u v) (B : Board (Fin 8))
    (k : Nat) (hk : 2 * k ≤ B u) : Reach L10_Graph B (fireK8 B u v k) := by
  have hne : u ≠ v := fun h => L10_Graph.irrefl v (h ▸ hadj)
  induction k generalizing B with
  | zero =>
    have heq : fireK8 B u v 0 = B := funext (fun w => by
      unfold fireK8; by_cases h1 : w = u; · subst h1; simp
      · by_cases h2 : w = v; · subst h2; simp [h1]
        · simp [h1, h2])
    rw [heq]; exact .refl B
  | succ m ih =>
    let B1 : Board (Fin 8) := fireK8 B u v 1
    have hst : Step L10_Graph B B1 :=
      ⟨u, v, hadj, by omega, by simp [B1, fireK8]; omega,
       by simp [B1, fireK8, Ne.symm hne],
       fun w h1 h2 => by simp [B1, fireK8, h1, h2]⟩
    have hrec := ih B1 (by simp [B1, fireK8]; omega)
    have heq : fireK8 B1 u v m = fireK8 B u v (m + 1) := funext (fun w => by
      unfold B1 fireK8
      by_cases h1 : w = u
      · subst h1; simp only [↓reduceIte]; omega
      · by_cases h2 : w = v
        · subst h2; simp only [h1, ↓reduceIte]; omega
        · simp only [h1, h2, ↓reduceIte])
    rw [heq] at hrec
    exact reach_head hst hrec

/-- Explicit 8-step legal routing on `L_{10}` toward root `0` parametrized by `(s6, s7, t1, t2)`. -/
private theorem route_L10_0 (B : Board (Fin 8)) (s6 s7 t1 t2 : Nat)
    (hs6 : s6 ≤ B 6 / 2) (hs7 : s7 ≤ B 7 / 2)
    (ht : t1 + t2 ≤ (B 4 + (B 6 / 2 - s6) + (B 7 / 2 - s7)) / 2) :
    Delivers L10_Graph B 0
      (B 0 + (B 1 + (B 3 + s6) / 2 + t1) / 2 +
             (B 2 + (B 5 + s7) / 2 + t2) / 2) := by
  have e63 : L10_Graph.adj 6 3 := by decide
  have e64 : L10_Graph.adj 6 4 := by decide
  have e75 : L10_Graph.adj 7 5 := by decide
  have e74 : L10_Graph.adj 7 4 := by decide
  have e31 : L10_Graph.adj 3 1 := by decide
  have e52 : L10_Graph.adj 5 2 := by decide
  have e41 : L10_Graph.adj 4 1 := by decide
  have e42 : L10_Graph.adj 4 2 := by decide
  have e10 : L10_Graph.adj 1 0 := by decide
  have e20 : L10_Graph.adj 2 0 := by decide
  let B1 := fireK8 B 6 3 s6
  have r1 : Reach L10_Graph B B1 := reach_fireK8 e63 B s6 (by omega)
  let B2 := fireK8 B1 6 4 (B 6 / 2 - s6)
  have r2 : Reach L10_Graph B1 B2 := reach_fireK8 e64 B1 (B 6 / 2 - s6) (by simp [B1, fireK8]; omega)
  let B3 := fireK8 B2 7 5 s7
  have r3 : Reach L10_Graph B2 B3 := reach_fireK8 e75 B2 s7 (by simp [B2, B1, fireK8]; omega)
  let B4 := fireK8 B3 7 4 (B 7 / 2 - s7)
  have r4 : Reach L10_Graph B3 B4 := reach_fireK8 e74 B3 (B 7 / 2 - s7) (by simp [B3, B2, B1, fireK8]; omega)
  let B5 := fireK8 B4 3 1 ((B 3 + s6) / 2)
  have r5 : Reach L10_Graph B4 B5 := reach_fireK8 e31 B4 ((B 3 + s6) / 2) (by simp [B4, B3, B2, B1, fireK8]; omega)
  let B6 := fireK8 B5 5 2 ((B 5 + s7) / 2)
  have r6 : Reach L10_Graph B5 B6 := reach_fireK8 e52 B5 ((B 5 + s7) / 2) (by simp [B5, B4, B3, B2, B1, fireK8]; omega)
  let B7 := fireK8 B6 4 1 t1
  have r7 : Reach L10_Graph B6 B7 := reach_fireK8 e41 B6 t1 (by simp [B6, B5, B4, B3, B2, B1, fireK8]; omega)
  let B8 := fireK8 B7 4 2 t2
  have r8 : Reach L10_Graph B7 B8 := reach_fireK8 e42 B7 t2 (by simp [B7, B6, B5, B4, B3, B2, B1, fireK8]; omega)
  let B9 := fireK8 B8 1 0 ((B 1 + (B 3 + s6) / 2 + t1) / 2)
  have r9 : Reach L10_Graph B8 B9 := reach_fireK8 e10 B8 _ (by simp [B8, B7, B6, B5, B4, B3, B2, B1, fireK8]; omega)
  let B10 := fireK8 B9 2 0 ((B 2 + (B 5 + s7) / 2 + t2) / 2)
  have r10 : Reach L10_Graph B9 B10 := reach_fireK8 e20 B9 _ (by simp [B9, B8, B7, B6, B5, B4, B3, B2, B1, fireK8]; omega)
  refine ⟨B10, reach_trans r1 (reach_trans r2 (reach_trans r3 (reach_trans r4 (reach_trans r5
    (reach_trans r6 (reach_trans r7 (reach_trans r8 (reach_trans r9 r10)))))))), ?_⟩
  simp [B10, B9, B8, B7, B6, B5, B4, B3, B2, B1, fireK8]

/-- Tiny 2-variable division lemma for optimal `(t1, t2)` split on `L_{10}`:
    extracts a purely linear (division-free) upper bound when no `(t1, t2)` achieves `k`. -/
private theorem greedy_pair_cap (b0 c1 c2 q4 k : Nat) (hk : 1 ≤ k)
    (hfail : ∀ t1 t2, t1 + t2 ≤ q4 → b0 + (c1 + t1) / 2 + (c2 + t2) / 2 ≤ k - 1) :
    (q4 = 0 → 2 * b0 + c1 + c2 ≤ 2 * k - 2 + c1 % 2 + c2 % 2) ∧
    (1 ≤ q4 → 2 * b0 + c1 + c2 + q4 ≤ 2 * k - 1) := by
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · have h0 := hfail 0 0 (by omega); omega
  · have ha := hfail q4 0 (by omega)
    have hb := hfail 0 q4 (by omega)
    have hc := hfail 1 (q4 - 1) (by omega)
    omega

/-- Purely division-free linear core for `L_{10}` at root `0`: `(0, 0)`, `(1, 0)`, or `(0, 1)` wins! -/
private theorem l10_route_linear (b0 b1 b2 b4 q3 r3 q5 r5 q6 r6 q7 r7 q4 r4 p1 p2 k : Nat)
    (hk : 1 ≤ k) (hr3 : r3 ≤ 1) (hr5 : r5 ≤ 1) (hr6 : r6 ≤ 1) (hr7 : r7 ≤ 1)
    (hr4 : r4 ≤ 1) (hp1 : p1 ≤ 1) (hp2 : p2 ≤ 1)
    (h4 : b4 + q6 + q7 = 2 * q4 + r4)
    (hsum : 8 * k + 2 ≤ b0 + b1 + b2 + (2 * q3 + r3) + b4 + (2 * q5 + r5) + (2 * q6 + r6) + (2 * q7 + r7))
    (h0_zero : q4 = 0 → 2 * b0 + (b1 + q3) + (b2 + q5) ≤ 2 * k - 2 + p1 + p2)
    (h0_pos : 1 ≤ q4 → 2 * b0 + (b1 + q3) + (b2 + q5) + q4 ≤ 2 * k - 1)
    (h10_zero : r3 = 1 → 1 ≤ q6 → q4 = 0 → r4 = 1 → b0 + (b1 + q3 + 1) / 2 + (b2 + q5) / 2 ≤ k - 1)
    (h10_pos : r3 = 1 → 1 ≤ q6 → 1 ≤ q4 → r4 = 1 → 2 * b0 + (b1 + q3 + 1) + (b2 + q5) + q4 ≤ 2 * k - 1)
    (h01_zero : r5 = 1 → 1 ≤ q7 → q4 = 0 → r4 = 1 → b0 + (b1 + q3) / 2 + (b2 + q5 + 1) / 2 ≤ k - 1)
    (h01_pos : r5 = 1 → 1 ≤ q7 → 1 ≤ q4 → r4 = 1 → 2 * b0 + (b1 + q3) + (b2 + q5 + 1) + q4 ≤ 2 * k - 1) :
    False := by
  by_cases hq : q4 = 0
  · have hlin := h0_zero hq
    have hk1 : k = 1 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b4 = 0 ∧ q3 = 1 ∧ q5 = 1 ∧
        r3 = 1 ∧ r5 = 1 ∧ r6 = 1 ∧ r7 = 1 ∧ r4 = 1 ∧ q6 + q7 = 1 := by omega
    rcases hk1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hq67⟩
    by_cases h6 : 1 ≤ q6
    · have := h10_zero rfl h6 hq rfl; omega
    · have h7 : 1 ≤ q7 := by omega
      have := h01_zero rfl h7 hq rfl; omega
  · have hq1 : 1 ≤ q4 := by omega
    have hlin := h0_pos hq1
    have hforce : b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b4 = 0 ∧ q3 = 0 ∧ q5 = 0 ∧
        q4 = 2 * k - 1 ∧ r4 = 1 ∧ r3 = 1 ∧ r5 = 1 ∧ r6 = 1 ∧ r7 = 1 := by omega
    rcases hforce with ⟨rfl, rfl, rfl, rfl, rfl, rfl, hq4eq, rfl, rfl, rfl, rfl, rfl⟩
    by_cases h6 : 1 ≤ q6
    · have := h10_pos rfl h6 hq1 rfl; omega
    · have h7 : 1 ≤ q7 := by omega
      have := h01_pos rfl h7 hq1 rfl; omega

/-- Exact linear-arithmetic delivery bound for `L_{10}` at root `0`:
    for ANY `(b0..b7)` with `b0 + ... + b7 ≥ 8 * k + 2` (`k ≥ 1`), one of `(0, 0)`, `(1, 0)`, or `(0, 1)`
    delivers `≥ k` pebbles to `0`! -/
private theorem l10_root0_route_arith (b0 b1 b2 b3 b4 b5 b6 b7 k : Nat)
    (hk : 1 ≤ k) (hsum : 8 * k + 2 ≤ b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7) :
    ∃ s6 s7 t1 t2 : Nat,
      s6 ≤ b6 / 2 ∧ s7 ≤ b7 / 2 ∧
      t1 + t2 ≤ (b4 + (b6 / 2 - s6) + (b7 / 2 - s7)) / 2 ∧
      k ≤ b0 + (b1 + (b3 + s6) / 2 + t1) / 2 + (b2 + (b5 + s7) / 2 + t2) / 2 := by
  by_cases h00 : ∃ t1 t2, t1 + t2 ≤ (b4 + b6 / 2 + b7 / 2) / 2 ∧
      k ≤ b0 + (b1 + b3 / 2 + t1) / 2 + (b2 + b5 / 2 + t2) / 2
  · rcases h00 with ⟨t1, t2, ht, hd⟩
    exact ⟨0, 0, t1, t2, Nat.zero_le _, Nat.zero_le _, by simpa using ht, by simpa using hd⟩
  · by_cases h10 : 1 ≤ b6 / 2 ∧ ∃ t1 t2, t1 + t2 ≤ (b4 + (b6 / 2 - 1) + b7 / 2) / 2 ∧
        k ≤ b0 + (b1 + (b3 + 1) / 2 + t1) / 2 + (b2 + b5 / 2 + t2) / 2
    · rcases h10 with ⟨h6, t1, t2, ht, hd⟩
      exact ⟨1, 0, t1, t2, h6, Nat.zero_le _, by simpa using ht, by simpa using hd⟩
    · by_cases h01 : 1 ≤ b7 / 2 ∧ ∃ t1 t2, t1 + t2 ≤ (b4 + b6 / 2 + (b7 / 2 - 1)) / 2 ∧
          k ≤ b0 + (b1 + b3 / 2 + t1) / 2 + (b2 + (b5 + 1) / 2 + t2) / 2
      · rcases h01 with ⟨h7, t1, t2, ht, hd⟩
        exact ⟨0, 1, t1, t2, Nat.zero_le _, h7, by simpa using ht, by simpa using hd⟩
      · exfalso
        have hcap0 := greedy_pair_cap b0 (b1 + b3 / 2) (b2 + b5 / 2) ((b4 + b6 / 2 + b7 / 2) / 2) k hk
          (fun t1 t2 ht => by
            by_cases hle : b0 + (b1 + b3 / 2 + t1) / 2 + (b2 + b5 / 2 + t2) / 2 ≤ k - 1
            · exact hle
            · exact absurd ⟨t1, t2, ht, by omega⟩ h00)
        refine l10_route_linear b0 b1 b2 b4 (b3 / 2) (b3 % 2) (b5 / 2) (b5 % 2)
          (b6 / 2) (b6 % 2) (b7 / 2) (b7 % 2)
          ((b4 + b6 / 2 + b7 / 2) / 2) ((b4 + b6 / 2 + b7 / 2) % 2)
          ((b1 + b3 / 2) % 2) ((b2 + b5 / 2) % 2) k
          hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) hcap0.1 hcap0.2 ?_ ?_ ?_ ?_
        · intro hr3 h6 hq0 hr4
          have hqeq : (b4 + (b6 / 2 - 1) + b7 / 2) / 2 = 0 := by omega
          have hd3 : (b3 + 1) / 2 = b3 / 2 + 1 := by omega
          by_cases hle : b0 + (b1 + b3 / 2 + 1) / 2 + (b2 + b5 / 2) / 2 ≤ k - 1
          · exact hle
          · exact absurd ⟨h6, 0, 0, by omega, by rw [hd3]; omega⟩ h10
        · intro hr3 h6 hq1 hr4
          have hqeq : (b4 + (b6 / 2 - 1) + b7 / 2) / 2 = (b4 + b6 / 2 + b7 / 2) / 2 := by omega
          have hd3 : (b3 + 1) / 2 = b3 / 2 + 1 := by omega
          have hcap10 := greedy_pair_cap b0 (b1 + b3 / 2 + 1) (b2 + b5 / 2) ((b4 + b6 / 2 + b7 / 2) / 2) k hk
            (fun t1 t2 ht => by
              by_cases hle : b0 + (b1 + b3 / 2 + 1 + t1) / 2 + (b2 + b5 / 2 + t2) / 2 ≤ k - 1
              · exact hle
              · exact absurd ⟨h6, t1, t2, by omega, by rw [hd3]; omega⟩ h10)
          exact hcap10.2 hq1
        · intro hr5 h7 hq0 hr4
          have hqeq : (b4 + b6 / 2 + (b7 / 2 - 1)) / 2 = 0 := by omega
          have hd5 : (b5 + 1) / 2 = b5 / 2 + 1 := by omega
          by_cases hle : b0 + (b1 + b3 / 2) / 2 + (b2 + b5 / 2 + 1) / 2 ≤ k - 1
          · exact hle
          · exact absurd ⟨h7, 0, 0, by omega, by rw [hd5]; omega⟩ h01
        · intro hr5 h7 hq1 hr4
          have hqeq : (b4 + b6 / 2 + (b7 / 2 - 1)) / 2 = (b4 + b6 / 2 + b7 / 2) / 2 := by omega
          have hd5 : (b5 + 1) / 2 = b5 / 2 + 1 := by omega
          have hcap01 := greedy_pair_cap b0 (b1 + b3 / 2) (b2 + b5 / 2 + 1) ((b4 + b6 / 2 + b7 / 2) / 2) k hk
            (fun t1 t2 ht => by
              by_cases hle : b0 + (b1 + b3 / 2 + t1) / 2 + (b2 + b5 / 2 + 1 + t2) / 2 ≤ k - 1
              · exact hle
              · exact absurd ⟨h7, t1, t2, by omega, by rw [hd5]; omega⟩ h01)
          exact hcap01.2 hq1

/-- **`L10_Graph` Root-0 Exact Prices (`thm_L10_root0_exact`):**
    On literal 10-edge `L_{10}` at root `0`, the exact 1-pebble price is `10` and the exact
    2-pebble price is `18` (and in fact `π_k(L_{10}, 0) = 8k + 2` for all `k ≥ 1`)! -/
theorem thm_L10_root0_all_k (k : Nat) (hk : 1 ≤ k) :
    HasExactRootedPrice L10_Graph 0 k (8 * k + 2) := by
  refine ⟨?_, fun _ => ?_⟩
  · -- Upper bound `8 * k + 2` via `l10_root0_route_arith` + `route_L10_0`!
    intro B hBm
    have hsum : mass L10_Graph B = B 0 + B 1 + B 2 + B 3 + B 4 + B 5 + B 6 + B 7 := by
      unfold mass L10_Graph; change total [0, 1, 2, 3, 4, 5, 6, 7] B = _
      simp [total]; omega
    rcases l10_root0_route_arith (B 0) (B 1) (B 2) (B 3) (B 4) (B 5) (B 6) (B 7) k hk (by omega) with
      ⟨s6, s7, t1, t2, hs6, hs7, ht, hdel⟩
    rcases route_L10_0 B s6 s7 t1 t2 hs6 hs7 ht with ⟨E, hr, hE⟩
    exact ⟨E, hr, Nat.le_trans hdel hE⟩
  · -- Lower bound `8 * k + 1` via the single exact potential `Φ(B) = ∑ termΦ v (B v)`
    -- on witness `Bw = (0, 0, 0, 0, 0, 1, 8*k - 1, 1)`!
    let termΦ : Fin 8 → Nat → Nat := fun v x =>
      if v = 0 then 8 * x else if v = 1 then 4 * x else if v = 2 then 4 * x
      else if v = 3 then 2 * x else if v = 4 then 2 * x else if v = 5 then 4 * (x / 2)
      else if v = 6 then x else 4 * (x / 2)
    let dropΦ : Fin 8 → Nat := fun v =>
      if v = 0 then 16 else if v = 1 then 8 else if v = 2 then 8
      else if v = 3 then 4 else if v = 4 then 4 else if v = 5 then 4
      else if v = 6 then 2 else 4
    let gainΦ : Fin 8 → Nat := fun v =>
      if v = 0 then 8 else if v = 1 then 4 else if v = 2 then 4
      else if v = 3 then 2 else if v = 4 then 2 else if v = 5 then 4
      else if v = 6 then 1 else 4
    have hdrop : ∀ (u : Fin 8) (a : Nat), 2 ≤ a → termΦ u (a - 2) + dropΦ u = termΦ u a := by
      intro u a ha
      dsimp only [termΦ, dropΦ]
      split; · omega
      · split; · omega
        · split; · omega
          · split; · omega
            · split; · omega
              · split; · omega
                · split; · omega
                  · omega
    have hgain : ∀ (v : Fin 8) (b : Nat), termΦ v (b + 1) ≤ termΦ v b + gainΦ v := by
      intro v b
      dsimp only [termΦ, gainΦ]
      split; · omega
      · split; · omega
        · split; · omega
          · split; · omega
            · split; · omega
              · split; · omega
                · split; · omega
                  · omega
    have hedge_le : ∀ u v : Fin 8, L10_Graph.adj u v → gainΦ v ≤ dropΦ u := by
      intro u v; revert u v; decide
    let Φ : Board (Fin 8) → Nat := fun B => total L10_Graph.verts (fun w => termΦ w (B w))
    have hstep_Φ : ∀ A C : Board (Fin 8), Step L10_Graph A C → Φ C ≤ Φ A := by
      intro A C hs
      rcases hs with ⟨u, v, hadj, hu2, hu_eq, hv_eq, hoth⟩
      have hne : u ≠ v := fun h => L10_Graph.irrefl v (h ▸ hadj)
      have h1 : total L10_Graph.verts (fun w => termΦ w (C w) + if w = u then dropΦ u else 0) ≤
          total L10_Graph.verts (fun w => termΦ w (A w) + if w = v then gainΦ v else 0) :=
        total_le_total (fun w _ => by
          by_cases h1 : w = u
          · subst h1; simp only [hne, ↓reduceIte, Nat.add_zero]
            have hCu : C w = A w - 2 := by omega
            rw [hCu, hdrop w (A w) hu2]; exact Nat.le_refl _
          · by_cases h2 : w = v
            · subst h2; simp only [h1, ↓reduceIte, Nat.add_zero]
              rw [hv_eq]; exact hgain w (A w)
            · simp only [h1, h2, ↓reduceIte, Nat.add_zero]
              rw [hoth w h1 h2]; exact Nat.le_refl _)
      rw [total_add, total_add, total_ite_eq L10_Graph.nodup (L10_Graph.complete u),
          total_ite_eq L10_Graph.nodup (L10_Graph.complete v)] at h1
      have hle := hedge_le u v hadj
      dsimp only [Φ]; omega
    have hreach_Φ : ∀ A E : Board (Fin 8), Reach L10_Graph A E → Φ E ≤ Φ A := by
      intro A E hr; induction hr with
      | refl => exact Nat.le_refl _
      | tail _ hs ih => exact Nat.le_trans (hstep_Φ _ _ hs) ih
    let Bw : Board (Fin 8) := fun v =>
      if v = 5 then 1 else if v = 6 then 8 * k - 1 else if v = 7 then 1 else 0
    have hmass : mass L10_Graph Bw = 8 * k + 1 := by
      unfold mass L10_Graph; change total [0, 1, 2, 3, 4, 5, 6, 7] Bw = 8 * k + 1
      simp [total, Bw]; omega
    refine ⟨Bw, by omega, ?_⟩
    rintro ⟨E, hr, hE0⟩
    have h1 := hreach_Φ Bw E hr
    have h2 : Φ Bw = 8 * k - 1 := by
      dsimp only [Φ]; change total [0, 1, 2, 3, 4, 5, 6, 7] (fun w => termΦ w (Bw w)) = 8 * k - 1
      simp only [total_cons, total_nil]
      dsimp only [termΦ, Bw]; simp only [Fin.reduceEq, ↓reduceIte]; omega
    have h3 : 8 * E 0 ≤ Φ E := by
      have hm := le_total_of_mem (f := fun w => termΦ w (E w)) (L10_Graph.complete 0)
      exact hm
    omega

theorem thm_L10_root0_exact :
    HasExactRootedPrice L10_Graph 0 1 10 ∧ HasExactRootedPrice L10_Graph 0 2 18 :=
  ⟨thm_L10_root0_all_k 1 (by decide), thm_L10_root0_all_k 2 (by decide)⟩

/-! ## 5. Rectangular Grids `P_m □ P_n` (`thm_grids_exact`) -/

/-- Path graph `P_m` on `Fin m` (`m ≥ 1`): `u ~ v ↔ u + 1 = v ∨ v + 1 = u`. -/
def PathGraph (m : Nat) : Graph (Fin m) where
  verts := List.finRange m
  nodup := List.nodup_finRange m
  complete := List.mem_finRange
  adj := fun u v => u.val + 1 = v.val ∨ v.val + 1 = u.val
  irrefl := fun u h => by omega
  symm := fun h => h.symm

/-- Hamming weight `wt : Q_d → Fin (d + 1)`. -/
def hammingWeight : (d : Nat) → PowVert (Fin 2) d → Nat
  | 0, () => 0
  | d + 1, (b, rest) => b.val + hammingWeight d rest

theorem hammingWeight_le : ∀ (d : Nat) (x : PowVert (Fin 2) d), hammingWeight d x ≤ d
  | 0, () => Nat.le_refl 0
  | d + 1, (b, rest) => by
    have := hammingWeight_le d rest; simp only [hammingWeight]; omega

/-- Construct a vertex of `Q_d` with exact Hamming weight `j ≤ d`. -/
def vertexOfWeight : (d : Nat) → (j : Nat) → PowVert (Fin 2) d
  | 0, _ => ()
  | d + 1, 0 => (0, vertexOfWeight d 0)
  | d + 1, j + 1 => (1, vertexOfWeight d j)

theorem hammingWeight_vertexOfWeight : ∀ (d j : Nat), j ≤ d → hammingWeight d (vertexOfWeight d j) = j
  | 0, j, hj => by change 0 = j; omega
  | d + 1, 0, _ => by
    change 0 + hammingWeight d (vertexOfWeight d 0) = 0
    rw [Nat.zero_add]; exact hammingWeight_vertexOfWeight d 0 (Nat.zero_le _)
  | d + 1, j + 1, hj => by
    simp only [vertexOfWeight, hammingWeight, Fin.val_one]
    rw [hammingWeight_vertexOfWeight d j (by omega)]; omega

theorem hammingWeight_adj : ∀ (d : Nat) {x y : PowVert (Fin 2) d},
    (HypercubeGraph d).adj x y →
    hammingWeight d x + 1 = hammingWeight d y ∨ hammingWeight d y + 1 = hammingWeight d x
  | 0, _, _, h => False.elim h
  | d + 1, (a, rx), (b, ry), hadj => by
    rcases hadj with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · dsimp only at h1 h2; subst h1
      rcases hammingWeight_adj d h2 with ha | ha
      · left; simp only [hammingWeight]; omega
      · right; simp only [hammingWeight]; omega
    · dsimp only at h1 h2; subst h2
      have hne : a ≠ b := h1
      match a, b with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hne
      | ⟨0, _⟩, ⟨1, _⟩ => left; simp only [hammingWeight]; omega
      | ⟨1, _⟩, ⟨0, _⟩ => right; simp only [hammingWeight]; omega
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hne

/-- Surjective strict graph homomorphism `Q_{m-1} → P_m` via Hamming weight! -/
def cubeToPath (m : Nat) (hm : 1 ≤ m) (x : PowVert (Fin 2) (m - 1)) : Fin m :=
  ⟨hammingWeight (m - 1) x, by have := hammingWeight_le (m - 1) x; omega⟩

theorem cubeToPath_weakCover (m : Nat) (hm : 1 ≤ m) :
    IsWeakCover (HypercubeGraph (m - 1)) (PathGraph m) (cubeToPath m hm) where
  surj := fun j =>
    ⟨vertexOfWeight (m - 1) j.val,
     Fin.ext (hammingWeight_vertexOfWeight (m - 1) j.val (by omega))⟩
  map_adj := fun {x y} hadj => Or.inr (hammingWeight_adj (m - 1) hadj)

/-- **Rectangular Grids Exact Pebbling Theorem (`thm_grids_exact`):**
    For ALL `m, n ≥ 1`, `P_m □ P_n` has BOTH exact rooted pebbling number at `(0, 0)` AND
    exact global pebbling number equal to `2 ^ (m + n - 2)`! -/
theorem thm_grids_exact (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    HasExactRootedPrice (Cart (PathGraph m) (PathGraph n)) (⟨0, hm⟩, ⟨0, hn⟩) 1 (2 ^ (m + n - 2)) ∧
    HasExactGlobalKPrice (Cart (PathGraph m) (PathGraph n)) 1 (2 ^ (m + n - 2)) := by
  -- Upper bound for ALL targets via `Q_{m-1} □ Q_{n-1} → P_m □ P_n`!
  have hQ_up : HasGlobalKUpper (Cart (HypercubeGraph (m - 1)) (HypercubeGraph (n - 1))) 1 (2 ^ (m + n - 2)) := by
    intro ⟨r1, r2⟩
    rcases thm_chung_hypercube_odd2pp (m - 1) r1 with ⟨hup1, hodd1⟩
    have hcl := thm_odd2pp_Qd_closure (HypercubeGraph (m - 1)) (HypercubeGraph_connected (m - 1))
      r1 (2 ^ (m - 1)) hup1 hodd1 (n - 1) r2
    have hpow : 2 ^ (n - 1) * 2 ^ (m - 1) = 2 ^ (m + n - 2) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow] at hcl
    exact hcl.1
  have hup_all : HasGlobalKUpper (Cart (PathGraph m) (PathGraph n)) 1 (2 ^ (m + n - 2)) :=
    thm_weakCover_global_upper ((cubeToPath_weakCover m hm).cart (cubeToPath_weakCover n hn)) hQ_up
  -- Lower bound at `(0, 0)` via dyadic potential `phi (i, j) = i.val + j.val` on `2^(m+n-2) - 1` at `(m-1, n-1)`!
  have hlb : ∃ B : Board (Fin m × Fin n),
      mass (Cart (PathGraph m) (PathGraph n)) B = 2 ^ (m + n - 2) - 1 ∧
      ¬ Delivers (Cart (PathGraph m) (PathGraph n)) B (⟨0, hm⟩, ⟨0, hn⟩) 1 := by
    let G := Cart (PathGraph m) (PathGraph n)
    let src : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)
    let tgt : Fin m × Fin n := (⟨0, hm⟩, ⟨0, hn⟩)
    let phi : Fin m × Fin n → Nat := fun p => p.1.val + p.2.val
    let B : Board (Fin m × Fin n) := single src (2 ^ (m + n - 2) - 1)
    refine ⟨B, mass_single G src _, ?_⟩
    rintro ⟨E, hr, hEt⟩
    have hpot := dyadic_potential_reach G (m + n - 2) phi
      (fun p => by dsimp only [phi]; omega)
      (fun {p q} hadj => by
        rcases hadj with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · dsimp only [PathGraph] at h2; dsimp only [phi]; rw [h1]; omega
        · dsimp only [PathGraph] at h1; dsimp only [phi]; rw [h2]; omega)
      hr
    have hlhs : 2 ^ (m + n - 2) ≤ total G.verts (fun w => E w * 2 ^ (m + n - 2 - phi w)) := by
      have hmem := le_total_of_mem (f := fun w => E w * 2 ^ (m + n - 2 - phi w)) (G.complete tgt)
      have h0 : phi tgt = 0 := rfl
      rw [h0, Nat.sub_zero] at hmem
      have h1 : 1 * 2 ^ (m + n - 2) ≤ E tgt * 2 ^ (m + n - 2) := Nat.mul_le_mul_right _ hEt
      rw [Nat.one_mul] at h1; exact Nat.le_trans h1 hmem
    have hrhs : total G.verts (fun w => B w * 2 ^ (m + n - 2 - phi w)) = 2 ^ (m + n - 2) - 1 := by
      have hc : total G.verts (fun w => B w * 2 ^ (m + n - 2 - phi w)) =
          total G.verts (fun w => if w = src then 2 ^ (m + n - 2) - 1 else 0) :=
        total_congr (fun w _ => by
          dsimp only [B]; unfold single
          by_cases hw : w = src
          · subst hw
            have hsrc : phi src = m + n - 2 := by dsimp only [phi, src]; omega
            rw [hsrc, Nat.sub_self]; simp
          · simp [hw])
      rw [hc, total_ite_eq G.nodup (G.complete src)]
    have hpos : 1 ≤ 2 ^ (m + n - 2) := Nat.one_le_pow _ 2 (by decide)
    omega
  refine ⟨⟨hup_all (⟨0, hm⟩, ⟨0, hn⟩), fun _ => hlb⟩, ⟨hup_all, fun _ => ?_⟩⟩
  rcases hlb with ⟨B, hBm, hnd⟩
  exact ⟨(⟨0, hm⟩, ⟨0, hn⟩), B, hBm, hnd⟩

end PositiveProductsPart1

end GraphPebbling.PaperE
