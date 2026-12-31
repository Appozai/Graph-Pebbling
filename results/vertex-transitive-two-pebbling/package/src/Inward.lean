import Fixed
/- Moves that always go one step closer to a centre `v`. They have an exact invariant, and any delivery they make can be
paid for with few pebbles. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Law
namespace Inward
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {v : V} {D : Nat} {B E : Board V}

/-- `E` comes from `B` by moves toward `v`. -/
inductive In (c : Connected G) (v : V) (B : Board V) : Board V → Prop
  | refl : In c v B B
  | tail {E : Board V} {a b : V} : In c v B E → G.adj a b → dst c v a = dst c v b + 1 → 2 ≤ E a → In c v B (Cut.mv a b E)

theorem mv_at {a b : V} (ne : a ≠ b) (E : Board V) (x : V) :
    Cut.mv a b E x = if x = a then E a - 2 else if x = b then E b + 1 else E x := by
  unfold Cut.mv
  by_cases i : x = a
  · subst i; simp
  · by_cases j : x = b
    · subst j; simp [i]
    · simp [i, j]

theorem ne_of {c : Connected G} {a b : V} (h : dst c v a = dst c v b + 1) : a ≠ b := fun e => by rw [e] at h; omega

theorem In.reach {c : Connected G} (h : In c v B E) : Reach G B E := by
  induction h with
  | refl => exact .refl _
  | tail _ e _ two ih => exact reach_trans ih (reach_step (Cut.mv_step e two))

/-- Weight of a board seen from `v`. -/
noncomputable def wt (G : Graph V) (c : Connected G) (D : Nat) (v : V) (E : Board V) : Nat :=
  total G.verts fun x => E x * 2 ^ (D - dst c v x)

theorem wt_single (c : Connected G) (D : Nat) (v x : V) (m : Nat) : wt G c D v (single x m) = m * 2 ^ (D - dst c v x) := by
  unfold wt single
  refine Eq.trans (total_congr fun y _ => ?_) (total_ite_eq G.nodup (G.complete x) _)
  by_cases k : y = x
  · subst k; simp
  · simp [k]

theorem wt_add (c : Connected G) (D : Nat) (v : V) (A C : Board V) : wt G c D v (addBoard A C) = wt G c D v A + wt G c D v C := by
  unfold wt addBoard; rw [← total_add]; exact total_congr fun _ _ => Nat.add_mul _ _ _

/-- Exchange: a move toward `v` keeps the weight. -/
theorem wt_mv (c : Connected G) (le : ∀ x, dst c v x ≤ D) {a b : V} (h : dst c v a = dst c v b + 1) (E : Board V) (two : 2 ≤ E a) :
    wt G c D v (Cut.mv a b E) = wt G c D v E := by
  have ne := ne_of h
  have e : addBoard (Cut.mv a b E) (single a 2) = addBoard E (single b 1) := by
    funext x; unfold addBoard; rw [mv_at ne]; unfold single
    by_cases i : x = a
    · subst i; simp [ne]; omega
    · by_cases j : x = b
      · subst j; simp [i]
      · simp [i, j]
  have w := congrArg (wt G c D v) e
  rw [wt_add, wt_add, wt_single, wt_single] at w
  have p : 2 ^ (D - dst c v b) = 2 * 2 ^ (D - dst c v a) := by
    have := le a
    rw [show D - dst c v b = (D - dst c v a) + 1 by omega, Nat.pow_succ]; omega
  omega

theorem In.weight {c : Connected G} (le : ∀ x, dst c v x ≤ D) (h : In c v B E) : wt G c D v E = wt G c D v B := by
  induction h with
  | refl => rfl
  | tail _ _ d two ih => rw [wt_mv c le d _ two, ih]

/-- **Pay only for what is used.** Anything below `E` is covered by a part of `B` of no larger weight. -/
theorem In.pay {c : Connected G} (le : ∀ x, dst c v x ≤ D) (h : In c v B E) : ∀ Y : Board V, leBoard Y E →
    ∃ W, leBoard W B ∧ CoversDist G W Y ∧ wt G c D v W ≤ wt G c D v Y := by
  induction h with
  | refl => exact fun Y l => ⟨Y, l, ⟨Y, .refl _, fun _ => Nat.le_refl _⟩, Nat.le_refl _⟩
  | @tail E a b _ e d two ih =>
    intro Y l
    have ne := ne_of d
    have la := l a; have lb := l b
    rw [mv_at ne] at la lb
    simp only [ite_true] at la
    simp only [Ne.symm ne, ite_false, ite_true] at lb
    have lx : ∀ x, x ≠ a → x ≠ b → Y x ≤ E x := fun x i j => by have := l x; rw [mv_at ne] at this; simpa [i, j] using this
    by_cases k : Y b ≤ E b
    · exact ih Y fun x => by
        by_cases i : x = a
        · subst i; omega
        · by_cases j : x = b
          · subst j; exact k
          · exact lx x i j
    · let Y0 : Board V := fun x => if x = a then Y a + 2 else if x = b then Y b - 1 else Y x
      obtain ⟨W, wl, wc, ww⟩ := ih Y0 fun x => by
        show (if x = a then Y a + 2 else if x = b then Y b - 1 else Y x) ≤ E x
        by_cases i : x = a
        · subst i; simp; omega
        · by_cases j : x = b
          · subst j; simp [i]; omega
          · simp [i, j]; exact lx x i j
      have y2 : 2 ≤ Y0 a := by simp [Y0]
      have back : Cut.mv a b Y0 = Y := by
        funext x; rw [mv_at ne]
        by_cases i : x = a
        · subst i; simp [Y0]
        · by_cases j : x = b
          · subst j; simp [Y0, i]; omega
          · simp [Y0, i, j]
      refine ⟨W, wl, Odd.covers_trans wc ⟨_, reach_step (Cut.mv_step e y2), fun x => by rw [back]; exact Nat.le_refl _⟩, ?_⟩
      rw [← back, wt_mv c le d Y0 y2]; exact ww

theorem mass_le_wt (c : Connected G) (D : Nat) (v : V) (W : Board V) : mass G W ≤ wt G c D v W :=
  total_le_total fun _ _ => Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))

/-- **Cheap delivery.** If inward moves put `t` pebbles on `v`, some part of `B` with at most `t * 2^D` pebbles does so. -/
theorem In.cheap {c : Connected G} (le : ∀ x, dst c v x ≤ D) (h : In c v B E) {t : Nat} (ht : t ≤ E v) :
    ∃ W, leBoard W B ∧ Delivers G W v t ∧ mass G W ≤ t * 2 ^ D := by
  obtain ⟨W, wl, ⟨Z, z, zl⟩, ww⟩ := h.pay le (single v t) fun x => by
    unfold single; split
    · rename_i i; subst i; exact ht
    · exact Nat.zero_le _
  refine ⟨W, wl, ⟨Z, z, by have := zl v; simpa [single] using this⟩, Nat.le_trans (mass_le_wt c D v W) (Nat.le_trans ww ?_)⟩
  rw [wt_single]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

/-- Inward moves can go on until every other site holds at most one pebble. -/
theorem settle (c : Connected G) (v : V) (B : Board V) : ∃ E, In c v B E ∧ ∀ x, x ≠ v → E x ≤ 1 := by
  have go : ∀ m (E : Board V), mass G E ≤ m → In c v B E → ∃ E, In c v B E ∧ ∀ x, x ≠ v → E x ≤ 1 := by
    intro m
    induction m with
    | zero =>
      intro E l h
      refine ⟨E, h, fun x _ => ?_⟩
      have := le_total_of_mem (f := E) (G.complete x)
      change E x ≤ mass G E at this; omega
    | succ m ih =>
      intro E l h
      by_cases d : ∀ x, x ≠ v → E x ≤ 1
      · exact ⟨E, h, d⟩
      · obtain ⟨x, xv, x2⟩ : ∃ x, x ≠ v ∧ 2 ≤ E x := Classical.byContradiction fun no =>
          d fun x i => Nat.le_of_not_lt fun j => no ⟨x, i, j⟩
        have pos : dst c v x ≠ 0 := fun e => xv (dst_zero c e)
        obtain ⟨w, wd, wa⟩ := closer c (v := v) (u := x) (j := dst c v x - 1) (by omega)
        have h2 := In.tail h wa (by omega) x2
        refine ih _ ?_ h2
        have ne : x ≠ w := fun e => by rw [e] at pos wd; omega
        have e : addBoard (Cut.mv x w E) (single x 2) = addBoard E (single w 1) := by
          funext y; unfold addBoard; rw [mv_at ne]; unfold single
          by_cases i : y = x
          · subst i; simp [ne]; omega
          · by_cases j : y = w
            · subst j; simp [i]
            · simp [i, j]
        have := congrArg (mass G) e
        rw [mass_add, mass_add, mass_single, mass_single] at this
        omega
  exact go _ B (Nat.le_refl _) .refl
end Inward
#print axioms Inward.In.cheap
#print axioms Inward.In.weight
#print axioms Inward.settle
