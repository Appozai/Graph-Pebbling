import CertBase
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace Cert
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V}

open Classical in
/-- The two-pebbling score bound for dyadic certificates.
`l` is a level function, `E u` bounds the levels of the neighbors of `u`. -/
theorem dyadic (c : Connected G) {l E : V → Nat} (lip : ∀ u w, G.adj u w → l w ≤ l u + 1)
    (up : ∀ u w, G.adj u w → l w ≤ E u) {o r : V} (z : l o = 0)
    (S : V → Prop) (nr : ¬ S r) :
    2 * 2 ^ l r + 2 * sites G S ≤
      2 * piRooted G c r 1 + 1 + mass G (fun v => if S v then 2 ^ E v - 2 ^ l v else 0) := by
  by_cases same : o = r
  · subst o
    have a : sites G S + 1 ≤ G.order := by
      rw [← sites_eq (G := G) r, sites_apart (fun v s (e : v = r) => nr (e ▸ s))]
      rw [← Seven.total_one (G := G)]
      apply total_le_total; intro v _; split <;> omega
    have := piRooted_ge_order G c r
    rw [z]; omega
  let l' : V → Nat := fun v => if v = o then 0 else max (l v) 1
  have lo : l' o = 0 := by simp [l']
  have ln : ∀ v, v ≠ o → l' v = max (l v) 1 := fun v h => by simp [l', h]
  have lip' : ∀ u w, G.adj u w → l' w ≤ l' u + 1 := by
    intro u w e
    by_cases b : w = o
    · subst w; omega
    rw [ln w b]
    by_cases a : u = o
    · subst u; have := lip _ _ e; omega
    rw [ln u a]; have := lip _ _ e; omega
  obtain ⟨U, hU⟩ : ∃ U : V → Prop, ∀ v, U v ↔ v ≠ o ∧ v ≠ r ∧ ∀ w, G.adj v w → l' w ≤ l' v :=
    ⟨_, fun _ => Iff.rfl⟩
  have low := level_bound c lip' lo same U (fun v h => (hU v).mp h)
  have rise : ∀ v, S v → v ≠ o → ¬ U v → 2 ≤ 2 ^ E v - 2 ^ l v := by
    intro v s no nu
    have nrv : v ≠ r := fun h => nr (h ▸ s)
    obtain ⟨w, e, gt⟩ : ∃ w, G.adj v w ∧ l' v < l' w := by
      apply Classical.byContradiction; intro none
      exact nu ((hU v).mpr ⟨no, nrv, fun w e => Nat.le_of_not_lt fun t => none ⟨w, e, t⟩⟩)
    have wo : w ≠ o := fun h => by rw [h, lo] at gt; omega
    rw [ln v no, ln w wo] at gt
    have a := lip v w e
    have b := up v w e
    have one : 1 ≤ l v := by omega
    have p : 2 ^ (l v + 1) ≤ 2 ^ E v := Nat.pow_le_pow_right (by decide) (by omega)
    have q : 2 ^ 1 ≤ 2 ^ l v := Nat.pow_le_pow_right (by decide) one
    rw [Nat.pow_succ] at p; omega
  have top : 2 ^ l r ≤ 2 ^ l' r := by
    rw [ln r (Ne.symm same)]; exact Nat.pow_le_pow_right (by decide) (by omega)
  -- the generic count, with an allowance `x` at `o` and a possible gain at `p`
  have count : ∀ (x : Nat) (p : V) (y : Nat),
      (2 ≤ x + if S o then 2 ^ E o - 2 ^ l o else 0) →
      (y = 0 ∨ (y = 1 ∧ p ≠ o ∧ U p ∧ (S p → 1 ≤ 2 ^ E p - 2 ^ l p))) →
      2 * sites G S + y ≤ 2 * sites G U + mass G (fun v => if S v then 2 ^ E v - 2 ^ l v else 0) + x := by
    intro x p y hx hy
    have t : mass G (fun v => 2 * (if S v then 1 else 0) + if v = p then y else 0) ≤
        mass G (fun v => (2 * (if U v then 1 else 0) + if S v then 2 ^ E v - 2 ^ l v else 0) +
          if v = o then x else 0) := by
      apply total_le_total
      intro v _
      by_cases a : v = o
      · subst v
        have yo : (if o = p then y else 0) = 0 := by
          rcases hy with h | h
          · simp [h]
          · exact ite_eq_right fun t => h.2.1 t.symm
        rw [yo, ite_eq_left rfl]
        by_cases s : S o <;> simp only [s, ite_true, ite_false] at hx ⊢ <;> omega
      rw [ite_eq_right a]
      by_cases vp : v = p
      · subst v
        rcases hy with h | ⟨h, _, u, g⟩
        · subst y
          by_cases s : S p
          · by_cases u : U p
            · simp only [s, u, ite_true]; omega
            · have := rise p s a u
              simp only [s, u, ite_true, ite_false]; omega
          · simp only [s, ite_false, ite_true]; omega
        · by_cases s : S p
          · have := g s
            simp only [s, u, ite_true]; omega
          · simp only [s, u, ite_true, ite_false]; omega
      rw [ite_eq_right vp]
      by_cases s : S v
      · by_cases u : U v
        · simp only [s, u, ite_true]; omega
        · have := rise v s a u
          simp only [s, u, ite_true, ite_false]; omega
      · simp only [s, ite_false]; omega
    unfold mass at t
    rw [total_add, total_add, total_add, total_scale_left, total_scale_left,
      total_ite_eq G.nodup (G.complete p), total_ite_eq G.nodup (G.complete o)] at t
    exact t
  by_cases eo : 1 ≤ E o
  · have p : 2 ^ 1 ≤ 2 ^ E o := Nat.pow_le_pow_right (by decide) eo
    by_cases s : S o
    · have := count 1 o 0 (by rw [ite_eq_left s, z]; omega) (.inl rfl)
      omega
    · -- an unused centre leaves its whole allowance
      have t : mass G (fun v => 2 * (if S v then 1 else 0)) ≤
          mass G (fun v => 2 * (if U v then 1 else 0) + if S v then 2 ^ E v - 2 ^ l v else 0) := by
        apply total_le_total
        intro v _
        by_cases sv : S v
        · have a : v ≠ o := fun h => s (h ▸ sv)
          by_cases u : U v
          · simp only [sv, u, ite_true]; omega
          · have := rise v sv a u
            simp only [sv, u, ite_true, ite_false]; omega
        · simp only [sv, ite_false]; omega
      unfold mass at t
      rw [total_add, total_scale_left, total_scale_left] at t
      change 2 * sites G S ≤ 2 * sites G U + mass G _ at t
      omega
  have flat : ∀ w, G.adj o w → l w = 0 := fun w e => by have := up o w e; omega
  by_cases lr : l r = 0
  · have := count 2 o 0 (by omega) (.inl rfl)
    have e : l' r = 1 := by rw [ln r (Ne.symm same), lr]; rfl
    rw [e] at low; rw [lr]; omega
  obtain ⟨d, q⟩ := c o r
  obtain ⟨p, w, e, lp, lw⟩ := crossing q z lr
  have po : p ≠ o := fun h => lw (flat w (h ▸ e))
  have pr : p ≠ r := fun h => lr (h ▸ lp)
  have up1 : U p := by
    refine (hU p).mpr ⟨po, pr, fun v f => ?_⟩
    by_cases vo : v = o
    · subst v; omega
    rw [ln v vo, ln p po]; have := lip _ _ f; omega
  have := count 2 p 1 (by omega) (.inr ⟨rfl, po, up1, fun _ => by
    have a := up p w e
    have b : 2 ^ 1 ≤ 2 ^ E p := Nat.pow_le_pow_right (by decide) (by omega)
    rw [lp]; omega⟩)
  omega

/-- Finite sums over an initial segment. -/
def sm : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sm n f + f n

theorem sm_le {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) : sm n f ≤ sm n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have a := ih fun i t => h i (by omega)
    have b := h n (by omega)
    show sm n f + f n ≤ sm n g + g n
    omega

theorem sm_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) : sm n f = sm n g :=
  Nat.le_antisymm (sm_le fun i t => Nat.le_of_eq (h i t)) (sm_le fun i t => Nat.le_of_eq (h i t).symm)

theorem sm_add (n : Nat) (f g : Nat → Nat) : sm n (fun i => f i + g i) = sm n f + sm n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sm, ih]; omega

theorem sm_mul (n a : Nat) (f : Nat → Nat) : sm n (fun i => a * f i) = a * sm n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sm, ih, Nat.mul_add]

theorem sm_const (n a : Nat) : sm n (fun _ => a) = n * a := by
  induction n with
  | zero => simp [sm]
  | succ n ih => simp only [sm, ih, Nat.succ_mul]

theorem sm_mass (n : Nat) (f : Nat → V → Nat) :
    sm n (fun i => mass G (f i)) = mass G (fun v => sm n (fun i => f i v)) := by
  induction n with
  | zero => exact (total_zero_of_all_zero fun _ _ => rfl).symm
  | succ n ih => simp only [sm, ih]; exact (total_add _ _ _).symm

theorem sm_count (n b a : Nat) : sm n (fun i => if b + i + 1 ≤ a then 1 else 0) = min n (a - b) := by
  induction n with
  | zero => simp [sm]
  | succ n ih => simp only [sm, ih]; split <;> omega

/-- The last threshold `t, 2t, 4t, ...` below `x`. -/
def lev (t x : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if 2 ^ k * t ≤ x then k + 1 else lev t x k

theorem lev_le (t x k : Nat) : lev t x k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => simp only [lev]; split <;> omega

theorem lev_spec {t x k m : Nat} (h : lev t x k = m + 1) : 2 ^ m * t ≤ x := by
  induction k with
  | zero => simp [lev] at h
  | succ k ih =>
    simp only [lev] at h
    split at h
    · have : k = m := by omega
      subst this; assumption
    · exact ih h

theorem lev_ge {t x k i : Nat} (h : i < k) (p : 2 ^ i * t ≤ x) : i + 1 ≤ lev t x k := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [lev]; split
    · omega
    · rename_i n
      have : i ≠ k := fun e => n (e ▸ p)
      exact ih (by omega)

theorem lev_mono {t x y : Nat} (k : Nat) (h : x ≤ y) : lev t x k ≤ lev t y k := by
  cases e : lev t x k with
  | zero => omega
  | succ m =>
    have := lev_le t x k
    exact lev_ge (by omega) (Nat.le_trans (lev_spec e) h)

theorem lev_double {t x y : Nat} (k : Nat) (h : y ≤ 2 * x) : lev t y k ≤ lev t x k + 1 := by
  cases e : lev t y k with
  | zero => omega
  | succ m =>
    have le := lev_le t y k
    have s := lev_spec e
    cases m with
    | zero => omega
    | succ m =>
      rw [Nat.pow_succ, Nat.mul_right_comm] at s
      have := lev_ge (t := t) (x := x) (k := k) (i := m) (by omega) (by omega)
      omega

theorem lev_zero {t x : Nat} (k : Nat) (h : x < t) : lev t x k = 0 := by
  cases e : lev t x k with
  | zero => rfl
  | succ m =>
    have s := lev_spec e
    have := Nat.mul_le_mul_right t (Nat.pow_pos (n := m) (show 0 < 2 by decide))
    omega

theorem lev_pow (t x k : Nat) :
    2 ^ lev t x (k + 1) = 2 ^ lev t x k + 2 ^ k * (if 2 ^ k * t ≤ x then 1 else 0) := by
  by_cases h : 2 ^ k * t ≤ x
  · have full : lev t x k = k := by
      cases k with
      | zero => rfl
      | succ k =>
        have a := lev_le t x (k + 1)
        have b := lev_ge (t := t) (x := x) (k := k + 1) (i := k) (by omega) (by
          rw [Nat.pow_succ, Nat.mul_right_comm] at h; omega)
        omega
    simp only [lev, h, ite_true, full, Nat.pow_succ]; omega
  · simp [lev, h]

/-- Rounding is exact on average. -/
theorem average (C : Nat) : ∀ k a, C ≤ 2 ^ k * a →
    sm C (fun i => 2 ^ lev (C + i + 1) (2 ^ k * a) k) = min (2 ^ k * a) (2 ^ k * C) := by
  have gen : ∀ k j a, C ≤ 2 ^ (k + j) * a →
      sm C (fun i => 2 ^ lev (C + i + 1) (2 ^ (k + j) * a) k) = min (2 ^ (k + j) * a) (2 ^ k * C) := by
    intro k
    induction k with
    | zero =>
      intro j a h
      simp only [lev, Nat.pow_zero, sm_const, Nat.one_mul, Nat.mul_one]; omega
    | succ k ih =>
      intro j a h
      have e : k + 1 + j = k + (j + 1) := by omega
      rw [e] at h ⊢
      have x := ih (j + 1) a h
      rw [sm_congr (fun i _ => lev_pow (C + i + 1) (2 ^ (k + (j + 1)) * a) k), sm_add, x, sm_mul]
      have q : 2 ^ (k + (j + 1)) * a = 2 ^ k * (2 ^ (j + 1) * a) := by rw [Nat.pow_add, Nat.mul_assoc]
      have pk : 0 < 2 ^ k := Nat.pow_pos (by decide)
      have r : sm C (fun i => if 2 ^ k * (C + i + 1) ≤ 2 ^ (k + (j + 1)) * a then 1 else 0) =
          min C (2 ^ (j + 1) * a - C) := by
        rw [← sm_count]
        apply sm_congr
        intro i _
        rw [q]
        by_cases t : C + i + 1 ≤ 2 ^ (j + 1) * a
        · rw [ite_eq_left t, ite_eq_left (Nat.mul_le_mul_left _ t)]
        · rw [ite_eq_right t, ite_eq_right fun s => t (Nat.le_of_mul_le_mul_left s pk)]
      rw [r, q, Nat.pow_succ 2 k]
      rw [show 2 ^ k * 2 * C = 2 * (2 ^ k * C) by rw [Nat.mul_assoc, Nat.mul_left_comm]]
      generalize 2 ^ (j + 1) * a = y
      rcases Nat.le_total y C with t | t
      · rw [show min C (y - C) = 0 by omega]
        have := Nat.mul_le_mul_left (2 ^ k) t
        omega
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le t
        rw [show C + d - C = d by omega]
        rcases Nat.le_total C d with s | s
        · rw [Nat.min_eq_left s]
          have := Nat.mul_le_mul_left (2 ^ k) s
          rw [Nat.mul_add]; omega
        · rw [Nat.min_eq_right s]
          have := Nat.mul_le_mul_left (2 ^ k) s
          rw [Nat.mul_add]; omega
  intro k a h
  have := gen k 0 a h
  exact this

end Cert
#print axioms Cert.dyadic
#print axioms Cert.average
