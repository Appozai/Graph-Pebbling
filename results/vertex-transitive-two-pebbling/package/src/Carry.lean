import OddCycle
/- Carrying one pebble along a shortest occupied route, and repeating it. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven
namespace Carry
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {A : V → Prop} {t : V}

/-- A walk whose vertices after the first all satisfy `A`. -/
inductive Go (G : Graph V) (A : V → Prop) : V → V → Nat → Prop
  | refl (a : V) : Go G A a a 0
  | step {a b c : V} {n : Nat} : G.adj a b → A b → Go G A b c n → Go G A a c (n+1)

theorem Go.trans {a b c : V} {m n : Nat} (p : Go G A a b m) (q : Go G A b c n) : Go G A a c (m+n) := by
  induction p with
  | refl => rw [Nat.zero_add]; exact q
  | @step a b c k e h _ ih => rw [show k + 1 + n = k + n + 1 by omega]; exact .step e h (ih q)

theorem Go.mono {C : V → Prop} (h : ∀ v, A v → C v) {a b : V} {n : Nat} (p : Go G A a b n) : Go G C a b n := by
  induction p with
  | refl => exact .refl _
  | step e i _ ih => exact .step e (h _ i) ih

theorem Go.back {a b : V} {n : Nat} (p : Go G A a b n) : Go G (fun v => A v ∨ v = a) b a n := by
  induction p with
  | refl => exact .refl _
  | @step a b c k e h _ ih =>
    have q : Go G (fun v => A v ∨ v = a) c b k := ih.mono fun v i => i.elim .inl fun j => .inl (j ▸ h)
    exact q.trans (.step (G.symm e) (.inr rfl) (.refl _))

/-- One pebble travels a shortest route; every stop on the way loses one, the start loses two. -/
theorem carry : ∀ n (w : V) (C : Board V), Go G (fun v => A v ∨ v = t) w t n → w ≠ t → 2 ≤ C w →
    (∀ m, m < n → ¬ Go G (fun v => A v ∨ v = t) w t m) →
    (∀ v m, m < n → Go G (fun v => A v ∨ v = t) v t m → A v → v ≠ t → 1 ≤ C v) →
    ∃ (E : Board V) (F : V → Prop), Reach G C E ∧ C t + 1 ≤ E t ∧ sites G F ≤ n ∧ F w ∧
      (∀ v, F v → ∃ m, m ≤ n ∧ Go G (fun v => A v ∨ v = t) v t m) ∧
      (∀ v, ¬ F v → v ≠ t → E v = C v) ∧ C w ≤ E w + 2 ∧ (∀ v, v ≠ w → v ≠ t → C v ≤ E v + 1) := by
  intro n
  induction n with
  | zero => intro w C p ne; cases p; exact (ne rfl).elim
  | succ n ih =>
    intro w C p ne two low occ
    cases p with
    | @step _ b _ _ e h p =>
      have wb : w ≠ b := fun i => G.irrefl w (by rw [← i] at e; exact e)
      let C1 := Cut.mv w b C
      have c1 : ∀ v, C1 v = if v = w then C w - 2 else if v = b then C b + 1 else C v := fun v => by
        show Cut.mv w b C v = _
        unfold Cut.mv
        by_cases i : v = w
        · subst i; simp [wb]
        · by_cases j : v = b
          · subst j; simp [i]
          · simp [i, j]
      have s1 : Reach G C C1 := reach_step (Cut.mv_step e two)
      by_cases bt : b = t
      · subst bt
        refine ⟨C1, fun v => v = w, s1, by rw [c1]; simp [Ne.symm wb], by rw [sites_eq]; omega, rfl,
          fun v i => ⟨1, by omega, by rw [i]; exact .step e h (.refl _)⟩, fun v i j => ?_, ?_, fun v i j => ?_⟩
        · rw [c1]; simp [i, j]
        · rw [c1]; simp; omega
        · rw [c1]; simp [i, j]
      have ab : A b := h.elim id fun i => (bt i).elim
      have cb := occ b n (by omega) p ab bt
      obtain ⟨E, F, r2, et, sf, fb, fd, same, eb, rest⟩ := ih b C1 p bt (by rw [c1]; simp [Ne.symm wb]; omega)
        (fun m l q => low (m+1) (by omega) (.step e h q))
        (fun v m l q av vt => by
          have := occ v m (by omega) q av vt
          have vw : v ≠ w := fun i => low m (by omega) (i ▸ q)
          rw [c1]; simp only [vw, if_false]; split <;> omega)
      have fw : ¬ F w := fun i => by
        obtain ⟨m, l, q⟩ := fd w i
        exact low m (by omega) q
      refine ⟨E, fun v => F v ∨ v = w, reach_trans s1 r2, ?_, ?_, .inr rfl, ?_, ?_, ?_, ?_⟩
      · rw [c1] at et; simpa [Ne.symm ne, Ne.symm bt] using et
      · have := sites_or (G := G) F fun v => v = w
        rw [sites_eq] at this; omega
      · rintro v (i | i)
        · obtain ⟨m, l, q⟩ := fd v i; exact ⟨m, by omega, q⟩
        · exact ⟨n+1, Nat.le_refl _, i ▸ .step e h p⟩
      · intro v i j
        have i1 : ¬ F v := fun k => i (.inl k)
        have i2 : v ≠ w := fun k => i (.inr k)
        have i3 : v ≠ b := fun k => i1 (k ▸ fb)
        rw [same v i1 j, c1]; simp [i2, i3]
      · rw [same w fw ne, c1]; simp; omega
      · intro v i j
        by_cases k : v = b
        · subst k; rw [c1] at eb; simp [i] at eb; omega
        · have := rest v k j; rw [c1] at this; simpa [i, k] using this

/-- **Repeated delivery.** If every good pile keeps a short route to `t` whatever small set `F` is
additionally closed, and the good piles hold more than `m * L` pairs, then `m` pebbles reach `t`. -/
theorem gather {B : Board V} {Q : V → Prop} [DecidablePred Q] {m L : Nat}
    (route : ∀ F : V → Prop, sites G F ≤ m * L → ∀ w, Q w → w ≠ t →
      ∃ n, n ≤ L ∧ Go G (fun v => (B v ≠ 0 ∧ ¬ F v) ∨ v = t) w t n)
    (rich : m * L < total G.verts fun v => if Q v ∧ v ≠ t then B v / 2 else 0) : Delivers G B t m := by
  have go : ∀ i, i ≤ m → ∃ (C : Board V) (F : V → Prop), Reach G B C ∧ i ≤ C t ∧ sites G F ≤ i * L ∧
      (∀ v, ¬ F v → v ≠ t → C v = B v) ∧
      (total G.verts fun v => if Q v ∧ v ≠ t then B v / 2 else 0) ≤
        (total G.verts fun v => if Q v ∧ v ≠ t then C v / 2 else 0) + i * L := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨B, fun _ => False, .refl _, Nat.zero_le _, by
        rw [show sites G (fun _ : V => False) = 0 from total_zero_of_all_zero fun v _ => by simp]; omega,
        fun _ _ _ => rfl, by omega⟩
    | succ i ih =>
      intro le
      obtain ⟨C, F, rc, ct, sf, same, wt⟩ := ih (by omega)
      have il : i * L ≤ m * L := Nat.mul_le_mul_right _ (by omega)
      obtain ⟨w, qw, wt', cw⟩ : ∃ w, Q w ∧ w ≠ t ∧ 2 ≤ C w := by
        apply Classical.byContradiction; intro no
        have ne : 0 < total G.verts fun v => if Q v ∧ v ≠ t then C v / 2 else 0 := by
          have a := Nat.lt_of_le_of_lt il rich
          exact Nat.pos_of_ne_zero fun k => by rw [k] at wt; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le a (by rw [Nat.zero_add] at wt; exact wt))
        have : (total G.verts fun v => if Q v ∧ v ≠ t then C v / 2 else 0) = 0 := total_zero_of_all_zero fun v _ => by
          by_cases h : Q v ∧ v ≠ t
          · have : ¬ 2 ≤ C v := fun k => no ⟨v, h.1, h.2, k⟩
            rw [ite_eq_left h]; omega
          · rw [ite_eq_right h]
        omega
      obtain ⟨n0, n0L, p0⟩ := route F (by omega) w qw wt'
      obtain ⟨n, p, low⟩ := nat_least (Go G (fun v => (B v ≠ 0 ∧ ¬ F v) ∨ v = t) w t) ⟨n0, p0⟩
      have nl : n ≤ L := Nat.le_trans (Nat.le_of_not_lt fun k => low n0 k p0) n0L
      obtain ⟨E, F1, re, et, s1, _, _, sm, ew, ev⟩ := carry n w C p wt' cw low (fun v _ _ _ av vt => by
        rw [same v av.2 vt]; exact Nat.pos_of_ne_zero av.1)
      have ml : (i+1) * L = i * L + L := Nat.succ_mul _ _
      refine ⟨E, fun v => F v ∨ F1 v, reach_trans rc re, by omega, ?_, fun v a b => ?_, ?_⟩
      · have := sites_or (G := G) F F1; omega
      · rw [sm v (fun k => a (.inr k)) b, same v (fun k => a (.inl k)) b]
      · have : (total G.verts fun v => if Q v ∧ v ≠ t then C v / 2 else 0) ≤
            (total G.verts fun v => if Q v ∧ v ≠ t then E v / 2 else 0) + sites G F1 := by
          classical
          unfold sites; rw [← total_add]
          refine total_le_total fun v _ => ?_
          by_cases h : Q v ∧ v ≠ t
          · rw [ite_eq_left h, ite_eq_left h]
            by_cases k : F1 v
            · rw [ite_eq_left k]
              by_cases j : v = w
              · have ew' : C v ≤ E v + 2 := by rw [j]; exact ew
                clear wt
                omega
              · have ev' := ev v j h.2
                clear wt
                omega
            · rw [sm v k h.2]; exact Nat.le_add_right _ _
          · rw [ite_eq_right h, ite_eq_right h]; exact Nat.zero_le _
        omega
  obtain ⟨C, _, rc, ct, _⟩ := go m (Nat.le_refl _)
  exact ⟨C, rc, ct⟩
end Carry
#print axioms Carry.gather
