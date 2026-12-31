import CutLaw
/- Spare pairs. If a graph has the two-pebbling property then every extra 2j of score leaves
   j unused pairs next to a double win. No bound on diameter, degree or order; no symmetry. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven
namespace Spare
variable {V : Type} [DecidableEq V] {G : Graph V} {B C W : Board V} {r y : V}
set_option autoImplicit false
set_option linter.unusedSectionVars false

def score (G : Graph V) (B : Board V) : Nat := mass G B + supportSize G B

theorem score_eq (B : Board V) : score G B = total G.verts fun v => B v + if 0 < B v then 1 else 0 := by
  unfold score; rw [support_count, total_add]; rfl

/-- A change at one site changes a site sum by that site's term only. -/
theorem total_one_site (f g : V → Nat) (y : V) (off : ∀ v, v ≠ y → f v = g v) :
    total G.verts f + g y = total G.verts g + f y := by
  have a := total_ite_eq G.nodup (G.complete y) (g y)
  have b := total_ite_eq G.nodup (G.complete y) (f y)
  rw [← a, ← b, ← total_add, ← total_add]
  apply total_congr; intro v _
  by_cases e : v = y
  · subst e; simp; omega
  · simp [e, off v e]

theorem stuck {A Z : Board V} (h : Reach G A Z) (low : ∀ v, A v ≤ 1) : Z = A := by
  induction h with
  | refl => rfl
  | tail _ s ih =>
    obtain ⟨u, _, _, two, _⟩ := s
    rw [ih] at two; have := low u; omega

theorem has_pair {A : Board V} {u : V} (h : Delivers G A u 2) : ∃ v, 2 ≤ A v := by
  apply Classical.byContradiction; intro no
  have low : ∀ v, A v ≤ 1 := fun v => by
    have : ¬ 2 ≤ A v := fun t => no ⟨v, t⟩
    omega
  obtain ⟨Z, p, z⟩ := h
  rw [stuck p low] at z; have := low u; omega

/-- **Exchange.** A single pebble at `y` is either never needed, or a second pebble there frees a
whole pair somewhere else. -/
theorem exchange {A X Z : Board V} (ay : A y = 0) (h : Reach G X Z) (hx : X = addBoard A (single y 1)) :
    (∃ Z', Z' y = 0 ∧ Z = addBoard Z' (single y 1) ∧ Reach G A Z') ∨
    ∃ A1, leBoard A1 A ∧ (∃ v, A1 v + 2 ≤ A v) ∧ CoversDist G (addBoard A1 (single y 2)) Z := by
  induction h with
  | refl => exact .inl ⟨A, ay, hx, .refl _⟩
  | @tail Y Z p s ih =>
    rcases ih with ⟨Y', y0, e, q⟩ | ⟨A1, le, pr, Q, q, ql⟩
    · obtain ⟨u, v, adj, two, du, dv, rest⟩ := s
      have uy : u ≠ y := by
        intro t; subst t; rw [e] at two; simp [addBoard, single, y0] at two
      have yu : Y' u = Y u := by rw [e]; simp [addBoard, single, uy]
      by_cases vy : v = y
      · subst vy
        let K : Board V := fun w => if w = v then 0 else Z w
        have ek : addBoard K (single u 2) = Y' := by
          funext w
          by_cases i : w = v
          · subst i; simp [K, addBoard, single, y0, Ne.symm uy]
          by_cases j : w = u
          · subst j; simp [K, addBoard, single, i]; omega
          · have := rest w j i
            have t : Y w = Y' w := by rw [e]; simp [addBoard, single, i]
            simp [K, addBoard, single, i, j]; omega
        have cov : CoversDist G A (addBoard K (single u 2)) := by rw [ek]; exact ⟨_, q, leBoard_refl _⟩
        obtain ⟨A1, A2, le, c1, c2⟩ := (coversDist_split G A K (single u 2)).mp cov
        obtain ⟨x, hx2⟩ := has_pair (delivers_iff_coversDist_single.mpr c2)
        refine .inr ⟨A1, fun w => ?_, ⟨x, ?_⟩, ?_⟩
        · have := le w; simp only [addBoard] at this; omega
        · have := le x; simp only [addBoard] at this; omega
        · have ez : Z = addBoard K (single v 2) := by
            funext w
            by_cases i : w = v
            · subst i
              have : Y w = 1 := by rw [e]; simp [addBoard, single, y0]
              simp [K, addBoard, single]; omega
            · simp [K, addBoard, single, i]
          rw [ez]
          exact coversDist_add G c1 ⟨_, .refl _, leBoard_refl _⟩
      · let Z' : Board V := fun w => if w = y then 0 else Z w
        have zy : Z y = 1 := by
          rw [rest y (Ne.symm uy) (Ne.symm vy), e]; simp [addBoard, single, y0]
        refine .inl ⟨Z', by simp [Z'], ?_, .tail q ⟨u, v, adj, by omega, ?_, ?_, ?_⟩⟩
        · funext w; by_cases i : w = y
          · subst i; simp [Z', addBoard, single, zy]
          · simp [Z', addBoard, single, i]
        · simp [Z', uy]; omega
        · have : Y' v = Y v := by rw [e]; simp [addBoard, single, vy]
          simp [Z', vy]; omega
        · intro w a b
          by_cases i : w = y
          · subst i; simp [Z', y0]
          · have : Y' w = Y w := by rw [e]; simp [addBoard, single, i]
            simp [Z', i, rest w a b, this]
    · obtain ⟨F, fr, fl⟩ := reach_mono G ql (reach_step s)
      exact .inr ⟨A1, le, pr, F, reach_trans q fr, fl⟩

theorem pair_single (A : Board V) (y : V) (k : Nat) :
    pairSum G (addBoard A (single y k)) + A y / 2 = pairSum G A + (A y + k) / 2 := by
  have := total_one_site (G := G) (fun v => addBoard A (single y k) v / 2) (fun v => A v / 2) y
    (fun v n => by simp [addBoard, single, n])
  simpa [pairSum, addBoard, single] using this

theorem gap {A A1 : Board V} (le : leBoard A1 A) {v : V} (h : A1 v + 2 ≤ A v) :
    mass G A1 + 2 ≤ mass G A ∧ pairSum G A1 + 1 ≤ pairSum G A := by
  have s : leBoard (addBoard A1 (single v 2)) A := fun w => by
    have := le w
    by_cases i : w = v
    · subst i; simp [addBoard, single]; omega
    · simp [addBoard, single, i]; omega
  have m := mass_mono G s
  rw [mass_add, mass_single] at m
  have p : pairSum G (addBoard A1 (single v 2)) ≤ pairSum G A :=
    total_le_total fun w _ => Nat.div_le_div_right (s w)
  have := pair_single (G := G) A1 v 2
  omega

/-- On a flat board a double win can be rearranged, without more pairs, so that it uses each pile
of two completely or not at all. -/
theorem settle : ∀ m W, mass G W = m → leBoard W C → Delivers G W r 2 →
    ∃ W', leBoard W' C ∧ Delivers G W' r 2 ∧ pairSum G W' ≤ pairSum G W ∧ ∀ v, C v = 2 → W' v ≠ 1 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
  intro W hm le w
  by_cases done : ∀ v, C v = 2 → W v ≠ 1
  · exact ⟨W, le, w, Nat.le_refl _, done⟩
  have ⟨y, cy, wy⟩ : ∃ y, C y = 2 ∧ W y = 1 := by
    apply Classical.byContradiction; intro no
    exact done fun v a b => no ⟨v, a, b⟩
  by_cases yr : y = r
  · subst yr
    obtain ⟨v, hv⟩ := has_pair w
    have big : 1 ≤ pairSum G W := Nat.le_trans (by omega) (le_total_of_mem (f := fun v => W v / 2) (G.complete v))
    have one : pairSum G (single y 2) = 1 := by
      have := total_ite_eq G.nodup (G.complete y) 1
      rw [← this]; apply total_congr; intro v _
      by_cases i : v = y <;> simp [single, i]
    refine ⟨single y 2, fun v => ?_, ⟨_, .refl _, by simp [single]⟩, by omega, fun v _ => ?_⟩
    · by_cases i : v = y <;> simp [single, i, cy]
    · by_cases i : v = y <;> simp [single, i]
  let A : Board V := fun v => if v = y then 0 else W v
  have aw : W = addBoard A (single y 1) := by
    funext v; by_cases i : v = y
    · subst i; simp [A, addBoard, single, wy]
    · simp [A, addBoard, single, i]
  have ay : A y = 0 := by simp [A]
  have ma : mass G A + 1 = m := by rw [← hm, aw, mass_add, mass_single]
  have pa : pairSum G A = pairSum G W := by
    have := pair_single (G := G) A y 1; rw [← aw, ay] at this; omega
  have ale : leBoard A C := fun v => by
    by_cases i : v = y
    · simp [A, i]
    · simpa [A, i] using le v
  obtain ⟨Z, p, z⟩ := w
  rcases exchange ay p aw with ⟨Z', _, e, q⟩ | ⟨A1, l1, ⟨v, hv⟩, Q, q, ql⟩
  · have : Delivers G A r 2 := ⟨Z', q, by rw [e] at z; simpa [addBoard, single, Ne.symm yr] using z⟩
    obtain ⟨W', a, b, c, d⟩ := ih (m-1) (by omega) A (by omega) ale this
    exact ⟨W', a, b, by omega, d⟩
  · have ⟨g1, g2⟩ := gap (G := G) l1 hv
    have a1y : A1 y = 0 := by have := l1 y; omega
    have p1 := pair_single (G := G) A1 y 2
    rw [a1y] at p1
    have m1 : mass G (addBoard A1 (single y 2)) = mass G A1 + 2 := by rw [mass_add, mass_single]
    obtain ⟨W', a, b, c, d⟩ := ih (mass G A1 + 2) (by omega) (addBoard A1 (single y 2)) m1
      (fun v => by
        by_cases i : v = y
        · subst i; simp [addBoard, single, a1y, cy]
        · have := l1 v; have := ale v; simp [addBoard, single, i]; omega)
      ⟨Q, q, Nat.le_trans z (ql r)⟩
    exact ⟨W', a, b, by omega, d⟩

/-- Lower `j` piles of two to one. -/
theorem lower (flat : ∀ v, C v ≤ 2) : ∀ j, j ≤ pairSum G C →
    ∃ D, leBoard D C ∧ pairSum G D + j = pairSum G C ∧ score G D + j = score G C := by
  intro j
  induction j with
  | zero => intro _; exact ⟨C, leBoard_refl _, rfl, rfl⟩
  | succ j ih =>
    intro h
    obtain ⟨D, le, p, s⟩ := ih (by omega)
    have ⟨v, hv⟩ : ∃ v, 2 ≤ D v := by
      apply Classical.byContradiction; intro no
      have : pairSum G D = 0 := total_zero_of_all_zero fun v _ => by
        have : ¬ 2 ≤ D v := fun t => no ⟨v, t⟩
        omega
      omega
    have dv : D v = 2 := by have := le v; have := flat v; omega
    let E : Board V := fun w => if w = v then 1 else D w
    refine ⟨E, fun w => ?_, ?_, ?_⟩
    · have := le w; by_cases i : w = v
      · subst i; simp [E]; omega
      · simpa [E, i] using this
    · have := total_one_site (G := G) (fun w => E w / 2) (fun w => D w / 2) v (fun w n => by simp [E, n])
      have ev : E v = 1 := by simp [E]
      simp only [ev, dv] at this
      unfold pairSum at p ⊢; omega
    · have := total_one_site (G := G) (fun w => E w + if 0 < E w then 1 else 0)
        (fun w => D w + if 0 < D w then 1 else 0) v (fun w n => by simp [E, n])
      have ev : E v = 1 := by simp [E]
      rw [score_eq] at s ⊢
      simp only [ev, dv, Nat.zero_lt_one, Nat.zero_lt_two, ite_true] at this
      omega

theorem flat_score (flat : ∀ v, C v ≤ 2) : score G C = 2 * supportSize G C + pairSum G C := by
  rw [score_eq, support_count]
  unfold pairSum mass
  rw [← total_scale_left, ← total_add]
  apply total_congr; intro v _
  have := flat v
  split <;> omega

theorem support_le (B : Board V) : supportSize G B ≤ G.order := by
  rw [support_count, show G.order = mass G (fun _ => 1) from Seven.total_one.symm]
  exact mass_mono G fun v => by split <;> omega

/-- **Spare pairs.** -/
theorem spare {f : Nat} (size : G.order ≤ f) (tp : HasRootedStdTPP G r f 2) :
    ∀ j B, 2 * f + 1 + 2 * j ≤ score G B →
      ∃ W R, leBoard (addBoard W R) B ∧ Delivers G W r 2 ∧ j ≤ pairSum G R := by
  classical
  intro j
  induction j with
  | zero => intro B h; exact ⟨B, fun _ => 0, fun v => by simp [addBoard], tp B h, by omega⟩
  | succ j ih =>
    intro B h
    by_cases tall : ∃ v, 3 ≤ B v
    · obtain ⟨v, hv⟩ := tall
      let B0 : Board V := fun w => if w = v then B v - 2 else B w
      have := total_one_site (G := G) (fun w => B0 w + if 0 < B0 w then 1 else 0)
        (fun w => B w + if 0 < B w then 1 else 0) v (fun w n => by simp [B0, n])
      have s : score G B0 + 2 = score G B := by
        rw [score_eq, score_eq]
        have a : 0 < B v := by omega
        have b : 0 < B v - 2 := by omega
        have ev : B0 v = B v - 2 := by simp [B0]
        simp only [ev, a, b, ite_true] at this
        omega
      obtain ⟨W, R, le, w, p⟩ := ih B0 (by omega)
      refine ⟨W, addBoard R (single v 2), fun u => ?_, w, ?_⟩
      · have := le u
        by_cases i : u = v
        · subst i; simp [B0, addBoard, single] at this ⊢; omega
        · simp [B0, addBoard, single, i] at this ⊢; omega
      · have := pair_single (G := G) R v 2; omega
    have flat : ∀ v, B v ≤ 2 := fun v => by
      have : ¬ 3 ≤ B v := fun t => tall ⟨v, t⟩
      omega
    have fs := flat_score (G := G) flat
    have sl := support_le (G := G) B
    obtain ⟨D, dl, dp, ds⟩ := lower (G := G) flat (j+1) (by omega)
    have w := tp D (show 2 * f + 1 ≤ score G D by omega)
    obtain ⟨W, wl, ww, wp, full⟩ := settle _ D rfl dl w
    refine ⟨W, fun v => if B v = 2 ∧ W v = 0 then 2 else 0, fun v => ?_, ww, ?_⟩
    · have := wl v
      simp only [addBoard]; split <;> omega
    · have : pairSum G B ≤ pairSum G W + pairSum G (fun v => if B v = 2 ∧ W v = 0 then 2 else 0) := by
        unfold pairSum
        rw [← total_add]
        apply total_le_total; intro v _
        have a := flat v; have b := wl v; have c := full v
        by_cases t : B v = 2
        · have := c t
          by_cases z : W v = 0
          · simp [t, z]
          · simp [t, z]; omega
        · have : B v / 2 = 0 := by omega
          omega
      omega

end Spare
#print axioms Spare.exchange
#print axioms Spare.settle
#print axioms Spare.spare
