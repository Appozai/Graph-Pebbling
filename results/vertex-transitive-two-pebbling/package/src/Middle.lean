import Hubs
/- The two-way join. `E` touches both the root's part `P` and the outer part `Q`, so each board can
   choose where to send the pairs on `E`. The cost is f + 2g - 1 + |E|; with `E` empty this is the
   join of two parts that share only one edge. It reaches graphs whose price is above their order. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Spare Linked Chain Root
namespace Middle
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {H : Graph V} {P Q E : V → Prop} {r q : V} {f g c : Nat}

/-- Set aside any number of pairs. -/
theorem take (A : Board V) : ∀ j, j ≤ pairSum H A →
    ∃ X Z, addBoard X Z = A ∧ pairSum H X = j ∧ pairSum H Z + j = pairSum H A := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨fun _ => 0, A, by funext v; simp [addBoard], total_zero_of_all_zero fun _ _ => Nat.zero_div 2, rfl⟩
  | succ j ih =>
    intro h
    obtain ⟨X, Z, e, x, z⟩ := ih (by omega)
    have ⟨v, hv⟩ : ∃ v, 2 ≤ Z v := by
      apply Classical.byContradiction; intro no
      have : pairSum H Z = 0 := total_zero_of_all_zero fun v _ => by
        have : ¬ 2 ≤ Z v := fun t => no ⟨v, t⟩
        omega
      omega
    let Y : Board V := fun w => if w = v then Z v - 2 else Z w
    have ez : addBoard Y (single v 2) = Z := by
      funext w; by_cases i : w = v
      · subst i; simp [Y, addBoard, single]; omega
      · simp [Y, addBoard, single, i]
    refine ⟨addBoard X (single v 2), Y, ?_, ?_, ?_⟩
    · rw [← e, ← ez]; funext w; simp only [addBoard]; omega
    · have := pair_single (G := H) X v 2; omega
    · have := pair_single (G := H) Y v 2; rw [ez] at this; omega

theorem score_add (A T : Board V) : score H A + mass H T ≤ score H (addBoard A T) := by
  have : supportSize H A ≤ supportSize H (addBoard A T) := by
    rw [support_count, support_count]; apply mass_mono H; intro v
    by_cases i : 0 < A v
    · have : 0 < A v + T v := by omega
      simp [addBoard, i, this]
    · simp [i]
  unfold score; rw [mass_add]; omega

theorem support_pos (A : Board V) (h : 0 < mass H A) : 0 < supportSize H A := by
  apply Classical.byContradiction; intro t
  have z : supportSize H A = 0 := by omega
  rw [support_count] at z
  have : mass H A = 0 := total_zero_of_all_zero fun v m => by
    have := le_total_of_mem (f := fun v => if 0 < A v then 1 else 0) m
    unfold mass at z; rw [z] at this
    apply Classical.byContradiction; intro n
    simp [Nat.pos_of_ne_zero n] at this
  omega

theorem score_pairs (A : Board V) : score H A ≤ 2 * pairSum H A + 2 * supportSize H A := by
  rw [score_eq, support_count]; unfold mass pairSum
  rw [← total_scale_left, ← total_scale_left, ← total_add]
  apply total_le_total; intro v _; split <;> omega

theorem mass_pairs (A : Board V) : mass H A ≤ 2 * pairSum H A + supportSize H A := by
  rw [support_count]; unfold mass pairSum
  rw [← total_scale_left, ← total_add]
  apply total_le_total; intro v _; split <;> omega

theorem pairs_mass (A : Board V) : 2 * pairSum H A ≤ mass H A := by
  unfold mass pairSum; rw [← total_scale_left]
  apply total_le_total; intro v _; omega

theorem support_mass (A : Board V) : supportSize H A ≤ mass H A := by
  rw [support_count]; apply mass_mono H; intro v
  show (if 0 < A v then 1 else 0) ≤ A v
  split <;> omega

theorem on_add {S : V → Prop} {A B : Board V} (a : On S A) (b : On S B) : On S (addBoard A B) := fun v n => by
  by_cases z : A v = 0
  · exact b v (by simpa [addBoard, z] using n)
  · exact a v z

/-- **Two-way join.** -/
theorem join (p : Ready H P r f) (o : Ready H Q q g) (gate : H.adj q r) (pos : 0 < g)
    (toP : ∀ v, E v → ∃ w, P w ∧ H.adj v w) (toQ : ∀ v, E v → ∃ w, Q w ∧ H.adj v w)
    (few : ∀ B, On E B → supportSize H B ≤ c) :
    Ready H (fun v => (P v ∨ Q v) ∨ E v) r (f + (2 * g - 1) + c) := by
  classical
  have cut : ∀ B, On (fun v => (P v ∨ Q v) ∨ E v) B → ∃ B1 B2 B3, On P B1 ∧ On Q B2 ∧ On E B3 ∧
      B = addBoard (addBoard B1 B2) B3 ∧ score H B = score H B1 + score H B2 + score H B3 ∧
      supportSize H B = supportSize H B1 + supportSize H B2 + supportSize H B3 := by
    intro B h
    refine ⟨fun v => if P v then B v else 0, fun v => if P v then 0 else if Q v then B v else 0,
      fun v => if P v then 0 else if Q v then 0 else B v, fun v n => ?_, fun v n => ?_, fun v n => ?_, ?_, ?_, ?_⟩
    · by_cases i : P v
      · exact i
      · simp [i] at n
    · by_cases i : P v
      · simp [i] at n
      · by_cases j : Q v
        · exact j
        · simp [i, j] at n
    · by_cases i : P v
      · simp [i] at n
      · by_cases j : Q v
        · simp [i, j] at n
        · simp [i, j] at n; exact (h v n).resolve_left fun t => t.elim i j
    · funext v; by_cases i : P v <;> by_cases j : Q v <;> simp [addBoard, i, j]
    · rw [score_eq, score_eq, score_eq, score_eq, ← total_add, ← total_add]
      apply total_congr; intro v _; by_cases i : P v <;> by_cases j : Q v <;> simp [i, j]
    · rw [support_count, support_count, support_count, support_count]; unfold mass; rw [← total_add, ← total_add]
      apply total_congr; intro v _; by_cases i : P v <;> by_cases j : Q v <;> simp [i, j]
  -- pairs of `E` may be shared out between the two parts
  have deal : ∀ B3, On E B3 → ∀ a b, a + b = pairSum H B3 → ∃ X Y T U, addBoard X Y = B3 ∧
      On P T ∧ mass H T = a ∧ CoversDist H X T ∧ On Q U ∧ mass H U = b ∧ CoversDist H Y U := by
    intro B3 o3 a b e
    obtain ⟨X, Y, s, x, y⟩ := take (H := H) B3 a (by omega)
    have lx : leBoard X B3 := fun v => by rw [← s]; simp [addBoard]
    have ly : leBoard Y B3 := fun v => by rw [← s]; simp [addBoard]
    obtain ⟨T, ot, mt, ct⟩ := sweep_on toP (o3.sub lx)
    obtain ⟨U, ou, mu, cu⟩ := sweep_on toQ (o3.sub ly)
    exact ⟨X, Y, T, U, s, ot, by omega, ct, ou, by omega, cu⟩
  have use : ∀ {A X T : Board V} {t k}, CoversDist H X T → Delivers H (addBoard A T) t k →
      Delivers H (addBoard A X) t k := fun ct d =>
    covers_delivers (coversDist_add H ⟨_, .refl _, leBoard_refl _⟩ ct) d
  have twoQ : ∀ A, On Q A → 2 * g ≤ mass H A → Delivers H A q 2 := fun A oa m => by
    have := support_pos (H := H) A (by omega)
    exact o.two A oa (by unfold score; omega)
  refine ⟨fun B h => ?_, fun B h m => ?_, fun B h m => ?_⟩
  · obtain ⟨B1, B2, B3, o1, o2, o3, _, _, s⟩ := cut B h
    have := p.size B1 o1; have := o.size B2 o2; have := few B3 o3; omega
  · obtain ⟨B1, B2, B3, o1, o2, o3, e, _, _⟩ := cut B h
    subst e
    rw [mass_add, mass_add] at m
    have a := mass_pairs (H := H) B3; have b := few B3 o3
    by_cases i : f ≤ mass H B1 + pairSum H B3
    · obtain ⟨X, Y, T, U, s, ot, mt, ct, _⟩ := deal B3 o3 _ 0 (Nat.add_zero _)
      have d := use ct (p.one (addBoard B1 T) (on_add o1 ot) (by rw [mass_add]; omega))
      exact delivers_mono H (fun v => by rw [← s]; simp only [addBoard]; omega) d
    · obtain ⟨X, Y, T, U, s, _, _, _, ou, mu, cu⟩ := deal B3 o3 0 _ (Nat.zero_add _)
      have d := near_two gate (use cu (twoQ (addBoard B2 U) (on_add o2 ou) (by rw [mass_add]; omega)))
      exact delivers_mono H (fun v => by rw [← s]; simp only [addBoard]; omega) d
  · obtain ⟨B1, B2, B3, o1, o2, o3, e, sc, _⟩ := cut B h
    subst e
    have a := score_pairs (H := H) B3; have b := few B3 o3
    have h1 := half (H := H) B1
    have h2 := support_mass (H := H) B2
    have h3 := support_pos (H := H) B2
    have s2 : score H B2 = mass H B2 + supportSize H B2 := rfl
    by_cases i : 2 * f + 1 ≤ score H B1 + pairSum H B3
    · obtain ⟨X, Y, T, U, s, ot, mt, ct, _⟩ := deal B3 o3 _ 0 (Nat.add_zero _)
      have d := use ct (p.two (addBoard B1 T) (on_add o1 ot) (by
        have := score_add (H := H) B1 T; omega))
      exact delivers_mono H (fun v => by rw [← s]; simp only [addBoard]; omega) d
    by_cases j : 4 * g + 1 ≤ score H B2 + pairSum H B3
    · obtain ⟨X, Y, T, U, s, _, _, _, ou, mu, cu⟩ := deal B3 o3 0 _ (Nat.zero_add _)
      obtain ⟨W, R, le, w, pr⟩ := spare_on o g (addBoard B2 U) (on_add o2 ou) (by
        have := score_add (H := H) B2 U; omega)
      have w' := twoQ R ((on_add o2 ou).sub fun v => by
        have := le v; simp only [addBoard] at this ⊢; omega) (by have := pairs_mass (H := H) R; omega)
      have d := use cu ((delivers_split H _ r 1 1).mpr ⟨W, R, le, near_two gate w, near_two gate w'⟩)
      exact delivers_mono H (fun v => by rw [← s]; simp only [addBoard]; omega) d
    · have k1 : f - mass H B1 ≤ pairSum H B3 := by omega
      obtain ⟨X, Y, T, U, s, ot, mt, ct, ou, mu, cu⟩ := deal B3 o3 (f - mass H B1)
        (pairSum H B3 - (f - mass H B1)) (by omega)
      have d1 := use ct (p.one (addBoard B1 T) (on_add o1 ot) (by rw [mass_add]; omega))
      have d2 : Delivers H (addBoard B2 U) q 2 := by
        by_cases t : 2 * g ≤ mass H B2 + mass H U
        · exact twoQ _ (on_add o2 ou) (by rw [mass_add]; exact t)
        · refine o.two _ (on_add o2 ou) ?_
          have := score_add (H := H) B2 U; omega
      refine (delivers_split H _ r 1 1).mpr ⟨_, _, fun v => ?_, d1, near_two gate (use cu d2)⟩
      rw [← s]; simp only [addBoard]; omega

/-- Two parts sharing one edge. -/
theorem edge (p : Ready H P r f) (o : Ready H Q q g) (gate : H.adj q r) (pos : 0 < g) :
    Ready H (fun v => P v ∨ Q v) r (f + (2 * g - 1)) := by
  have := join (E := fun _ => False) (c := 0) p o gate pos (fun _ h => h.elim) (fun _ h => h.elim)
    (fun B h => by
      rw [support_count]
      exact Nat.le_of_eq (total_zero_of_all_zero fun v _ => by
        by_cases n : B v = 0
        · simp [n]
        · exact (h v n).elim))
  simpa using this
end Middle
#print axioms Middle.join
#print axioms Middle.edge
