import Cheap
/- Moving pebbles while the background board `H` stays put: piles pay to hop, single pebbles glide free over occupied sites. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Spare Linked Chain Sym Carry Orbit Law Grow
namespace Pile
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

theorem cle {A B : Board V} (l : ∀ v, B v ≤ A v) : CoversDist G A B := ⟨A, .refl _, l⟩

/-- `g` tokens, each worth `m` pebbles. -/
def scale (m : Nat) (g : Board V) : Board V := fun v => g v * m

theorem hop (c : Connected G) {w u : V} {j : Nat} (l : dst c w u ≤ j) (m : Nat) :
    CoversDist G (single w (m * 2 ^ j)) (single u m) := by
  obtain ⟨E, a, b⟩ := delivers_of_walkLen G (k := m) (B := single w (m * 2 ^ j)) (Prepub.Demand.metric c w u).1 (by
    simp only [single, ite_true]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) l))
  refine ⟨E, a, fun v => ?_⟩
  unfold single; split
  · rename_i e; subst e; exact b
  · exact Nat.zero_le _

/-- Take one token from `w`. -/
def less (g : Board V) (w : V) : Board V := fun x => if x = w then g w - 1 else g x

theorem less_eq {g : Board V} {w : V} (h : 1 ≤ g w) : addBoard (less g w) (single w 1) = g := by
  funext x; unfold addBoard less single
  by_cases k : x = w
  · subst k; simp; omega
  · simp [k]

theorem less_le (g : Board V) (w x : V) : less g w x ≤ g x := by
  unfold less; split
  · rename_i k; subst k; omega
  · exact Nat.le_refl _

theorem less_mass {g : Board V} {w : V} (h : 1 ≤ g w) : mass G (less g w) + 1 = mass G g := by
  have := mass_add G (less g w) (single w 1)
  rw [less_eq h, mass_single] at this; exact this.symm

/-- **Merge.** Tokens within `j` of `x`, each worth `2^j`, become single pebbles on `x`. -/
theorem merge (c : Connected G) {j : Nat} {x : V} : ∀ (θ : Nat) (g : Board V),
    θ ≤ (total G.verts fun w => if dst c w x ≤ j then g w else 0) →
    ∃ g' : Board V, (∀ w, g' w ≤ g w) ∧ mass G g' + θ = mass G g ∧
      CoversDist G (scale (2 ^ j) g) (addBoard (scale (2 ^ j) g') (single x θ))
  | 0, g, _ => ⟨g, fun _ => Nat.le_refl _, rfl, cle fun v => by unfold addBoard single; split <;> omega⟩
  | θ+1, g, le => by
    obtain ⟨w, wj, w1⟩ : ∃ w, dst c w x ≤ j ∧ 1 ≤ g w := by
      apply Classical.byContradiction; intro no
      have : (total G.verts fun w => if dst c w x ≤ j then g w else 0) = 0 := total_zero_of_all_zero fun w _ => by
        by_cases k : dst c w x ≤ j
        · have : ¬ 1 ≤ g w := fun i => no ⟨w, k, i⟩
          rw [ite_eq_left k]; omega
        · rw [ite_eq_right k]
      omega
    have keep : (total G.verts fun w => if dst c w x ≤ j then g w else 0) ≤
        (total G.verts fun y => if dst c y x ≤ j then less g w y else 0) + 1 := by
      rw [← total_ite_eq G.nodup (G.complete w) 1, ← total_add]
      refine total_le_total fun y _ => ?_
      by_cases k : dst c y x ≤ j
      · rw [ite_eq_left k, ite_eq_left k]; unfold less
        by_cases i : y = w
        · subst i; simp; omega
        · simp [i]
      · rw [ite_eq_right k]; exact Nat.zero_le _
    obtain ⟨g', gl, gm, cv⟩ := merge c θ (less g w) (Nat.le_of_succ_le_succ (Nat.le_trans le keep))
    refine ⟨g', fun y => Nat.le_trans (gl y) (less_le g w y), by have := less_mass (G := G) w1; omega, ?_⟩
    have one := hop c wj 1
    refine Odd.covers_trans (cle fun v => ?_) (Odd.covers_trans (coversDist_add G cv one) (cle fun v => ?_))
    · have e : g v = less g w v + if v = w then 1 else 0 := (congrFun (less_eq w1) v).symm
      show less g w v * 2 ^ j + (if v = w then 1 * 2 ^ j else 0) ≤ g v * 2 ^ j
      rw [e, Nat.add_mul]
      by_cases i : v = w
      · rw [ite_eq_left i, ite_eq_left i]; exact Nat.le_refl _
      · rw [ite_eq_right i, ite_eq_right i]; omega
    · unfold addBoard single; split <;> omega

/-- Free routes over `A` that end on first entering `T`. -/
inductive Rt (G : Graph V) (A T : V → Prop) : V → Nat → Prop
  | here {u : V} : T u → Rt G A T u 0
  | step {u b : V} {n : Nat} : A u → G.adj u b → Rt G A T b n → Rt G A T u (n+1)

theorem enter {X T : V → Prop} {u t : V} {m : Nat} (q : Go G (fun v => ¬ X v) u t m) (hu : ¬ X u) (ht : T t) :
    ∃ n, n ≤ m ∧ Rt G (fun v => ¬ X v ∧ ¬ T v) (fun v => T v ∧ ¬ X v) u n := by
  induction q with
  | refl a => exact ⟨0, Nat.le_refl _, .here ⟨ht, hu⟩⟩
  | @step a b _ k e hb _ ih =>
    by_cases i : T a
    · exact ⟨0, Nat.zero_le _, .here ⟨i, hu⟩⟩
    · obtain ⟨n, l, w⟩ := ih hb ht
      exact ⟨n+1, by omega, .step ⟨hu, i⟩ e w⟩

/-- **Glide.** One pebble follows a shortest free route. It uses up at most one pebble per step, all inside `A`. -/
theorem slide {A T : V → Prop} : ∀ (n : Nat) (u : V) (H : Board V), Rt G A T u n → (∀ m, m < n → ¬ Rt G A T u m) →
    (∀ v m, m ≤ n → Rt G A T v m → A v → 1 ≤ H v) →
    ∃ (H' : Board V) (F : V → Prop) (v : V), T v ∧ CoversDist G (addBoard H (single u 1)) (addBoard H' (single v 1)) ∧
      sites G F ≤ n ∧ (∀ x, F x → A x) ∧ ∀ x, ¬ F x → H' x = H x := by
  intro n
  induction n with
  | zero =>
    intro u H q _ _
    cases q with
    | here t => exact ⟨H, fun _ => False, u, t, cle fun _ => Nat.le_refl _,
        Nat.le_of_eq (total_zero_of_all_zero fun v _ => by simp), fun _ => False.elim, fun _ _ => rfl⟩
  | succ n ih =>
    intro u H q low occ
    cases q with
    | @step _ b _ au e q =>
      have ub : u ≠ b := fun i => G.irrefl u (by rw [← i] at e; exact e)
      have hu := occ u (n+1) (Nat.le_refl _) (.step au e q) au
      let H1 : Board V := less H u
      obtain ⟨H', F, v, tv, cv, sf, fa, same⟩ := ih b H1 q (fun m l k => low (m+1) (by omega) (.step au e k))
        (fun v m l k av => by
          have : v ≠ u := fun i => low m (by omega) (i ▸ k)
          simp only [H1, less, this, ite_false]
          exact occ v m (by omega) k av)
      refine ⟨H', fun x => F x ∨ x = u, v, tv, Odd.covers_trans ⟨_, reach_step (Cut.mv_step e (by
          unfold addBoard single; simp; omega)), fun x => ?_⟩ cv, ?_, ?_, fun x k => ?_⟩
      · simp only [H1, addBoard, less, single, Cut.mv]
        by_cases i : x = u
        · subst i; simp [ub]
        · by_cases j : x = b
          · subst j; simp [i]
          · simp [i, j]
      · have := sites_or (G := G) F fun x => x = u
        rw [sites_eq] at this; omega
      · rintro x (k | k)
        · exact fa x k
        · exact k ▸ au
      · rw [same x fun i => k (.inl i)]
        simp only [H1, less, show x ≠ u from fun i => k (.inr i), ite_false]

/-- **Fold.** Extra pebbles landed on occupied sites of a ball whose inside is occupied reach the centre, halving per step. -/
theorem fold (c : Connected G) (t : V) {q : Nat} : ∀ (l : Nat) (H ℓ : Board V),
    (∀ v, ℓ v ≠ 0 → dst c t v ≤ l ∧ 1 ≤ H v) → (∀ v, dst c t v < l → 1 ≤ H v) → q * 2 ^ l ≤ mass G ℓ →
    Delivers G (addBoard H ℓ) t q := by
  intro l
  induction l with
  | zero =>
    intro H ℓ on _ big
    have e : ℓ = single t (ℓ t) := by
      funext v; unfold single; split
      · rename_i i; rw [i]
      · rename_i i; exact Classical.byContradiction fun k => i (dst_zero c (Nat.le_zero.mp (on v k).1))
    rw [e, mass_single] at big
    exact ⟨_, .refl _, by unfold addBoard; omega⟩
  | succ l ih =>
    intro H ℓ on inn big
    let E : Board V := fun v => if dst c t v = l+1 ∧ ℓ v ≠ 0 then 1 + ℓ v else 0
    obtain ⟨T, onT, mT, cT⟩ := Root.sweep_on (H := G) (P := fun v => dst c t v = l) (Q := fun v => dst c t v = l+1)
      (fun v e => closer c e) (E := E) (fun v n => by
        apply Classical.byContradiction; intro k; exact n (by simp [E, k]))
    let H1 : Board V := fun v => if dst c t v ≤ l then H v else 0
    let L1 : Board V := fun v => if dst c t v ≤ l then ℓ v else 0
    have half : mass G ℓ ≤ 2 * mass G (addBoard L1 T) := by
      rw [mass_add, mT]; unfold mass pairSum
      rw [Nat.mul_add, ← total_scale_left, ← total_scale_left, ← total_add]
      refine total_le_total fun v _ => ?_
      simp only [L1, E]
      by_cases a : dst c t v ≤ l
      · simp only [a, ite_true]; omega
      · by_cases b : ℓ v = 0
        · omega
        · have := (on v b).1
          have b' : dst c t v = l+1 ∧ ℓ v ≠ 0 := ⟨by omega, b⟩
          rw [ite_eq_right a, ite_eq_left b']; omega
    have win := ih H1 (addBoard L1 T) (fun v n => by
      have d : dst c t v ≤ l := by
        by_cases k : T v = 0
        · by_cases i : dst c t v ≤ l
          · exact i
          · exact (n (by simp [addBoard, L1, k, i])).elim
        · exact Nat.le_of_eq (onT v k)
      exact ⟨d, by simp only [H1, d, ite_true]; exact inn v (by omega)⟩)
      (fun v d => by simp only [H1, show dst c t v ≤ l by omega, ite_true]; exact inn v (by omega))
      (by rw [Nat.pow_succ, ← Nat.mul_assoc] at big; omega)
    refine covers_delivers (Odd.covers_trans (cle (B := addBoard (addBoard H1 L1) E) fun v => ?_)
      (Odd.covers_trans (coversDist_add G (cle (A := addBoard H1 L1) fun _ => Nat.le_refl _) cT) (cle fun v => ?_))) win
    · simp only [addBoard, H1, L1, E]
      by_cases a : dst c t v ≤ l
      · simp only [a, ite_true, show ¬ (dst c t v = l+1 ∧ ℓ v ≠ 0) from fun k => by omega, ite_false]; omega
      · by_cases b : dst c t v = l+1 ∧ ℓ v ≠ 0
        · have := (on v b.2).2
          rw [ite_eq_right a, ite_eq_right a, ite_eq_left b]; omega
        · rw [ite_eq_right a, ite_eq_right a, ite_eq_right b]; exact Nat.zero_le _
    · unfold addBoard; omega
end Pile
#print axioms Pile.merge
#print axioms Pile.slide
#print axioms Pile.fold
