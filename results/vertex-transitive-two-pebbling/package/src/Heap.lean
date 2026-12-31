import Ride
/- Crowded places. If many tokens reach one vertex freely, they fold into one pile there. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Spare Linked Chain Sym Carry Orbit Law Grow Pile Ride
namespace Heap
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V}

/-- `u` is at free distance exactly `l` from `v`. -/
def Lv (G : Graph V) (X : V → Prop) (v : V) (l : Nat) (u : V) : Prop :=
  Rt G (fun x => ¬ X x) (fun x => x = v) u l ∧ ∀ m, m < l → ¬ Rt G (fun x => ¬ X x) (fun x => x = v) u m

theorem Lv.zero {X : V → Prop} {v u : V} (h : Lv G X v 0 u) : u = v := by cases h.1; assumption

theorem Lv.one {X : V → Prop} {v u : V} {l : Nat} (h : Lv G X v l u) {l' : Nat} (h' : Lv G X v l' u) : l = l' :=
  Nat.le_antisymm (Nat.le_of_not_lt fun a => h.2 _ a h'.1) (Nat.le_of_not_lt fun a => h'.2 _ a h.1)

theorem Lv.next {X : V → Prop} {v u : V} {l : Nat} (h : Lv G X v (l+1) u) : ¬ X u ∧ ∃ b, Lv G X v l b ∧ G.adj u b := by
  obtain ⟨a, b⟩ := h
  cases a with
  | @step _ w _ fu e q => exact ⟨fu, w, ⟨q, fun m k z => b (m+1) (by omega) (.step fu e z)⟩, e⟩

theorem level {X : V → Prop} {v u : V} {n : Nat} (h : Rt G (fun x => ¬ X x) (fun x => x = v) u n) : ∃ l, l ≤ n ∧ Lv G X v l u := by
  obtain ⟨k, a, b⟩ := nat_least (fun k => Rt G (fun x => ¬ X x) (fun x => x = v) u k) ⟨n, h⟩
  exact ⟨k, Nat.le_of_not_lt fun z => b n z h, a, b⟩

theorem of_go {X : V → Prop} {u v : V} {n : Nat} (q : Go G (fun x => ¬ X x) u v n) (fu : ¬ X u) :
    Rt G (fun x => ¬ X x) (fun x => x = v) u n := by
  induction q with
  | refl a => exact .here rfl
  | step e hb _ ih => exact .step fu e (ih hb)

/-- **Sink.** Extra pebbles at free distance at most `L` from `v` fold to `v`, halving per step. -/
theorem sink {X : V → Prop} (v : V) {q : Nat} : ∀ (L : Nat) (H ℓ : Board V), (∀ u l, 1 ≤ l → l ≤ L → Lv G X v l u → 1 ≤ H u) →
    (∀ u, ℓ u ≠ 0 → ∃ l, l ≤ L ∧ Lv G X v l u) → q * 2 ^ L ≤ mass G ℓ →
    ∃ (H' : Board V) (F : V → Prop), sites G F ≤ L * mass G ℓ ∧ (∀ u, ¬ F u → H' u = H u) ∧
      CoversDist G (addBoard H ℓ) (addBoard H' (single v q)) := by
  classical
  intro L
  induction L with
  | zero =>
    intro H ℓ _ on big
    have e : ℓ = single v (ℓ v) := by
      funext u; unfold single; split
      · rename_i i; rw [i]
      · rename_i i; exact Classical.byContradiction fun k => by
          obtain ⟨l, a, b⟩ := on u k
          have : l = 0 := by omega
          subst this; exact i b.zero
    rw [e, mass_single] at big
    refine ⟨H, fun _ => False, Nat.le_trans (Nat.le_of_eq (total_zero_of_all_zero fun u _ => by simp)) (Nat.zero_le _), fun _ _ => rfl, cle fun u => ?_⟩
    show H u + (if u = v then q else 0) ≤ H u + ℓ u
    split
    · rename_i k; subst k; omega
    · omega
  | succ L ih =>
    intro H ℓ occ on big
    let P : V → Prop := fun u => Lv G X v (L+1) u ∧ ℓ u ≠ 0
    let E : Board V := fun u => if P u then 1 + ℓ u else 0
    let H1 : Board V := fun u => if P u then H u - 1 else H u
    let L1 : Board V := fun u => if P u then 0 else ℓ u
    obtain ⟨T, onT, mT, cT⟩ := Root.sweep_on (H := G) (P := fun u => Lv G X v L u) (Q := fun u => Lv G X v (L+1) u)
      (fun u e => e.next.2) (E := E) (fun u n => by
        apply Classical.byContradiction; intro k; exact n (ite_eq_right fun z : P u => k z.1))
    have pairs : ∀ u, ℓ u ≤ 2 * (L1 u + E u / 2) ∧ L1 u + E u / 2 ≤ ℓ u := fun u => by
      by_cases k : P u
      · have : ℓ u ≠ 0 := k.2
        simp only [L1, E, ite_eq_left k]; omega
      · simp only [L1, E, ite_eq_right k]; omega
    have half : mass G ℓ ≤ 2 * mass G (addBoard L1 T) := by
      rw [mass_add, mT]; unfold mass pairSum
      rw [← total_add, ← total_scale_left]; exact total_le_total fun u _ => (pairs u).1
    have less : mass G (addBoard L1 T) ≤ mass G ℓ := by
      rw [mass_add, mT]; unfold mass pairSum
      rw [← total_add]; exact total_le_total fun u _ => (pairs u).2
    obtain ⟨H', F, sF, same, cv⟩ := ih H1 (addBoard L1 T) (fun u l a b k => by
        have : ¬ P u := fun z => by have := k.one z.1; omega
        simp only [H1, ite_eq_right this]; exact occ u l a (by omega) k)
      (fun u n => by
        by_cases k : T u = 0
        · have n' : L1 u ≠ 0 := fun z => n (by unfold addBoard; omega)
          have np : ¬ P u := fun z => n' (ite_eq_left z)
          have : ℓ u ≠ 0 := fun z => n' (by simp only [L1, ite_eq_right np]; exact z)
          obtain ⟨l, a, b⟩ := on u this
          refine ⟨l, Nat.le_of_not_lt fun z => np ?_, b⟩
          have : l = L+1 := by omega
          subst this; exact ⟨b, by assumption⟩
        · exact ⟨L, Nat.le_refl _, onT u k⟩)
      (by rw [Nat.pow_succ, ← Nat.mul_assoc] at big; omega)
    refine ⟨H', fun u => F u ∨ P u, ?_, fun u k => ?_, ?_⟩
    · have a := sites_or (G := G) F P
      have b : sites G P ≤ mass G ℓ := total_le_total fun u _ => by
        split
        · rename_i k; exact Nat.pos_of_ne_zero k.2
        · exact Nat.zero_le _
      have d := Nat.mul_le_mul_left L less
      rw [Nat.succ_mul]; omega
    · rw [same u fun z => k (.inl z)]; exact ite_eq_right fun z => k (.inr z)
    · refine Odd.covers_trans (cle (B := addBoard (addBoard H1 L1) E) fun u => ?_)
        (Odd.covers_trans (coversDist_add G (cle (A := addBoard H1 L1) fun _ => Nat.le_refl _) cT) (Odd.covers_trans (cle fun u => ?_) cv))
      · simp only [addBoard, H1, L1, E]
        by_cases k : P u
        · have := occ u (L+1) (by omega) (Nat.le_refl _) k.1
          rw [ite_eq_left k, ite_eq_left k, ite_eq_left k]; omega
        · rw [ite_eq_right k, ite_eq_right k, ite_eq_right k]; omega
      · unfold addBoard; omega

/-- Every token of `g` moves to its own chosen vertex within `i`. -/
theorem land (c : Connected G) (i : Nat) (g : Board V) (to : V → V) (near : ∀ w, g w ≠ 0 → dst c w (to w) ≤ i) :
    CoversDist G (scale (2 ^ i) g) (fun u => total G.verts fun w => if u = to w then g w else 0) := by
  have go : ∀ xs : List V, CoversDist G (fun x => total xs fun w => if x = w then g w * 2 ^ i else 0)
      (fun u => total xs fun w => if u = to w then g w else 0) := by
    intro xs
    induction xs with
    | nil => exact cle fun _ => Nat.le_refl _
    | cons w xs ih =>
      have one : CoversDist G (single w (g w * 2 ^ i)) (single (to w) (g w)) := by
        by_cases k : g w = 0
        · rw [k]; exact cle fun x => by simp [single]
        · exact hop c (near w k) (g w)
      exact Odd.covers_trans (cle fun x => Nat.le_refl _) (Odd.covers_trans (coversDist_add G one ih) (cle fun x => Nat.le_refl _))
  refine Odd.covers_trans (cle fun x => Nat.le_of_eq ?_) (go G.verts)
  refine Eq.trans (total_congr fun w _ => ?_) (total_ite_eq G.nodup (G.complete x) (g x * 2 ^ i))
  by_cases k : w = x
  · subst k; simp
  · rw [ite_eq_right k, ite_eq_right fun j => k j.symm]

/-- Token `w` reaches `v`: by a hop alone, or by a hop and a free route of length at most `ℓ`. -/
def Near (c : Connected G) (X : V → Prop) (i ℓ : Nat) (w v : V) : Prop := dst c w v ≤ i ∨ Fr c X i ℓ w v

open Classical in
noncomputable def crowd (c : Connected G) (X : V → Prop) (i ℓ : Nat) (g : Board V) (v : V) : Nat :=
  total G.verts fun w => if Near c X i ℓ w v then g w else 0

/-- **Gather.** A crowded vertex receives one pile. -/
theorem gather (c : Connected G) {i ℓ θ q : Nat} {H g : Board V} {X : V → Prop} (occ : ∀ u, ¬ X u → 1 ≤ H u) (v : V)
    (big : θ ≤ crowd c X i ℓ g v) (hq : q * 2 ^ ℓ ≤ θ) :
    ∃ (g' H' : Board V) (F : V → Prop), (∀ w, g' w ≤ g w) ∧ mass G g' + θ = mass G g ∧ sites G F ≤ ℓ * θ ∧
      (∀ u, ¬ F u → H' u = H u) ∧
      CoversDist G (addBoard H (scale (2 ^ i) g)) (addBoard H' (addBoard (scale (2 ^ i) g') (single v q))) := by
  classical
  obtain ⟨g2, l2, m2⟩ := trim (G := G) (fun w => if Near c X i ℓ w v then g w else 0) θ big
  have le2 : ∀ w, g2 w ≤ g w := fun w => Nat.le_trans (l2 w) (by split; exact Nat.le_refl _; exact Nat.zero_le _)
  have nr : ∀ w, g2 w ≠ 0 → Near c X i ℓ w v := fun w n => Classical.byContradiction fun k => n (by
    have := l2 w; rw [ite_eq_right k] at this; omega)
  have ex : ∀ w, ∃ u, g2 w ≠ 0 → dst c w u ≤ i ∧ ∃ l, l ≤ ℓ ∧ Lv G X v l u := fun w => by
    by_cases k : g2 w = 0
    · exact ⟨w, fun n => (n k).elim⟩
    · rcases nr w k with d | ⟨u, n, d, fu, l, p⟩
      · exact ⟨v, fun _ => ⟨d, 0, Nat.zero_le _, .here rfl, fun _ z => by omega⟩⟩
      · obtain ⟨l', a, b⟩ := level (of_go p fu)
        exact ⟨u, fun _ => ⟨d, l', by omega, b⟩⟩
  let to : V → V := fun w => Classical.choose (ex w)
  have hto := fun w => Classical.choose_spec (ex w)
  let e : Board V := fun u => total G.verts fun w => if u = to w then g2 w else 0
  have em : mass G e = θ := by
    rw [← m2]
    show (total G.verts fun u => total G.verts fun w => if u = to w then g2 w else 0) = total G.verts g2
    rw [swap (fun (u w : V) => if u = to w then g2 w else 0)]
    exact total_congr fun w _ => total_ite_eq G.nodup (G.complete (to w)) (g2 w)
  obtain ⟨H', F, sF, same, cv⟩ := sink (G := G) (X := X) v (q := q) ℓ H e (fun u l a _ k => by
      obtain ⟨l, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
      exact occ u k.next.1) (fun u n => by
      obtain ⟨w, w1, w2⟩ : ∃ w, u = to w ∧ g2 w ≠ 0 := by
        apply Classical.byContradiction; intro no
        refine n (total_zero_of_all_zero fun w _ => ?_)
        by_cases k : u = to w
        · rw [ite_eq_left k]; exact Classical.byContradiction fun z => no ⟨w, k, z⟩
        · rw [ite_eq_right k]
      rw [w1]; exact (hto w w2).2) (by rw [em]; exact hq)
  refine ⟨fun w => g w - g2 w, H', F, fun w => Nat.sub_le _ _, ?_, by rw [em] at sF; exact sF, same, ?_⟩
  · rw [← m2]; unfold mass; rw [← total_add]; exact total_congr fun w _ => by have := le2 w; omega
  · have a := land c i g2 to fun w n => (hto w n).1
    refine Odd.covers_trans (cle (B := addBoard (addBoard H (scale (2 ^ i) g2)) (scale (2 ^ i) fun w => g w - g2 w)) fun x => ?_)
      (Odd.covers_trans (coversDist_add G (Odd.covers_trans (coversDist_add G (cle fun _ => Nat.le_refl _) a) cv) (cle fun _ => Nat.le_refl _))
        (cle fun x => ?_))
    · show H x + g2 x * 2 ^ i + (g x - g2 x) * 2 ^ i ≤ H x + g x * 2 ^ i
      have := le2 x
      rw [Nat.add_assoc, ← Nat.add_mul, show g2 x + (g x - g2 x) = g x by omega]; exact Nat.le_refl _
    · unfold addBoard; omega

/-- **Piles or no crowd.** At one length `ℓ`, either many piles form, or after removing few tokens and few sites no
vertex is crowded. -/
theorem piles (c : Connected G) {i ℓ θ q μ : Nat} {H g : Board V} {X : V → Prop} (occ : ∀ u, ¬ X u → 1 ≤ H u)
    (hq : q * 2 ^ ℓ ≤ θ) (θ1 : 1 ≤ θ) :
    (∃ (p : Nat) (b H' : Board V) (F : V → Prop), 1 ≤ p ∧ μ ≤ p * θ ∧ p * θ ≤ mass G g ∧ mass G b = p ∧ sites G F ≤ ℓ * (p * θ) ∧
      (∀ u, ¬ F u → H' u = H u) ∧ CoversDist G (addBoard H (scale (2 ^ i) g)) (addBoard H' (scale q b))) ∨
    ∃ (g' : Board V) (F : V → Prop), (∀ w, g' w ≤ g w) ∧ mass G g ≤ mass G g' + μ ∧ sites G F ≤ ℓ * μ ∧
      ∀ v, crowd c (fun u => X u ∨ F u) i ℓ g' v < θ := by
  classical
  apply Classical.byContradiction; intro no
  have go : ∀ n, ∃ (p : Nat) (g' b H' : Board V) (F : V → Prop), ((1 ≤ p ∧ μ ≤ p * θ) ∨ n ≤ p) ∧ (p = 0 ∨ p * θ ≤ mass G g) ∧ (∀ w, g' w ≤ g w) ∧ mass G g' + p * θ = mass G g ∧
      mass G b = p ∧ sites G F ≤ ℓ * (p * θ) ∧ (∀ u, ¬ F u → H' u = H u) ∧
      CoversDist G (addBoard H (scale (2 ^ i) g)) (addBoard H' (addBoard (scale (2 ^ i) g') (scale q b))) := by
    intro n
    induction n with
    | zero =>
      exact ⟨0, g, fun _ => 0, H, fun _ => False, .inr (Nat.le_refl _), .inl rfl, fun _ => Nat.le_refl _, by simp,
        total_zero_of_all_zero fun _ _ => rfl, Nat.le_trans (Nat.le_of_eq (total_zero_of_all_zero fun u _ => by simp)) (Nat.zero_le _),
        fun _ _ => rfl, cle fun x => by simp [addBoard, scale]⟩
    | succ n ih =>
      obtain ⟨p, g', b, H', F, st, pz, gl, gm, bm, sF, same, cv⟩ := ih
      by_cases done : 1 ≤ p ∧ μ ≤ p * θ
      · exact ⟨p, g', b, H', F, .inl done, pz, gl, gm, bm, sF, same, cv⟩
      have np : n ≤ p := st.resolve_left done
      have few : p * θ ≤ μ := by
        by_cases k : p = 0
        · rw [k, Nat.zero_mul]; exact Nat.zero_le _
        · exact Nat.le_of_lt (Nat.lt_of_not_le fun z => done ⟨by omega, z⟩)
      obtain ⟨v, hv⟩ : ∃ v, θ ≤ crowd c (fun u => X u ∨ F u) i ℓ g' v := by
        apply Classical.byContradiction; intro none
        exact no (.inr ⟨g', F, gl, by omega, Nat.le_trans sF (Nat.mul_le_mul_left _ few), fun v => Nat.lt_of_not_le fun k => none ⟨v, k⟩⟩)
      obtain ⟨g1, H1, F1, l1, m1, s1, e1, c1⟩ := gather c (H := H') (X := fun u => X u ∨ F u)
        (fun u k => by rw [same u fun z => k (.inr z)]; exact occ u fun z => k (.inl z)) v hv hq
      have sm : (p+1) * θ = p * θ + θ := Nat.succ_mul _ _
      refine ⟨p+1, g1, addBoard b (single v 1), H1, fun u => F u ∨ F1 u, .inr (by omega), .inr (by omega), fun w => Nat.le_trans (l1 w) (gl w), by omega,
        by rw [mass_add, mass_single, bm], ?_, fun u k => (e1 u fun z => k (.inr z)).trans (same u fun z => k (.inl z)), ?_⟩
      · have := sites_or (G := G) F F1
        rw [sm, Nat.mul_add]; omega
      · refine Odd.covers_trans cv (Odd.covers_trans (cle (B := addBoard (addBoard H' (scale (2 ^ i) g')) (scale q b)) fun x => ?_)
          (Odd.covers_trans (coversDist_add G c1 (cle fun _ => Nat.le_refl _)) (cle fun x => ?_)))
        · unfold addBoard; omega
        · show H1 x + (scale (2 ^ i) g1 x + (b x + if x = v then 1 else 0) * q) ≤ H1 x + (scale (2 ^ i) g1 x + if x = v then q else 0) + b x * q
          rw [Nat.add_mul]
          by_cases k : x = v
          · rw [ite_eq_left k, ite_eq_left k]; omega
          · rw [ite_eq_right k, ite_eq_right k]; omega
  obtain ⟨p, g', b, H', F, st, _, gl, gm, bm, sF, same, cv⟩ := go (μ + 1)
  have st' : 1 ≤ p ∧ μ ≤ p * θ := by
    rcases st with a | a
    · exact a
    · exact ⟨by omega, Nat.le_trans (by omega) (Nat.le_mul_of_pos_right p θ1)⟩
  refine no (.inl ⟨p, b, H', F, st'.1, st'.2, by omega, bm, sF, same, Odd.covers_trans cv (cle fun x => by unfold addBoard; omega)⟩)
end Heap
#print axioms Heap.piles
