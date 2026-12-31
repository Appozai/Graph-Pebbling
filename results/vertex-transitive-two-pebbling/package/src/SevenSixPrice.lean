import SevenLeafSixSixB1b
import SevenQuintDone

/-! # Shape 6B: the two price lemmas

    `price_lose`   : a family of site weights that no move raises beats the price of three pairs and five blanks.
    `two_exits_way`: three pairs in a region with two exits `p`, `q`. With `p`, `q` and three more sites empty,
                     the price gives a clear way from `p` or from `q` to `r`.

    Overview of the Shape 6B case analysis (completed across this module and its downstream companions):
    - Two groups in one part, the third apart: a lobe behind a hub has the hub and `z` as its only exits, so
      `two_exits_way` opens a way to `r`, yielding the second delivery.
    - All groups in one part: a donor that cannot feed both other groups sits in a set with one odd exit; the three sets
      are disjoint; if `r` or `z` is open two deliveries follow; otherwise every set has exactly three exits, and the price of
      one pair in each set gives the second delivery. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

open Classical in
/-- **Weights beat the price.** -/
theorem price_lose (up : UpN G r) {ι : Type} (U : Board V) (Z : V → Prop) (zr : ¬ Z r) (few : sites G Z + 1 ≤ 2 * mass G U)
    (Ur : U r = 0) (w : ι → V → Nat → Nat) (K : ι → Nat)
    (start : ∀ i, total G.verts (fun v => w i v ((if v = r ∨ Z v then 0 else 1) + 2 * U v)) ≤ K i)
    (step : ∀ u v n m, G.adj u v → u ≠ r → 2 ≤ n → (∀ i, w i u n ≤ K i) →
      v ≠ r ∧ ∀ i, w i u (n - 2) + w i v (m + 1) ≤ w i u n + w i v m) : False := by
  obtain ⟨B, re, br⟩ := upN_barrier up U Z zr few
  have inv : ∀ B, Reach G (fun v => (if v = r ∨ Z v then 0 else 1) + 2 * U v) B →
      B r = 0 ∧ ∀ i, total G.verts (fun v => w i v (B v)) ≤ K i := by
    intro B re
    induction re with
    | refl => exact ⟨by simp [Ur], start⟩
    | @tail B₁ B₂ _ st ih =>
      obtain ⟨z, le⟩ := ih
      obtain ⟨u, v, uv, two, rfl⟩ := step_eq_hop_6b st
      have ne : u ≠ v := fun e => G.irrefl u (e ▸ uv)
      have ur : u ≠ r := fun e => by rw [e, z] at two; omega
      obtain ⟨vr, dr⟩ := step u v (B₁ u) (B₁ v) uv ur two fun i =>
        Nat.le_trans (le_total_of_mem (f := fun y => w i y (B₁ y)) (G.complete u)) (le i)
      refine ⟨by simp [hop, ur.symm, vr.symm, z], fun i => ?_⟩
      have h := total_hop_6b (G := G) B₁ ne (w i)
      have := dr i; have := le i
      omega
  have := (inv B re).1
  omega

theorem way_snoc_r {A : V → Prop} {a b c : V} (w : Way G A b a) (h : A b) (e : G.adj b c) : Way G A c a := w.snoc h e

open Classical in
/-- **A region with two exits opens a way to the root.** -/
theorem two_exits_way (up : UpN G r) {S : V → Prop} {x p q e₁ e₂ e₃ : V} (hx : S x) (Sr : ¬ S r) (pr : p ≠ r) (qr : q ≠ r)
    (e₁r : e₁ ≠ r) (e₂r : e₂ ≠ r) (e₃r : e₃ ≠ r) (Sp : ¬ S p) (Sq : ¬ S q) (S₁ : ¬ S e₁) (S₂ : ¬ S e₂) (S₃ : ¬ S e₃)
    (ex : ∀ a b, S a → G.adj a b → S b ∨ b = p ∨ b = q) :
    Way G (fun v => ¬ S v ∧ v ≠ r ∧ v ≠ p ∧ v ≠ q ∧ v ≠ e₁ ∧ v ≠ e₂ ∧ v ≠ e₃) r p ∨
    Way G (fun v => ¬ S v ∧ v ≠ r ∧ v ≠ p ∧ v ≠ q ∧ v ≠ e₁ ∧ v ≠ e₂ ∧ v ≠ e₃) r q := by
  refine Classical.byContradiction fun no => ?_
  obtain ⟨A, hA⟩ : ∃ A : V → Prop, ∀ v, A v ↔ ¬ S v ∧ v ≠ r ∧ v ≠ p ∧ v ≠ q ∧ v ≠ e₁ ∧ v ≠ e₂ ∧ v ≠ e₃ := ⟨_, fun _ => Iff.rfl⟩
  have Ae : (fun v => ¬ S v ∧ v ≠ r ∧ v ≠ p ∧ v ≠ q ∧ v ≠ e₁ ∧ v ≠ e₂ ∧ v ≠ e₃) = A := funext fun v => propext (hA v).symm
  rw [Ae] at no
  obtain ⟨T, hT⟩ : ∃ T : V → Prop, ∀ v, T v ↔ A v ∧ (Way G A v p ∨ Way G A v q) := ⟨_, fun _ => Iff.rfl⟩
  have Tn : ∀ {u v}, T u → G.adj u v → A v → T v := fun hu uv av =>
    (hT _).2 ⟨av, ((hT _).1 hu).2.imp (fun w => w.snoc ((hT _).1 hu).1 uv) fun w => w.snoc ((hT _).1 hu).1 uv⟩
  have Tr : ∀ {u}, T u → ¬ G.adj u r := fun hu ur =>
    no (((hT _).1 hu).2.imp (fun w => w.snoc ((hT _).1 hu).1 ur) fun w => w.snoc ((hT _).1 hu).1 ur)
  let wt : V → Nat → Nat := fun v n =>
    if v = p ∨ v = q then n else if v = e₁ ∨ v = e₂ ∨ v = e₃ then 2 * n else if S v then n / 2 else if T v then 2 * (n / 2) else 4 * (n / 2)
  have wp : ∀ {v} n, (v = p ∨ v = q) → wt v n = n := fun n h => by simp only [wt, if_pos h]
  have we : ∀ {v} n, ¬ (v = p ∨ v = q) → (v = e₁ ∨ v = e₂ ∨ v = e₃) → wt v n = 2 * n := fun n h k => by simp only [wt, if_neg h, if_pos k]
  have notS : ∀ {v}, S v → ¬ (v = p ∨ v = q) ∧ ¬ (v = e₁ ∨ v = e₂ ∨ v = e₃) := fun h =>
    ⟨fun k => k.elim (fun e => Sp (e ▸ h)) fun e => Sq (e ▸ h), fun k => k.elim (fun e => S₁ (e ▸ h)) fun k => k.elim (fun e => S₂ (e ▸ h)) fun e => S₃ (e ▸ h)⟩
  have wS : ∀ {v} n, S v → wt v n = n / 2 := fun n h => by simp only [wt, if_neg (notS h).1, if_neg (notS h).2, if_pos h]
  have wT : ∀ {v} n, T v → wt v n = 2 * (n / 2) := fun {v} n h => by
    have a := (hA v).1 ((hT v).1 h).1
    simp only [wt, if_neg (show ¬ (v = p ∨ v = q) from fun k => k.elim a.2.2.1 a.2.2.2.1),
      if_neg (show ¬ (v = e₁ ∨ v = e₂ ∨ v = e₃) from fun k => k.elim a.2.2.2.2.1 fun k => k.elim a.2.2.2.2.2.1 a.2.2.2.2.2.2), if_neg a.1, if_pos h]
  have wM : ∀ {v} n, A v → ¬ T v → wt v n = 4 * (n / 2) := fun {v} n h t => by
    have a := (hA v).1 h
    simp only [wt, if_neg (show ¬ (v = p ∨ v = q) from fun k => k.elim a.2.2.1 a.2.2.2.1),
      if_neg (show ¬ (v = e₁ ∨ v = e₂ ∨ v = e₃) from fun k => k.elim a.2.2.2.2.1 fun k => k.elim a.2.2.2.2.2.1 a.2.2.2.2.2.2), if_neg a.1, if_neg t]
  have kinds : ∀ v, v ≠ r → (v = p ∨ v = q) ∨ (¬ (v = p ∨ v = q) ∧ (v = e₁ ∨ v = e₂ ∨ v = e₃)) ∨ S v ∨ A v := fun v vr => by
    by_cases a : v = p ∨ v = q
    · exact .inl a
    by_cases b : v = e₁ ∨ v = e₂ ∨ v = e₃
    · exact .inr (.inl ⟨a, b⟩)
    by_cases c : S v
    · exact .inr (.inr (.inl c))
    · exact .inr (.inr (.inr ((hA v).2 ⟨c, vr, fun e => a (.inl e), fun e => a (.inr e), fun e => b (.inl e), fun e => b (.inr (.inl e)), fun e => b (.inr (.inr e))⟩)))
  refine price_lose (ι := Unit) up (single x 3) (fun v => v ∈ [p, q, e₁, e₂, e₃]) (by simp [pr.symm, qr.symm, e₁r.symm, e₂r.symm, e₃r.symm])
    (by have := sites_list (G := G) [p, q, e₁, e₂, e₃]; rw [mass_single]; simp only [List.length] at this; omega)
    (by simp [single, show r ≠ x from fun e => Sr (e ▸ hx)]) (fun _ => wt) (fun _ => 3) (fun _ => ?_) ?_
  · refine Nat.le_trans (total_le_total (g := fun v => if v = x then 3 else 0) fun v _ => ?_) (Nat.le_of_eq (total_ite_eq G.nodup (G.complete x) 3))
    by_cases vx : v = x
    · subst vx
      rw [wS _ hx]; simp only [single, if_true]; split <;> omega
    · have s0 : single x 3 v = 0 := by simp [single, vx]
      rw [s0, if_neg vx]
      by_cases vr : v = r
      · subst vr; simp only [true_or, if_true, wt]; repeat' split
        all_goals omega
      · rcases kinds v vr with h | ⟨h, k⟩ | h | h
        · rw [wp _ h, if_pos (.inr (by simpa using h.elim (fun e => .inl e) fun e => .inr (.inl e)))]; omega
        · rw [we _ h k, if_pos (.inr (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact .inr (.inr k)))]; omega
        · rw [wS _ h]; split <;> omega
        · by_cases t : T v
          · rw [wT _ t]; split <;> omega
          · rw [wM _ h t]; split <;> omega
  · intro u v n m uv ur two le
    have le := le ()
    have goal : v ≠ r ∧ wt u (n - 2) + wt v (m + 1) ≤ wt u n + wt v m := by
      rcases kinds u ur with hu | ⟨nu, hu⟩ | hu | hu
      · have vr : v ≠ r := fun e => no (by
          subst e; rcases hu with e | e
          · subst e; exact .inl (.edge uv)
          · subst e; exact .inr (.edge uv))
        refine ⟨vr, ?_⟩
        rw [wp _ hu, wp _ hu]
        rcases kinds v vr with h | ⟨h, k⟩ | h | h
        · rw [wp _ h, wp _ h]; omega
        · rw [we _ h k, we _ h k]; omega
        · rw [wS _ h, wS _ h]; omega
        · have t : T v := (hT v).2 ⟨h, by
            rcases hu with e | e
            · subst e; exact .inl (.edge uv)
            · subst e; exact .inr (.edge uv)⟩
          rw [wT _ t, wT _ t]; omega
      · rw [we _ nu hu] at le; omega
      · have vk := ex u v hu uv
        have vr : v ≠ r := fun e => by
          subst e; rcases vk with h | h | h
          · exact Sr h
          · exact pr h.symm
          · exact qr h.symm
        refine ⟨vr, ?_⟩
        rw [wS _ hu, wS _ hu]
        rcases vk with h | h
        · rw [wS _ h, wS _ h]; omega
        · rw [wp _ h, wp _ h]; omega
      · by_cases t : T u
        · have vr : v ≠ r := fun e => Tr t (e ▸ uv)
          refine ⟨vr, ?_⟩
          rw [wT _ t, wT _ t]
          rcases kinds v vr with h | ⟨h, k⟩ | h | h
          · rw [wp _ h, wp _ h]; omega
          · rw [we _ h k, we _ h k]; omega
          · have a := (hA u).1 hu
            rcases ex v u h (G.symm uv) with k | k | k
            · exact absurd k a.1
            · exact absurd k a.2.2.1
            · exact absurd k a.2.2.2.1
          · have tv := Tn t uv h
            rw [wT _ tv, wT _ tv]; omega
        · rw [wM _ hu t] at le; omega
    exact ⟨goal.1, fun _ => goal.2⟩

end Seven
#print axioms Seven.two_exits_way
