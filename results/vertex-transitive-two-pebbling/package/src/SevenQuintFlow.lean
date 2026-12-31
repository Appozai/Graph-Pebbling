import SevenQuintNut

/-! # Flow with a readable cut

    `flow_cut`: pairs on listed sites flow through `P` to three sinks with bounds, or a set `R` holds them back, and its cost is
    (listed sites outside `R`) + (sites of `P` next to `R`) + (bounds of the sinks next to `R`).
    `site_name`: a set with at most one site is covered by one name. -/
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

/-- `n` pebbles on every listed site. -/
def packs (n : Nat) : List V → Board V
  | [] => fun _ => 0
  | x :: xs => single x n ⊞ packs n xs

open Classical in
/-- How many listed sites lie outside `R`. -/
noncomputable def unmet (R : V → Prop) : List V → Nat
  | [] => 0
  | x :: xs => (if R x then 0 else 1) + unmet R xs

/-- `R` has a neighbour `s`. -/
def Nbr (G : Graph V) (R : V → Prop) (s : V) : Prop := ∃ u, R u ∧ G.adj u s

theorem packs_two (xs : List V) (v : V) : packs 2 xs v = 2 * packs 1 xs v := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have t : single x 2 v = 2 * single x 1 v := by simp only [single]; split <;> rfl
    simp only [packs, addBoard, ih, t]; omega

theorem packs_zero {xs : List V} {v : V} (h : v ∉ xs) : packs 1 xs v = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h1 : v ≠ x := fun e => h (e ▸ List.mem_cons_self)
    have h2 := ih fun m => h (List.mem_cons_of_mem _ m)
    simp [packs, addBoard, single, h1, h2]

open Classical in
theorem unmet_le (R : V → Prop) (xs : List V) : unmet R xs ≤ total G.verts (fun v => if ¬ R v then packs 1 xs v else 0) := by
  have t : ∀ (z : V) c, total G.verts (fun v => if v = z then c else 0) = c := fun z c => total_ite_eq G.nodup (G.complete z) c
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    refine Nat.le_trans (Nat.add_le_add_left ih _) ?_
    show (if R x then 0 else 1) + _ ≤ _
    rw [← t x (if R x then 0 else 1), ← total_add]
    refine total_le_total fun v _ => ?_
    by_cases e : v = x
    · subst e; by_cases h : R v <;> simp [h, packs, addBoard, single]
    · by_cases h : R v <;> simp [h, e, packs, addBoard, single]

theorem site_name {p : V → Prop} (o : V) (h : sites G p ≤ 1) : ∃ c, (∀ v, p v → v = c) ∧ (c = o ∨ p c) := by
  by_cases k : ∃ c, p c
  · obtain ⟨c, hc⟩ := k; exact ⟨c, fun v hv => sites_only h hc hv, .inr hc⟩
  · exact ⟨o, fun v hv => (k ⟨v, hv⟩).elim, .inl rfl⟩

theorem site_none {p : V → Prop} (h : sites G p = 0) (v : V) : ¬ p v := fun hv => by
  have := sites_drop (G := G) (p := p) hv; omega

open Classical in
/-- **Flow or cut.** -/
theorem flow_cut (P : V → Prop) (xs : List V) (s₁ s₂ s₃ : V) (c₁ c₂ c₃ k : Nat) (n₁₂ : s₁ ≠ s₂) (n₁₃ : s₁ ≠ s₃) (n₂₃ : s₂ ≠ s₃)
    (out : ∀ x, x ∈ xs → x ≠ s₁ ∧ x ≠ s₂ ∧ x ≠ s₃) :
    (∃ g₁ g₂ g₃, g₁ ≤ c₁ ∧ g₂ ≤ c₂ ∧ g₃ ≤ c₃ ∧ g₁ + g₂ + g₃ = k ∧
      Can G (onSet P ⊞ packs 2 xs) (single s₁ g₁ ⊞ single s₂ g₂ ⊞ single s₃ g₃)) ∨
    ∃ R : V → Prop, (∀ v, R v → (P v ∨ v ∈ xs) ∧ v ≠ s₁ ∧ v ≠ s₂ ∧ v ≠ s₃) ∧
      unmet R xs + sites G (fun w => P w ∧ w ≠ s₁ ∧ w ≠ s₂ ∧ w ≠ s₃ ∧ ¬ R w ∧ Nbr G R w) +
      (if Nbr G R s₁ then c₁ else 0) + (if Nbr G R s₂ then c₂ else 0) + (if Nbr G R s₃ then c₃ else 0) < k := by
  have t : ∀ (z : V) c, total G.verts (fun v => if v = z then c else 0) = c := fun z c => total_ite_eq G.nodup (G.complete z) c
  obtain ⟨Sk, hSk⟩ : ∃ Sk : V → Prop, ∀ v, Sk v ↔ v = s₁ ∨ v = s₂ ∨ v = s₃ := ⟨_, fun _ => Iff.rfl⟩
  let cs : V → Nat := fun v => if v = s₁ then c₁ else if v = s₂ then c₂ else c₃
  have e₁ : cs s₁ = c₁ := by simp [cs]
  have e₂ : cs s₂ = c₂ := by simp [cs, n₁₂.symm]
  have e₃ : cs s₃ = c₃ := by simp [cs, n₁₃.symm, n₂₃.symm]
  have S₁ : Sk s₁ := (hSk _).2 (.inl rfl)
  have S₂ : Sk s₂ := (hSk _).2 (.inr (.inl rfl))
  have S₃ : Sk s₃ := (hSk _).2 (.inr (.inr rfl))
  have three : ∀ f : V → Nat, total G.verts (fun v => if Sk v then f v else 0) = f s₁ + f s₂ + f s₃ := fun f => by
    rw [← t s₁ (f s₁), ← t s₂ (f s₂), ← t s₃ (f s₃), ← total_add, ← total_add]
    refine total_congr fun v _ => ?_
    by_cases a : v = s₁
    · rw [a, if_pos S₁, if_pos rfl, if_neg n₁₂, if_neg n₁₃]; rfl
    · by_cases b : v = s₂
      · rw [b, if_pos S₂, if_pos rfl, if_neg n₁₂.symm, if_neg n₂₃]; omega
      · by_cases c : v = s₃
        · rw [c, if_pos S₃, if_pos rfl, if_neg n₁₃.symm, if_neg n₂₃.symm]; omega
        · rw [if_neg (fun h => ((hSk v).1 h).elim a fun h => h.elim b c), if_neg a, if_neg b, if_neg c]
  rcases menger_cap (G := G) (packs 1 xs) cs P Sk k (fun v h => packs_zero fun m => by
      have := out v m; exact ((hSk v).1 h).elim this.1 fun h => h.elim this.2.1 this.2.2) with ⟨m, adj, stop, hit, cap, bal⟩ | ⟨X, no, few⟩
  · left
    refine ⟨into G m s₁, into G m s₂, into G m s₃, e₁ ▸ cap _ S₁, e₂ ▸ cap _ S₂, e₃ ▸ cap _ S₃, by rw [← hit]; exact (three _).symm, ?_⟩
    refine (can_of_menger_cap (B := onSet P ⊞ packs 2 xs) adj stop bal fun v _ => ?_).less fun v => ?_
    · simp only [addBoard, onSet, packs_two]; by_cases h : P v <;> simp [h]
    · by_cases a : v = s₁
      · rw [a]; simp only [if_pos S₁, addBoard, single, if_true, if_neg n₁₂, if_neg n₁₃]; omega
      · by_cases b : v = s₂
        · rw [b]; simp only [if_pos S₂, addBoard, single, if_true, if_neg n₁₂.symm, if_neg n₂₃]; omega
        · by_cases c : v = s₃
          · rw [c]; simp only [if_pos S₃, addBoard, single, if_true, if_neg n₁₃.symm, if_neg n₂₃.symm]; omega
          · simp only [addBoard, single, if_neg a, if_neg b, if_neg c]; exact Nat.zero_le _
  · right
    obtain ⟨R, hR⟩ : ∃ R : V → Prop, ∀ v, R v ↔ X v ∧ (P v ∨ v ∈ xs) := ⟨_, fun _ => Iff.rfl⟩
    refine ⟨R, fun v h => ⟨((hR v).1 h).2, ?_⟩, Nat.lt_of_le_of_lt ?_ few⟩
    · have n := no v ((hR v).1 h).1
      exact ⟨fun e => n (e ▸ S₁), fun e => n (e ▸ S₂), fun e => n (e ▸ S₃)⟩
    · have m1 : unmet R xs ≤ total G.verts (fun v => if ¬ X v then packs 1 xs v else 0) := by
        refine Nat.le_trans (unmet_le (G := G) R xs) (total_le_total fun v _ => ?_)
        by_cases x : X v
        · by_cases m : P v ∨ v ∈ xs
          · rw [if_neg (fun h => h ((hR v).2 ⟨x, m⟩))]; exact Nat.zero_le _
          · rw [packs_zero fun h => m (.inr h)]; split <;> exact Nat.zero_le _
        · rw [if_pos x, if_pos (fun h => x ((hR v).1 h).1)]; exact Nat.le_refl _
      have m2 : sites G (fun w => P w ∧ w ≠ s₁ ∧ w ≠ s₂ ∧ w ≠ s₃ ∧ ¬ R w ∧ Nbr G R w) +
          ((if Nbr G R s₁ then c₁ else 0) + (if Nbr G R s₂ then c₂ else 0) + (if Nbr G R s₃ then c₃ else 0)) ≤
          total G.verts (fun w => if ¬ X w ∧ ∃ u, X u ∧ G.adj u w then (if Sk w then cs w else if P w then 1 else 0) else 0) := by
        have q := three fun v => if Nbr G R v then cs v else 0
        rw [e₁, e₂, e₃] at q
        rw [← q]; unfold sites; rw [← total_add]
        refine total_le_total fun v _ => ?_
        by_cases sk : Sk v
        · have nx : ¬ X v := fun h => no v h sk
          have np : ¬ (P v ∧ v ≠ s₁ ∧ v ≠ s₂ ∧ v ≠ s₃ ∧ ¬ R v ∧ Nbr G R v) := fun h =>
            ((hSk v).1 sk).elim h.2.1 fun k => k.elim h.2.2.1 h.2.2.2.1
          rw [if_neg np, if_pos sk]
          by_cases tv : Nbr G R v
          · obtain ⟨u, hu, uv⟩ := tv
            rw [if_pos ⟨u, hu, uv⟩, if_pos ⟨nx, u, ((hR u).1 hu).1, uv⟩, if_pos sk]; omega
          · rw [if_neg tv]; omega
        · rw [if_neg sk]
          by_cases p : P v ∧ v ≠ s₁ ∧ v ≠ s₂ ∧ v ≠ s₃ ∧ ¬ R v ∧ Nbr G R v
          · obtain ⟨u, hu, uv⟩ := p.2.2.2.2.2
            have nx : ¬ X v := fun h => p.2.2.2.2.1 ((hR v).2 ⟨h, .inl p.1⟩)
            rw [if_pos p, if_pos ⟨nx, u, ((hR u).1 hu).1, uv⟩, if_neg sk, if_pos p.1]; omega
          · rw [if_neg p]; omega
      omega

namespace Quint
variable {E : Board V} {Q : Quint G r E}

theorem Shut.bare_two {K I : V → Prop} (C : Q.Shut K) (B : Q.Bare K I) {x : V} (hx : I x) {p q : V}
    (all : ∀ v, Q.ORim I v → v = p ∨ v = q) : False := by
  have h := C.three_exits B hx
  have : sites G (Q.ORim I) ≤ 2 := Nat.le_trans (Nat.le_trans (sites_mono fun v h => by simpa using all v h) (sites_list (G := G) [p, q])) (by simp)
  omega

theorem rim_three {I : V → Prop} {p q t : V} (all : ∀ v, Q.ORim I v → v = p ∨ v = q ∨ v = t) : sites G (Q.ORim I) ≤ 3 :=
  Nat.le_trans (Nat.le_trans (sites_mono fun v h => by simpa using all v h) (sites_list (G := G) [p, q, t])) (by simp)

end Quint
end Seven
#print axioms Seven.flow_cut
