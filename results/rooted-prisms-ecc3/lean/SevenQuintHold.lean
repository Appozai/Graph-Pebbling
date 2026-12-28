import SevenQuintFree

/-! # The crossings, part one

    `Quint.Shut.lone`: a closed part with a unit and without `h₁`: two wins.
    `Quint.Shut.merged`: `a₂, b₂, e` bring one pebble to `h₁` or `d₁` and two to the door `d` (two wins), or a cheap set holds them back.
    `Quint.Shut.crossing`: `h₁` has a way to `d` past the set `X` and its hub: two wins, or a cheap set again. -/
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

theorem unmet_ex {R : V → Prop} {xs : List V} (h : unmet R xs < xs.length) : ∃ x, x ∈ xs ∧ R x := by
  classical
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases k : R x
    · exact ⟨x, List.mem_cons_self, k⟩
    · obtain ⟨y, m, ry⟩ := ih (by simp only [unmet, if_neg k, List.length_cons] at h; omega)
      exact ⟨y, List.mem_cons_of_mem _ m, ry⟩

theorem unmet_all {R : V → Prop} {xs : List V} (h : unmet R xs = 0) : ∀ x, x ∈ xs → R x := by
  classical
  induction xs with
  | nil => intro x m; simp at m
  | cons x xs ih =>
    have k : R x := Classical.byContradiction fun k => by simp only [unmet, if_neg k] at h; omega
    simp only [unmet, if_pos k] at h
    intro y m
    rcases List.mem_cons.1 m with e | m
    · exact e ▸ k
    · exact ih (by omega) y m

theorem unmet_none {R : V → Prop} {xs : List V} (h : ∀ x, x ∈ xs → ¬ R x) : unmet R xs = xs.length := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [unmet, if_neg (h x List.mem_cons_self), List.length_cons, ih fun y m => h y (List.mem_cons_of_mem _ m)]; omega

theorem unmet_uncross (A B : V → Prop) (xs : List V) :
    unmet (fun v => A v ∧ B v) xs + unmet (fun v => A v ∨ B v) xs = unmet A xs + unmet B xs := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [unmet]
    by_cases a : A x <;> by_cases b : B x <;> simp only [a, b, and_true, true_and, and_false, or_true, true_or, or_false, false_or, false_and, if_true, if_false] <;> omega

theorem rim_gen (p A B : V → Prop) : sites G (fun v => p v ∧ ¬ (A v ∧ B v) ∧ Nbr G (fun v => A v ∧ B v) v) +
    sites G (fun v => p v ∧ ¬ (A v ∨ B v) ∧ Nbr G (fun v => A v ∨ B v) v) ≤
    sites G (fun v => p v ∧ ¬ A v ∧ Nbr G A v) + sites G (fun v => p v ∧ ¬ B v ∧ Nbr G B v) := by
  classical
  unfold sites
  rw [← total_add, ← total_add]
  refine total_le_total fun v _ => ?_
  obtain ⟨i, hi⟩ : ∃ i : Prop, i ↔ (p v ∧ ¬ (A v ∧ B v) ∧ Nbr G (fun v => A v ∧ B v) v) := ⟨_, Iff.rfl⟩
  obtain ⟨o, ho⟩ : ∃ o : Prop, o ↔ (p v ∧ ¬ (A v ∨ B v) ∧ Nbr G (fun v => A v ∨ B v) v) := ⟨_, Iff.rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Prop, a ↔ (p v ∧ ¬ A v ∧ Nbr G A v) := ⟨_, Iff.rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Prop, b ↔ (p v ∧ ¬ B v ∧ Nbr G B v) := ⟨_, Iff.rfl⟩
  have h1 : i → a ∨ b := fun h => by
    obtain ⟨o, n, u, hu, uv⟩ := hi.1 h
    by_cases k : A v
    · exact .inr (hb.2 ⟨o, fun b => n ⟨k, b⟩, u, hu.2, uv⟩)
    · exact .inl (ha.2 ⟨o, k, u, hu.1, uv⟩)
  have h2 : o → a ∨ b := fun h => by
    obtain ⟨o, n, u, hu, uv⟩ := ho.1 h
    exact hu.elim (fun hu => .inl (ha.2 ⟨o, fun a => n (.inl a), u, hu, uv⟩)) fun hu => .inr (hb.2 ⟨o, fun b => n (.inr b), u, hu, uv⟩)
  have h3 : i → o → a ∧ b := fun h h' => by
    obtain ⟨o, _, u, hu, uv⟩ := hi.1 h
    obtain ⟨_, n, _⟩ := ho.1 h'
    exact ⟨ha.2 ⟨o, fun a => n (.inl a), u, hu.1, uv⟩, hb.2 ⟨o, fun b => n (.inr b), u, hu.2, uv⟩⟩
  simp only [← hi, ← ho, ← ha, ← hb]
  by_cases i' : i <;> by_cases o' : o <;> by_cases a' : a <;> by_cases b' : b <;> simp_all

theorem site_if (a : V) (c : Prop) [Decidable c] : sites G (fun v => v = a ∧ c) ≤ if c then 1 else 0 := by
  by_cases h : c
  · rw [if_pos h]; exact Nat.le_trans (sites_mono fun v k => k.1) (Nat.le_of_eq (sites_eq a))
  · rw [if_neg h]
    have z : sites G (fun _ : V => False) = 0 := by unfold sites; exact total_zero_of_all_zero fun v _ => by simp
    exact Nat.le_trans (sites_mono fun v k => h k.2) (Nat.le_of_eq z)

namespace Quint
variable {E : Board V} {Q : Quint G r E}

variable (Q) in
/-- What is looked for: two wins, or a bare set with `e` and a unit of group two and at most three exits. -/
def Fine (K : V → Prop) : Prop := Delivers G E r 2 ∨
  ∃ I x₂, Q.Bare K I ∧ (x₂ = Q.a₂ ∨ x₂ = Q.b₂) ∧ I x₂ ∧ I Q.e ∧ sites G (Q.ORim I) ≤ 3

/-- The three units aimed. -/
theorem three_mem {x : V} (h : x ∈ [Q.a₂, Q.b₂, Q.e]) : x = Q.a₂ ∨ x = Q.b₂ ∨ x = Q.e := by simpa using h

theorem Shut.lone {K X : V → Prop} (C : Q.Shut K) (XK : ∀ v, X v → K v) (nh : ¬ X Q.h₁)
    (cl : ∀ a b, X a → G.adj a b → Q.O b → X b) (h : ∃ x, x ∈ [Q.a₂, Q.b₂, Q.e] ∧ X x) : Delivers G E r 2 := by
  have n₁ : ¬ X Q.a₁ := fun h => nh (cl _ _ h Q.a₁h₁ Q.Oh₁)
  have n₁' : ¬ X Q.b₁ := fun h => nh (cl _ _ h Q.b₁h₁ Q.Oh₁)
  have ab : X Q.a₂ → X Q.b₂ := fun h => cl _ _ (cl _ _ h Q.a₂h₂ Q.Oh₂) (G.symm Q.b₂h₂) Q.Ob₂
  have ba : X Q.b₂ → X Q.a₂ := fun h => cl _ _ (cl _ _ h Q.b₂h₂ Q.Oh₂) (G.symm Q.a₂h₂) Q.Oa₂
  by_cases k : X Q.a₂
  · exact Q.split_win (K := X) (fun v h => C.sub v (XK v h)) cl k (ab k) ⟨Q.Oa₁, n₁⟩ ⟨Q.Ob₁, n₁'⟩ fun v => by simp only [u, addBoard]; omega
  · have k' : ¬ X Q.b₂ := fun h => k (ba h)
    have he : X Q.e := by
      obtain ⟨x, m, hx⟩ := h
      rcases three_mem m with e | e | e
      · exact absurd (e ▸ hx) k
      · exact absurd (e ▸ hx) k'
      · exact e ▸ hx
    exact Q.alone_wins ⟨X, ⟨fun v h => C.sub v (XK v h), fun a b h ab => by
      rcases C.ex a b (XK a h) ab with q | q
      · exact .inl (cl a b h ab (C.sub b q))
      · exact .inr q⟩, he, n₁, n₁', k, k'⟩

variable (Q) in
/-- The odd exits of `X` in `K`, without `h₁`. -/
def Rk (K X : V → Prop) (w : V) : Prop := (K w ∧ w ≠ Q.h₁) ∧ ¬ X w ∧ Nbr G X w

open Classical in
theorem Shut.merged {K : V → Prop} (C : Q.Shut K) (Ka₂ : K Q.a₂) (Kb₂ : K Q.b₂) (Ke : K Q.e) {d : V} (hd : d = Q.d₂ ∨ d = Q.d₃) :
    Delivers G E r 2 ∨ ∃ X : V → Prop, (∀ v, X v → K v ∧ v ≠ Q.h₁) ∧ unmet X [Q.a₂, Q.b₂, Q.e] + sites G (Q.Rk K X) +
      (if Nbr G X d then 2 else 0) + (if Nbr G X Q.h₁ ∨ Nbr G X Q.d₁ then 1 else 0) ≤ 2 := by
  have dr : G.adj d r := hd.elim (fun e => e ▸ Q.d₂r) fun e => e ▸ Q.d₃r
  have od : ∀ v, Q.O v → v ≠ d := fun v o e => Q.notdoor o (.inr (hd.imp (fun h => e.trans h) fun h => e.trans h))
  have dd : d ≠ Q.d₁ := hd.elim (fun e => e ▸ Q.d₁₂.symm) fun e => e ▸ Q.d₁₃.symm
  have hub : ∀ {x}, 2 ≤ E x → x ≠ Q.h₁ := fun h e => (Q.unit_O h).2 (.inl e)
  have ms : ∀ x, x ∈ [Q.a₂, Q.b₂, Q.e] → K x ∧ x ≠ Q.h₁ := fun x m => by
    rcases three_mem m with e | e | e <;> subst e
    · exact ⟨Ka₂, hub Q.Ea₂⟩
    · exact ⟨Kb₂, hub Q.Eb₂⟩
    · exact ⟨Ke, hub Q.Ee⟩
  have os : ∀ x, x ∈ [Q.a₂, Q.b₂, Q.e] → x ≠ Q.h₁ ∧ x ≠ d ∧ x ≠ Q.d₁ := fun x m =>
    ⟨(ms x m).2, od x (C.sub x (ms x m).1), (C.sub x (ms x m).1).2.1⟩
  have base : ∀ v, onSet (fun v => K v ∧ v ≠ Q.h₁) v + single Q.h₁ 1 v ≤ onSet Q.O v := fun v => by
    simp only [onSet, single]
    by_cases e : v = Q.h₁
    · rw [if_neg (fun h => h.2 e), if_pos e, if_pos (e ▸ Q.Oh₁)]; omega
    · rw [if_neg e]
      by_cases k : K v
      · rw [if_pos ⟨k, e⟩, if_pos (C.sub v k)]; omega
      · rw [if_neg (fun h => k h.1)]; omega
  have cut : ∀ R : V → Prop, sites G (Q.Rk K R) ≤ sites G (fun w => (K w ∧ w ≠ Q.h₁) ∧ w ≠ Q.h₁ ∧ w ≠ d ∧ w ≠ Q.d₁ ∧ ¬ R w ∧ Nbr G R w) := fun R =>
    sites_mono fun w h => ⟨h.1, h.1.2, od w (C.sub w h.1.1), (C.sub w h.1.1).2.1, h.2.1, h.2.2⟩
  rcases flow_cut (G := G) (fun v => K v ∧ v ≠ Q.h₁) [Q.a₂, Q.b₂, Q.e] Q.h₁ d Q.d₁ 1 2 0 3 (od _ Q.Oh₁) Q.Oh₁.2.1 dd os with
    ⟨g₁, g₂, g₃, l₁, l₂, l₃, sum, can⟩ | ⟨A, subA, costA⟩
  · left
    have a : g₁ = 1 := by omega
    have b : g₂ = 2 := by omega
    subst a; subst b
    have four : Can G (single Q.h₁ 4) (single r 1) := Can.deliver.2 (hub_four_delivers Q.hd₁ Q.d₁r)
    have c := ((((can.add (Can.refl (single Q.h₁ 1))).add ((Can.move Q.a₁h₁).add (Can.move Q.b₁h₁))).less (U := single Q.h₁ 4 ⊞ single d 2) fun v => by
      simp only [addBoard, single]; split <;> split <;> omega).trans (four.add (Can.move dr))).less (U := single r 2) fun v => by
        simp only [addBoard, single]; split <;> omega
    refine Q.play_one (S := Q.O) (U := Q.u) (c.more fun v => ?_) (fun _ h => h) fun _ => Nat.le_refl _
    have := base v
    simp only [packs, u, addBoard]; omega
  rcases flow_cut (G := G) (fun v => K v ∧ v ≠ Q.h₁) [Q.a₂, Q.b₂, Q.e] Q.h₁ d Q.d₁ 0 2 1 3 (od _ Q.Oh₁) Q.Oh₁.2.1 dd os with
    ⟨g₁, g₂, g₃, l₁, l₂, l₃, sum, can⟩ | ⟨B, subB, costB⟩
  · left
    have a : g₃ = 1 := by omega
    have b : g₂ = 2 := by omega
    subst a; subst b
    have p₃ : Can G (single Q.a₁ 2 ⊞ single Q.h₁ 1) (single Q.d₁ 1) :=
      (((Can.move (G := G) Q.a₁h₁).add (Can.refl (single Q.h₁ 1))).less (U := single Q.h₁ 2) fun v => by
        simp only [addBoard, single]; split <;> omega).trans (Can.move Q.hd₁)
    have c := (((can.add p₃).less (U := single Q.d₁ 2 ⊞ single d 2) fun v => by
      simp only [addBoard, single]; split <;> split <;> omega).trans ((Can.move Q.d₁r).add (Can.move dr))).less (U := single r 2) fun v => by
        simp only [addBoard, single]; split <;> omega
    refine Q.play_one (S := Q.O) (U := Q.u) (c.more fun v => ?_) (fun _ h => h) fun _ => Nat.le_refl _
    have := base v
    simp only [packs, u, addBoard]; omega
  right
  have sA : ∀ v, A v → K v ∧ v ≠ Q.h₁ := fun v h => (subA v h).1.elim id (ms v)
  have sB : ∀ v, B v → K v ∧ v ≠ Q.h₁ := fun v h => (subB v h).1.elim id (ms v)
  have cA := cut A
  have cB := cut B
  have uu := unmet_uncross A B [Q.a₂, Q.b₂, Q.e]
  have ss := rim_gen (G := G) (fun w => K w ∧ w ≠ Q.h₁) A B
  have dn : (if Nbr G (fun v => A v ∧ B v) d then 2 else 0) + (if Nbr G (fun v => A v ∨ B v) d then 2 else 0) ≤
      (if Nbr G A d then 2 else 0) + (if Nbr G B d then 2 else 0) := by
    have h1 : Nbr G (fun v => A v ∧ B v) d → Nbr G A d ∧ Nbr G B d := fun ⟨u, h, k⟩ => ⟨⟨u, h.1, k⟩, ⟨u, h.2, k⟩⟩
    have h2 : Nbr G (fun v => A v ∨ B v) d → Nbr G A d ∨ Nbr G B d := fun ⟨u, h, k⟩ => h.elim (fun h => .inl ⟨u, h, k⟩) fun h => .inr ⟨u, h, k⟩
    by_cases i : Nbr G (fun v => A v ∧ B v) d <;> by_cases o : Nbr G (fun v => A v ∨ B v) d <;> by_cases a : Nbr G A d <;> by_cases b : Nbr G B d <;>
      simp only [i, o, a, b, if_true, if_false] <;> first | omega | (exfalso; simp [i, o, a, b] at h1 h2)
  have zi : (if Nbr G (fun v => A v ∧ B v) Q.h₁ ∨ Nbr G (fun v => A v ∧ B v) Q.d₁ then 1 else 0) ≤ (if Nbr G A Q.h₁ then 1 else 0) + (if Nbr G B Q.d₁ then 1 else 0) := by
    by_cases i : Nbr G (fun v => A v ∧ B v) Q.h₁ ∨ Nbr G (fun v => A v ∧ B v) Q.d₁
    · rcases i with ⟨u, h, k⟩ | ⟨u, h, k⟩
      · rw [if_pos (show Nbr G A Q.h₁ from ⟨u, h.1, k⟩)]; split <;> omega
      · rw [if_pos (show Nbr G B Q.d₁ from ⟨u, h.2, k⟩)]; split <;> omega
    · rw [if_neg i]; exact Nat.zero_le _
  have zo : (if Nbr G (fun v => A v ∨ B v) Q.h₁ ∨ Nbr G (fun v => A v ∨ B v) Q.d₁ then 1 else 0) ≤ 1 := by split <;> omega
  have si : sites G (Q.Rk K fun v => A v ∧ B v) = sites G (fun v => (K v ∧ v ≠ Q.h₁) ∧ ¬ (A v ∧ B v) ∧ Nbr G (fun v => A v ∧ B v) v) := rfl
  have so : sites G (Q.Rk K fun v => A v ∨ B v) = sites G (fun v => (K v ∧ v ≠ Q.h₁) ∧ ¬ (A v ∨ B v) ∧ Nbr G (fun v => A v ∨ B v) v) := rfl
  have sa : sites G (Q.Rk K A) = sites G (fun v => (K v ∧ v ≠ Q.h₁) ∧ ¬ A v ∧ Nbr G A v) := rfl
  have sb : sites G (Q.Rk K B) = sites G (fun v => (K v ∧ v ≠ Q.h₁) ∧ ¬ B v ∧ Nbr G B v) := rfl
  by_cases pick : unmet (fun v => A v ∧ B v) [Q.a₂, Q.b₂, Q.e] + sites G (Q.Rk K fun v => A v ∧ B v) +
      (if Nbr G (fun v => A v ∧ B v) d then 2 else 0) + (if Nbr G (fun v => A v ∧ B v) Q.h₁ ∨ Nbr G (fun v => A v ∧ B v) Q.d₁ then 1 else 0) ≤ 2
  · exact ⟨_, fun v h => sA v h.1, pick⟩
  · refine ⟨fun v => A v ∨ B v, fun v h => h.elim (sA v) (sB v), ?_⟩
    omega

/-- **Crossing.** `X` holds `a₂, b₂, e`; its odd exits are `h` and `h₁`; it does not touch `d`. -/
theorem Shut.crossing {K X : V → Prop} {h d : V} (C : Q.Shut K) (Kh₁ : K Q.h₁) (hd : G.adj h d) (dr : G.adj d r) (dd : d ≠ Q.d₁)
    (Kh : K h) (hh : Q.h₁ ≠ h) (XK : ∀ v, X v → K v ∧ v ≠ Q.h₁) (Xh : ¬ X h) (xa₂ : X Q.a₂) (xb₂ : X Q.b₂) (xe : X Q.e)
    (Xex : ∀ a b, X a → G.adj a b → Q.O b → X b ∨ b = h ∨ b = Q.h₁) (hU : ∃ x, x ∈ [Q.a₂, Q.b₂, Q.e] ∧ G.adj x h)
    (over : ∃ t, Join G (fun v => K v ∧ ¬ X v ∧ v ≠ h) Q.h₁ t ∧ G.adj t d)
    (verdict : ∀ Y : V → Prop, (∀ v, Y v → X v) → (∀ u, Y u → ¬ G.adj u Q.d₁) → unmet Y [Q.a₂, Q.b₂, Q.e] + sites G (Q.ORim Y) ≤ 2 → Q.Fine K) :
    Q.Fine K := by
  classical
  have KO := C.sub
  have Oh := KO h Kh
  have ms : ∀ x, x ∈ [Q.a₂, Q.b₂, Q.e] → X x := fun x m => by
    rcases three_mem m with e | e | e <;> subst e; exact xa₂; exact xb₂; exact xe
  have os : ∀ x, x ∈ [Q.a₂, Q.b₂, Q.e] → x ≠ Q.h₁ ∧ x ≠ Q.d₁ ∧ x ≠ h := fun x m =>
    ⟨(XK x (ms x m)).2, (KO x (XK x (ms x m)).1).2.1, fun e => Xh (e ▸ ms x m)⟩
  have four : Can G (single Q.h₁ 4) (single r 1) := Can.deliver.2 (hub_four_delivers Q.hd₁ Q.d₁r)
  rcases flow_cut (G := G) X [Q.a₂, Q.b₂, Q.e] Q.h₁ Q.d₁ h 1 1 1 3 Q.Oh₁.2.1 hh Oh.2.1.symm os with
    ⟨g₁, g₂, g₃, l₁, l₂, l₃, sum, can⟩ | ⟨Y, sub, cost⟩
  · left
    have a : g₁ = 1 := by omega
    have b : g₂ = 1 := by omega
    have c : g₃ = 1 := by omega
    subst a; subst b; subst c
    obtain ⟨t, jt, td⟩ := over
    have w : Way G (fun v => (K v ∧ ¬ X v ∧ v ≠ h) ∧ ¬ v = Q.h₁) d Q.h₁ := by
      rcases way_last_in (H := fun v => v = Q.h₁) (join_way jt td) with k | ⟨f, e, _, k⟩
      · exact k
      · subst e; exact k
    have dK : ¬ K d := fun k => by
      rcases C.ex d r k dr with q | q | q | q
      · exact (KO r q).1 rfl
      · have p := Q.d₁r; rw [← q] at p; exact G.irrefl _ p
      · have p := Q.d₂r; rw [← q] at p; exact G.irrefl _ p
      · have p := Q.d₃r; rw [← q] at p; exact G.irrefl _ p
    have dT : ¬ (fun v => (K v ∧ ¬ X v ∧ v ≠ h) ∧ ¬ v = Q.h₁) d := fun k => dK k.1.1
    have lane := way_send w dT
    have c := (((can.add ((Can.refl (single Q.h₁ 1 ⊞ single h 1)).add ((Can.move (G := G) Q.a₁h₁).add (Can.move Q.b₁h₁)))).add
      (Can.refl (onSet fun v => (K v ∧ ¬ X v ∧ v ≠ h) ∧ ¬ v = Q.h₁))).less
      (U := (onSet (fun v => (K v ∧ ¬ X v ∧ v ≠ h) ∧ ¬ v = Q.h₁) ⊞ single Q.h₁ 2) ⊞ (single Q.h₁ 2 ⊞ (single h 2 ⊞ single Q.d₁ 1))) fun v => by
        have t1 : single Q.h₁ 2 v = 2 * single Q.h₁ 1 v := by simp only [single]; split <;> rfl
        have t2 : single h 2 v = 2 * single h 1 v := by simp only [single]; split <;> rfl
        simp only [addBoard, t1, t2]; omega).trans (lane.add ((Can.move Q.hd₁).add ((Can.move hd).add (Can.refl (single Q.d₁ 1)))))
    have c' := ((c.less (U := single Q.d₁ 2 ⊞ single d 2) fun v => by
      simp only [addBoard, single]; split <;> split <;> omega).trans ((Can.move Q.d₁r).add (Can.move dr))).less (U := single r 2) fun v => by
        simp only [addBoard, single]; split <;> omega
    refine Q.play_one (S := Q.O) (U := Q.u) (c'.more fun v => ?_) (fun _ h => h) fun _ => Nat.le_refl _
    have st : onSet X v + onSet (fun v => (K v ∧ ¬ X v ∧ v ≠ h) ∧ ¬ v = Q.h₁) v + single Q.h₁ 1 v + single h 1 v ≤ onSet Q.O v := by
      simp only [onSet, single]
      by_cases e : v = Q.h₁
      · have n1 : ¬ X v := fun k => (XK v k).2 e
        have n2 : v ≠ h := fun k => hh (e.symm.trans k)
        rw [if_neg n1, if_neg (fun k => k.2 e), if_pos e, if_neg n2, if_pos (e ▸ Q.Oh₁)]; omega
      · by_cases e' : v = h
        · rw [if_neg (fun k => Xh (e' ▸ k)), if_neg (fun k => k.1.2.2 e'), if_neg e, if_pos e', if_pos (e' ▸ Oh)]; omega
        · by_cases x : X v
          · rw [if_pos x, if_neg (fun k => k.1.2.1 x), if_neg e, if_neg e', if_pos (KO v (XK v x).1)]; omega
          · by_cases k : K v
            · rw [if_neg x, if_pos ⟨⟨k, x, e'⟩, e⟩, if_neg e, if_neg e', if_pos (KO v k)]; omega
            · rw [if_neg x, if_neg (fun q => k q.1.1), if_neg e, if_neg e']; omega
    simp only [packs, u, addBoard]; omega
  -- the first cut
  have YX : ∀ v, Y v → X v := fun v k => (sub v k).1.elim id (ms v)
  have exits : ∀ (Z : V → Prop) (P : V → Prop), (∀ v, Z v → P v ∧ X v) → (∀ v, P v → Q.O v) → ∀ v, Q.ORim Z v →
      (P v ∧ v ≠ Q.h₁ ∧ v ≠ Q.d₁ ∧ v ≠ h ∧ ¬ Z v ∧ Nbr G Z v) ∨ (v = Q.h₁ ∧ Nbr G Z Q.h₁) ∨ (v = h ∧ Nbr G Z h) ∨ (X v ∧ ¬ P v) := fun Z P sz PO v ⟨o, n, u, hu, uv⟩ => by
    rcases Xex u v (sz u hu).2 uv o with k | k | k
    · by_cases p : P v
      · exact .inl ⟨p, (XK v k).2, o.2.1, fun e => Xh (e ▸ k), n, u, hu, uv⟩
      · exact .inr (.inr (.inr ⟨k, p⟩))
    · exact .inr (.inr (.inl ⟨k, u, hu, k ▸ uv⟩))
    · exact .inr (.inl ⟨k, u, hu, k ▸ uv⟩)
  have rimY : sites G (Q.ORim Y) ≤ sites G (fun w => X w ∧ w ≠ Q.h₁ ∧ w ≠ Q.d₁ ∧ w ≠ h ∧ ¬ Y w ∧ Nbr G Y w) +
      (if Nbr G Y Q.h₁ then 1 else 0) + (if Nbr G Y h then 1 else 0) := by
    refine Nat.le_trans (sites_mono (q := fun v => ((X v ∧ v ≠ Q.h₁ ∧ v ≠ Q.d₁ ∧ v ≠ h ∧ ¬ Y v ∧ Nbr G Y v) ∨ (v = Q.h₁ ∧ Nbr G Y Q.h₁)) ∨ (v = h ∧ Nbr G Y h)) fun v k => ?_)
      (Nat.le_trans (sites_or _ _) (Nat.add_le_add (Nat.le_trans (sites_or _ _) (Nat.add_le_add_left (site_if _ _) _)) (site_if _ _)))
    rcases exits Y X (fun v k => ⟨YX v k, YX v k⟩) (fun v k => KO v (XK v k).1) v k with q | q | q | q
    · exact .inl (.inl q)
    · exact .inl (.inr q)
    · exact .inr q
    · exact absurd q.1 q.2
  by_cases n₁ : ¬ Nbr G Y Q.d₁
  · rw [if_neg n₁] at cost
    exact verdict Y YX (fun u h k => n₁ ⟨u, h, k⟩) (by omega)
  replace n₁ := Classical.not_not.1 n₁
  rw [if_pos n₁] at cost
  have lone : ∀ Z : V → Prop, (∀ v, Z v → K v ∧ v ≠ Q.h₁) → (∀ v, ¬ Q.ORim Z v) → unmet Z [Q.a₂, Q.b₂, Q.e] ≤ 2 → Q.Fine K := fun Z zk no few =>
    .inl (C.lone (fun v k => (zk v k).1) (fun k => (zk _ k).2 rfl) (fun a b ha ab ob => Classical.byContradiction fun nb => no b ⟨ob, nb, a, ha, ab⟩)
      (unmet_ex (Nat.lt_of_le_of_lt few (by simp))))
  by_cases zero : sites G (Q.ORim Y) = 0
  · exact lone Y (fun v k => XK v (YX v k)) (site_none zero) (by omega)
  have full := unmet_all (R := Y) (xs := [Q.a₂, Q.b₂, Q.e]) (by omega)
  obtain ⟨x, mx, xh⟩ := hU
  have rh : Q.ORim Y h := ⟨Oh, fun k => Xh (YX _ k), x, full x mx, xh⟩
  have only : ∀ v, Q.ORim Y v → v = h := fun v k => sites_only (G := G) (p := Q.ORim Y) (by omega) rh k
  obtain ⟨T, hT⟩ : ∃ T : V → Prop, ∀ v, T v ↔ K v ∧ ¬ Y v ∧ v ≠ Q.h₁ := ⟨_, fun _ => Iff.rfl⟩
  have Th : T h := (hT h).2 ⟨Kh, fun k => Xh (YX _ k), fun e => hh e.symm⟩
  by_cases go : ¬ ∃ t, Join G T h t ∧ G.adj t Q.h₁
  · refine lone (fun v => Y v ∨ Join G T h v) (fun v k => k.elim (fun k => XK v (YX v k)) fun j => ⟨((hT v).1 j.last).1, ((hT v).1 j.last).2.2⟩)
      (fun v ⟨o, n, u, hu, uv⟩ => ?_) (by
        have := unmet_uncross (fun v => Y v) (fun v => Join G T h v) [Q.a₂, Q.b₂, Q.e]
        have z : unmet (fun v => Y v ∨ Join G T h v) [Q.a₂, Q.b₂, Q.e] = 0 := by
          simp only [unmet]
          rw [if_pos (Or.inl (full _ (by simp))), if_pos (Or.inl (full _ (by simp))), if_pos (Or.inl (full _ (by simp)))]
        omega)
    rcases hu with hu | hu
    · by_cases yv : Y v
      · exact n (.inl yv)
      · have e := only v ⟨o, yv, u, hu, uv⟩
        exact n (.inr (by rw [e]; exact .refl Th))
    · have kv : K v := (C.ex u v ((hT u).1 hu.last).1 uv).resolve_right (Q.notdoor o)
      by_cases e : v = Q.h₁
      · exact go ⟨u, hu, e ▸ uv⟩
      · exact n (.inr (hu.tail uv ((hT v).2 ⟨kv, fun k => n (.inl k), e⟩)))
  obtain ⟨t, jt, th⟩ := Classical.not_not.1 go
  rcases flow_cut (G := G) Y [Q.a₂, Q.b₂, Q.e] h Q.d₁ Q.h₁ 1 2 0 3 Oh.2.1 (fun e => hh e.symm) Q.Oh₁.2.1.symm
    (fun x m => ⟨(os x m).2.2, (os x m).2.1, (os x m).1⟩) with ⟨g₁, g₂, g₃, l₁, l₂, l₃, sum, can⟩ | ⟨Z, subZ, costZ⟩
  · left
    have a : g₁ = 1 := by omega
    have b : g₂ = 2 := by omega
    subst a; subst b
    have p := own_send jt th (fun k => ((hT _).1 k).2.2 rfl) Th
    have c := (((can.add ((Can.refl (onSet T)).add (Can.refl (single Q.h₁ 1 ⊞ single Q.a₁ 2 ⊞ single Q.b₁ 2)))).less
      (U := (onSet T ⊞ single h 1) ⊞ (single Q.h₁ 1 ⊞ (single Q.a₁ 2 ⊞ (single Q.b₁ 2 ⊞ single Q.d₁ 2)))) fun v => by simp only [addBoard]; omega).trans
      (p.add ((Can.refl (single Q.h₁ 1)).add ((Can.move Q.a₁h₁).add ((Can.move Q.b₁h₁).add (Can.move Q.d₁r)))))).less (U := single Q.h₁ 4 ⊞ single r 1) fun v => by
        simp only [addBoard, single]; split <;> split <;> omega
    have c' := (c.trans (four.add (Can.refl (single r 1)))).less (U := single r 2) fun v => by simp only [addBoard, single]; split <;> omega
    refine Q.play_one (S := Q.O) (U := Q.u) (c'.more fun v => ?_) (fun _ h => h) fun _ => Nat.le_refl _
    have st : onSet Y v + onSet T v + single Q.h₁ 1 v ≤ onSet Q.O v := by
      simp only [onSet, single]
      by_cases e : v = Q.h₁
      · rw [if_neg (fun k => (XK v (YX v k)).2 e), if_neg (fun k => ((hT v).1 k).2.2 e), if_pos e, if_pos (e ▸ Q.Oh₁)]; omega
      · by_cases y : Y v
        · rw [if_pos y, if_neg (fun k => ((hT v).1 k).2.1 y), if_neg e, if_pos (KO v (XK v (YX v y)).1)]; omega
        · by_cases k : T v
          · rw [if_neg y, if_pos k, if_neg e, if_pos (KO v ((hT v).1 k).1)]; omega
          · rw [if_neg y, if_neg k, if_neg e]; omega
    simp only [packs, u, addBoard]; omega
  · have ZY : ∀ v, Z v → Y v := fun v k => (subZ v k).1.elim id (full v)
    have rimZ : sites G (Q.ORim Z) ≤ sites G (fun w => Y w ∧ w ≠ h ∧ w ≠ Q.d₁ ∧ w ≠ Q.h₁ ∧ ¬ Z w ∧ Nbr G Z w) + (if Nbr G Z h then 1 else 0) := by
      refine Nat.le_trans (sites_mono (q := fun v => (Y v ∧ v ≠ h ∧ v ≠ Q.d₁ ∧ v ≠ Q.h₁ ∧ ¬ Z v ∧ Nbr G Z v) ∨ (v = h ∧ Nbr G Z h)) fun v ⟨o, n, u, hu, uv⟩ => ?_)
        (Nat.le_trans (sites_or _ _) (Nat.add_le_add_left (site_if _ _) _))
      by_cases y : Y v
      · exact .inl ⟨y, fun e => Xh (e ▸ YX v y), o.2.1, (XK v (YX v y)).2, n, u, hu, uv⟩
      · have e := only v ⟨o, y, u, ZY u hu, uv⟩
        exact .inr ⟨e, u, hu, e ▸ uv⟩
    by_cases k₁ : Nbr G Z Q.d₁
    · rw [if_pos k₁] at costZ
      have fz := unmet_all (R := Z) (xs := [Q.a₂, Q.b₂, Q.e]) (by omega)
      rw [if_pos (show Nbr G Z h from ⟨x, fz x mx, xh⟩)] at costZ; omega
    · rw [if_neg k₁] at costZ
      exact verdict Z (fun v k => YX v (ZY v k)) (fun u h k => k₁ ⟨u, h, k⟩) (by omega)

end Quint
end Seven
#print axioms Seven.Quint.Shut.lone
#print axioms Seven.Quint.Shut.merged
#print axioms Seven.Quint.Shut.crossing
