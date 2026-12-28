import SevenQuintFlow

/-! # Three pairs behind two sites reach the hub `h₃`

    `Quint.Behind K A h d`: a part `A` of `K` whose only odd exit is `h` and which does not touch the door `d`.
    `Quint.Shut.triple_no`: `Z` has the odd exits `p, q` only. No part `Y` of `Z` that misses the hubs has just one more exit `c`:
    three pairs on one site of `Y` would lose against `p, q` and the doors.
    `Quint.Shut.triple_hub`: so `e`, a unit of `Z` and a third one (in `Z`, or arriving at `q`) win at `h₃`. -/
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

namespace Quint
variable {E : Board V} (Q : Quint G r E)

/-- Everything in `A` reaches the door `d` only past `h`. -/
structure Behind (K A : V → Prop) (h d : V) : Prop where
  sub : ∀ v, A v → K v
  nh : ¬ A h
  nd : ∀ u, A u → ¬ G.adj u d
  ex : ∀ a b, A a → G.adj a b → Q.O b → A b ∨ b = h

variable {Q}
theorem Shut.triple_no {K A A' Z Y : V → Prop} {p q c y : V} (C : Q.Shut K) (B₂ : Q.Behind K A Q.h₂ Q.d₂) (B₃ : Q.Behind K A' Q.h₃ Q.d₃)
    (ZA : ∀ v, Z v → A v) (Z₁ : ∀ u, Z u → ¬ G.adj u Q.d₁) (pA : A p ∧ A' p ∧ ¬ Z p) (qA : A q ∧ A' q ∧ ¬ Z q)
    (Zex : ∀ a b, Z a → G.adj a b → Q.O b → Z b ∨ b = p ∨ b = q)
    (YZ : ∀ v, Y v → Z v ∧ A' v) (cA : A' c) (cY : ¬ Y c) (hy : Y y)
    (Yex : ∀ a b, Y a → G.adj a b → Q.O b → Y b ∨ b = p ∨ b = q ∨ b = c) : False := by
  classical
  have KO := C.sub
  have door : ∀ b, K b → b ≠ Q.d₁ ∧ b ≠ Q.d₂ ∧ b ≠ Q.d₃ := fun b h => ⟨(KO b h).2.1, (KO b h).2.2.1, (KO b h).2.2.2⟩
  have d_r : Q.d₁ ≠ r ∧ Q.d₂ ≠ r ∧ Q.d₃ ≠ r := by
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · have q := Q.d₁r; rw [e] at q; exact G.irrefl _ q
    · have q := Q.d₂r; rw [e] at q; exact G.irrefl _ q
    · have q := Q.d₃r; rw [e] at q; exact G.irrefl _ q
  have yZ := (YZ y hy).1
  have yK := B₂.sub _ (ZA _ yZ)
  have pK := B₂.sub _ pA.1
  have qK := B₂.sub _ qA.1
  obtain ⟨B, hB⟩ : ∃ B : V → Prop, ∀ v, B v ↔ v = p ∨ v = q ∨ v = Q.d₁ ∨ v = Q.d₂ ∨ v = Q.d₃ := ⟨_, fun _ => Iff.rfl⟩
  have few : sites G B ≤ 5 := Nat.le_trans (sites_mono fun v h => by simpa using (hB v).1 h) (sites_list (G := G) [p, q, Q.d₁, Q.d₂, Q.d₃])
  have Br : ¬ B r := fun h => by
    rcases (hB r).1 h with e | e | e | e | e
    · exact (KO _ pK).1 e.symm
    · exact (KO _ qK).1 e.symm
    · exact d_r.1 e.symm
    · exact d_r.2.1 e.symm
    · exact d_r.2.2 e.symm
  have yB : ¬ B y := fun h => by
    rcases (hB y).1 h with e | e | e | e | e
    · exact pA.2.2 (e ▸ yZ)
    · exact qA.2.2 (e ▸ yZ)
    · exact (door _ yK).1 e
    · exact (door _ yK).2.1 e
    · exact (door _ yK).2.2 e
  let L : Board V := fun v => (if v = r ∨ B v then 0 else 1) + if v = y then 6 else 0
  have win : Solves G L r := upN_three_pairs Q.up Br few y
  have Ly : L y = 7 := by simp only [L]; rw [if_neg (fun h => h.elim (KO _ yK).1 yB)]; simp
  have L1 : ∀ v, v ≠ y → L v ≤ 1 := fun v h => by simp only [L, if_neg h]; split <;> omega
  have L0 : ∀ v, B v → L v = 0 := fun v h => by
    have : v ≠ y := fun e => yB (e ▸ h)
    simp only [L, if_neg this, if_pos (Or.inr h)]
  let k₁ : V → Nat := fun v => if Z v then 1 else if v = p ∨ v = q then 2 else if K v then 3 else if v = Q.d₁ then 4 else 0
  let k₂ : V → Nat := fun v => if Z v then 1 else if v = p ∨ v = q then 2 else if v = Q.h₂ then 4 else if A v then 3 else
    if K v then 5 else if v = Q.d₂ then 6 else 0
  let k₃ : V → Nat := fun v => if Y v then 1 else if v = p ∨ v = q ∨ v = c then 2 else if v = Q.h₃ then 4 else if A' v then 3 else
    if K v then 5 else if v = Q.d₃ then 6 else 0
  -- where an edge out of `K` goes
  have step : ∀ a b, K a → G.adj a b → (K b ∧ Q.O b) ∨ (b = Q.d₁ ∨ b = Q.d₂ ∨ b = Q.d₃) ∧ ¬ K b := fun a b ha ab => by
    rcases C.ex a b ha ab with h | h
    · exact .inl ⟨h, KO b h⟩
    · exact .inr ⟨h, fun k => Q.notdoor (KO b k) h⟩
  have AK := B₂.sub
  have AK' := B₃.sub
  have ZK : ∀ v, Z v → K v := fun v h => AK v (ZA v h)
  have gain4 : ∀ n, gain n ≤ 4 := fun n => by unfold gain; split <;> omega
  refine guard (ι := Fin 3) (W := K) (k := fun i => if i.val = 0 then k₁ else if i.val = 1 then k₂ else k₃)
    (N := fun i => if i.val = 0 then 3 else if i.val = 1 then 5 else 6) (L := L) ?_ ?_ ?_ ?_ ?_ ?_ win
  · intro i a b ha ab
    have all : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    rcases all with e | e | e <;> subst e
    · show gain (k₁ b) ≤ loss (k₁ a)
      by_cases za : Z a
      · have ka : k₁ a = 1 := by simp only [k₁, if_pos za]
        rw [ka]
        rcases step a b ha ab with ⟨kb, ob⟩ | ⟨db, nk⟩
        · rcases Zex a b za ab ob with h | h
          · simp only [k₁, if_pos h]; decide
          · by_cases zb : Z b
            · simp only [k₁, if_pos zb]; decide
            · simp only [k₁, if_neg zb, if_pos h]; decide
        · have nz : ¬ Z b := fun h => nk (ZK b h)
          have npq : ¬ (b = p ∨ b = q) := fun h => nk (h.elim (fun e => e ▸ pK) fun e => e ▸ qK)
          have n1 : b ≠ Q.d₁ := fun e => Z₁ a za (e ▸ ab)
          simp only [k₁, if_neg nz, if_neg npq, if_neg nk, if_neg n1]; decide
      · have la : loss (k₁ a) = 2 := by
          simp only [k₁, if_neg za]; split
          · rfl
          · first | rfl | (rw [if_pos ha]; rfl)
        rw [la]; simp only [k₁]; split; decide; split; decide; split; decide; split <;> decide
    · show gain (k₂ b) ≤ loss (k₂ a)
      by_cases za : Z a
      · have ka : k₂ a = 1 := by simp only [k₂, if_pos za]
        rw [ka]
        rcases step a b ha ab with ⟨kb, ob⟩ | ⟨db, nk⟩
        · rcases Zex a b za ab ob with h | h
          · simp only [k₂, if_pos h]; decide
          · by_cases zb : Z b
            · simp only [k₂, if_pos zb]; decide
            · simp only [k₂, if_neg zb, if_pos h]; decide
        · have nz : ¬ Z b := fun h => nk (ZK b h)
          have npq : ¬ (b = p ∨ b = q) := fun h => nk (h.elim (fun e => e ▸ pK) fun e => e ▸ qK)
          have nh : b ≠ Q.h₂ := fun e => Q.notdoor Q.Oh₂ (e ▸ db)
          have n1 : b ≠ Q.d₂ := fun e => B₂.nd a (ZA a za) (e ▸ ab)
          simp only [k₂, if_neg nz, if_neg npq, if_neg nh, if_neg (fun h => nk (AK b h)), if_neg nk, if_neg n1]; decide
      · by_cases aA : A a
        · have la : 2 ≤ loss (k₂ a) := by
            simp only [k₂, if_neg za]; split
            · decide
            · split
              · decide
              · first | decide | (rw [if_pos aA]; decide)
          refine Nat.le_trans ?_ la
          rcases step a b ha ab with ⟨kb, ob⟩ | ⟨db, nk⟩
          · simp only [k₂]; split; decide; split; decide; split; decide
            rename_i _ _ nh
            rw [if_pos ((B₂.ex a b aA ab ob).resolve_right nh)]; decide
          · have nz : ¬ Z b := fun h => nk (ZK b h)
            have npq : ¬ (b = p ∨ b = q) := fun h => nk (h.elim (fun e => e ▸ pK) fun e => e ▸ qK)
            have nh : b ≠ Q.h₂ := fun e => Q.notdoor Q.Oh₂ (e ▸ db)
            have n1 : b ≠ Q.d₂ := fun e => B₂.nd a aA (e ▸ ab)
            simp only [k₂, if_neg nz, if_neg npq, if_neg nh, if_neg (fun h => nk (AK b h)), if_neg nk, if_neg n1]; decide
        · have npq : ¬ (a = p ∨ a = q) := fun h => aA (h.elim (fun e => e ▸ pA.1) fun e => e ▸ qA.1)
          have la : loss (k₂ a) = 4 := by
            simp only [k₂, if_neg za, if_neg npq]; split
            · rfl
            · first | rfl | (rw [if_neg aA, if_pos ha]; rfl)
          rw [la]; exact gain4 _
    · show gain (k₃ b) ≤ loss (k₃ a)
      by_cases za : Y a
      · have ka : k₃ a = 1 := by simp only [k₃, if_pos za]
        rw [ka]
        rcases step a b ha ab with ⟨kb, ob⟩ | ⟨db, nk⟩
        · rcases Yex a b za ab ob with h | h
          · simp only [k₃, if_pos h]; decide
          · by_cases zb : Y b
            · simp only [k₃, if_pos zb]; decide
            · simp only [k₃, if_neg zb, if_pos h]; decide
        · have nz : ¬ Y b := fun h => nk (AK' b (YZ b h).2)
          have npq : ¬ (b = p ∨ b = q ∨ b = c) := fun h => nk (h.elim (fun e => e ▸ pK) fun h => h.elim (fun e => e ▸ qK) fun e => e ▸ AK' _ cA)
          have nh : b ≠ Q.h₃ := fun e => Q.notdoor Q.Oh₃ (e ▸ db)
          have n1 : b ≠ Q.d₃ := fun e => B₃.nd a (YZ a za).2 (e ▸ ab)
          simp only [k₃, if_neg nz, if_neg npq, if_neg nh, if_neg (fun h => nk (AK' b h)), if_neg nk, if_neg n1]; decide
      · by_cases aA : A' a
        · have la : 2 ≤ loss (k₃ a) := by
            simp only [k₃, if_neg za]; split
            · decide
            · split
              · decide
              · first | decide | (rw [if_pos aA]; decide)
          refine Nat.le_trans ?_ la
          rcases step a b ha ab with ⟨kb, ob⟩ | ⟨db, nk⟩
          · simp only [k₃]; split; decide; split; decide; split; decide
            rename_i _ _ nh
            rw [if_pos ((B₃.ex a b aA ab ob).resolve_right nh)]; decide
          · have nz : ¬ Y b := fun h => nk (AK' b (YZ b h).2)
            have npq : ¬ (b = p ∨ b = q ∨ b = c) := fun h => nk (h.elim (fun e => e ▸ pK) fun h => h.elim (fun e => e ▸ qK) fun e => e ▸ AK' _ cA)
            have nh : b ≠ Q.h₃ := fun e => Q.notdoor Q.Oh₃ (e ▸ db)
            have n1 : b ≠ Q.d₃ := fun e => B₃.nd a aA (e ▸ ab)
            simp only [k₃, if_neg nz, if_neg npq, if_neg nh, if_neg (fun h => nk (AK' b h)), if_neg nk, if_neg n1]; decide
        · have npq : ¬ (a = p ∨ a = q ∨ a = c) := fun h => aA (h.elim (fun e => e ▸ pA.2.1) fun h => h.elim (fun e => e ▸ qA.2.1) fun e => e ▸ cA)
          have la : loss (k₃ a) = 4 := by
            simp only [k₃, if_neg za, if_neg npq]; split
            · rfl
            · first | rfl | (rw [if_neg aA, if_pos ha]; rfl)
          rw [la]; exact gain4 _
  · intro a b ha ab nb
    have db := (step a b ha ab).resolve_left fun h => nb h.1
    have nz : ¬ Z b := fun h => nb (ZK b h)
    have ny : ¬ Y b := fun h => nz (YZ b h).1
    have npq : ¬ (b = p ∨ b = q) := fun h => nb (h.elim (fun e => e ▸ pK) fun e => e ▸ qK)
    have npc : ¬ (b = p ∨ b = q ∨ b = c) := fun h => nb (h.elim (fun e => e ▸ pK) fun h => h.elim (fun e => e ▸ qK) fun e => e ▸ AK' _ cA)
    rcases db.1 with e | e | e
    · refine ⟨fun h => d_r.1 (e.symm.trans h), 0, ?_⟩
      show 3 < wo (k₁ b) 2
      simp only [k₁, if_neg nz, if_neg npq, if_neg nb, if_pos e]; decide
    · refine ⟨fun h => d_r.2.1 (e.symm.trans h), 1, ?_⟩
      show 5 < wo (k₂ b) 2
      have nh : b ≠ Q.h₂ := fun e' => Q.notdoor Q.Oh₂ (.inr (.inl (e'.symm.trans e)))
      simp only [k₂, if_neg nz, if_neg npq, if_neg nh, if_neg (fun h => nb (AK b h)), if_neg nb, if_pos e]; decide
    · refine ⟨fun h => d_r.2.2 (e.symm.trans h), 2, ?_⟩
      show 6 < wo (k₃ b) 2
      have nh : b ≠ Q.h₃ := fun e' => Q.notdoor Q.Oh₃ (.inr (.inr (e'.symm.trans e)))
      simp only [k₃, if_neg ny, if_neg npc, if_neg nh, if_neg (fun h => nb (AK' b h)), if_neg nb, if_pos e]; decide
  · intro i
    have all : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    have yp : ¬ (y = p ∨ y = q) := fun h => yB ((hB y).2 (h.elim .inl fun h => .inr (.inl h)))
    have bl : ∀ v, (v = p ∨ v = q) → L v = 0 := fun v h => L0 v ((hB v).2 (h.elim .inl fun h => .inr (.inl h)))
    have low : ∀ k v, v ≠ y → (k = 0 ∨ k = 1 ∨ k = 3 ∨ k = 5) → wo k (L v) = 0 := fun k v h hk => by
      have := L1 v h
      rcases hk with e | e | e | e <;> subst e <;> simp only [wo] <;> omega
    have z0 : ∀ k v, L v = 0 → wo k (L v) = 0 := fun k v h => by rw [h]; unfold wo; split <;> rfl
    rcases all with e | e | e <;> subst e
    · show total G.verts (fun v => wo (k₁ v) (L v)) ≤ 3
      refine start_le (a := y) (b := y) (c := y) (n := 3) (m := 0) (l := 0) (fun v => ?_) (by omega)
      by_cases e : v = y
      · subst e; have : k₁ v = 1 := by simp only [k₁, if_pos yZ]
        rw [this, Ly]; simp only [if_true]; decide
      · have : wo (k₁ v) (L v) = 0 := by
          by_cases h1 : Z v
          · exact low _ v e (by simp only [k₁, if_pos h1]; decide)
          by_cases h2 : v = p ∨ v = q
          · exact z0 _ v (bl v h2)
          by_cases h3 : K v
          · exact low _ v e (by simp only [k₁, if_neg h1, if_neg h2, if_pos h3]; decide)
          by_cases h4 : v = Q.d₁
          · exact z0 _ v (L0 v ((hB v).2 (.inr (.inr (.inl h4)))))
          · exact low _ v e (by simp only [k₁, if_neg h1, if_neg h2, if_neg h3, if_neg h4]; decide)
        rw [this]; exact Nat.zero_le _
    · show total G.verts (fun v => wo (k₂ v) (L v)) ≤ 5
      refine start_le (a := y) (b := Q.h₂) (c := y) (n := 3) (m := 2) (l := 0) (fun v => ?_) (by omega)
      by_cases e : v = y
      · subst e; have : k₂ v = 1 := by simp only [k₂, if_pos yZ]
        rw [this, Ly]; simp only [if_true]; have : wo 1 7 = 3 := rfl
        rw [this]; omega
      · by_cases h1 : Z v
        · rw [low _ v e (by simp only [k₂, if_pos h1]; decide)]; exact Nat.zero_le _
        by_cases h2 : v = p ∨ v = q
        · rw [z0 _ v (bl v h2)]; exact Nat.zero_le _
        by_cases h3 : v = Q.h₂
        · have : k₂ v = 4 := by simp only [k₂, if_neg h1, if_neg h2, if_pos h3]
          have l1 := L1 v e
          rw [this, if_pos h3]; simp only [wo]; omega
        by_cases h4 : A v
        · rw [low _ v e (by simp only [k₂, if_neg h1, if_neg h2, if_neg h3, if_pos h4]; decide)]; exact Nat.zero_le _
        by_cases h5 : K v
        · rw [low _ v e (by simp only [k₂, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]; decide)]; exact Nat.zero_le _
        by_cases h6 : v = Q.d₂
        · rw [z0 _ v (L0 v ((hB v).2 (.inr (.inr (.inr (.inl h6))))))]; exact Nat.zero_le _
        · rw [low _ v e (by simp only [k₂, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6]; decide)]; exact Nat.zero_le _
    · show total G.verts (fun v => wo (k₃ v) (L v)) ≤ 6
      refine start_le (a := y) (b := Q.h₃) (c := c) (n := 3) (m := 2) (l := 1) (fun v => ?_) (by omega)
      by_cases e : v = y
      · subst e; have : k₃ v = 1 := by simp only [k₃, if_pos hy]
        rw [this, Ly]; simp only [if_true]; have : wo 1 7 = 3 := rfl
        rw [this]; omega
      · by_cases h1 : Y v
        · rw [low _ v e (by simp only [k₃, if_pos h1]; decide)]; exact Nat.zero_le _
        by_cases h2 : v = p ∨ v = q
        · rw [z0 _ v (bl v h2)]; exact Nat.zero_le _
        by_cases h2' : v = c
        · have : k₃ v = 2 := by simp only [k₃, if_neg h1, if_pos (show v = p ∨ v = q ∨ v = c from .inr (.inr h2'))]
          have l1 := L1 v e
          rw [this, if_pos h2']; simp only [wo]; omega
        have h2'' : ¬ (v = p ∨ v = q ∨ v = c) := fun h => h.elim (fun h => h2 (.inl h)) fun h => h.elim (fun h => h2 (.inr h)) h2'
        by_cases h3 : v = Q.h₃
        · have : k₃ v = 4 := by simp only [k₃, if_neg h1, if_neg h2'', if_pos h3]
          have l1 := L1 v e
          rw [this, if_pos h3]; simp only [wo]; omega
        by_cases h4 : A' v
        · rw [low _ v e (by simp only [k₃, if_neg h1, if_neg h2'', if_neg h3, if_pos h4]; decide)]; exact Nat.zero_le _
        by_cases h5 : K v
        · rw [low _ v e (by simp only [k₃, if_neg h1, if_neg h2'', if_neg h3, if_neg h4, if_pos h5]; decide)]; exact Nat.zero_le _
        by_cases h6 : v = Q.d₃
        · rw [z0 _ v (L0 v ((hB v).2 (.inr (.inr (.inr (.inr h6))))))]; exact Nat.zero_le _
        · rw [low _ v e (by simp only [k₃, if_neg h1, if_neg h2'', if_neg h3, if_neg h4, if_neg h5, if_neg h6]; decide)]; exact Nat.zero_le _
  · intro v nv; exact L1 v fun e => nv (e ▸ yK)
  · exact fun h => (KO _ h).1 rfl
  · have ry : r ≠ y := fun e => (KO _ yK).1 e.symm
    simp only [L, if_neg ry]; simp

/-- **Three units win at `h₃`.** -/
theorem Shut.triple_hub {K A A' Z : V → Prop} {p q y t : V} (C : Q.Shut K) (B₂ : Q.Behind K A Q.h₂ Q.d₂) (B₃ : Q.Behind K A' Q.h₃ Q.d₃)
    (ZA : ∀ v, Z v → A v) (Z₁ : ∀ u, Z u → ¬ G.adj u Q.d₁) (pA : A p ∧ A' p ∧ ¬ Z p) (qA : A q ∧ A' q ∧ ¬ Z q)
    (Zex : ∀ a b, Z a → G.adj a b → Q.O b → Z b ∨ b = p ∨ b = q) (z₃ : Z Q.h₃) (ze : Z Q.e)
    (hy : Z y ∧ A' y) (ht : (Z t ∧ A' t) ∨ (t = q ∧ Nbr G Z q)) :
    Can G (onSet Z ⊞ packs 2 [Q.e, y, t]) (single r 1) := by
  classical
  have ZO : ∀ v, Z v → Q.O v := fun v h => C.sub v (B₂.sub v (ZA v h))
  have qO : Q.O q := C.sub _ (B₂.sub _ qA.1)
  have nd₁ : ∀ v, Q.O v → v ≠ Q.d₁ := fun v h => h.2.1
  have nd₂ : ∀ v, Q.O v → v ≠ Q.d₂ := fun v h => h.2.2.1
  have eh : Q.e ≠ Q.h₃ := fun e => (Q.unit_O Q.Ee).2 (.inr (.inr e))
  have yh : y ≠ Q.h₃ := fun e => B₃.nh (e ▸ hy.2)
  have th : t ≠ Q.h₃ := fun e => ht.elim (fun h => B₃.nh (e ▸ h.2)) fun h => B₃.nh (e ▸ h.1 ▸ qA.2.1)
  have tO : Q.O t := ht.elim (fun h => ZO t h.1) fun h => h.1 ▸ qO
  rcases flow_cut (G := G) (fun v => Z v ∧ v ≠ Q.h₃) [Q.e, y, t] Q.h₃ Q.d₁ Q.d₂ 3 0 0 3 (nd₁ _ Q.Oh₃) (nd₂ _ Q.Oh₃) Q.d₁₂ (by
      intro x hx
      have : x = Q.e ∨ x = y ∨ x = t := by simpa using hx
      rcases this with e | e | e <;> subst e
      · exact ⟨eh, nd₁ _ Q.Oe, nd₂ _ Q.Oe⟩
      · exact ⟨yh, nd₁ _ (ZO _ hy.1), nd₂ _ (ZO _ hy.1)⟩
      · exact ⟨th, nd₁ _ tO, nd₂ _ tO⟩) with ⟨g₁, g₂, g₃, l₁, l₂, l₃, sum, can⟩ | ⟨R, sub, cost⟩
  · have e₁ : g₁ = 3 := by omega
    subst e₁
    have four : Can G (single Q.h₃ 4) (single r 1) := Can.deliver.2 (hub_four_delivers Q.hd₃ Q.d₃r)
    refine (((can.add (Can.refl (single Q.h₃ 1))).less (U := single Q.h₃ 4) fun v => ?_).trans four).more fun v => ?_
    · simp only [addBoard, single]; split <;> omega
    · simp only [addBoard, onSet, single]
      by_cases e : v = Q.h₃
      · subst e; simp [z₃]; omega
      · by_cases z : Z v <;> simp [z, e]
  · exfalso
    have nt : ¬ Nbr G R Q.h₃ := fun h => by rw [if_pos h] at cost; omega
    have nRe : ¬ R Q.e := fun h => nt ⟨_, h, Q.eh₃⟩
    simp only [unmet, if_neg nRe, if_neg nt] at cost
    -- a site of `R` in `Z` gives the forbidden part
    have key : ∀ y₀, R y₀ → Z y₀ → A' y₀ → False := fun y₀ r₀ z₀ a₀ => by
      obtain ⟨c, hc, hc'⟩ := site_name (G := G) (p := fun w => (Z w ∧ w ≠ Q.h₃) ∧ w ≠ Q.h₃ ∧ w ≠ Q.d₁ ∧ w ≠ Q.d₂ ∧ ¬ R w ∧ Nbr G R w) p (by omega)
      obtain ⟨c', cA', cY', cc⟩ : ∃ c', A' c' ∧ ¬ (R c' ∧ Z c' ∧ A' c') ∧ (A' c → c' = c) := by
        by_cases a : A' c
        · exact ⟨c, a, fun h => hc'.elim (fun e => pA.2.2 (e ▸ h.2.1)) fun k => k.2.2.2.2.1 h.1, fun _ => rfl⟩
        · exact ⟨p, pA.2.1, fun h => pA.2.2 h.2.1, fun h => absurd h a⟩
      refine C.triple_no B₂ B₃ (Z := Z) (Y := fun v => R v ∧ Z v ∧ A' v) (p := p) (q := q) (c := c') (y := y₀) ZA Z₁ pA qA Zex
        (fun v h => ⟨h.2.1, h.2.2⟩) cA' cY' ⟨r₀, z₀, a₀⟩ fun a b ha ab ob => ?_
      rcases Zex a b ha.2.1 ab ob with zb | e | e
      · have bh : b ≠ Q.h₃ := fun e => nt ⟨a, ha.1, e ▸ ab⟩
        have ab' : A' b := (B₃.ex a b ha.2.2 ab ob).resolve_right bh
        by_cases rb : R b
        · exact .inl ⟨rb, zb, ab'⟩
        · have q := hc b ⟨⟨zb, bh⟩, bh, nd₁ _ ob, nd₂ _ ob, rb, a, ha.1, ab⟩
          exact .inr (.inr (.inr (q.trans (cc (q ▸ ab')).symm)))
      · exact .inr (.inl e)
      · exact .inr (.inr (.inl e))
    by_cases ry : R y
    · exact key y ry hy.1 hy.2
    by_cases rt : R t
    · rcases ht with h | ⟨e, n, zn, nq⟩
      · exact key t rt h.1 h.2
      · subst e
        have nh : n ≠ Q.h₃ := fun e => nt ⟨t, rt, e ▸ G.symm nq⟩
        have an : A' n := (B₃.ex t n qA.2.1 (G.symm nq) (ZO n zn)).resolve_right nh
        by_cases rn : R n
        · exact key n rn zn an
        · have := sites_drop (G := G) (p := fun w => (Z w ∧ w ≠ Q.h₃) ∧ w ≠ Q.h₃ ∧ w ≠ Q.d₁ ∧ w ≠ Q.d₂ ∧ ¬ R w ∧ Nbr G R w) (a := n)
            ⟨⟨zn, nh⟩, nh, nd₁ _ (ZO n zn), nd₂ _ (ZO n zn), rn, t, rt, G.symm nq⟩
          simp only [if_neg ry, if_pos rt] at cost; omega
    · simp only [if_neg ry, if_neg rt] at cost; omega

end Quint
end Seven
#print axioms Seven.Quint.Shut.triple_no
#print axioms Seven.Quint.Shut.triple_hub
