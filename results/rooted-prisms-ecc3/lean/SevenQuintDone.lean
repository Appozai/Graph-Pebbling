import SevenQuintHold

/-! # No way to the root: two wins. The case 6-NF-A is closed

    `Quint.Shut.hold`: a shut `K` with all five units gives two wins or a bare set with few exits.
    `Quint.noway_wins`, `quint_wins`: every `Quint` wins twice.
    `fiveDoors_holds`, `sixSpare_holds`: the case with six pairs and one filling step left. -/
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
variable {E : Board V} {Q : Quint G r E}

/-- `h₁` reaches `d` only past `X` and `h`: then all of it lies behind `h`. -/
theorem Shut.extend_behind {K X : V → Prop} {h d : V} (C : Q.Shut K) (Kh₁ : K Q.h₁) (hh : Q.h₁ ≠ h) (XK : ∀ v, X v → K v ∧ v ≠ Q.h₁) (Xh : ¬ X h)
    (Xd : ∀ u, X u → ¬ G.adj u d) (Xex : ∀ a b, X a → G.adj a b → Q.O b → X b ∨ b = h ∨ b = Q.h₁)
    (no : ¬ ∃ t, Join G (fun v => K v ∧ ¬ X v ∧ v ≠ h) Q.h₁ t ∧ G.adj t d) :
    ∃ A, Q.Behind K A h d ∧ (∀ v, X v → A v) ∧ A Q.h₁ := by
  classical
  have s₁ : (fun v => K v ∧ ¬ X v ∧ v ≠ h) Q.h₁ := ⟨Kh₁, fun k => (XK _ k).2 rfl, hh⟩
  refine ⟨fun v => X v ∨ Join G (fun v => K v ∧ ¬ X v ∧ v ≠ h) Q.h₁ v, ⟨fun v k => k.elim (fun k => (XK v k).1) fun j => j.last.1,
    fun k => k.elim Xh fun j => j.last.2.2 rfl, fun u k ud => k.elim (fun k => Xd u k ud) fun j => no ⟨u, j, ud⟩, fun a b ha ab ob => ?_⟩, fun v => .inl, .inr (.refl s₁)⟩
  rcases ha with ha | ha
  · rcases Xex a b ha ab ob with k | k | k
    · exact .inl (.inl k)
    · exact .inr k
    · exact .inl (.inr (by rw [k]; exact .refl s₁))
  · by_cases bh : b = h
    · exact .inr bh
    by_cases xb : X b
    · exact .inl (.inl xb)
    · exact .inl (.inr (ha.tail ab ⟨(C.ex a b ha.last.1 ab).resolve_right (Q.notdoor ob), xb, bh⟩))

theorem Shut.verdict_two {K X X' Y : V → Prop} {h' d d' : V} (C : Q.Shut K) (doors : (d = Q.d₂ ∧ d' = Q.d₃) ∨ (d = Q.d₃ ∧ d' = Q.d₂))
    (XK : ∀ v, X v → K v ∧ v ≠ Q.h₁) (Xd : ∀ u, X u → ¬ G.adj u d) (Xd' : ∀ u, X' u → ¬ G.adj u d')
    (Xex' : ∀ a b, X' a → G.adj a b → Q.O b → X' b ∨ b = h' ∨ b = Q.h₁) (all : ∀ x, x ∈ [Q.a₂, Q.b₂, Q.e] → X' x)
    (YX : ∀ v, Y v → X v) (Y₁ : ∀ u, Y u → ¬ G.adj u Q.d₁) (cost : unmet Y [Q.a₂, Q.b₂, Q.e] + sites G (Q.ORim Y) ≤ 2) : Q.Fine K := by
  classical
  have B : Q.Bare K fun v => Y v ∧ X' v := ⟨fun v k => (XK v (YX v k.1)).1, fun a b k ab => by
    rcases C.ex a b (XK a (YX a k.1)).1 ab with q | q | q | q
    · exact C.sub b q
    · exact absurd (q ▸ ab) (Y₁ a k.1)
    · rcases doors with ⟨e, _⟩ | ⟨_, e⟩
      · exact absurd (by rw [e, ← q]; exact ab) (Xd a (YX a k.1))
      · exact absurd (by rw [e, ← q]; exact ab) (Xd' a k.2)
    · rcases doors with ⟨_, e⟩ | ⟨e, _⟩
      · exact absurd (by rw [e, ← q]; exact ab) (Xd' a k.2)
      · exact absurd (by rw [e, ← q]; exact ab) (Xd a (YX a k.1))⟩
  have few : sites G (Q.ORim fun v => Y v ∧ X' v) ≤ sites G (Q.ORim Y) + 1 := by
    refine Nat.le_trans (sites_mono (q := fun v => Q.ORim Y v ∨ v = h') fun v ⟨o, n, u, hu, uv⟩ => ?_)
      (Nat.le_trans (sites_or _ _) (Nat.add_le_add_left (Nat.le_of_eq (sites_eq h')) _))
    by_cases y : Y v
    · rcases Xex' u v hu.2 uv o with k | k | k
      · exact absurd ⟨y, k⟩ n
      · exact .inr k
      · exact absurd k (XK v (YX v y)).2
    · exact .inl ⟨o, y, u, hu.1, uv⟩
  obtain ⟨x, mx, yx⟩ := unmet_ex (R := Y) (xs := [Q.a₂, Q.b₂, Q.e]) (by simp only [List.length_cons, List.length_nil]; omega)
  have three := C.three_exits B (x := x) ⟨yx, all x mx⟩
  have full := unmet_all (R := Y) (xs := [Q.a₂, Q.b₂, Q.e]) (by omega)
  exact .inr ⟨_, Q.a₂, B, .inl rfl, ⟨full _ (by simp), all _ (by simp)⟩, ⟨full _ (by simp), all _ (by simp)⟩, by omega⟩

/-- **A shut set with all units.** -/
theorem Shut.hold {K : V → Prop} (C : Q.Shut K) (Ka₁ : K Q.a₁) (Kb₁ : K Q.b₁) (Ka₂ : K Q.a₂) (Kb₂ : K Q.b₂) (Ke : K Q.e) : Q.Fine K := by
  classical
  have KO := C.sub
  have inK : ∀ a b, K a → G.adj a b → Q.O b → K b := fun a b ha ab ob => (C.ex a b ha ab).resolve_right (Q.notdoor ob)
  have Kh₁ := inK _ _ Ka₁ Q.a₁h₁ Q.Oh₁
  have Kh₂ := inK _ _ Ka₂ Q.a₂h₂ Q.Oh₂
  have Kh₃ := inK _ _ Ke Q.eh₃ Q.Oh₃
  have hub : ∀ {x}, 2 ≤ E x → ¬ Q.Hub x := fun h => (Q.unit_O h).2
  have loneZ : ∀ Z : V → Prop, (∀ v, Z v → K v ∧ v ≠ Q.h₁) → sites G (Q.Rk K Z) = 0 → ¬ Nbr G Z Q.h₁ → (∃ x, x ∈ [Q.a₂, Q.b₂, Q.e] ∧ Z x) → Q.Fine K :=
    fun Z ZK zero nz ex => .inl (C.lone (fun v k => (ZK v k).1) (fun k => (ZK _ k).2 rfl) (fun a b ha ab ob => Classical.byContradiction fun nb =>
      site_none (G := G) zero b ⟨⟨inK a b (ZK a ha).1 ab ob, fun e => nz ⟨a, ha, e ▸ ab⟩⟩, nb, a, ha, ab⟩) ex)
  rcases C.merged Ka₂ Kb₂ Ke (d := Q.d₂) (.inl rfl) with w | ⟨X₂, K₂, c₂⟩
  · exact .inl w
  rcases C.merged Ka₂ Kb₂ Ke (d := Q.d₃) (.inr rfl) with w | ⟨X₃, K₃, c₃⟩
  · exact .inl w
  have len : ([Q.a₂, Q.b₂, Q.e] : List V).length = 3 := rfl
  by_cases n₂ : Nbr G X₂ Q.d₂
  · rw [if_pos n₂] at c₂
    have z : ¬ (Nbr G X₂ Q.h₁ ∨ Nbr G X₂ Q.d₁) := fun h => by rw [if_pos h] at c₂; omega
    exact loneZ X₂ K₂ (by omega) (fun h => z (.inl h)) (unmet_ex (by omega))
  by_cases n₃ : Nbr G X₃ Q.d₃
  · rw [if_pos n₃] at c₃
    have z : ¬ (Nbr G X₃ Q.h₁ ∨ Nbr G X₃ Q.d₁) := fun h => by rw [if_pos h] at c₃; omega
    exact loneZ X₃ K₃ (by omega) (fun h => z (.inl h)) (unmet_ex (by omega))
  rw [if_neg n₂] at c₂
  rw [if_neg n₃] at c₃
  have D₂ : ∀ u, X₂ u → ¬ G.adj u Q.d₂ := fun u h k => n₂ ⟨u, h, k⟩
  have D₃ : ∀ u, X₃ u → ¬ G.adj u Q.d₃ := fun u h k => n₃ ⟨u, h, k⟩
  by_cases both : ¬ ((Nbr G X₂ Q.h₁ ∨ Nbr G X₂ Q.d₁) ∧ (Nbr G X₃ Q.h₁ ∨ Nbr G X₃ Q.d₁))
  · -- one of the two sets misses `h₁` and `d₁`: the common part is bare
    have B : Q.Bare K fun v => X₂ v ∧ X₃ v := ⟨fun v k => (K₂ v k.1).1, fun a b k ab => by
      rcases C.ex a b (K₂ a k.1).1 ab with q | q | q | q
      · exact KO b q
      · exact (both ⟨.inr ⟨a, k.1, q ▸ ab⟩, .inr ⟨a, k.2, q ▸ ab⟩⟩).elim
      · exact absurd (q ▸ ab) (D₂ a k.1)
      · exact absurd (q ▸ ab) (D₃ a k.2)⟩
    have le : sites G (Q.ORim fun v => X₂ v ∧ X₃ v) ≤ sites G (Q.Rk K fun v => X₂ v ∧ X₃ v) := sites_mono fun v ⟨o, n, u, hu, uv⟩ =>
      ⟨⟨inK u v (K₂ u hu.1).1 uv o, fun e => both ⟨.inl ⟨u, hu.1, e ▸ uv⟩, .inl ⟨u, hu.2, e ▸ uv⟩⟩⟩, n, u, hu, uv⟩
    have uu := unmet_uncross X₂ X₃ [Q.a₂, Q.b₂, Q.e]
    have ss : sites G (Q.Rk K fun v => X₂ v ∧ X₃ v) + sites G (Q.Rk K fun v => X₂ v ∨ X₃ v) ≤ sites G (Q.Rk K X₂) + sites G (Q.Rk K X₃) :=
      rim_gen (G := G) (fun w => K w ∧ w ≠ Q.h₁) X₂ X₃
    by_cases ne : ∃ x, x ∈ [Q.a₂, Q.b₂, Q.e] ∧ X₂ x ∧ X₃ x
    · obtain ⟨x, mx, hx⟩ := ne
      have three := C.three_exits B (x := x) hx
      have fin : unmet (fun v => X₂ v ∧ X₃ v) [Q.a₂, Q.b₂, Q.e] + sites G (Q.Rk K fun v => X₂ v ∧ X₃ v) ≤ 3 → Q.Fine K := fun h => by
        have full := unmet_all (R := fun v => X₂ v ∧ X₃ v) (xs := [Q.a₂, Q.b₂, Q.e]) (by omega)
        exact .inr ⟨_, Q.a₂, B, .inl rfl, full _ (by simp), full _ (by simp), by omega⟩
      by_cases zero : unmet (fun v => X₂ v ∨ X₃ v) [Q.a₂, Q.b₂, Q.e] + sites G (Q.Rk K fun v => X₂ v ∨ X₃ v) = 0
      · by_cases nU : Nbr G (fun v => X₂ v ∨ X₃ v) Q.h₁
        · obtain ⟨w, hw, wh⟩ := nU
          rcases hw with hw | hw
          · rw [if_pos (show Nbr G X₂ Q.h₁ ∨ Nbr G X₂ Q.d₁ from .inl ⟨w, hw, wh⟩)] at c₂
            exact fin (by omega)
          · rw [if_pos (show Nbr G X₃ Q.h₁ ∨ Nbr G X₃ Q.d₁ from .inl ⟨w, hw, wh⟩)] at c₃
            exact fin (by omega)
        · exact loneZ _ (fun v k => k.elim (K₂ v) (K₃ v)) (by omega) nU ⟨x, mx, .inl hx.1⟩
      · exact fin (by omega)
    · have i3 := unmet_none (R := fun v => X₂ v ∧ X₃ v) (xs := [Q.a₂, Q.b₂, Q.e]) fun x m k => ne ⟨x, m, k⟩
      by_cases two : unmet X₂ [Q.a₂, Q.b₂, Q.e] = 2
      · have z : ¬ (Nbr G X₂ Q.h₁ ∨ Nbr G X₂ Q.d₁) := fun h => by rw [if_pos h] at c₂; omega
        exact loneZ X₂ K₂ (by omega) (fun h => z (.inl h)) (unmet_ex (by omega))
      · have z : ¬ (Nbr G X₃ Q.h₁ ∨ Nbr G X₃ Q.d₁) := fun h => by rw [if_pos h] at c₃; omega
        exact loneZ X₃ K₃ (by omega) (fun h => z (.inl h)) (unmet_ex (by omega))
  replace both := Classical.not_not.1 both
  rw [if_pos both.1] at c₂
  rw [if_pos both.2] at c₃
  -- `X₂` holds all three; its odd exits are `h₂` and `h₁`
  have nh₂ : ¬ X₂ Q.h₂ := fun h => D₂ _ h Q.hd₂
  have nh₃ : ¬ X₃ Q.h₃ := fun h => D₃ _ h Q.hd₃
  have r₂ : Q.Rk K X₂ Q.h₂ := by
    refine ⟨⟨Kh₂, fun e => Q.h₁₂ e.symm⟩, nh₂, ?_⟩
    by_cases h : X₂ Q.a₂
    · exact ⟨_, h, Q.a₂h₂⟩
    by_cases h' : X₂ Q.b₂
    · exact ⟨_, h', Q.b₂h₂⟩
    · simp only [unmet, if_neg h, if_neg h'] at c₂; omega
  have s₂ := sites_drop (G := G) (p := Q.Rk K X₂) r₂
  have f₂ := unmet_all (R := X₂) (xs := [Q.a₂, Q.b₂, Q.e]) (by omega)
  have xa₂ : X₂ Q.a₂ := f₂ _ (by simp)
  have xb₂ : X₂ Q.b₂ := f₂ _ (by simp)
  have xe : X₂ Q.e := f₂ _ (by simp)
  have ex₂ : ∀ a b, X₂ a → G.adj a b → Q.O b → X₂ b ∨ b = Q.h₂ ∨ b = Q.h₁ := fun a b ha ab ob => by
    by_cases xb : X₂ b
    · exact .inl xb
    by_cases e : b = Q.h₁
    · exact .inr (.inr e)
    · exact .inr (.inl (sites_only (G := G) (p := Q.Rk K X₂) (by omega) r₂ ⟨⟨inK a b (K₂ a ha).1 ab ob, e⟩, xb, a, ha, ab⟩))
  have a₁h : Q.a₁ ≠ Q.h₂ ∧ Q.a₁ ≠ Q.h₃ := ⟨fun e => hub Q.Ea₁ (.inr (.inl e)), fun e => hub Q.Ea₁ (.inr (.inr e))⟩
  have b₁h : Q.b₁ ≠ Q.h₂ ∧ Q.b₁ ≠ Q.h₃ := ⟨fun e => hub Q.Eb₁ (.inr (.inl e)), fun e => hub Q.Eb₁ (.inr (.inr e))⟩
  have by₁ : ∀ {A : V → Prop} {h d : V}, Q.Behind K A h d → A Q.h₁ → Q.a₁ ≠ h → Q.b₁ ≠ h → A Q.a₁ ∧ A Q.b₁ := fun B hA na nb =>
    ⟨(B.ex _ _ hA (G.symm Q.a₁h₁) Q.Oa₁).resolve_right na, (B.ex _ _ hA (G.symm Q.b₁h₁) Q.Ob₁).resolve_right nb⟩
  by_cases e₃ : X₃ Q.e
  · -- `X₃` holds all three as well; its odd exits are `h₃` and `h₁`
    have r₃ : Q.Rk K X₃ Q.h₃ := ⟨⟨Kh₃, fun e => Q.h₁₃ e.symm⟩, nh₃, _, e₃, Q.eh₃⟩
    have s₃ := sites_drop (G := G) (p := Q.Rk K X₃) r₃
    have f₃ := unmet_all (R := X₃) (xs := [Q.a₂, Q.b₂, Q.e]) (by omega)
    have ya₂ : X₃ Q.a₂ := f₃ _ (by simp)
    have yb₂ : X₃ Q.b₂ := f₃ _ (by simp)
    have ex₃ : ∀ a b, X₃ a → G.adj a b → Q.O b → X₃ b ∨ b = Q.h₃ ∨ b = Q.h₁ := fun a b ha ab ob => by
      by_cases xb : X₃ b
      · exact .inl xb
      by_cases e : b = Q.h₁
      · exact .inr (.inr e)
      · exact .inr (.inl (sites_only (G := G) (p := Q.Rk K X₃) (by omega) r₃ ⟨⟨inK a b (K₃ a ha).1 ab ob, e⟩, xb, a, ha, ab⟩))
    by_cases o₂ : ∃ t, Join G (fun v => K v ∧ ¬ X₂ v ∧ v ≠ Q.h₂) Q.h₁ t ∧ G.adj t Q.d₂
    · exact C.crossing Kh₁ Q.hd₂ Q.d₂r Q.d₁₂.symm Kh₂ Q.h₁₂ K₂ nh₂ xa₂ xb₂ xe ex₂ ⟨Q.a₂, by simp, Q.a₂h₂⟩ o₂
        fun Y YX Y₁ cost => C.verdict_two (.inl ⟨rfl, rfl⟩) K₂ D₂ D₃ ex₃ f₃ YX Y₁ cost
    by_cases o₃ : ∃ t, Join G (fun v => K v ∧ ¬ X₃ v ∧ v ≠ Q.h₃) Q.h₁ t ∧ G.adj t Q.d₃
    · exact C.crossing Kh₁ Q.hd₃ Q.d₃r Q.d₁₃.symm Kh₃ Q.h₁₃ K₃ nh₃ ya₂ yb₂ e₃ ex₃ ⟨Q.e, by simp, Q.eh₃⟩ o₃
        fun Y YX Y₁ cost => C.verdict_two (.inr ⟨rfl, rfl⟩) K₃ D₃ D₂ ex₂ f₂ YX Y₁ cost
    obtain ⟨A₂, B₂, i₂, t₂⟩ := C.extend_behind Kh₁ Q.h₁₂ K₂ nh₂ D₂ ex₂ o₂
    obtain ⟨A₃, B₃, i₃, t₃⟩ := C.extend_behind Kh₁ Q.h₁₃ K₃ nh₃ D₃ ex₃ o₃
    have u₂ := by₁ B₂ t₂ a₁h.1 b₁h.1
    have u₃ := by₁ B₃ t₃ a₁h.2 b₁h.2
    exact .inl (C.free_door B₂ B₃ ⟨t₂, t₃⟩ ⟨u₂.1, u₃.1⟩ ⟨u₂.2, u₃.2⟩ ⟨i₂ _ xa₂, i₃ _ ya₂⟩ ⟨i₂ _ xb₂, i₃ _ yb₂⟩ ⟨i₂ _ xe, i₃ _ e₃⟩)
  -- `X₃` misses `e`; its only odd exit is `h₁`
  have ya₂ : X₃ Q.a₂ := Classical.byContradiction fun h => by simp only [unmet, if_neg h, if_neg e₃] at c₃; omega
  have yb₂ : X₃ Q.b₂ := Classical.byContradiction fun h => by simp only [unmet, if_neg h, if_neg e₃] at c₃; omega
  have z₃ : sites G (Q.Rk K X₃) = 0 := by simp only [unmet, if_neg e₃] at c₃; omega
  have ex₃ : ∀ a b, X₃ a → G.adj a b → Q.O b → X₃ b ∨ b = Q.h₁ := fun a b ha ab ob => by
    by_cases xb : X₃ b
    · exact .inl xb
    by_cases e : b = Q.h₁
    · exact .inr e
    · exact absurd ⟨⟨inK a b (K₃ a ha).1 ab ob, e⟩, xb, a, ha, ab⟩ (site_none (G := G) z₃ b)
  -- a bare part of both, with a unit of group two
  have clash : ∀ Y : V → Prop, (∀ v, Y v → K v ∧ v ≠ Q.h₁) → (∀ u, Y u → ¬ G.adj u Q.d₁) → (Y Q.a₂ ∨ Y Q.b₂) →
      sites G (Q.ORim fun v => Y v ∧ X₂ v ∧ X₃ v) ≤ 2 → False := fun Y YK Y₁ hx few => by
    have B : Q.Bare K fun v => Y v ∧ X₂ v ∧ X₃ v := ⟨fun v k => (YK v k.1).1, fun a b k ab => by
      rcases C.ex a b (YK a k.1).1 ab with q | q | q | q
      · exact KO b q
      · exact absurd (q ▸ ab) (Y₁ a k.1)
      · exact absurd (q ▸ ab) (D₂ a k.2.1)
      · exact absurd (q ▸ ab) (D₃ a k.2.2)⟩
    have := hx.elim (fun h => C.three_exits B (x := Q.a₂) ⟨h, xa₂, ya₂⟩) fun h => C.three_exits B (x := Q.b₂) ⟨h, xb₂, yb₂⟩
    omega
  by_cases o₂ : ∃ t, Join G (fun v => K v ∧ ¬ X₂ v ∧ v ≠ Q.h₂) Q.h₁ t ∧ G.adj t Q.d₂
  · refine C.crossing Kh₁ Q.hd₂ Q.d₂r Q.d₁₂.symm Kh₂ Q.h₁₂ K₂ nh₂ xa₂ xb₂ xe ex₂ ⟨Q.a₂, by simp, Q.a₂h₂⟩ o₂ fun Y YX Y₁ cost => ?_
    have YK := fun v k => K₂ v (YX v k)
    by_cases hx : Y Q.a₂ ∨ Y Q.b₂
    · refine (clash Y YK Y₁ hx (Nat.le_trans (sites_mono fun v ⟨o, n, u, hu, uv⟩ => ?_) (show sites G (Q.ORim Y) ≤ 2 by omega))).elim
      refine ⟨o, fun y => ?_, u, hu.1, uv⟩
      exact (ex₃ u v hu.2.2 uv o).elim (fun k => n ⟨y, YX v y, k⟩) (YK v y).2
    · have zero : sites G (Q.ORim Y) = 0 := by
        simp only [unmet, if_neg (fun h => hx (.inl h)), if_neg (fun h => hx (.inr h))] at cost; omega
      exact .inl (C.lone (fun v k => (YK v k).1) (fun k => (YK _ k).2 rfl) (fun a b ha ab ob => Classical.byContradiction fun nb =>
        site_none (G := G) zero b ⟨ob, nb, a, ha, ab⟩) (unmet_ex (by omega)))
  obtain ⟨A₂, B₂, i₂, t₂⟩ := C.extend_behind Kh₁ Q.h₁₂ K₂ nh₂ D₂ ex₂ o₂
  have u₂ := by₁ B₂ t₂ a₁h.1 b₁h.1
  have eh₁ : Q.e ≠ Q.h₁ := fun e => hub Q.Ee (.inl e)
  have odoor : ∀ v, Q.O v → v ≠ Q.d₃ ∧ v ≠ Q.d₁ ∧ v ≠ Q.d₂ := fun v o => ⟨o.2.2.2, o.2.1, o.2.2.1⟩
  rcases flow_cut (G := G) (fun v => K v ∧ ¬ X₃ v ∧ v ≠ Q.h₁) [Q.e, Q.h₁] Q.d₃ Q.d₁ Q.d₂ 2 0 0 2 Q.d₁₃.symm Q.d₂₃.symm Q.d₁₂ (by
      intro x hx
      have : x = Q.e ∨ x = Q.h₁ := by simpa using hx
      rcases this with e | e <;> subst e
      · exact odoor _ Q.Oe
      · exact odoor _ Q.Oh₁) with ⟨g₁, g₂, g₃, l₁, l₂, l₃, sum, can⟩ | ⟨Y, sub, cost⟩
  · -- `e` and one pebble from `h₁` win at `d₃`; `a₁, b₁, a₂, b₂` win at `d₁`
    have a : g₁ = 2 := by omega
    subst a
    rcases flow_cut (G := G) X₃ [Q.a₂, Q.b₂] Q.h₁ Q.d₁ Q.d₂ 1 1 0 2 Q.Oh₁.2.1 Q.Oh₁.2.2.1 Q.d₁₂ (by
        intro x hx
        have : x = Q.a₂ ∨ x = Q.b₂ := by simpa using hx
        rcases this with e | e <;> subst e
        · exact ⟨(K₃ _ ya₂).2, (odoor _ Q.Oa₂).2⟩
        · exact ⟨(K₃ _ yb₂).2, (odoor _ Q.Ob₂).2⟩) with ⟨k₁, k₂, k₃, m₁, m₂, m₃, sum', can'⟩ | ⟨Y, sub, cost⟩
    · left
      have a : k₁ = 1 := by omega
      have b : k₂ = 1 := by omega
      subst a; subst b
      have c := (((can'.add ((Can.refl (single Q.h₁ 1)).add ((Can.move (G := G) Q.a₁h₁).add (Can.move Q.b₁h₁)))).add
        (Can.refl (onSet (fun v => K v ∧ ¬ X₃ v ∧ v ≠ Q.h₁) ⊞ single Q.e 2))).less
        (U := (onSet (fun v => K v ∧ ¬ X₃ v ∧ v ≠ Q.h₁) ⊞ packs 2 [Q.e, Q.h₁]) ⊞ (single Q.h₁ 2 ⊞ single Q.d₁ 1)) fun v => by
          have t1 : single Q.h₁ 2 v = 2 * single Q.h₁ 1 v := by simp only [single]; split <;> rfl
          simp only [packs, addBoard, t1]; omega).trans (can.add ((Can.move Q.hd₁).add (Can.refl (single Q.d₁ 1))))
      have c' := ((c.less (U := single Q.d₃ 2 ⊞ single Q.d₁ 2) fun v => by
        simp only [addBoard, single]; split <;> split <;> omega).trans ((Can.move Q.d₃r).add (Can.move Q.d₁r))).less (U := single r 2) fun v => by
          simp only [addBoard, single]; split <;> omega
      refine Q.play_one (S := Q.O) (U := Q.u) (c'.more fun v => ?_) (fun _ h => h) fun _ => Nat.le_refl _
      have st : onSet X₃ v + onSet (fun v => K v ∧ ¬ X₃ v ∧ v ≠ Q.h₁) v + single Q.h₁ 1 v ≤ onSet Q.O v := by
        simp only [onSet, single]
        by_cases e : v = Q.h₁
        · rw [if_neg (fun k => (K₃ v k).2 e), if_neg (fun k => k.2.2 e), if_pos e, if_pos (e ▸ Q.Oh₁)]; omega
        · by_cases x : X₃ v
          · rw [if_pos x, if_neg (fun k => k.2.1 x), if_neg e, if_pos (KO v (K₃ v x).1)]; omega
          · by_cases k : K v
            · rw [if_neg x, if_pos ⟨k, x, e⟩, if_neg e, if_pos (KO v k)]; omega
            · rw [if_neg x, if_neg (fun q => k q.1), if_neg e]; omega
      simp only [packs, u, addBoard]; omega
    · have YX : ∀ v, Y v → X₃ v := fun v k => (sub v k).1.elim id fun m => by
        have : v = Q.a₂ ∨ v = Q.b₂ := by simpa using m
        rcases this with e | e <;> subst e; exact ya₂; exact yb₂
      have hx : Y Q.a₂ ∨ Y Q.b₂ := Classical.byContradiction fun h => by
        simp only [unmet, if_neg (fun k => h (.inl k)), if_neg (fun k => h (.inr k))] at cost; omega
      have rimY : sites G (Q.ORim Y) ≤ sites G (fun w => X₃ w ∧ w ≠ Q.h₁ ∧ w ≠ Q.d₁ ∧ w ≠ Q.d₂ ∧ ¬ Y w ∧ Nbr G Y w) + (if Nbr G Y Q.h₁ then 1 else 0) := by
        refine Nat.le_trans (sites_mono (q := fun v => (X₃ v ∧ v ≠ Q.h₁ ∧ v ≠ Q.d₁ ∧ v ≠ Q.d₂ ∧ ¬ Y v ∧ Nbr G Y v) ∨ (v = Q.h₁ ∧ Nbr G Y Q.h₁)) fun v ⟨o, n, u, hu, uv⟩ => ?_)
          (Nat.le_trans (sites_or _ _) (Nat.add_le_add_left (site_if _ _) _))
        rcases ex₃ u v (YX u hu) uv o with k | k
        · exact .inl ⟨k, (K₃ v k).2, (odoor v o).2.1, (odoor v o).2.2, n, u, hu, uv⟩
        · exact .inr ⟨k, u, hu, k ▸ uv⟩
      by_cases n₁ : Nbr G Y Q.d₁
      · rw [if_pos n₁] at cost
        have zero : sites G (Q.ORim Y) = 0 := by omega
        exact .inl (C.lone (fun v k => (K₃ v (YX v k)).1) (fun k => (K₃ _ (YX _ k)).2 rfl) (fun a b ha ab ob => Classical.byContradiction fun nb =>
          site_none (G := G) zero b ⟨ob, nb, a, ha, ab⟩) (hx.elim (fun h => ⟨_, by simp, h⟩) fun h => ⟨_, by simp, h⟩))
      · rw [if_neg n₁] at cost
        refine (clash Y (fun v k => K₃ v (YX v k)) (fun u h k => n₁ ⟨u, h, k⟩) hx ?_).elim
        refine Nat.le_trans (sites_mono (q := fun v => Q.ORim Y v ∨ v = Q.h₂) fun v ⟨o, n, u, hu, uv⟩ => ?_)
          (Nat.le_trans (sites_or _ _) (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_eq (sites_eq Q.h₂)) _) (by omega)))
        by_cases y : Y v
        · rcases ex₂ u v hu.2.1 uv o with k | k | k
          · exact absurd ⟨y, k, YX v y⟩ n
          · exact .inr k
          · exact absurd k (K₃ v (YX v y)).2
        · exact .inl ⟨o, y, u, hu.1, uv⟩
  -- the cut before `d₃`
  have n₃' : ¬ Nbr G Y Q.d₃ := fun h => by rw [if_pos h] at cost; omega
  rw [if_neg n₃'] at cost
  have YK : ∀ v, Y v → K v := fun v k => (sub v k).1.elim (fun k => k.1) fun m => by
    have : v = Q.e ∨ v = Q.h₁ := by simpa using m
    rcases this with e | e <;> subst e; exact Ke; exact Kh₁
  obtain ⟨St, hSt⟩ : ∃ St : V → Prop, ∀ w, St w ↔ (K w ∧ ¬ X₃ w ∧ w ≠ Q.h₁) ∧ w ≠ Q.d₃ ∧ w ≠ Q.d₁ ∧ w ≠ Q.d₂ ∧ ¬ Y w ∧ Nbr G Y w := ⟨_, fun _ => Iff.rfl⟩
  have Se : (fun w => (K w ∧ ¬ X₃ w ∧ w ≠ Q.h₁) ∧ w ≠ Q.d₃ ∧ w ≠ Q.d₁ ∧ w ≠ Q.d₂ ∧ ¬ Y w ∧ Nbr G Y w) = St := (funext fun w => propext (hSt w)).symm
  rw [Se] at cost
  have exY : ∀ a b, Y a → G.adj a b → Q.O b → X₃ b ∨ Y b ∨ b = Q.h₁ ∨ St b := fun a b ha ab ob => by
    by_cases x : X₃ b
    · exact .inl x
    by_cases y : Y b
    · exact .inr (.inl y)
    by_cases e : b = Q.h₁
    · exact .inr (.inr (.inl e))
    · exact .inr (.inr (.inr ((hSt b).2 ⟨⟨inK a b (YK a ha) ab ob, x, e⟩, (odoor b ob).1, (odoor b ob).2.1, (odoor b ob).2.2, y, a, ha, ab⟩)))
  by_cases ye : Y Q.e
  · have nY₃ : ¬ Y Q.h₃ := fun h => n₃' ⟨_, h, Q.hd₃⟩
    have nX₃ : ¬ X₃ Q.h₃ := nh₃
    have S₃ : St Q.h₃ := by
      rcases exY _ _ ye Q.eh₃ Q.Oh₃ with k | k | k | k
      · exact absurd k nX₃
      · exact absurd k nY₃
      · exact absurd k.symm Q.h₁₃
      · exact k
    have dr := sites_drop (G := G) (p := St) S₃
    have yh : Y Q.h₁ := unmet_all (R := Y) (xs := [Q.e, Q.h₁]) (by omega) _ (by simp)
    have only : ∀ b, St b → b = Q.h₃ := fun b k => sites_only (G := G) (p := St) (by omega) S₃ k
    have B₃ : Q.Behind K (fun v => X₃ v ∨ Y v) Q.h₃ Q.d₃ := ⟨fun v k => k.elim (fun k => (K₃ v k).1) (YK v), fun k => k.elim nX₃ nY₃,
      fun u k ud => k.elim (fun k => D₃ u k ud) fun k => n₃' ⟨u, k, ud⟩, fun a b ha ab ob => by
        rcases ha with ha | ha
        · rcases ex₃ a b ha ab ob with k | k
          · exact .inl (.inl k)
          · exact .inl (.inr (by rw [k]; exact yh))
        · rcases exY a b ha ab ob with k | k | k | k
          · exact .inl (.inl k)
          · exact .inl (.inr k)
          · exact .inl (.inr (by rw [k]; exact yh))
          · exact .inr (only b k)⟩
    have u₃ := by₁ B₃ (.inr yh) a₁h.2 b₁h.2
    exact .inl (C.free_door B₂ B₃ ⟨t₂, .inr yh⟩ ⟨u₂.1, u₃.1⟩ ⟨u₂.2, u₃.2⟩ ⟨i₂ _ xa₂, .inl ya₂⟩ ⟨i₂ _ xb₂, .inl yb₂⟩ ⟨i₂ _ xe, .inr ye⟩)
  · have zero : sites G St = 0 := by simp only [unmet, if_neg ye] at cost; omega
    have yh : Y Q.h₁ := Classical.byContradiction fun h => by simp only [unmet, if_neg ye, if_neg h] at cost; omega
    have near : ∀ x, G.adj Q.h₁ x → Q.O x → X₃ x ∨ Y x := fun x hx ox => by
      rcases exY _ _ yh hx ox with k | k | k | k
      · exact .inl k
      · exact .inr k
      · exact .inr (by rw [k]; exact yh)
      · exact absurd k (site_none (G := G) zero x)
    refine .inl (Q.alone_wins ⟨fun v => K v ∧ ¬ (X₃ v ∨ Y v), ⟨fun v k => KO v k.1, fun a b ha ab => ?_⟩, ⟨Ke, fun k => k.elim e₃ ye⟩,
      fun k => k.2 (near _ (G.symm Q.a₁h₁) Q.Oa₁), fun k => k.2 (near _ (G.symm Q.b₁h₁) Q.Ob₁), fun k => k.2 (.inl ya₂), fun k => k.2 (.inl yb₂)⟩)
    rcases C.ex a b ha.1 ab with q | q
    · refine .inl ⟨q, fun k => ha.2 ?_⟩
      rcases k with k | k
      · exact (ex₃ b a k (G.symm ab) (KO a ha.1)).imp id fun e => by rw [e]; exact yh
      · rcases exY b a k (G.symm ab) (KO a ha.1) with l | l | l | l
        · exact .inl l
        · exact .inr l
        · exact .inr (by rw [l]; exact yh)
        · exact absurd l (site_none (G := G) zero a)
    · exact .inr q

/-- **No way to the root.** -/
theorem noway_wins (h : Q.NoWay) : Delivers G E r 2 := by
  obtain ⟨K, C, k₁, k₁', k₂, k₂', kₑ⟩ := h
  rcases C.hold k₁ k₁' k₂ k₂' kₑ with w | ⟨I, x₂, B, g₂, i₂, iₑ, few⟩
  · exact w
  rcases C.swap.hold k₂ k₂' k₁ k₁' kₑ with w | ⟨I', x₁, B', g₁, i₁, iₑ', few'⟩
  · exact w
  exact C.two_nuts B ⟨B'.sub, fun a b k ab => Q.swap_O.1 (B'.ex a b k ab)⟩ g₁ g₂ i₂ iₑ i₁ iₑ' few
    (Nat.le_trans (sites_mono fun v k => ⟨Q.swap_O.2 k.1, k.2⟩) few')

end Quint

/-- **Every `Quint` wins twice.** -/
theorem quint_wins {E : Board V} (Q : Quint G r E) : Delivers G E r 2 := Q.wins_or_noway.elim id Quint.noway_wins

/-- The five-pair case is closed. -/
theorem fiveDoors_holds : FiveDoors := fiveDoors_of_quint fun V _ G r E Q => quint_wins Q

/-- **6-NF-A is closed.** -/
theorem sixSpare_holds : SixSpare := sixSpare_of_five fiveDoors_holds

end Seven
#print axioms Seven.Quint.Shut.hold
#print axioms Seven.quint_wins
#print axioms Seven.fiveDoors_holds
#print axioms Seven.sixSpare_holds
