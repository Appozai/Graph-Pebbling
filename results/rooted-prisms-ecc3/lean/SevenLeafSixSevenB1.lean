import SevenLeafSixSevenA

/-! # Closure of Shape `7B` (`FFFHs`), Part 1: Cases `7B-1` (`h₃, h₄ ∉ K`) and `7B-2` (`h₃ ∉ K, h₄ ∈ K`)

    Defines `FFFHs` (7 pairs, 6 even sites, FillFree: 3 full groups `P₁, P₂, P₃`, 1 half group `x₄, h₄, w₄`,
    1 spare empty site `z`, with `h₁, h₂` joined in `O`) and proves:
    - Shared helpers: `pot_z_le`, `fork_full_door_z`, `two_full_win_rest_4`, `two_full_win_rest_5`
    - `FFFHs.case_7B1` (`¬ K h₃ ∧ ¬ K h₄`): Subcase 2a + Subcase 2b (`L2` at `z` + `pot_z_le` + `L4`)
    - `FFFHs.case_7B2` (`¬ K h₃ ∧ K h₄`): `K ~ w₃` (`L4`), `K₃` PRIME (`L4`), `K₃` WEAK (`GoodCut7B2` + `L3` + `L4`). -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

structure FFFHs (G : Graph V) (r : V) (C : Board V) where
  up : UpN G r
  conn : IsKConnected G 2
  root : C r = 0
  all : Priced G r C
  co : Costly G r C
  seven : pairSum G C = 7
  ev : evenCount G C = 6
  ff : FillFree G C
  w₁ : V
  w₂ : V
  w₃ : V
  w₄ : V
  z : V
  h₁ : V
  h₂ : V
  h₃ : V
  h₄ : V
  P₁ : Board V
  P₂ : Board V
  P₃ : Board V
  x₄ : V
  f₁ : FullAt G r C P₁ h₁ w₁
  f₂ : FullAt G r C P₂ h₂ w₂
  f₃ : FullAt G r C P₃ h₃ w₃
  x₄h₄ : G.adj x₄ h₄
  h₄w₄ : G.adj h₄ w₄
  ch₄ : C h₄ = 1
  door₄ : Exit G r C w₄
  cz : C z = 0
  zr : z ≠ r
  dw₁₂ : w₁ ≠ w₂
  dw₁₃ : w₁ ≠ w₃
  dw₁₄ : w₁ ≠ w₄
  dw₂₃ : w₂ ≠ w₃
  dw₂₄ : w₂ ≠ w₄
  dw₃₄ : w₃ ≠ w₄
  dz₁ : z ≠ w₁
  dz₂ : z ≠ w₂
  dz₃ : z ≠ w₃
  dz₄ : z ≠ w₄
  dh₁₂ : h₁ ≠ h₂
  dh₁₃ : h₁ ≠ h₃
  dh₁₄ : h₁ ≠ h₄
  dh₂₃ : h₂ ≠ h₃
  dh₂₄ : h₂ ≠ h₄
  dh₃₄ : h₃ ≠ h₄
  h₁_nr : ¬ G.adj h₁ r
  h₂_nr : ¬ G.adj h₂ r
  h₃_nr : ¬ G.adj h₃ r
  h₄_nr : ¬ G.adj h₄ r
  h₁_nw : ∀ w, (w = w₂ ∨ w = w₃ ∨ w = w₄) → ¬ G.adj h₁ w
  h₂_nw : ∀ w, (w = w₁ ∨ w = w₃ ∨ w = w₄) → ¬ G.adj h₂ w
  h₃_nw : ∀ w, (w = w₁ ∨ w = w₂ ∨ w = w₄) → ¬ G.adj h₃ w
  h₄_nw : ∀ w, (w = w₁ ∨ w = w₂ ∨ w = w₃) → ¬ G.adj h₄ w
  only_zero : ∀ v, C v = 0 → v = r ∨ v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄ ∨ v = z
  cover : ∀ v, onSet (fun x => C x % 2 = 1) v + P₁ v + P₂ v + P₃ v + single x₄ 2 v ≤ C v
  p1x4 : P₁ x₄ = 0
  p2x4 : P₂ x₄ = 0
  p3x4 : P₃ x₄ = 0
  j12 : Join G (fun x => C x % 2 = 1) h₁ h₂

namespace FFFHs
variable {C : Board V} (D : FFFHs G r C)

abbrev O (_ : FFFHs G r C) (v : V) : Prop := C v % 2 = 1
abbrev K (D : FFFHs G r C) (v : V) : Prop := Join G D.O D.h₁ v
abbrev AllD4 (D : FFFHs G r C) (v : V) : Prop := v = D.w₁ ∨ v = D.w₂ ∨ v = D.w₃ ∨ v = D.w₄
abbrev AllE5 (D : FFFHs G r C) (v : V) : Prop := v = D.w₁ ∨ v = D.w₂ ∨ v = D.w₃ ∨ v = D.w₄ ∨ v = D.z

theorem not_O_iff_zero (D : FFFHs G r C) (v : V) : ¬ D.O v ↔ C v = 0 := by
  have := D.ff.1 v; simp only [O]; omega

theorem O_h₁ (D : FFFHs G r C) : D.O D.h₁ := by simp [O, D.f₁.hub]
theorem O_h₂ (D : FFFHs G r C) : D.O D.h₂ := by simp [O, D.f₂.hub]
theorem O_h₃ (D : FFFHs G r C) : D.O D.h₃ := by simp [O, D.f₃.hub]
theorem O_h₄ (D : FFFHs G r C) : D.O D.h₄ := by simp [O, D.ch₄]

theorem O_x₄ (D : FFFHs G r C) : D.O D.x₄ := by
  have hc := D.cover D.x₄; have ho := D.ff.1 D.x₄; simp only [single, if_true] at hc; simp only [O]; omega

theorem sites_eq_one_7b (x : V) : sites G (fun v => v = x) = 1 := by
  classical
  unfold sites
  exact (total_congr fun v _ => by by_cases e : v = x <;> simp [e]).trans (total_ite_eq G.nodup (G.complete x) 1)

theorem w_ne_r (D : FFFHs G r C) : D.w₁ ≠ r ∧ D.w₂ ≠ r ∧ D.w₃ ≠ r ∧ D.w₄ ≠ r :=
  ⟨fun e => G.irrefl _ (e ▸ D.f₁.door.1), fun e => G.irrefl _ (e ▸ D.f₂.door.1),
   fun e => G.irrefl _ (e ▸ D.f₃.door.1), fun e => G.irrefl _ (e ▸ D.door₄.1)⟩

theorem allD4_adj_r (D : FFFHs G r C) {d : V} (hd : D.AllD4 d) : G.adj d r := by
  rcases hd with rfl | rfl | rfl | rfl
  · exact D.f₁.door.1
  · exact D.f₂.door.1
  · exact D.f₃.door.1
  · exact D.door₄.1

theorem allD4_zero (D : FFFHs G r C) {d : V} (hd : D.AllD4 d) : C d = 0 := by
  rcases hd with rfl | rfl | rfl | rfl
  · exact D.f₁.door.2
  · exact D.f₂.door.2
  · exact D.f₃.door.2
  · exact D.door₄.2

theorem allE5_zero (D : FFFHs G r C) {d : V} (hd : D.AllE5 d) : C d = 0 := by
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact D.f₁.door.2
  · exact D.f₂.door.2
  · exact D.f₃.door.2
  · exact D.door₄.2
  · exact D.cz

theorem allD4_nr (D : FFFHs G r C) : ¬ D.AllD4 r := fun h => G.irrefl _ (D.allD4_adj_r h)
theorem allE5_nr (D : FFFHs G r C) : ¬ D.AllE5 r := fun h =>
  h.elim D.w_ne_r.1.symm (fun h => h.elim D.w_ne_r.2.1.symm (fun h => h.elim D.w_ne_r.2.2.1.symm
    (fun h => h.elim D.w_ne_r.2.2.2.symm D.zr.symm)))

theorem sites_allD4 (D : FFFHs G r C) : sites G D.AllD4 ≤ 4 := by
  classical
  have h1 := sites_or (G := G) (fun v => v = D.w₁) (fun v => v = D.w₂ ∨ v = D.w₃ ∨ v = D.w₄)
  have h2 := sites_or (G := G) (fun v => v = D.w₂) (fun v => v = D.w₃ ∨ v = D.w₄)
  have h3 := sites_or (G := G) (fun v => v = D.w₃) (fun v => v = D.w₄)
  have := sites_eq_one_7b (G := G) D.w₁; have := sites_eq_one_7b (G := G) D.w₂
  have := sites_eq_one_7b (G := G) D.w₃; have := sites_eq_one_7b (G := G) D.w₄
  unfold AllD4; omega

theorem sites_allE5 (D : FFFHs G r C) : sites G D.AllE5 ≤ 5 := by
  classical
  have h1 := sites_or (G := G) (fun v => v = D.w₁) (fun v => v = D.w₂ ∨ v = D.w₃ ∨ v = D.w₄ ∨ v = D.z)
  have h2 := sites_or (G := G) (fun v => v = D.w₂) (fun v => v = D.w₃ ∨ v = D.w₄ ∨ v = D.z)
  have h3 := sites_or (G := G) (fun v => v = D.w₃) (fun v => v = D.w₄ ∨ v = D.z)
  have h4 := sites_or (G := G) (fun v => v = D.w₄) (fun v => v = D.z)
  have := sites_eq_one_7b (G := G) D.w₁; have := sites_eq_one_7b (G := G) D.w₂
  have := sites_eq_one_7b (G := G) D.w₃; have := sites_eq_one_7b (G := G) D.w₄; have := sites_eq_one_7b (G := G) D.z
  unfold AllE5; omega

theorem K_h₁ (D : FFFHs G r C) : D.K D.h₁ := .refl D.O_h₁
theorem K_h₂ (D : FFFHs G r C) : D.K D.h₂ := D.j12
theorem K_conn (D : FFFHs G r C) : ∀ a b, D.K a → D.K b → Join G D.K a b := fun a b ha hb =>
  Join.in_comp (ha.symm.trans hb) ha

theorem sP₁_K (D : FFFHs G r C) : ∀ v, 1 ≤ D.P₁ v → D.K v := fun v hv =>
  D.K_h₁.tail (G.symm (D.f₁.near v hv)) (by have := D.f₁.le v; have := D.ff.1 v; simp [O]; omega)
theorem sP₂_K (D : FFFHs G r C) : ∀ v, 1 ≤ D.P₂ v → D.K v := fun v hv =>
  D.K_h₂.tail (G.symm (D.f₂.near v hv)) (by have := D.f₂.le v; have := D.ff.1 v; simp [O]; omega)

theorem deliver_of_can (D : FFFHs G r C) {A B : Board V} (hA : Can G A (single r 1)) (hB : Can G B (single r 1))
    (hle : ∀ v, A v + B v ≤ C v) : Delivers G C r 2 :=
  delivers_mono (G := G) hle (LeafFiveProof.can_two_wins hA hB)

theorem K_joined_win (D : FFFHs G r C) : Can G (onSet D.K ⊞ D.P₁ ⊞ D.P₂) (single r 1) := by
  obtain ⟨x₁, px₁, x₁h₁⟩ := LeafFiveProof.full_some_pair D.f₁
  have jx12 : Join G D.K x₁ D.h₂ := D.K_conn x₁ D.h₂ (D.sP₁_K x₁ (by omega)) D.K_h₂
  exact (LeafFiveProof.full_win_with_extra D.f₂ jx12).more fun v => by
    by_cases e : v = x₁
    · subst v; simp [addBoard, single]; omega
    · simp [addBoard, single, e]

def swap12 (D : FFFHs G r C) : FFFHs G r C where
  up := D.up; conn := D.conn; root := D.root; all := D.all; co := D.co; seven := D.seven; ev := D.ev; ff := D.ff
  w₁ := D.w₂; w₂ := D.w₁; w₃ := D.w₃; w₄ := D.w₄; z := D.z
  h₁ := D.h₂; h₂ := D.h₁; h₃ := D.h₃; h₄ := D.h₄
  P₁ := D.P₂; P₂ := D.P₁; P₃ := D.P₃; x₄ := D.x₄
  f₁ := D.f₂; f₂ := D.f₁; f₃ := D.f₃
  x₄h₄ := D.x₄h₄; h₄w₄ := D.h₄w₄; ch₄ := D.ch₄; door₄ := D.door₄; cz := D.cz; zr := D.zr
  dw₁₂ := D.dw₁₂.symm; dw₁₃ := D.dw₂₃; dw₁₄ := D.dw₂₄; dw₂₃ := D.dw₁₃; dw₂₄ := D.dw₁₄; dw₃₄ := D.dw₃₄
  dz₁ := D.dz₂; dz₂ := D.dz₁; dz₃ := D.dz₃; dz₄ := D.dz₄
  dh₁₂ := D.dh₁₂.symm; dh₁₃ := D.dh₂₃; dh₁₄ := D.dh₂₄; dh₂₃ := D.dh₁₃; dh₂₄ := D.dh₁₄; dh₃₄ := D.dh₃₄
  h₁_nr := D.h₂_nr; h₂_nr := D.h₁_nr; h₃_nr := D.h₃_nr; h₄_nr := D.h₄_nr
  h₁_nw := D.h₂_nw; h₂_nw := D.h₁_nw
  h₃_nw := fun w hw => D.h₃_nw w (by rcases hw with h | h | h <;> simp [h])
  h₄_nw := fun w hw => D.h₄_nw w (by rcases hw with h | h | h <;> simp [h])
  only_zero := fun v hv => by rcases D.only_zero v hv with h | h | h | h | h | h <;> simp [h]
  cover := fun v => by have := D.cover v; omega
  p1x4 := D.p2x4; p2x4 := D.p1x4; p3x4 := D.p3x4
  j12 := D.j12.symm

def swap23 (D : FFFHs G r C) (j13 : Join G D.O D.h₁ D.h₃) : FFFHs G r C where
  up := D.up; conn := D.conn; root := D.root; all := D.all; co := D.co; seven := D.seven; ev := D.ev; ff := D.ff
  w₁ := D.w₁; w₂ := D.w₃; w₃ := D.w₂; w₄ := D.w₄; z := D.z
  h₁ := D.h₁; h₂ := D.h₃; h₃ := D.h₂; h₄ := D.h₄
  P₁ := D.P₁; P₂ := D.P₃; P₃ := D.P₂; x₄ := D.x₄
  f₁ := D.f₁; f₂ := D.f₃; f₃ := D.f₂
  x₄h₄ := D.x₄h₄; h₄w₄ := D.h₄w₄; ch₄ := D.ch₄; door₄ := D.door₄; cz := D.cz; zr := D.zr
  dw₁₂ := D.dw₁₃; dw₁₃ := D.dw₁₂; dw₁₄ := D.dw₁₄; dw₂₃ := D.dw₂₃.symm; dw₂₄ := D.dw₃₄; dw₃₄ := D.dw₂₄
  dz₁ := D.dz₁; dz₂ := D.dz₃; dz₃ := D.dz₂; dz₄ := D.dz₄
  dh₁₂ := D.dh₁₃; dh₁₃ := D.dh₁₂; dh₁₄ := D.dh₁₄; dh₂₃ := D.dh₂₃.symm; dh₂₄ := D.dh₃₄; dh₃₄ := D.dh₂₄
  h₁_nr := D.h₁_nr; h₂_nr := D.h₃_nr; h₃_nr := D.h₂_nr; h₄_nr := D.h₄_nr
  h₁_nw := fun w hw => D.h₁_nw w (by rcases hw with h | h | h <;> simp [h])
  h₂_nw := fun w hw => D.h₃_nw w (by rcases hw with h | h | h <;> simp [h])
  h₃_nw := fun w hw => D.h₂_nw w (by rcases hw with h | h | h <;> simp [h])
  h₄_nw := fun w hw => D.h₄_nw w (by rcases hw with h | h | h <;> simp [h])
  only_zero := fun v hv => by rcases D.only_zero v hv with h | h | h | h | h | h <;> simp [h]
  cover := fun v => by have := D.cover v; omega
  p1x4 := D.p1x4; p2x4 := D.p3x4; p3x4 := D.p2x4
  j12 := j13

def swap13 (D : FFFHs G r C) (j13 : Join G D.O D.h₁ D.h₃) : FFFHs G r C :=
  (D.swap23 j13).swap12

theorem two_mul_single_7b (a b : V) : 2 * single a 1 b = single a 2 b := by
  by_cases e : b = a <;> simp [single, e]

/-! ## Shared Helpers for `FFFHs` -/

/-- **Potential bound at cut vertex `z`:** `Φ(E) := ∑_{v ≠ z} (E v / 2) + E z` is non-increasing along
    every pebbling move, so `onSet S ⊞ P₃ ⊞ single x₄ 2` (with `¬ S z`, `P₃ z = 0`, `x₄ ≠ z`)
    can NEVER deliver `4` pebbles to `z`! -/
theorem pot_z_le {S : V → Prop} {P : Board V} {x z₀ : V}
    (nSz : ¬ S z₀) (p4 : mass G P = 4) (pev : ∀ v, P v % 2 = 0) (pz : P z₀ = 0) (xz : x ≠ z₀) :
    ¬ Can G (onSet S ⊞ P ⊞ single x 2) (single z₀ 4) := by
  classical
  let Φ : Board V → Nat := fun E => total G.verts (fun v => if v = z₀ then E v else E v / 2)
  have hstep : ∀ {A B : Board V}, Step G A B → Φ B ≤ Φ A := by
    intro A B st
    rcases st with ⟨a, b, ab, two, hBa, hBb, hBrest⟩
    have ab_ne : a ≠ b := fun e => G.irrefl _ (e ▸ ab)
    have hsplit : ∀ f : V → Nat, total G.verts f = f a + f b +
        total G.verts (fun v => if v = a ∨ v = b then 0 else f v) := fun f => by
      have eq1 : total G.verts f = total G.verts (fun v =>
          (if v = a then f a else 0) + (if v = b then f b else 0) + (if v = a ∨ v = b then 0 else f v)) :=
        total_congr fun v _ => by
          by_cases va : v = a
          · subst v; simp [ab_ne]
          · by_cases vb : v = b
            · subst v; simp [va]
            · simp [va, vb]
      rw [eq1, total_add, total_add, total_ite_eq G.nodup (G.complete a), total_ite_eq G.nodup (G.complete b)]
    let fA : V → Nat := fun v => if v = z₀ then A v else A v / 2
    let fB : V → Nat := fun v => if v = z₀ then B v else B v / 2
    have rest : total G.verts (fun v => if v = a ∨ v = b then 0 else fB v) =
        total G.verts (fun v => if v = a ∨ v = b then 0 else fA v) :=
      total_congr fun v _ => by
        by_cases h : v = a ∨ v = b
        · simp [h]
        · have va : v ≠ a := fun e => h (.inl e)
          have vb : v ≠ b := fun e => h (.inr e)
          simp [h, fA, fB, hBrest v va vb]
    have hA := hsplit fA; have hB := hsplit fB
    have hpair : fB a + fB b ≤ fA a + fA b := by
      simp only [fA, fB]
      by_cases az : a = z₀
      · subst az; simp [ab_ne.symm]; omega
      · by_cases bz : b = z₀
        · subst bz; simp [az]; omega
        · simp [az, bz]; omega
    show total G.verts fB ≤ total G.verts fA
    omega
  have hreach : ∀ {A B : Board V}, Reach G A B → Φ B ≤ Φ A := fun r => by
    induction r with
    | refl => exact Nat.le_refl _
    | tail _ st ih => exact Nat.le_trans (hstep st) ih
  intro hcan
  obtain ⟨E, hr, hle⟩ := hcan
  have hE4 : 4 ≤ E z₀ := by have := hle z₀; simp [single] at this; exact this
  have hE_ge : 4 ≤ Φ E := by
    have := le_total_of_mem (f := fun v => if v = z₀ then E v else E v / 2) (G.complete z₀)
    simp only [if_true] at this; exact Nat.le_trans hE4 this
  have hstart : Φ (onSet S ⊞ P ⊞ single x 2) = 3 := by
    have eq1 : Φ (onSet S ⊞ P ⊞ single x 2) = total G.verts (fun v => P v / 2 + single x 1 v) :=
      total_congr fun v _ => by
        by_cases vz : v = z₀
        · subst v; simp [addBoard, onSet, single, nSz, pz, xz.symm]
        · have ev := pev v
          by_cases vx : v = x
          · subst v; by_cases sv : S x <;> simp [addBoard, onSet, single, vz, sv] <;> omega
          · by_cases sv : S v <;> simp [addBoard, onSet, single, vz, vx, sv] <;> omega
    rw [eq1, total_add]
    have mP : total G.verts (fun v => P v / 2) = 2 := half_four p4 pev
    have mx : total G.verts (single x 1) = 1 := mass_single (G := G) x 1
    omega
  have := hreach hr; omega

/-- **Full-group 2-exit fork (`fork_full_door_z`):**
    If a full group `(P, h, w)` lies in an `O`-component `K_g` whose ONLY exits are `{w, z}`,
    and `onSet K_g ⊞ P` does NOT win `r` alone, then `P` splits into `a, b` (`single a 2 + single b 2 ≤ P`)
    with `b` reaching `z` inside `K_g \ {h}` (so `K_g` simultaneously sends `a, h → w` AND `b → z`!). -/
theorem fork_full_door_z (D : FFFHs G r C) {P : Board V} {h w : V} {K_g : V → Prop}
    (fg : FullAt G r C P h w) (hKg : K_g = Join G D.O h)
    (ex : ∀ u v, K_g u → G.adj u v → K_g v ∨ v = w ∨ v = D.z)
    (nwin : ¬ Can G (onSet K_g ⊞ P) (single r 1)) :
    ∃ a b, (∀ v, single a 2 v + single b 2 v ≤ P v) ∧ G.adj a h ∧ G.adj b h ∧
      Can G (onSet (fun v => K_g v ∧ v ≠ h) ⊞ single b 2) (single D.z 1) := by
  classical
  obtain ⟨a, b, hab⟩ := two_units (G := G) (U := fun v => P v / 2) (half_four fg.four fg.even)
  have ha1 : 1 ≤ P a := by have := hab a; simp [single] at this; omega
  have hb1 : 1 ≤ P b := by have := hab b; simp [single] at this; omega
  have ah : G.adj a h := fg.near a ha1
  have bh : G.adj b h := fg.near b hb1
  have hleP : ∀ v, single a 2 v + single b 2 v ≤ P v := fun v => by
    have hv := hab v; have ev := fg.even v
    by_cases va : v = a
    · by_cases vb : v = b
      · simp only [single, if_pos va, if_pos vb] at hv ⊢; omega
      · simp only [single, if_pos va, if_neg vb] at hv ⊢; omega
    · by_cases vb : v = b
      · simp only [single, if_neg va, if_pos vb] at hv ⊢; omega
      · simp only [single, if_neg va, if_neg vb] at hv ⊢; omega
  have oh : D.O h := by simp [O, fg.hub]
  have ob : D.O b := by have := fg.le b; have := D.ff.1 b; simp [O]; omega
  have bh_ne : b ≠ h := fun e => G.irrefl _ (e ▸ bh)
  have bKg : K_g b := by rw [hKg]; exact (Join.refl oh).tail (G.symm bh) ob
  let K' : V → Prop := fun v => K_g v ∧ v ≠ h
  let Mb : V → Prop := Join G K' b
  have bMb : Mb b := .refl ⟨bKg, bh_ne⟩
  have hr_ne : h ≠ r := fun e => by have := fg.hub; rw [e, D.root] at this; omega
  have nrMb : ¬ Mb r := fun m => by
    have : D.O r := by have k := m.last.1; rw [hKg] at k; exact k.last
    simp [O, D.root] at this
  obtain ⟨u, t, hu, nt, ut, th, _⟩ := cutless_of_two D.conn Mb h hr_ne ⟨b, bMb⟩ nrMb (fun _ _ => id)
  have hntKg : ¬ K_g t := fun kt => nt (hu.tail ut ⟨kt, th⟩)
  rcases ex u t hu.last.1 ut with kt | tw | tz
  · exact absurd kt hntKg
  · subst t; exfalso; apply nwin
    have c_b : Can G (onSet Mb ⊞ single b 2) (single w 1) :=
      (go (Join.in_comp hu bMb) ut nt).more fun v => by
        by_cases e : v = b
        · subst v; have hb : Join G K' b b := bMb; simp only [addBoard, onSet, single, if_pos hb, if_pos bMb, if_true]; omega
        · simp only [addBoard, onSet, single, if_neg e]; change onSet Mb v + 0 ≤ onSet Mb v + 0; omega
    have c_a : Can G (single a 2 ⊞ single h 1) (single w 1) := LeafFiveProof.can_half_door ah fg.hw
    refine (LeafFiveProof.can_join_door fg.door.1 c_b c_a).more fun v => ?_
    have hp := hleP v; simp only [single] at hp
    by_cases vh : v = h
    · subst v; have nhm : ¬ Mb h := fun m => m.last.2 rfl
      have hk : K_g h := by rw [hKg]; exact .refl oh
      simp [addBoard, onSet, single, nhm, hk]; omega
    · by_cases hm : Mb v
      · simp [addBoard, onSet, single, vh, hm, hm.last.1]; omega
      · simp [addBoard, onSet, single, vh, hm]; omega
  · subst t; refine ⟨a, b, hleP, ah, bh, ?_⟩
    have nz' : ¬ K' D.z := fun h => hntKg h.1
    exact (go (hu.mono fun _ h => h) ut nz').more fun v => by
      by_cases e : v = b
      · subst v; have hb : K' b := ⟨bKg, bh_ne⟩; simp only [addBoard, onSet, single, if_pos hb, if_true]; omega
      · simp only [addBoard, onSet, single, if_neg e]; change onSet K' v + 0 ≤ onSet K' v + 0; omega

/-- **4-door pigeonhole win (`two_full_win_rest_4`):**
    Any `K_rest ⊆ K \ {c}` holding `h₁, h₂, P₁, P₂` that MISSES `z`, whose ONLY exits are `{c, r} ∪ AllD4`,
    UNCONDITIONALLY delivers `1` to `r` via `onSet K_rest ⊞ P₁ ⊞ P₂`! -/
theorem two_full_win_rest_4 (D : FFFHs G r C) {K_rest : V → Prop} {c : V}
    (sub : ∀ v, K_rest v → D.K v) (nc : ¬ K_rest c) (cr : c ≠ r)
    (h₁R : K_rest D.h₁) (h₂R : K_rest D.h₂)
    (sP₁ : ∀ v, 1 ≤ D.P₁ v → K_rest v) (sP₂ : ∀ v, 1 ≤ D.P₂ v → K_rest v)
    (ex : ∀ u v, K_rest u → G.adj u v → K_rest v ∨ v = c ∨ v = r ∨ D.AllD4 v)
    (c_hit1 : ∃ u, Join G K_rest D.h₁ u ∧ G.adj u c)
    (c_hit2 : ∃ u, Join G K_rest D.h₂ u ∧ G.adj c u) :
    Can G (onSet K_rest ⊞ D.P₁ ⊞ D.P₂) (single r 1) := by
  classical
  by_cases j12 : Join G K_rest D.h₁ D.h₂
  · obtain ⟨x₁, px₁, x₁h₁⟩ := LeafFiveProof.full_some_pair D.f₁
    have jx12 : Join G K_rest x₁ D.h₂ := ((Join.refl (sP₁ x₁ (by omega))).tail x₁h₁ h₁R).trans j12
    exact (LeafFiveProof.full_win_with_extra D.f₂ jx12).more fun v => by
      by_cases e : v = x₁
      · subst v; simp [addBoard, single]; omega
      · simp [addBoard, single, e]
  let K₁ : V → Prop := Join G K_rest D.h₁
  let K₂ : V → Prop := Join G K_rest D.h₂
  have disj12 : ∀ v, K₁ v → ¬ K₂ v := fun v a b => j12 (a.trans b.symm)
  obtain ⟨x₁, px₁, x₁h₁⟩ := LeafFiveProof.full_some_pair D.f₁
  obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair D.f₂
  have x1K1 : K₁ x₁ := (Join.refl h₁R).tail (G.symm x₁h₁) (sP₁ x₁ (by omega))
  have x2K2 : K₂ x₂ := (Join.refl h₂R).tail (G.symm x₂h₂) (sP₂ x₂ (by omega))
  have nr1 : ¬ K₁ r := fun h => by have := (sub r h.last).last; simp [O, D.root] at this
  have nr2 : ¬ K₂ r := fun h => by have := (sub r h.last).last; simp [O, D.root] at this
  by_cases r1 : ∃ u, K₁ u ∧ G.adj u r
  · obtain ⟨u, hu, ur⟩ := r1
    exact (LeafFiveProof.FFFH.comp_send_rim D.P₁ px₁ (Join.in_comp (x1K1.symm.trans hu) x1K1) ur nr1).more fun v => by
      by_cases k : K₁ v
      · simp [addBoard, onSet, K₁, k, k.last]
      · simp [addBoard, onSet, K₁, k]; omega
  by_cases r2 : ∃ u, K₂ u ∧ G.adj u r
  · obtain ⟨u, hu, ur⟩ := r2
    exact (LeafFiveProof.FFFH.comp_send_rim D.P₂ px₂ (Join.in_comp (x2K2.symm.trans hu) x2K2) ur nr2).more fun v => by
      by_cases k : K₂ v
      · simp [addBoard, onSet, K₂, k, k.last]
      · simp [addBoard, onSet, K₂, k]
  by_cases sh : ∃ d, D.AllD4 d ∧ (∃ u, K₁ u ∧ G.adj u d) ∧ (∃ u, K₂ u ∧ G.adj u d)
  · obtain ⟨d, hd, ⟨u₁, hu₁, u₁d⟩, ⟨u₂, hu₂, u₂d⟩⟩ := sh
    have nd1 : ¬ K₁ d := fun h => by have := (sub d h.last).last; have := D.allD4_zero hd; unfold O at this; omega
    have nd2 : ¬ K₂ d := fun h => by have := (sub d h.last).last; have := D.allD4_zero hd; unfold O at this; omega
    have s1 := LeafFiveProof.FFFH.comp_send_rim D.P₁ px₁ (Join.in_comp (x1K1.symm.trans hu₁) x1K1) u₁d nd1
    have s2 := LeafFiveProof.FFFH.comp_send_rim D.P₂ px₂ (Join.in_comp (x2K2.symm.trans hu₂) x2K2) u₂d nd2
    refine (LeafFiveProof.can_join_door (D.allD4_adj_r hd) s1 s2).more fun v => ?_
    have hon : onSet K₁ v + onSet K₂ v ≤ onSet K_rest v := by
      by_cases k1 : K₁ v
      · simp [onSet, k1, disj12 v k1, k1.last]
      · by_cases k2 : K₂ v
        · simp [onSet, k1, k2, k2.last]
        · simp [onSet, k1, k2]
    dsimp only [K₁, K₂] at hon; simp only [addBoard]; omega
  let D₁ : V → Prop := fun d => D.AllD4 d ∧ ∃ u, K₁ u ∧ G.adj u d
  let D₂ : V → Prop := fun d => D.AllD4 d ∧ ∃ u, K₂ u ∧ G.adj u d
  have hsumD : sites G D₁ + sites G D₂ ≤ 4 := by
    have h12 : sites G D₁ + sites G D₂ = sites G (fun d => D₁ d ∨ D₂ d) := by
      unfold sites; rw [← total_add]
      refine total_congr fun v _ => ?_
      by_cases a : D₁ v
      · have nb : ¬ D₂ v := fun b => sh ⟨v, a.1, a.2, b.2⟩
        simp [a, nb]
      · by_cases b : D₂ v <;> simp [a, b]
    have hle : sites G (fun d => D₁ d ∨ D₂ d) ≤ sites G D.AllD4 :=
      sites_mono fun v hv => hv.elim (fun a => a.1) (fun b => b.1)
    have := D.sites_allD4; omega
  have win_via_L1 : ∀ (Kₐ K_b : V → Prop) (Pₐ P_b : Board V) (hₐ wₐ h_b w_b : V)
      (fa : FullAt G r C Pₐ hₐ wₐ) (fb : FullAt G r C P_b h_b w_b)
      (subA : ∀ v, Kₐ v → K_rest v) (subB : ∀ v, K_b v → K_rest v)
      (disjAB : ∀ v, Kₐ v → ¬ K_b v) (suppA : ∀ v, 1 ≤ Pₐ v → Kₐ v)
      (nrA : ¬ Kₐ r)
      (exA : ∀ u v, Kₐ u → G.adj u v → Kₐ v ∨ v = c ∨ (D.AllD4 v ∧ ∃ u', Kₐ u' ∧ G.adj u' v))
      (fewA : sites G (fun d => D.AllD4 d ∧ ∃ u', Kₐ u' ∧ G.adj u' d) ≤ 2)
      (connB : ∀ v, K_b v → Join G K_b v h_b) (cB : ∃ u, K_b u ∧ G.adj c u),
      Can G (onSet K_rest ⊞ Pₐ ⊞ P_b) (single r 1) := by
    intro Kₐ K_b Pₐ P_b hₐ wₐ h_b w_b fa fb subA subB disjAB suppA nrA exA fewA connB ⟨z_b, hz_b, cz_b⟩
    let D' : V → Prop := fun v => v = c ∨ (D.AllD4 v ∧ ∃ u', Kₐ u' ∧ G.adj u' v)
    have dr' : ¬ D' r := fun h => h.elim cr.symm (fun a => D.allD4_nr a.1)
    have disjA : ∀ v, Kₐ v → ¬ D' v := fun v kv hd => hd.elim
      (fun e => nc (e ▸ subA v kv))
      (fun a => by have := (sub v (subA v kv)).last; have := D.allD4_zero a.1; unfold O at this; omega)
    have fewD' : sites G D' ≤ 3 := by
      have h := sites_or (G := G) (fun v => v = c) (fun v => D.AllD4 v ∧ ∃ u', Kₐ u' ∧ G.adj u' v)
      have sc : sites G (fun v => v = c) = 1 := sites_eq_one_7b (G := G) c
      dsimp only [D']; omega
    obtain ⟨d, hd, hdel⟩ := upN_region_two_pairs D.up nrA dr' disjA exA
      (fun v hv => suppA v (by omega)) (Nat.le_of_eq (half_four fa.four fa.even).symm) fewD'
    have hcan : Can G (onSet Kₐ ⊞ Pₐ) (single d 2) := (Can.deliver.2 hdel).more fun v => by
      have ev := fa.even v; simp only [addBoard]; omega
    rcases hd with rfl | ⟨hd_all, _⟩
    · have step : Can G (onSet K_b ⊞ P_b ⊞ single d 2) (single r 1) :=
        (((Can.move cz_b).left (onSet K_b ⊞ P_b)).more fun v => by simp only [addBoard]; omega).trans
          ((LeafFiveProof.full_win_with_extra fb (connB z_b hz_b)).more fun v => by simp only [addBoard]; omega)
      refine ((hcan.left (onSet K_b ⊞ P_b)).trans (step.more fun v => by simp only [addBoard]; omega)).more fun v => ?_
      have hon : onSet Kₐ v + onSet K_b v ≤ onSet K_rest v := by
        by_cases a : Kₐ v
        · simp [onSet, a, disjAB v a, subA v a]
        · by_cases b : K_b v
          · simp [onSet, a, b, subB v b]
          · simp [onSet, a, b]
      simp only [addBoard]; omega
    · exact (hcan.trans (Can.move (D.allD4_adj_r hd_all))).more fun v => by
        by_cases a : Kₐ v
        · simp [addBoard, onSet, a, subA v a]
        · simp [addBoard, onSet, a]; omega
  by_cases h1 : sites G D₁ ≤ 2
  · obtain ⟨z₂, jz₂, cz₂⟩ := c_hit2
    refine win_via_L1 K₁ K₂ D.P₁ D.P₂ D.h₁ D.w₁ D.h₂ D.w₂ D.f₁ D.f₂
      (fun _ j => j.last) (fun _ j => j.last) disj12
      (fun v hv => (Join.refl h₁R).tail (G.symm (D.f₁.near v hv)) (sP₁ v hv))
      nr1 (fun u v hu uv => ?_) h1 (fun v j => Join.in_comp j.symm j) ⟨z₂, jz₂, cz₂⟩
    rcases ex u v hu.last uv with kr | rfl | rfl | hd
    · exact .inl (hu.tail uv kr)
    · exact .inr (.inl rfl)
    · exact absurd ⟨u, hu, uv⟩ r1
    · exact .inr (.inr ⟨hd, u, hu, uv⟩)
  · obtain ⟨z₁, jz₁, z₁c⟩ := c_hit1
    have h2 : sites G D₂ ≤ 2 := by omega
    refine (win_via_L1 K₂ K₁ D.P₂ D.P₁ D.h₂ D.w₂ D.h₁ D.w₁ D.f₂ D.f₁
      (fun _ j => j.last) (fun _ j => j.last) (fun v a b => disj12 v b a)
      (fun v hv => (Join.refl h₂R).tail (G.symm (D.f₂.near v hv)) (sP₂ v hv))
      nr2 (fun u v hu uv => ?_) h2 (fun v j => Join.in_comp j.symm j) ⟨z₁, jz₁, G.symm z₁c⟩).more fun v => by
        simp only [addBoard]; omega
    rcases ex u v hu.last uv with kr | rfl | rfl | hd
    · exact .inl (hu.tail uv kr)
    · exact .inr (.inl rfl)
    · exact absurd ⟨u, hu, uv⟩ r2
    · exact .inr (.inr ⟨hd, u, hu, uv⟩)

/-- **Two-component 5-exit (`AllE5`) pigeonhole win (`pigeon_two_comps_7B1`):**
    Given disjoint `K₁, K₂ ⊆ K` (`P₁ ⊆ K₁, P₂ ⊆ K₂`) each exiting only to `{y, r} ∪ AllE5` with `y ~ K₁` and `y ~ K₂`,
    EITHER `onSet K₁ ⊞ P₁ ⊞ onSet K₂ ⊞ P₂` wins `1` alone (without using `E y`!),
    OR BOTH `K₁` and `K₂` touch `z` AND one of them touches `w₃` (so with `K₃` forking `(w₃, z)` + `K₄ → z`, we win `2`!). -/
theorem pigeon_two_comps_5 (D : FFFHs G r C) {K₁ K₂ : V → Prop} {y : V}
    (sub1 : ∀ v, K₁ v → D.K v) (sub2 : ∀ v, K₂ v → D.K v)
    (disj12 : ∀ v, K₁ v → ¬ K₂ v) (ny1 : ¬ K₁ y) (ny2 : ¬ K₂ y) (yr : y ≠ r)
    (h1K : K₁ D.h₁) (h2K : K₂ D.h₂)
    (conn1 : ∀ v, K₁ v → Join G K₁ v D.h₁) (conn2 : ∀ v, K₂ v → Join G K₂ v D.h₂)
    (sP1 : ∀ v, 1 ≤ D.P₁ v → K₁ v) (sP2 : ∀ v, 1 ≤ D.P₂ v → K₂ v)
    (ex1 : ∀ u v, K₁ u → G.adj u v → K₁ v ∨ v = y ∨ v = r ∨ D.AllE5 v)
    (ex2 : ∀ u v, K₂ u → G.adj u v → K₂ v ∨ v = y ∨ v = r ∨ D.AllE5 v)
    (yh1 : ∃ u, K₁ u ∧ G.adj y u) (yh2 : ∃ u, K₂ u ∧ G.adj y u) :
    Can G (onSet K₁ ⊞ D.P₁ ⊞ (onSet K₂ ⊞ D.P₂)) (single r 1) ∨
    ((∃ u, K₁ u ∧ G.adj u D.w₃) ∧ (∃ u, K₂ u ∧ G.adj u D.z)) ∨
    ((∃ u, K₂ u ∧ G.adj u D.w₃) ∧ (∃ u, K₁ u ∧ G.adj u D.z)) := by
  classical
  obtain ⟨x₁, px₁, x₁h₁⟩ := LeafFiveProof.full_some_pair D.f₁
  obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair D.f₂
  have nr1 : ¬ K₁ r := fun h => by have := (sub1 r h).last; simp [O, D.root] at this
  have nr2 : ¬ K₂ r := fun h => by have := (sub2 r h).last; simp [O, D.root] at this
  by_cases r1 : ∃ u, K₁ u ∧ G.adj u r
  · obtain ⟨u, hu, ur⟩ := r1; left
    exact (LeafFiveProof.FFFH.comp_send_rim D.P₁ px₁ ((conn1 x₁ (sP1 x₁ (by omega))).trans (conn1 u hu).symm) ur nr1).more fun v => by
      simp only [addBoard]; omega
  by_cases r2 : ∃ u, K₂ u ∧ G.adj u r
  · obtain ⟨u, hu, ur⟩ := r2; left
    exact (LeafFiveProof.FFFH.comp_send_rim D.P₂ px₂ ((conn2 x₂ (sP2 x₂ (by omega))).trans (conn2 u hu).symm) ur nr2).more fun v => by
      simp only [addBoard]; omega
  by_cases sh : ∃ d, D.AllD4 d ∧ (∃ u, K₁ u ∧ G.adj u d) ∧ (∃ u, K₂ u ∧ G.adj u d)
  · obtain ⟨d, hd, ⟨u₁, hu₁, u₁d⟩, ⟨u₂, hu₂, u₂d⟩⟩ := sh; left
    have nd1 : ¬ K₁ d := fun h => by have := (sub1 d h).last; have := D.allD4_zero hd; unfold O at this; omega
    have nd2 : ¬ K₂ d := fun h => by have := (sub2 d h).last; have := D.allD4_zero hd; unfold O at this; omega
    have s1 := LeafFiveProof.FFFH.comp_send_rim D.P₁ px₁ ((conn1 x₁ (sP1 x₁ (by omega))).trans (conn1 u₁ hu₁).symm) u₁d nd1
    have s2 := LeafFiveProof.FFFH.comp_send_rim D.P₂ px₂ ((conn2 x₂ (sP2 x₂ (by omega))).trans (conn2 u₂ hu₂).symm) u₂d nd2
    exact LeafFiveProof.can_join_door (D.allD4_adj_r hd) s1 s2
  -- Helper: if `Kₐ` has `≤ 2` exits in `AllE5`, `L1` gives `w_i (2)` or `y (2) → K_b` or `z (2)` (if `K_b ~ z`)!
  let E₁ : V → Prop := fun d => D.AllE5 d ∧ ∃ u, K₁ u ∧ G.adj u d
  let E₂ : V → Prop := fun d => D.AllE5 d ∧ ∃ u, K₂ u ∧ G.adj u d
  have win_L1_5 : ∀ (Kₐ K_b : V → Prop) (Pₐ P_b : Board V) (hₐ wₐ h_b w_b : V)
      (fa : FullAt G r C Pₐ hₐ wₐ) (fb : FullAt G r C P_b h_b w_b)
      (subA : ∀ v, Kₐ v → D.K v) (nyA : ¬ Kₐ y) (nrA : ¬ Kₐ r)
      (suppA : ∀ v, 1 ≤ Pₐ v → Kₐ v)
      (exA : ∀ u v, Kₐ u → G.adj u v → Kₐ v ∨ v = y ∨ (D.AllE5 v ∧ ∃ u', Kₐ u' ∧ G.adj u' v))
      (fewA : sites G (fun d => D.AllE5 d ∧ ∃ u', Kₐ u' ∧ G.adj u' d) ≤ 2)
      (connB : ∀ v, K_b v → Join G K_b v h_b) (yB : ∃ u, K_b u ∧ G.adj y u)
      (z_ok : (∃ u, Kₐ u ∧ G.adj u D.z) → (∃ u, K_b u ∧ G.adj D.z u) ∨ G.adj D.z r),
      Can G (onSet Kₐ ⊞ Pₐ ⊞ (onSet K_b ⊞ P_b)) (single r 1) := by
    intro Kₐ K_b Pₐ P_b hₐ wₐ h_b w_b fa fb subA nyA nrA suppA exA fewA connB ⟨u_b, hu_b, yub⟩ z_ok
    let D' : V → Prop := fun v => v = y ∨ (D.AllE5 v ∧ ∃ u', Kₐ u' ∧ G.adj u' v)
    have dr' : ¬ D' r := fun h => h.elim yr.symm (fun a => D.allE5_nr a.1)
    have disjA : ∀ v, Kₐ v → ¬ D' v := fun v kv hd => hd.elim
      (fun e => nyA (e ▸ kv))
      (fun a => by have := (subA v kv).last; have := D.allE5_zero a.1; unfold O at this; omega)
    have fewD' : sites G D' ≤ 3 := by
      have h := sites_or (G := G) (fun v => v = y) (fun v => D.AllE5 v ∧ ∃ u', Kₐ u' ∧ G.adj u' v)
      have sy : sites G (fun v => v = y) = 1 := sites_eq_one_7b (G := G) y
      dsimp only [D']; omega
    obtain ⟨d, hd, hdel⟩ := upN_region_two_pairs D.up nrA dr' disjA exA
      (fun v hv => suppA v (by omega)) (Nat.le_of_eq (half_four fa.four fa.even).symm) fewD'
    have hcan : Can G (onSet Kₐ ⊞ Pₐ) (single d 2) := (Can.deliver.2 hdel).more fun v => by
      have ev := fa.even v; simp only [addBoard]; omega
    rcases hd with rfl | ⟨he, hit⟩
    · have step : Can G (onSet K_b ⊞ P_b ⊞ single d 2) (single r 1) :=
        (((Can.move yub).left (onSet K_b ⊞ P_b)).more fun v => by simp only [addBoard]; omega).trans
          ((LeafFiveProof.full_win_with_extra fb (connB u_b hu_b)).more fun v => by simp only [addBoard]; omega)
      exact ((hcan.left (onSet K_b ⊞ P_b)).trans (step.more fun v => by simp only [addBoard]; omega)).more fun v => by
        simp only [addBoard]; omega
    · rcases he with rfl | rfl | rfl | rfl | rfl
      · exact (hcan.trans (Can.move D.f₁.door.1)).more fun v => by simp only [addBoard]; omega
      · exact (hcan.trans (Can.move D.f₂.door.1)).more fun v => by simp only [addBoard]; omega
      · exact (hcan.trans (Can.move D.f₃.door.1)).more fun v => by simp only [addBoard]; omega
      · exact (hcan.trans (Can.move D.door₄.1)).more fun v => by simp only [addBoard]; omega
      · rcases z_ok hit with ⟨v_b, hv_b, zvb⟩ | zr
        · have step : Can G (onSet K_b ⊞ P_b ⊞ single D.z 2) (single r 1) :=
            (((Can.move zvb).left (onSet K_b ⊞ P_b)).more fun v => by simp only [addBoard]; omega).trans
              ((LeafFiveProof.full_win_with_extra fb (connB v_b hv_b)).more fun v => by simp only [addBoard]; omega)
          exact ((hcan.left (onSet K_b ⊞ P_b)).trans (step.more fun v => by simp only [addBoard]; omega)).more fun v => by
            simp only [addBoard]; omega
        · exact (hcan.trans (Can.move zr)).more fun v => by simp only [addBoard]; omega
  -- If `K₁` and `K₂` do NOT both touch `z`, then `E₁ ∩ E₂ = ∅`, so `|E₁| + |E₂| ≤ 5` ⇒ one has `|E_i| ≤ 2` AND misses `z` or other touches `z`!
  -- Even cleaner: check `K₁ ~ z` and `K₂ ~ z` directly!
  have ex1' : ∀ u v, K₁ u → G.adj u v → K₁ v ∨ v = y ∨ (D.AllE5 v ∧ ∃ u', K₁ u' ∧ G.adj u' v) := fun u v hu uv => by
    rcases ex1 u v hu uv with h | rfl | rfl | he
    · exact .inl h
    · exact .inr (.inl rfl)
    · exact absurd ⟨u, hu, uv⟩ r1
    · exact .inr (.inr ⟨he, u, hu, uv⟩)
  have ex2' : ∀ u v, K₂ u → G.adj u v → K₂ v ∨ v = y ∨ (D.AllE5 v ∧ ∃ u', K₂ u' ∧ G.adj u' v) := fun u v hu uv => by
    rcases ex2 u v hu uv with h | rfl | rfl | he
    · exact .inl h
    · exact .inr (.inl rfl)
    · exact absurd ⟨u, hu, uv⟩ r2
    · exact .inr (.inr ⟨he, u, hu, uv⟩)
  by_cases hz1 : ∃ u, K₁ u ∧ G.adj u D.z
  · by_cases hz2 : ∃ u, K₂ u ∧ G.adj u D.z
    · -- Both `K₁ ~ z` and `K₂ ~ z`!
      by_cases h1 : sites G E₁ ≤ 2
      · left; exact win_L1_5 K₁ K₂ D.P₁ D.P₂ D.h₁ D.w₁ D.h₂ D.w₂ D.f₁ D.f₂ sub1 ny1 nr1 sP1 ex1' h1 conn2 yh2
          (fun _ => .inl (by obtain ⟨u, hu, uz⟩ := hz2; exact ⟨u, hu, G.symm uz⟩))
      by_cases h2 : sites G E₂ ≤ 2
      · left; exact (win_L1_5 K₂ K₁ D.P₂ D.P₁ D.h₂ D.w₂ D.h₁ D.w₁ D.f₂ D.f₁ sub2 ny2 nr2 sP2 ex2' h2 conn1 yh1
          (fun _ => .inl (by obtain ⟨u, hu, uz⟩ := hz1; exact ⟨u, hu, G.symm uz⟩))).more fun v => by simp only [addBoard]; omega
      -- Both `|E₁| ≥ 3` and `|E₂| ≥ 3`, sharing ONLY `z` (`|AllE5| ≤ 5`) ⇒ `E₁ ∪ E₂ = AllE5` ⇒ `w₃ ∈ E₁ ∨ w₃ ∈ E₂`!
      have hcov : E₁ D.w₃ ∨ E₂ D.w₃ := by
        apply Classical.byContradiction; intro no
        let S4 : V → Prop := fun v => v = D.w₁ ∨ v = D.w₂ ∨ v = D.w₄ ∨ v = D.z
        have sS4 : sites G S4 ≤ 4 := by
          have a := sites_or (G := G) (fun v => v = D.w₁) (fun v => v = D.w₂ ∨ v = D.w₄ ∨ v = D.z)
          have b := sites_or (G := G) (fun v => v = D.w₂) (fun v => v = D.w₄ ∨ v = D.z)
          have c := sites_or (G := G) (fun v => v = D.w₄) (fun v => v = D.z)
          have := sites_eq_one_7b (G := G) D.w₁; have := sites_eq_one_7b (G := G) D.w₂
          have := sites_eq_one_7b (G := G) D.w₄; have := sites_eq_one_7b (G := G) D.z
          dsimp only [S4]; omega
        have hdrop1 := sites_drop (G := G) (p := E₁) (a := D.z) ⟨.inr (.inr (.inr (.inr rfl))), hz1⟩
        have hdrop2 := sites_drop (G := G) (p := E₂) (a := D.z) ⟨.inr (.inr (.inr (.inr rfl))), hz2⟩
        have hsum : sites G (fun v => E₁ v ∧ v ≠ D.z) + sites G (fun v => E₂ v ∧ v ≠ D.z) ≤ 3 := by
          have eq : sites G (fun v => E₁ v ∧ v ≠ D.z) + sites G (fun v => E₂ v ∧ v ≠ D.z) =
              sites G (fun v => (E₁ v ∧ v ≠ D.z) ∨ (E₂ v ∧ v ≠ D.z)) := by
            unfold sites; rw [← total_add]
            refine total_congr fun v _ => ?_
            by_cases a : E₁ v ∧ v ≠ D.z
            · have nb : ¬ (E₂ v ∧ v ≠ D.z) := fun b => by
                have hd4 : D.AllD4 v := by
                  rcases a.1.1 with rfl | rfl | rfl | rfl | rfl
                  · exact .inl rfl
                  · exact .inr (.inl rfl)
                  · exact .inr (.inr (.inl rfl))
                  · exact .inr (.inr (.inr rfl))
                  · exact absurd rfl a.2
                exact sh ⟨v, hd4, a.1.2, b.1.2⟩
              have nb' : ¬ E₂ v := fun b => nb ⟨b, a.2⟩
              simp [a, nb']
            · by_cases b : E₂ v ∧ v ≠ D.z
              · have na : ¬ E₁ v := fun e1 => a ⟨e1, b.2⟩
                simp [a, b, na]
              · simp [a, b]
          have le3 : sites G (fun v => (E₁ v ∧ v ≠ D.z) ∨ (E₂ v ∧ v ≠ D.z)) ≤
              sites G (fun v => v = D.w₁ ∨ v = D.w₂ ∨ v = D.w₄) := sites_mono fun v hv => by
            rcases hv with ⟨⟨he, hit⟩, nz⟩ | ⟨⟨he, hit⟩, nz⟩
            · rcases he with rfl | rfl | rfl | rfl | rfl
              · exact .inl rfl
              · exact .inr (.inl rfl)
              · exact absurd (.inl ⟨.inr (.inr (.inl rfl)), hit⟩) no
              · exact .inr (.inr rfl)
              · exact absurd rfl nz
            · rcases he with rfl | rfl | rfl | rfl | rfl
              · exact .inl rfl
              · exact .inr (.inl rfl)
              · exact absurd (.inr ⟨.inr (.inr (.inl rfl)), hit⟩) no
              · exact .inr (.inr rfl)
              · exact absurd rfl nz
          have s3 : sites G (fun v => v = D.w₁ ∨ v = D.w₂ ∨ v = D.w₄) ≤ 3 := by
            have a := sites_or (G := G) (fun v => v = D.w₁) (fun v => v = D.w₂ ∨ v = D.w₄)
            have b := sites_or (G := G) (fun v => v = D.w₂) (fun v => v = D.w₄)
            have := sites_eq_one_7b (G := G) D.w₁; have := sites_eq_one_7b (G := G) D.w₂; have := sites_eq_one_7b (G := G) D.w₄; omega
          omega
        omega
      rcases hcov with e1 | e2
      · exact .inr (.inl ⟨e1.2, hz2⟩)
      · exact .inr (.inr ⟨e2.2, hz1⟩)
    · -- `K₁ ~ z` and `K₂` misses `z`! Note `K₁` touches `w₁` (not `K₂`), `K₂` touches `w₂` (not `K₁`), `K₂` misses `z`!
      -- Since `E₁` and `E₂` are DISJOINT subsets of `AllE5`, `|E₁| + |E₂| ≤ 5`, and `|E₂| ≤ 3` (actually check `|E₂| ≤ 2`!):
      have hdisjE : sites G E₁ + sites G E₂ ≤ 5 := by
        have eq : sites G E₁ + sites G E₂ = sites G (fun v => E₁ v ∨ E₂ v) := by
          unfold sites; rw [← total_add]
          refine total_congr fun v _ => ?_
          by_cases a : E₁ v
          · have nb : ¬ E₂ v := fun b => by
              rcases a.1 with rfl | rfl | rfl | rfl | rfl
              · exact sh ⟨D.w₁, .inl rfl, a.2, b.2⟩
              · exact sh ⟨D.w₂, .inr (.inl rfl), a.2, b.2⟩
              · exact sh ⟨D.w₃, .inr (.inr (.inl rfl)), a.2, b.2⟩
              · exact sh ⟨D.w₄, .inr (.inr (.inr rfl)), a.2, b.2⟩
              · exact hz2 b.2
            simp [a, nb]
          · by_cases b : E₂ v <;> simp [a, b]
        have le5 : sites G (fun v => E₁ v ∨ E₂ v) ≤ sites G D.AllE5 := sites_mono fun _ h => h.elim (fun a => a.1) (fun b => b.1)
        have := D.sites_allE5; omega
      -- Notice `E₁` has at least `2` elements (`w₁` from `h₁ ~ w₁`, and `z` from `hz1`)!
      have h1_ge2 : 2 ≤ sites G E₁ := by
        have d1 := sites_drop (G := G) (p := E₁) (a := D.w₁) ⟨.inl rfl, D.h₁, h1K, D.f₁.hw⟩
        have d2 := sites_drop (G := G) (p := fun v => E₁ v ∧ v ≠ D.w₁) (a := D.z)
          ⟨⟨.inr (.inr (.inr (.inr rfl))), hz1⟩, D.dz₁⟩
        omega
      by_cases h2 : sites G E₂ ≤ 2
      · left; exact (win_L1_5 K₂ K₁ D.P₂ D.P₁ D.h₂ D.w₂ D.h₁ D.w₁ D.f₂ D.f₁ sub2 ny2 nr2 sP2 ex2' h2 conn1 yh1
          (fun h => absurd h hz2)).more fun v => by simp only [addBoard]; omega
      · have hw3_2 : E₂ D.w₃ := by
          apply Classical.byContradiction; intro nw3
          have le2 : sites G E₂ ≤ 2 := by
            have sub3 : sites G E₂ ≤ sites G (fun v => v = D.w₂ ∨ v = D.w₄) := sites_mono fun v hv => by
              rcases hv.1 with rfl | rfl | rfl | rfl | rfl
              · exact absurd ⟨D.w₁, .inl rfl, ⟨D.h₁, h1K, D.f₁.hw⟩, hv.2⟩ sh
              · exact .inl rfl
              · exact absurd hv nw3
              · exact .inr rfl
              · exact absurd hv.2 hz2
            have a := sites_or (G := G) (fun v => v = D.w₂) (fun v => v = D.w₄)
            have := sites_eq_one_7b (G := G) D.w₂; have := sites_eq_one_7b (G := G) D.w₄; omega
          omega
        exact .inr (.inr ⟨hw3_2.2, hz1⟩)
  · -- `K₁` misses `z`! Symmetric: either `|E₁| ≤ 2` (`win_L1_5` on `K₁`, NEVER hits `z`!),
    -- OR `|E₁| = 3` (`E₁` covers `w₁, w₃, w₄`, so `K₂` has `|E₂| ≤ 2` — and if `K₂ ~ z`, `K₁ ~ w₃ ∧ K₂ ~ z`,
    -- else `K₂` misses `z` too so `win_L1_5` on `K₂` wins!)
    by_cases h1 : sites G E₁ ≤ 2
    · left; exact win_L1_5 K₁ K₂ D.P₁ D.P₂ D.h₁ D.w₁ D.h₂ D.w₂ D.f₁ D.f₂ sub1 ny1 nr1 sP1 ex1' h1 conn2 yh2
        (fun h => absurd h hz1)
    · by_cases hz2 : ∃ u, K₂ u ∧ G.adj u D.z
      · have hw3_1 : E₁ D.w₃ := by
          apply Classical.byContradiction; intro nw3
          have le2 : sites G E₁ ≤ 2 := by
            have sub3 : sites G E₁ ≤ sites G (fun v => v = D.w₁ ∨ v = D.w₄) := sites_mono fun v hv => by
              rcases hv.1 with rfl | rfl | rfl | rfl | rfl
              · exact .inl rfl
              · exact absurd ⟨D.w₂, .inr (.inl rfl), hv.2, ⟨D.h₂, h2K, D.f₂.hw⟩⟩ sh
              · exact absurd hv nw3
              · exact .inr rfl
              · exact absurd hv.2 hz1
            have a := sites_or (G := G) (fun v => v = D.w₁) (fun v => v = D.w₄)
            have := sites_eq_one_7b (G := G) D.w₁; have := sites_eq_one_7b (G := G) D.w₄; omega
          omega
        exact .inr (.inl ⟨hw3_1.2, hz2⟩)
      · have le1 : sites G E₂ ≤ 1 := by
          have sub1' : sites G E₂ ≤ sites G (fun v => v = D.w₂ ∨ v = D.w₃ ∨ v = D.w₄) := sites_mono fun v hv => by
            rcases hv.1 with rfl | rfl | rfl | rfl | rfl
            · exact absurd ⟨D.w₁, .inl rfl, ⟨D.h₁, h1K, D.f₁.hw⟩, hv.2⟩ sh
            · exact .inl rfl
            · exact .inr (.inl rfl)
            · exact .inr (.inr rfl)
            · exact absurd hv.2 hz2
          have eq : sites G E₁ + sites G E₂ = sites G (fun v => E₁ v ∨ E₂ v) := by
            unfold sites; rw [← total_add]
            refine total_congr fun v _ => ?_
            by_cases a : E₁ v
            · have nb : ¬ E₂ v := fun b => by
                rcases a.1 with rfl | rfl | rfl | rfl | rfl
                · exact sh ⟨D.w₁, .inl rfl, a.2, b.2⟩
                · exact sh ⟨D.w₂, .inr (.inl rfl), a.2, b.2⟩
                · exact sh ⟨D.w₃, .inr (.inr (.inl rfl)), a.2, b.2⟩
                · exact sh ⟨D.w₄, .inr (.inr (.inr rfl)), a.2, b.2⟩
                · exact hz1 a.2
              simp [a, nb]
            · by_cases b : E₂ v <;> simp [a, b]
          have le4 : sites G (fun v => E₁ v ∨ E₂ v) ≤ sites G D.AllD4 := sites_mono fun v h => by
            rcases h with a | b
            · rcases a.1 with rfl | rfl | rfl | rfl | rfl
              · exact .inl rfl
              · exact .inr (.inl rfl)
              · exact .inr (.inr (.inl rfl))
              · exact .inr (.inr (.inr rfl))
              · exact absurd a.2 hz1
            · rcases b.1 with rfl | rfl | rfl | rfl | rfl
              · exact .inl rfl
              · exact .inr (.inl rfl)
              · exact .inr (.inr (.inl rfl))
              · exact .inr (.inr (.inr rfl))
              · exact absurd b.2 hz2
          have := D.sites_allD4; omega
        left; exact (win_L1_5 K₂ K₁ D.P₂ D.P₁ D.h₂ D.w₂ D.h₁ D.w₁ D.f₂ D.f₁ sub2 ny2 nr2 sP2 ex2' (by dsimp only [E₂] at le1; omega) conn1 yh1
          (fun h => absurd h hz2)).more fun v => by simp only [addBoard]; omega

/-! ## Case `7B-1`: `h₃ ∉ K` and `h₄ ∉ K` -/

theorem case_7B1 (D : FFFHs G r C) (nh₃ : ¬ D.K D.h₃) (nh₄ : ¬ D.K D.h₄) : Delivers G C r 2 := by
  classical
  let K₃ : V → Prop := Join G D.O D.h₃
  let K₄ : V → Prop := Join G D.O D.h₄
  have disjK3 : ∀ v, D.K v → ¬ K₃ v := fun v a b => nh₃ (a.trans b.symm)
  have disjK4 : ∀ v, D.K v → ¬ K₄ v := fun v a b => nh₄ (a.trans b.symm)
  obtain ⟨x₃, px₃, x₃h₃⟩ := LeafFiveProof.full_some_pair D.f₃
  have ox₃ : D.O x₃ := by have := D.f₃.le x₃; have := D.ff.1 x₃; simp [O]; omega
  have x3K3 : K₃ x₃ := (Join.refl D.O_h₃).tail (G.symm x₃h₃) ox₃
  have x4K4 : K₄ D.x₄ := (Join.refl D.O_h₄).tail (G.symm D.x₄h₄) D.O_x₄
  -- Case 1: `h₃` and `h₄` share an `O`-component (`K₃ h₄`) → `K` wins #1, `K₃ ⊞ P₃ ⊞ x₄` wins #2!
  by_cases j34 : K₃ D.h₄
  · have x4K3 : K₃ D.x₄ := j34.tail (G.symm D.x₄h₄) D.O_x₄
    have w2 : Can G (onSet K₃ ⊞ D.P₃ ⊞ single D.x₄ 2) (single r 1) :=
      (LeafFiveProof.full_win_with_extra D.f₃ (Join.in_comp x4K3.symm x4K3)).more fun v => by
        by_cases e : v = D.x₄ <;> simp [addBoard, single, K₃, e] <;> omega
    exact D.deliver_of_can D.K_joined_win w2 fun v => by
      have hc := D.cover v
      have hon : onSet D.K v + onSet K₃ v ≤ onSet D.O v := by
        by_cases a : D.K v
        · simp [onSet, O, a, disjK3 v a, a.last]
        · by_cases b : K₃ v
          · simp [onSet, O, a, b, b.last]
          · simp [onSet, a, b]
      unfold FFFHs.O at hon; simp only [addBoard]; omega
  -- Now `K, K₃, K₄` are pairwise disjoint!
  have disj34 : ∀ v, K₃ v → ¬ K₄ v := fun v a b => j34 (a.trans b.symm)
  have hcov3 : ∀ v, onSet D.K v + onSet K₃ v + onSet K₄ v ≤ onSet D.O v := fun v => by
    by_cases a : D.K v
    · simp [onSet, O, a, disjK3 v a, disjK4 v a, a.last]
    · by_cases b : K₃ v
      · simp [onSet, O, a, b, disj34 v b, b.last]
      · by_cases c : K₄ v
        · simp [onSet, O, a, b, c, c.last]
        · simp [onSet, a, b, c]
  -- Clear immediate wins of `K₃` or `K₄` alone!
  by_cases w3_alone : Can G (onSet K₃ ⊞ D.P₃) (single r 1)
  · exact D.deliver_of_can D.K_joined_win w3_alone fun v => by
      have hc := D.cover v; have h3 := hcov3 v; unfold FFFHs.O at h3; simp only [addBoard]; omega
  by_cases w4_alone : Can G (onSet K₄ ⊞ single D.x₄ 2) (single r 1)
  · exact D.deliver_of_can D.K_joined_win w4_alone fun v => by
      have hc := D.cover v; have h3 := hcov3 v; unfold FFFHs.O at h3; simp only [addBoard]; omega
  have send3 : ∀ {t : V}, ¬ K₃ t → (∃ u, K₃ u ∧ G.adj u t) → Can G (onSet K₃ ⊞ D.P₃) (single t 1) :=
    fun nt ⟨u, hu, ut⟩ => LeafFiveProof.FFFH.comp_send_rim D.P₃ px₃ (Join.in_comp (x3K3.symm.trans hu) x3K3) ut nt
  have send4 : ∀ {t : V}, ¬ K₄ t → (∃ u, K₄ u ∧ G.adj u t) → Can G (onSet K₄ ⊞ single D.x₄ 2) (single t 1) :=
    fun nt ⟨u, hu, ut⟩ => (go (Join.in_comp (x4K4.symm.trans hu) x4K4) ut nt).more fun v => by
      by_cases e : v = D.x₄ <;> simp [addBoard, single, K₄, e] <;> omega
  have nr3 : ¬ K₃ r := fun h => by have := h.last; simp [O, D.root] at this
  have nr4 : ¬ K₄ r := fun h => by have := h.last; simp [O, D.root] at this
  have no3_r : ¬ ∃ u, K₃ u ∧ G.adj u r := fun h => w3_alone (send3 nr3 h)
  have no4_r : ¬ ∃ u, K₄ u ∧ G.adj u r := fun h => w4_alone (send4 nr4 h)
  by_cases h3w4 : ∃ u, K₃ u ∧ G.adj u D.w₄
  · have nw4 : ¬ K₃ D.w₄ := fun h => by have := h.last; have := D.door₄.2; unfold O at this; omega
    have c4 : Can G (onSet K₄ ⊞ single D.x₄ 2) (single D.w₄ 1) :=
      (LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄).more fun v => by
        have xh : D.x₄ ≠ D.h₄ := fun e => G.irrefl _ (e ▸ D.x₄h₄)
        by_cases e1 : v = D.x₄
        · subst v; simp [addBoard, single, xh]
        · by_cases e2 : v = D.h₄
          · subst v; simp [addBoard, onSet, single, K₄, Join.refl D.O_h₄, xh.symm]
          · simp [addBoard, single, e1, e2]
    have w2 := LeafFiveProof.can_join_door D.door₄.1 (send3 nw4 h3w4) c4
    exact D.deliver_of_can D.K_joined_win w2 fun v => by
      have hc := D.cover v; have h3 := hcov3 v; unfold FFFHs.O at h3; simp only [addBoard]; omega
  by_cases h4w3 : ∃ u, K₄ u ∧ G.adj u D.w₃
  · have nw3 : ¬ K₄ D.w₃ := fun h => by have := h.last; have := D.f₃.door.2; unfold O at this; omega
    have c3 : Can G (onSet K₃ ⊞ D.P₃) (single D.w₃ 1) :=
      (LeafFiveProof.can_half_door x₃h₃ D.f₃.hw).more fun v => by
        have xh : x₃ ≠ D.h₃ := fun e => G.irrefl _ (e ▸ x₃h₃)
        by_cases e1 : v = x₃
        · subst v; simp [addBoard, single, xh]; omega
        · by_cases e2 : v = D.h₃
          · subst v; simp [addBoard, onSet, single, K₃, Join.refl D.O_h₃, xh.symm]
          · simp [addBoard, single, e1, e2]
    have w2 := LeafFiveProof.can_join_door D.f₃.door.1 (send4 nw3 h4w3) c3
    exact D.deliver_of_can D.K_joined_win w2 fun v => by
      have hc := D.cover v; have h3 := hcov3 v; unfold FFFHs.O at h3; simp only [addBoard]; omega
  by_cases h34_w1 : (∃ u, K₃ u ∧ G.adj u D.w₁) ∧ (∃ u, K₄ u ∧ G.adj u D.w₁)
  · have nw1_3 : ¬ K₃ D.w₁ := fun h => by have := h.last; have := D.f₁.door.2; unfold O at this; omega
    have nw1_4 : ¬ K₄ D.w₁ := fun h => by have := h.last; have := D.f₁.door.2; unfold O at this; omega
    exact D.deliver_of_can D.K_joined_win
      (LeafFiveProof.can_join_door D.f₁.door.1 (send3 nw1_3 h34_w1.1) (send4 nw1_4 h34_w1.2)) fun v => by
        have hc := D.cover v; have h3 := hcov3 v; unfold FFFHs.O at h3; simp only [addBoard]; omega
  by_cases h34_w2 : (∃ u, K₃ u ∧ G.adj u D.w₂) ∧ (∃ u, K₄ u ∧ G.adj u D.w₂)
  · have nw2_3 : ¬ K₃ D.w₂ := fun h => by have := h.last; have := D.f₂.door.2; unfold O at this; omega
    have nw2_4 : ¬ K₄ D.w₂ := fun h => by have := h.last; have := D.f₂.door.2; unfold O at this; omega
    exact D.deliver_of_can D.K_joined_win
      (LeafFiveProof.can_join_door D.f₂.door.1 (send3 nw2_3 h34_w2.1) (send4 nw2_4 h34_w2.2)) fun v => by
        have hc := D.cover v; have h3 := hcov3 v; unfold FFFHs.O at h3; simp only [addBoard]; omega
  -- Helper for Subcase 2a (`K₄ ~ w₁` OR `K₃ ~ w₁` with `N(K₄) ⊆ {w₄, z}`), reusable for `w₂` via `D.swap12`!
  have close_2a_k4_w1 : ∀ (D' : FFFHs G r C), ¬ D'.K D'.h₃ → ¬ D'.K D'.h₄ → ¬ Join G D'.O D'.h₃ D'.h₄ →
      ¬ Can G (onSet (Join G D'.O D'.h₃) ⊞ D'.P₃) (single r 1) →
      (¬ ∃ u, Join G D'.O D'.h₃ u ∧ G.adj u r) →
      (¬ ∃ u, Join G D'.O D'.h₃ u ∧ G.adj u D'.w₁) →
      (¬ ∃ u, Join G D'.O D'.h₃ u ∧ G.adj u D'.w₄) →
      (∃ u, Join G D'.O D'.h₄ u ∧ G.adj u D'.w₁) → Delivers G C r 2 := by
    intro D' nh3' nh4' j34' nw3' n3r n31 n34 h4w1
    let K3' : V → Prop := Join G D'.O D'.h₃
    let K4' : V → Prop := Join G D'.O D'.h₄
    have x4K4' : K4' D'.x₄ := (Join.refl D'.O_h₄).tail (G.symm D'.x₄h₄) D'.O_x₄
    have hc3' : ∀ v, onSet D'.K v + onSet K3' v + onSet K4' v ≤ onSet D'.O v := fun v => by
      by_cases a : D'.K v
      · have n3 : ¬ K3' v := fun b => nh3' (a.trans b.symm)
        have n4 : ¬ K4' v := fun b => nh4' (a.trans b.symm)
        simp [onSet, O, a, n3, n4, a.last]
      · by_cases b : K3' v
        · have n4 : ¬ K4' v := fun c => j34' (b.trans c.symm)
          simp [onSet, O, a, b, n4, b.last]
        · by_cases c : K4' v
          · simp [onSet, O, a, b, c, c.last]
          · simp [onSet, a, b, c]
    -- `N(K3') ⊆ {w₂, w₃, z}` (`|D'| ≤ 3`), so `L1` gives `K3' → z (2)`!
    let D3' : V → Prop := fun v => v = D'.w₂ ∨ v = D'.w₃ ∨ v = D'.z
    have ex3' : ∀ u v, K3' u → G.adj u v → K3' v ∨ D3' v := fun u v hu uv => by
      by_cases ov : D'.O v
      · exact .inl (hu.tail uv ov)
      · have cz : C v = 0 := (D'.not_O_iff_zero v).1 ov
        rcases D'.only_zero v cz with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd ⟨u, hu, uv⟩ n3r
        · exact absurd ⟨u, hu, uv⟩ n31
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl rfl))
        · exact absurd ⟨u, hu, uv⟩ n34
        · exact .inr (.inr (.inr rfl))
    have dr3' : ¬ D3' r := fun h => h.elim D'.w_ne_r.2.1.symm (fun h => h.elim D'.w_ne_r.2.2.1.symm D'.zr.symm)
    have nr3' : ¬ K3' r := fun h => by have := h.last; simp [O, D'.root] at this
    have dj3' : ∀ v, K3' v → ¬ D3' v := fun v kv hd => by
      have ov := kv.last
      rcases hd with rfl | rfl | rfl
      · have := D'.f₂.door.2; unfold O at ov; omega
      · have := D'.f₃.door.2; unfold O at ov; omega
      · have := D'.cz; unfold O at ov; omega
    have few3' : sites G D3' ≤ 3 := by
      have a := sites_or (G := G) (fun v => v = D'.w₂) (fun v => v = D'.w₃ ∨ v = D'.z)
      have b := sites_or (G := G) (fun v => v = D'.w₃) (fun v => v = D'.z)
      have := sites_eq_one_7b (G := G) D'.w₂; have := sites_eq_one_7b (G := G) D'.w₃; have := sites_eq_one_7b (G := G) D'.z
      dsimp only [D3']; omega
    obtain ⟨d3, hd3, hdel3⟩ := upN_region_two_pairs D'.up nr3' dr3' dj3' ex3'
      (fun v hv => (Join.refl D'.O_h₃).tail (G.symm (D'.f₃.near v (by omega)))
        (by have := D'.f₃.le v; have := D'.ff.1 v; simp [O]; omega))
      (Nat.le_of_eq (half_four D'.f₃.four D'.f₃.even).symm) few3'
    have hK3_z2 : Can G (onSet K3' ⊞ D'.P₃) (single D'.z 2) := by
      have hcan : Can G (onSet K3' ⊞ D'.P₃) (single d3 2) := (Can.deliver.2 hdel3).more fun v => by
        have ev := D'.f₃.even v; simp only [addBoard]; omega
      rcases hd3 with rfl | rfl | rfl
      · exact absurd (hcan.trans (Can.move D'.f₂.door.1)) nw3'
      · exact absurd (hcan.trans (Can.move D'.f₃.door.1)) nw3'
      · exact hcan
    obtain ⟨u4, hu4, u4w1⟩ := h4w1
    have nw14' : ¬ K4' D'.w₁ := fun h => by have := h.last; have := D'.f₁.door.2; unfold O at this; omega
    have s4w1 : Can G (onSet K4' ⊞ single D'.x₄ 2) (single D'.w₁ 1) :=
      (go (Join.in_comp (x4K4'.symm.trans hu4) x4K4') u4w1 nw14').more fun v => by
        by_cases e : v = D'.x₄ <;> simp [addBoard, single, K4', e] <;> omega
    -- Split `K' := K \ {h₁}` at `b₁` (`a₁, b₁` from `two_units` on `P₁ / 2`)!
    obtain ⟨a₁, b₁, hab1⟩ := two_units (G := G) (U := fun v => D'.P₁ v / 2) (half_four D'.f₁.four D'.f₁.even)
    have ha1 : 1 ≤ D'.P₁ a₁ := by have := hab1 a₁; simp [single] at this; omega
    have hb1 : 1 ≤ D'.P₁ b₁ := by have := hab1 b₁; simp [single] at this; omega
    have a1h1 : G.adj a₁ D'.h₁ := D'.f₁.near a₁ ha1
    have b1h1 : G.adj b₁ D'.h₁ := D'.f₁.near b₁ hb1
    have hleP1 : ∀ v, single a₁ 2 v + single b₁ 2 v ≤ D'.P₁ v := fun v => by
      have hv := hab1 v; have ev := D'.f₁.even v
      by_cases va : v = a₁
      · by_cases vb : v = b₁
        · simp only [single, if_pos va, if_pos vb] at hv ⊢; omega
        · simp only [single, if_pos va, if_neg vb] at hv ⊢; omega
      · by_cases vb : v = b₁
        · simp only [single, if_neg va, if_pos vb] at hv ⊢; omega
        · simp only [single, if_neg va, if_neg vb] at hv ⊢; omega
    let K' : V → Prop := fun v => D'.K v ∧ v ≠ D'.h₁
    let M₁ : V → Prop := Join G K' b₁
    have b1K' : K' b₁ := ⟨D'.sP₁_K b₁ hb1, fun e => G.irrefl _ (e ▸ b1h1)⟩
    have b1M1 : M₁ b₁ := .refl b1K'
    have w1_k4a1 : Can G (onSet K4' ⊞ single D'.x₄ 2 ⊞ (single a₁ 2 ⊞ single D'.h₁ 1)) (single r 1) :=
      LeafFiveProof.can_join_door D'.f₁.door.1 s4w1 (LeafFiveProof.can_half_door a1h1 D'.f₁.hw)
    by_cases h2M1 : M₁ D'.h₂
    · have w2 : Can G (onSet M₁ ⊞ single b₁ 2 ⊞ D'.P₂) (single r 1) :=
        (LeafFiveProof.full_win_with_extra D'.f₂ (Join.in_comp h2M1 b1M1)).more fun v => by
          by_cases e : v = b₁
          · subst v; have hb : Join G K' b₁ b₁ := b1M1; simp only [addBoard, onSet, single, if_pos hb, if_pos b1M1, if_true]; omega
          · simp only [addBoard, onSet, single, if_neg e]; change onSet M₁ v + D'.P₂ v + 0 ≤ onSet M₁ v + 0 + D'.P₂ v; omega
      refine D'.deliver_of_can w1_k4a1 w2 fun v => ?_
      have hc := D'.cover v; have h3 := hc3' v; unfold FFFHs.O at h3; have hp := hleP1 v
      have hon : single D'.h₁ 1 v + onSet M₁ v ≤ onSet D'.K v := by
        by_cases e : v = D'.h₁
        · subst v; have nm : ¬ M₁ D'.h₁ := fun m => m.last.2 rfl
          simp [onSet, single, nm, D'.K_h₁]
        · by_cases m : M₁ v
          · simp [onSet, single, e, m, m.last.1]
          · simp [onSet, single, e, m]
      simp only [addBoard]; omega
    -- `h₂ ∉ M₁`! Let `M₂ := Join G K' h₂` (disjoint from `M₁`!).
    let M₂ : V → Prop := Join G K' D'.h₂
    have h2K' : K' D'.h₂ := ⟨D'.K_h₂, D'.dh₁₂.symm⟩
    have disj12' : ∀ v, M₁ v → ¬ M₂ v := fun v a b => h2M1 (a.trans b.symm)
    obtain ⟨z₂, h1z2, jz2⟩ := (D'.K_conn D'.h₁ D'.h₂ D'.K_h₁ D'.K_h₂).leave_last D'.dh₁₂
    have z2M2 : M₂ z₂ := (jz2.mono fun _ h => h).symm
    have w2_a1M2 : Can G (single a₁ 2 ⊞ single D'.h₁ 1 ⊞ (onSet M₂ ⊞ D'.P₂)) (single r 1) :=
      (((((Can.move a1h1).left (single D'.h₁ 1)).less (U := single D'.h₁ 2) fun v => by
          by_cases e : v = D'.h₁ <;> simp [addBoard, single, e]).trans (Can.move h1z2)).left (onSet M₂ ⊞ D'.P₂)
        |>.more fun v => by simp only [addBoard]; omega).trans
        ((LeafFiveProof.full_win_with_extra D'.f₂ (Join.in_comp z2M2.symm z2M2)).more fun v => by
          simp only [addBoard, M₂]; omega)
    have hon_12 : ∀ v, single D'.h₁ 1 v + onSet M₁ v + onSet M₂ v ≤ onSet D'.K v := fun v => by
      by_cases e : v = D'.h₁
      · subst v; have n1 : ¬ M₁ D'.h₁ := fun m => m.last.2 rfl
        have n2 : ¬ M₂ D'.h₁ := fun m => m.last.2 rfl
        simp [onSet, single, n1, n2, D'.K_h₁]
      · by_cases a : M₁ v
        · simp [onSet, single, e, a, disj12' v a, a.last.1]
        · by_cases b : M₂ v
          · simp [onSet, single, e, a, b, b.last.1]
          · simp [onSet, single, e, a, b]
    have h1_nr' : D'.h₁ ≠ r := fun e => by have := D'.f₁.hub; rw [e, D'.root] at this; omega
    have nrM1 : ¬ M₁ r := fun m => by have := m.last.1.last; simp [O, D'.root] at this
    obtain ⟨u₁, t, hu₁, nt, u₁t, th1, _⟩ := cutless_of_two D'.conn M₁ D'.h₁ h1_nr' ⟨b₁, b1M1⟩ nrM1 (fun _ _ => id)
    have ct0 : C t = 0 := (D'.not_O_iff_zero t).1 fun ot => nt (hu₁.tail u₁t ⟨hu₁.last.1.tail u₁t ot, th1⟩)
    have sendM1 : Can G (onSet M₁ ⊞ single b₁ 2) (single t 1) :=
      (go (Join.in_comp hu₁ b1M1) u₁t nt).more fun v => by
        by_cases e : v = b₁
        · subst v; have hb : Join G K' b₁ b₁ := b1M1; simp only [addBoard, onSet, single, if_pos hb, if_pos b1M1, if_true]; omega
        · simp only [addBoard, onSet, single, if_neg e]; change onSet M₁ v + 0 ≤ onSet M₁ v + 0; omega
    rcases D'.only_zero t ct0 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact D'.deliver_of_can w1_k4a1 sendM1 fun v => by
        have hc := D'.cover v; have h3 := hc3' v; unfold FFFHs.O at h3; have hp := hleP1 v; have ho := hon_12 v
        simp only [addBoard]; omega
    · exact D'.deliver_of_can (LeafFiveProof.can_join_door D'.f₁.door.1 sendM1 s4w1) w2_a1M2 fun v => by
        have hc := D'.cover v; have h3 := hc3' v; unfold FFFHs.O at h3; have hp := hleP1 v; have ho := hon_12 v
        simp only [addBoard]; omega
    · obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair D'.f₂
      have c2 : Can G (onSet M₂ ⊞ D'.P₂) (single D'.w₂ 1) :=
        (LeafFiveProof.can_half_door x₂h₂ D'.f₂.hw).more fun v => by
          have xh : x₂ ≠ D'.h₂ := fun e => G.irrefl _ (e ▸ x₂h₂)
          by_cases e1 : v = x₂
          · subst v; simp [addBoard, single, xh]; omega
          · by_cases e2 : v = D'.h₂
            · subst v; simp [addBoard, onSet, single, M₂, Join.refl h2K', xh.symm]
            · simp [addBoard, single, e1, e2]
      have w2 := LeafFiveProof.can_join_door D'.f₂.door.1 sendM1 c2
      exact D'.deliver_of_can w1_k4a1 w2 fun v => by
        have hc := D'.cover v; have h3 := hc3' v; unfold FFFHs.O at h3; have hp := hleP1 v; have ho := hon_12 v
        simp only [addBoard]; omega
    · obtain ⟨x₃', px₃', x₃'h₃⟩ := LeafFiveProof.full_some_pair D'.f₃
      have c3 : Can G (onSet K3' ⊞ D'.P₃) (single D'.w₃ 1) :=
        (LeafFiveProof.can_half_door x₃'h₃ D'.f₃.hw).more fun v => by
          have xh : x₃' ≠ D'.h₃ := fun e => G.irrefl _ (e ▸ x₃'h₃)
          by_cases e1 : v = x₃'
          · subst v; simp [addBoard, single, xh]; omega
          · by_cases e2 : v = D'.h₃
            · subst v; simp [addBoard, onSet, single, K3', Join.refl D'.O_h₃, xh.symm]
            · simp [addBoard, single, e1, e2]
      have w2 := LeafFiveProof.can_join_door D'.f₃.door.1 sendM1 c3
      exact D'.deliver_of_can w1_k4a1 w2 fun v => by
        have hc := D'.cover v; have h3 := hc3' v; unfold FFFHs.O at h3; have hp := hleP1 v; have ho := hon_12 v
        simp only [addBoard]; omega
    · have c4 : Can G (onSet K4' ⊞ single D'.x₄ 2) (single D'.w₄ 1) :=
        (LeafFiveProof.can_half_door D'.x₄h₄ D'.h₄w₄).more fun v => by
          have xh : D'.x₄ ≠ D'.h₄ := fun e => G.irrefl _ (e ▸ D'.x₄h₄)
          by_cases e1 : v = D'.x₄
          · subst v; simp [addBoard, single, xh]
          · by_cases e2 : v = D'.h₄
            · subst v; simp [addBoard, onSet, single, K4', Join.refl D'.O_h₄, xh.symm]
            · simp [addBoard, single, e1, e2]
      have w1 := LeafFiveProof.can_join_door D'.door₄.1 sendM1 c4
      exact D'.deliver_of_can w1 w2_a1M2 fun v => by
        have hc := D'.cover v; have h3 := hc3' v; unfold FFFHs.O at h3; have hp := hleP1 v; have ho := hon_12 v
        simp only [addBoard]; omega
    · -- `M₁ ~ z` (`u₁ ~ z`): `P₁` neutral + `K4' → w₁` (first delivery, leaving `h₁` odd!) + `K3' → z (2) → u₁ ∈ K` (`P₂`, second delivery)!
      have w1_neu : Can G (onSet K4' ⊞ single D'.x₄ 2 ⊞ single D'.w₁ 1) (single r 1) :=
        LeafFiveProof.can_join_door D'.f₁.door.1 s4w1 (Can.refl _)
      have w2_z : Can G (onSet K3' ⊞ D'.P₃ ⊞ (onSet D'.K ⊞ D'.P₂)) (single r 1) :=
        (((hK3_z2.trans (Can.move (G.symm u₁t))).left (onSet D'.K ⊞ D'.P₂)).more fun v => by
          simp only [addBoard]; omega).trans
          ((LeafFiveProof.full_win_with_extra D'.f₂ (D'.K_conn u₁ D'.h₂ hu₁.last.1 D'.K_h₂)).more fun v => by
            simp only [addBoard]; omega)
      have step1 := (LeafFiveProof.full_neutral D'.f₁).left
        (onSet (fun v => D'.K v ∧ v ≠ D'.h₁) ⊞ D'.P₂ ⊞ (onSet K3' ⊞ D'.P₃) ⊞ (onSet K4' ⊞ single D'.x₄ 2))
      have step2 : Can G ((single D'.h₁ 1 ⊞ single D'.w₁ 1) ⊞
          (onSet (fun v => D'.K v ∧ v ≠ D'.h₁) ⊞ D'.P₂ ⊞ (onSet K3' ⊞ D'.P₃) ⊞ (onSet K4' ⊞ single D'.x₄ 2)))
          (single r 2) :=
        ((w1_neu.add w2_z).more fun v => by
          have hon : onSet D'.K v ≤ single D'.h₁ 1 v + onSet (fun v => D'.K v ∧ v ≠ D'.h₁) v := by
            by_cases e : v = D'.h₁
            · subst v; simp [onSet, single, D'.K_h₁]
            · by_cases kv : D'.K v <;> simp [onSet, single, e, kv]
          simp only [addBoard]; omega).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
      refine Can.deliver.1 ((step1.trans step2).more fun v => ?_)
      have hc := D'.cover v; have h3 := hc3' v; unfold FFFHs.O at h3
      have hon : single D'.h₁ 1 v + onSet (fun v => D'.K v ∧ v ≠ D'.h₁) v ≤ onSet D'.K v := by
        by_cases e : v = D'.h₁
        · subst v; simp [onSet, single, D'.K_h₁]
        · by_cases kv : D'.K v <;> simp [onSet, single, e, kv]
      simp only [addBoard]; omega
  -- Apply `close_2a_k4_w1` for `K₄ ~ w₁` and `K₄ ~ w₂`!
  by_cases h4w1 : ∃ u, K₄ u ∧ G.adj u D.w₁
  · exact close_2a_k4_w1 D nh₃ nh₄ j34 w3_alone no3_r (fun h => h34_w1 ⟨h, h4w1⟩) h3w4 h4w1
  by_cases h4w2 : ∃ u, K₄ u ∧ G.adj u D.w₂
  · have hKeq : ∀ v, D.swap12.K v ↔ D.K v := fun v => ⟨fun j => D.j12.trans j, fun j => D.j12.symm.trans j⟩
    exact close_2a_k4_w1 D.swap12 (fun h => nh₃ ((hKeq D.h₃).1 h)) (fun h => nh₄ ((hKeq D.h₄).1 h))
      j34 w3_alone no3_r (fun h => h34_w2 ⟨h, h4w2⟩) h3w4 h4w2
  -- Now `K₄` misses `r, w₁, w₂, w₃` → `N(K₄) ⊆ {w₄, z}`, so by 2-connectedness `K₄ ~ z`!
  have h4z : ∃ u, K₄ u ∧ G.adj u D.z := by
    obtain ⟨u, t, hu, nt, ut, tw4, _⟩ := cutless_of_two D.conn K₄ D.w₄ D.w_ne_r.2.2.2 ⟨D.h₄, .refl D.O_h₄⟩ nr4 (fun _ _ => id)
    have ct0 : C t = 0 := (D.not_O_iff_zero t).1 fun ot => nt (hu.tail ut ot)
    rcases D.only_zero t ct0 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd ⟨u, hu, ut⟩ no4_r
    · exact absurd ⟨u, hu, ut⟩ h4w1
    · exact absurd ⟨u, hu, ut⟩ h4w2
    · exact absurd ⟨u, hu, ut⟩ h4w3
    · exact absurd rfl tw4
    · exact ⟨u, hu, ut⟩
  -- Helper for Subcase 2a when `K₃ ~ w₁` (and `K₄ ~ z`, `N(K₄) ⊆ {w₄, z}`):
  have close_2a_k3_w1 : ∀ (D' : FFFHs G r C), ¬ D'.K D'.h₃ → ¬ D'.K D'.h₄ → ¬ Join G D'.O D'.h₃ D'.h₄ →
      ¬ Can G (onSet (Join G D'.O D'.h₃) ⊞ D'.P₃) (single r 1) →
      (¬ ∃ u, Join G D'.O D'.h₃ u ∧ G.adj u r) →
      (¬ ∃ u, Join G D'.O D'.h₃ u ∧ G.adj u D'.w₄) →
      (∃ u, Join G D'.O D'.h₄ u ∧ G.adj u D'.z) →
      (∃ u, Join G D'.O D'.h₃ u ∧ G.adj u D'.w₁) → Delivers G C r 2 := by
    intro D' nh3' nh4' j34' nw3' n3r n34 ⟨u4z, hu4z, u4z_z⟩ ⟨u3w1, hu3w1, u3w1_w1⟩
    let K3' : V → Prop := Join G D'.O D'.h₃
    let K4' : V → Prop := Join G D'.O D'.h₄
    obtain ⟨x3', px3', x3'h3⟩ := LeafFiveProof.full_some_pair D'.f₃
    have ox3' : D'.O x3' := by have := D'.f₃.le x3'; have := D'.ff.1 x3'; simp [O]; omega
    have x3K3' : K3' x3' := (Join.refl D'.O_h₃).tail (G.symm x3'h3) ox3'
    have x4K4' : K4' D'.x₄ := (Join.refl D'.O_h₄).tail (G.symm D'.x₄h₄) D'.O_x₄
    have hc3' : ∀ v, onSet D'.K v + onSet K3' v + onSet K4' v ≤ onSet D'.O v := fun v => by
      by_cases a : D'.K v
      · have n3 : ¬ K3' v := fun b => nh3' (a.trans b.symm)
        have n4 : ¬ K4' v := fun b => nh4' (a.trans b.symm)
        simp [onSet, O, a, n3, n4, a.last]
      · by_cases b : K3' v
        · have n4 : ¬ K4' v := fun c => j34' (b.trans c.symm)
          simp [onSet, O, a, b, n4, b.last]
        · by_cases c : K4' v
          · simp [onSet, O, a, b, c, c.last]
          · simp [onSet, a, b, c]
    -- `K3'` MUST touch `z` (else `N(K3') ⊆ {w₁, w₂, w₃}` → `L1` wins `K3'` alone!)
    have h3z : ∃ u, K3' u ∧ G.adj u D'.z := by
      apply Classical.byContradiction; intro n3z
      let D3' : V → Prop := fun v => v = D'.w₁ ∨ v = D'.w₂ ∨ v = D'.w₃
      have ex3' : ∀ u v, K3' u → G.adj u v → K3' v ∨ D3' v := fun u v hu uv => by
        by_cases ov : D'.O v
        · exact .inl (hu.tail uv ov)
        · have cz : C v = 0 := (D'.not_O_iff_zero v).1 ov
          rcases D'.only_zero v cz with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd ⟨u, hu, uv⟩ n3r
          · exact .inr (.inl rfl)
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inr rfl))
          · exact absurd ⟨u, hu, uv⟩ n34
          · exact absurd ⟨u, hu, uv⟩ n3z
      have nr3' : ¬ K3' r := fun h => by have := h.last; simp [O, D'.root] at this
      have dr3' : ¬ D3' r := fun h => h.elim D'.w_ne_r.1.symm (fun h => h.elim D'.w_ne_r.2.1.symm D'.w_ne_r.2.2.1.symm)
      have dj3' : ∀ v, K3' v → ¬ D3' v := fun v kv hd => by
        have ov := kv.last
        rcases hd with rfl | rfl | rfl
        · have := D'.f₁.door.2; unfold O at ov; omega
        · have := D'.f₂.door.2; unfold O at ov; omega
        · have := D'.f₃.door.2; unfold O at ov; omega
      have few3' : sites G D3' ≤ 3 := by
        have a := sites_or (G := G) (fun v => v = D'.w₁) (fun v => v = D'.w₂ ∨ v = D'.w₃)
        have b := sites_or (G := G) (fun v => v = D'.w₂) (fun v => v = D'.w₃)
        have := sites_eq_one_7b (G := G) D'.w₁; have := sites_eq_one_7b (G := G) D'.w₂; have := sites_eq_one_7b (G := G) D'.w₃
        dsimp only [D3']; omega
      obtain ⟨d3, hd3, hdel3⟩ := upN_region_two_pairs D'.up nr3' dr3' dj3' ex3'
        (fun v hv => (Join.refl D'.O_h₃).tail (G.symm (D'.f₃.near v (by omega)))
          (by have := D'.f₃.le v; have := D'.ff.1 v; simp [O]; omega))
        (Nat.le_of_eq (half_four D'.f₃.four D'.f₃.even).symm) few3'
      have hcan : Can G (onSet K3' ⊞ D'.P₃) (single d3 2) := (Can.deliver.2 hdel3).more fun v => by
        have ev := D'.f₃.even v; simp only [addBoard]; omega
      rcases hd3 with rfl | rfl | rfl
      · exact nw3' (hcan.trans (Can.move D'.f₁.door.1))
      · exact nw3' (hcan.trans (Can.move D'.f₂.door.1))
      · exact nw3' (hcan.trans (Can.move D'.f₃.door.1))
    obtain ⟨u3z, hu3z, u3z_z⟩ := h3z
    have nw13' : ¬ K3' D'.w₁ := fun h => by have := h.last; have := D'.f₁.door.2; unfold O at this; omega
    have nz4' : ¬ K4' D'.z := fun h => by have := h.last; have := D'.cz; unfold O at this; omega
    have s3w1 : Can G (onSet K3' ⊞ D'.P₃) (single D'.w₁ 1) :=
      LeafFiveProof.FFFH.comp_send_rim D'.P₃ px3' (Join.in_comp (x3K3'.symm.trans hu3w1) x3K3') u3w1_w1 nw13'
    have s4z : Can G (onSet K4' ⊞ single D'.x₄ 2) (single D'.z 1) :=
      (go (Join.in_comp (x4K4'.symm.trans hu4z) x4K4') u4z_z nz4').more fun v => by
        by_cases e : v = D'.x₄ <;> simp [addBoard, single, K4', e] <;> omega
    -- Split `K' := K \ {h₁}` at `b₁`!
    obtain ⟨a₁, b₁, hab1⟩ := two_units (G := G) (U := fun v => D'.P₁ v / 2) (half_four D'.f₁.four D'.f₁.even)
    have ha1 : 1 ≤ D'.P₁ a₁ := by have := hab1 a₁; simp [single] at this; omega
    have hb1 : 1 ≤ D'.P₁ b₁ := by have := hab1 b₁; simp [single] at this; omega
    have a1h1 : G.adj a₁ D'.h₁ := D'.f₁.near a₁ ha1
    have b1h1 : G.adj b₁ D'.h₁ := D'.f₁.near b₁ hb1
    have hleP1 : ∀ v, single a₁ 2 v + single b₁ 2 v ≤ D'.P₁ v := fun v => by
      have hv := hab1 v; have ev := D'.f₁.even v
      by_cases va : v = a₁
      · by_cases vb : v = b₁
        · simp only [single, if_pos va, if_pos vb] at hv ⊢; omega
        · simp only [single, if_pos va, if_neg vb] at hv ⊢; omega
      · by_cases vb : v = b₁
        · simp only [single, if_neg va, if_pos vb] at hv ⊢; omega
        · simp only [single, if_neg va, if_neg vb] at hv ⊢; omega
    let K' : V → Prop := fun v => D'.K v ∧ v ≠ D'.h₁
    let M₁ : V → Prop := Join G K' b₁
    have b1K' : K' b₁ := ⟨D'.sP₁_K b₁ hb1, fun e => G.irrefl _ (e ▸ b1h1)⟩
    have b1M1 : M₁ b₁ := .refl b1K'
    have w1_k3a1 : Can G (onSet K3' ⊞ D'.P₃ ⊞ (single a₁ 2 ⊞ single D'.h₁ 1)) (single r 1) :=
      LeafFiveProof.can_join_door D'.f₁.door.1 s3w1 (LeafFiveProof.can_half_door a1h1 D'.f₁.hw)
    by_cases h2M1 : M₁ D'.h₂
    · have w2 : Can G (onSet M₁ ⊞ single b₁ 2 ⊞ D'.P₂) (single r 1) :=
        (LeafFiveProof.full_win_with_extra D'.f₂ (Join.in_comp h2M1 b1M1)).more fun v => by
          by_cases e : v = b₁
          · subst v; have hb : Join G K' b₁ b₁ := b1M1; simp only [addBoard, onSet, single, if_pos hb, if_pos b1M1, if_true]; omega
          · simp only [addBoard, onSet, single, if_neg e]; change onSet M₁ v + D'.P₂ v + 0 ≤ onSet M₁ v + 0 + D'.P₂ v; omega
      refine D'.deliver_of_can w1_k3a1 w2 fun v => ?_
      have hc := D'.cover v; have h3 := hc3' v; unfold FFFHs.O at h3; have hp := hleP1 v
      have hon : single D'.h₁ 1 v + onSet M₁ v ≤ onSet D'.K v := by
        by_cases e : v = D'.h₁
        · subst v; have nm : ¬ M₁ D'.h₁ := fun m => m.last.2 rfl
          simp [onSet, single, nm, D'.K_h₁]
        · by_cases m : M₁ v
          · simp [onSet, single, e, m, m.last.1]
          · simp [onSet, single, e, m]
      simp only [addBoard]; omega
    let M₂ : V → Prop := Join G K' D'.h₂
    have h2K' : K' D'.h₂ := ⟨D'.K_h₂, D'.dh₁₂.symm⟩
    have disj12' : ∀ v, M₁ v → ¬ M₂ v := fun v a b => h2M1 (a.trans b.symm)
    obtain ⟨z₂, h1z2, jz2⟩ := (D'.K_conn D'.h₁ D'.h₂ D'.K_h₁ D'.K_h₂).leave_last D'.dh₁₂
    have z2M2 : M₂ z₂ := (jz2.mono fun _ h => h).symm
    have w2_a1M2 : Can G (single a₁ 2 ⊞ single D'.h₁ 1 ⊞ (onSet M₂ ⊞ D'.P₂)) (single r 1) :=
      (((((Can.move a1h1).left (single D'.h₁ 1)).less (U := single D'.h₁ 2) fun v => by
          by_cases e : v = D'.h₁ <;> simp [addBoard, single, e]).trans (Can.move h1z2)).left (onSet M₂ ⊞ D'.P₂)
        |>.more fun v => by simp only [addBoard]; omega).trans
        ((LeafFiveProof.full_win_with_extra D'.f₂ (Join.in_comp z2M2.symm z2M2)).more fun v => by
          simp only [addBoard, M₂]; omega)
    have hon_12 : ∀ v, single D'.h₁ 1 v + onSet M₁ v + onSet M₂ v ≤ onSet D'.K v := fun v => by
      by_cases e : v = D'.h₁
      · subst v; have n1 : ¬ M₁ D'.h₁ := fun m => m.last.2 rfl
        have n2 : ¬ M₂ D'.h₁ := fun m => m.last.2 rfl
        simp [onSet, single, n1, n2, D'.K_h₁]
      · by_cases a : M₁ v
        · simp [onSet, single, e, a, disj12' v a, a.last.1]
        · by_cases b : M₂ v
          · simp [onSet, single, e, a, b, b.last.1]
          · simp [onSet, single, e, a, b]
    have h1_nr' : D'.h₁ ≠ r := fun e => by have := D'.f₁.hub; rw [e, D'.root] at this; omega
    have nrM1 : ¬ M₁ r := fun m => by have := m.last.1.last; simp [O, D'.root] at this
    obtain ⟨u₁, t, hu₁, nt, u₁t, th1, _⟩ := cutless_of_two D'.conn M₁ D'.h₁ h1_nr' ⟨b₁, b1M1⟩ nrM1 (fun _ _ => id)
    have ct0 : C t = 0 := (D'.not_O_iff_zero t).1 fun ot => nt (hu₁.tail u₁t ⟨hu₁.last.1.tail u₁t ot, th1⟩)
    have sendM1 : Can G (onSet M₁ ⊞ single b₁ 2) (single t 1) :=
      (go (Join.in_comp hu₁ b1M1) u₁t nt).more fun v => by
        by_cases e : v = b₁
        · subst v; have hb : Join G K' b₁ b₁ := b1M1; simp only [addBoard, onSet, single, if_pos hb, if_pos b1M1, if_true]; omega
        · simp only [addBoard, onSet, single, if_neg e]; change onSet M₁ v + 0 ≤ onSet M₁ v + 0; omega
    rcases D'.only_zero t ct0 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact D'.deliver_of_can w1_k3a1 sendM1 fun v => by
        have hc := D'.cover v; have h3 := hc3' v; unfold FFFHs.O at h3; have hp := hleP1 v; have ho := hon_12 v
        simp only [addBoard]; omega
    · exact D'.deliver_of_can (LeafFiveProof.can_join_door D'.f₁.door.1 sendM1 s3w1) w2_a1M2 fun v => by
        have hc := D'.cover v; have h3 := hc3' v; unfold FFFHs.O at h3; have hp := hleP1 v; have ho := hon_12 v
        simp only [addBoard]; omega
    · obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair D'.f₂
      have c2 : Can G (onSet M₂ ⊞ D'.P₂) (single D'.w₂ 1) :=
        (LeafFiveProof.can_half_door x₂h₂ D'.f₂.hw).more fun v => by
          have xh : x₂ ≠ D'.h₂ := fun e => G.irrefl _ (e ▸ x₂h₂)
          by_cases e1 : v = x₂
          · subst v; simp [addBoard, single, xh]; omega
          · by_cases e2 : v = D'.h₂
            · subst v; simp [addBoard, onSet, single, M₂, Join.refl h2K', xh.symm]
            · simp [addBoard, single, e1, e2]
      have w2 := LeafFiveProof.can_join_door D'.f₂.door.1 sendM1 c2
      exact D'.deliver_of_can w1_k3a1 w2 fun v => by
        have hc := D'.cover v; have h3 := hc3' v; unfold FFFHs.O at h3; have hp := hleP1 v; have ho := hon_12 v
        simp only [addBoard]; omega
    · have c3 : Can G (onSet K3' ⊞ D'.P₃) (single D'.w₃ 1) :=
        (LeafFiveProof.can_half_door x3'h3 D'.f₃.hw).more fun v => by
          have xh : x3' ≠ D'.h₃ := fun e => G.irrefl _ (e ▸ x3'h3)
          by_cases e1 : v = x3'
          · subst v; simp [addBoard, single, xh]; omega
          · by_cases e2 : v = D'.h₃
            · subst v; simp [addBoard, onSet, single, K3', Join.refl D'.O_h₃, xh.symm]
            · simp [addBoard, single, e1, e2]
      have w1 := LeafFiveProof.can_join_door D'.f₃.door.1 sendM1 c3
      exact D'.deliver_of_can w1 w2_a1M2 fun v => by
        have hc := D'.cover v; have h3 := hc3' v; unfold FFFHs.O at h3; have hp := hleP1 v; have ho := hon_12 v
        simp only [addBoard]; omega
    · have c4 : Can G (onSet K4' ⊞ single D'.x₄ 2) (single D'.w₄ 1) :=
        (LeafFiveProof.can_half_door D'.x₄h₄ D'.h₄w₄).more fun v => by
          have xh : D'.x₄ ≠ D'.h₄ := fun e => G.irrefl _ (e ▸ D'.x₄h₄)
          by_cases e1 : v = D'.x₄
          · subst v; simp [addBoard, single, xh]
          · by_cases e2 : v = D'.h₄
            · subst v; simp [addBoard, onSet, single, K4', Join.refl D'.O_h₄, xh.symm]
            · simp [addBoard, single, e1, e2]
      have w2 := LeafFiveProof.can_join_door D'.door₄.1 sendM1 c4
      exact D'.deliver_of_can w1_k3a1 w2 fun v => by
        have hc := D'.cover v; have h3 := hc3' v; unfold FFFHs.O at h3; have hp := hleP1 v; have ho := hon_12 v
        simp only [addBoard]; omega
    · -- `M₁ ~ z` (`u₁ ~ z`): `M₁ → z (1)` + `K4' → z (1)` = `single z 2 → u3z ∈ K3'` (first delivery) + `w2_a1M2` (second delivery)!
      have z_two : Can G (onSet M₁ ⊞ single b₁ 2 ⊞ (onSet K4' ⊞ single D'.x₄ 2)) (single D'.z 2) :=
        (sendM1.add s4z).less fun v => by by_cases e : v = D'.z <;> simp [addBoard, single, e]
      have w1_z3 : Can G (onSet M₁ ⊞ single b₁ 2 ⊞ (onSet K4' ⊞ single D'.x₄ 2) ⊞ (onSet K3' ⊞ D'.P₃)) (single r 1) :=
        (((z_two.trans (Can.move (G.symm u3z_z))).left (onSet K3' ⊞ D'.P₃)).more fun v => by
          simp only [addBoard]; omega).trans
          ((LeafFiveProof.full_win_with_extra D'.f₃ (Join.in_comp hu3z.symm hu3z)).more fun v => by
            simp only [addBoard, K3']; omega)
      exact D'.deliver_of_can w1_z3 w2_a1M2 fun v => by
        have hc := D'.cover v; have h3 := hc3' v; unfold FFFHs.O at h3; have hp := hleP1 v; have ho := hon_12 v
        simp only [addBoard]; omega
  by_cases h3w1 : ∃ u, K₃ u ∧ G.adj u D.w₁
  · exact close_2a_k3_w1 D nh₃ nh₄ j34 w3_alone no3_r h3w4 h4z h3w1
  by_cases h3w2 : ∃ u, K₃ u ∧ G.adj u D.w₂
  · have hKeq : ∀ v, D.swap12.K v ↔ D.K v := fun v => ⟨fun j => D.j12.trans j, fun j => D.j12.symm.trans j⟩
    exact close_2a_k3_w1 D.swap12 (fun h => nh₃ ((hKeq D.h₃).1 h)) (fun h => nh₄ ((hKeq D.h₄).1 h))
      j34 w3_alone no3_r h3w4 h4z h3w2
  -- **Subcase 2b:** `N(K₃) ⊆ {w₃, z}` AND `N(K₄) ⊆ {w₄, z}`!
  have exK3 : ∀ u v, K₃ u → G.adj u v → K₃ v ∨ v = D.w₃ ∨ v = D.z := fun u v hu uv => by
    by_cases ov : D.O v
    · exact .inl (hu.tail uv ov)
    · have cz : C v = 0 := (D.not_O_iff_zero v).1 ov
      rcases D.only_zero v cz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd ⟨u, hu, uv⟩ no3_r
      · exact absurd ⟨u, hu, uv⟩ h3w1
      · exact absurd ⟨u, hu, uv⟩ h3w2
      · exact .inr (.inl rfl)
      · exact absurd ⟨u, hu, uv⟩ h3w4
      · exact .inr (.inr rfl)
  have exK4 : ∀ u v, K₄ u → G.adj u v → K₄ v ∨ v = D.w₄ ∨ v = D.z := fun u v hu uv => by
    by_cases ov : D.O v
    · exact .inl (hu.tail uv ov)
    · have cz : C v = 0 := (D.not_O_iff_zero v).1 ov
      rcases D.only_zero v cz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd ⟨u, hu, uv⟩ no4_r
      · exact absurd ⟨u, hu, uv⟩ h4w1
      · exact absurd ⟨u, hu, uv⟩ h4w2
      · exact absurd ⟨u, hu, uv⟩ h4w3
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
  -- `K₃` forks `(w₃, z)` (`fork_full_door_z`), and `K₄ → z (1)` (`h4z`)!
  obtain ⟨a₃, b₃, hleP3, a3h3, b3h3, hb3z⟩ := D.fork_full_door_z D.f₃ rfl exK3 w3_alone
  have hK4_z1 : Can G (onSet K₄ ⊞ single D.x₄ 2) (single D.z 1) :=
    send4 (fun h => by have := h.last; have := D.cz; unfold O at this; omega) h4z
  -- Helper: given disjoint `K₁, K₂ ⊆ K` (`P₁ ⊆ K₁, P₂ ⊆ K₂`) where `K₁ ~ w₃` and `K₂ ~ z`, win 2 using `K₃` fork + `K₄ → z`!
  have close_fork_w3_z : ∀ (Kₐ K_b : V → Prop) (Pₐ P_b : Board V) (hₐ wₐ h_b w_b : V)
      (fa : FullAt G r C Pₐ hₐ wₐ) (fb : FullAt G r C P_b h_b w_b)
      (subA : ∀ v, Kₐ v → D.K v) (subB : ∀ v, K_b v → D.K v) (disjAB : ∀ v, Kₐ v → ¬ K_b v)
      (suppA : ∀ v, 1 ≤ Pₐ v → Kₐ v) (connA : ∀ v, Kₐ v → Join G Kₐ v hₐ) (connB : ∀ v, K_b v → Join G K_b v h_b)
      (hPA : ∀ v, Pₐ v + P_b v ≤ D.P₁ v + D.P₂ v),
      (∃ u, Kₐ u ∧ G.adj u D.w₃) → (∃ u, K_b u ∧ G.adj u D.z) → Delivers G C r 2 := by
    intro Kₐ K_b Pₐ P_b hₐ wₐ h_b w_b fa fb subA subB disjAB suppA connA connB hPA ⟨ua, hua, uaw3⟩ ⟨ub, hub, ubz⟩
    obtain ⟨xa, pxa, _⟩ := LeafFiveProof.full_some_pair fa
    have nw3a : ¬ Kₐ D.w₃ := fun h => by have := (subA D.w₃ h).last; have := D.f₃.door.2; unfold O at this; omega
    have sa_w3 := LeafFiveProof.FFFH.comp_send_rim Pₐ pxa ((connA xa (suppA xa (by omega))).trans (connA ua hua).symm) uaw3 nw3a
    have w1 := LeafFiveProof.can_join_door D.f₃.door.1 sa_w3 (LeafFiveProof.can_half_door a3h3 D.f₃.hw)
    have z2 : Can G (onSet (fun v => K₃ v ∧ v ≠ D.h₃) ⊞ single b₃ 2 ⊞ (onSet K₄ ⊞ single D.x₄ 2)) (single D.z 2) :=
      (hb3z.add hK4_z1).less fun v => by by_cases e : v = D.z <;> simp [addBoard, single, e]
    have w2 : Can G (onSet (fun v => K₃ v ∧ v ≠ D.h₃) ⊞ single b₃ 2 ⊞ (onSet K₄ ⊞ single D.x₄ 2) ⊞ (onSet K_b ⊞ P_b)) (single r 1) :=
      (((z2.trans (Can.move (G.symm ubz))).left (onSet K_b ⊞ P_b)).more fun v => by simp only [addBoard]; omega).trans
        ((LeafFiveProof.full_win_with_extra fb (connB ub hub)).more fun v => by simp only [addBoard]; omega)
    refine D.deliver_of_can w1 w2 fun v => ?_
    have hc := D.cover v; have h3 := hcov3 v; unfold FFFHs.O at h3; have hp3 := hleP3 v; have hpa := hPA v
    have honK : onSet Kₐ v + onSet K_b v ≤ onSet D.K v := by
      by_cases a : Kₐ v
      · simp [onSet, a, disjAB v a, subA v a]
      · by_cases b : K_b v
        · simp [onSet, a, b, subB v b]
        · simp [onSet, a, b]
    have hon3 : single D.h₃ 1 v + onSet (fun v => K₃ v ∧ v ≠ D.h₃) v ≤ onSet K₃ v := by
      by_cases e : v = D.h₃
      · subst v; simp [onSet, single, K₃, Join.refl D.O_h₃]
      · by_cases k : K₃ v <;> simp [onSet, single, e, k]
    simp only [addBoard]; omega
  -- Apply `L2` (`split_cut_vertex_reach`) at cut vertex `z`!
  let S_in : V → Prop := fun v => K₃ v ∨ K₄ v
  let S_out : V → Prop := fun v => v ≠ r ∧ ¬ S_in v ∧ v ≠ D.z ∧ ¬ D.AllD4 v
  let A_in : Board V := onSet S_in ⊞ D.P₃ ⊞ single D.x₄ 2
  have nrSin : ¬ S_in r := fun h => h.elim nr3 nr4
  have nzSin : ¬ S_in D.z := fun h => by
    have ov : D.O D.z := h.elim (fun j => j.last) (fun j => j.last)
    have := D.cz; unfold O at ov; omega
  have dz4 : ¬ D.AllD4 D.z := fun h => h.elim D.dz₁ (fun h => h.elim D.dz₂ (fun h => h.elim D.dz₃ D.dz₄))
  have disjSin : ∀ v, S_in v → ¬ D.AllD4 v := fun v hv hd => by
    have ov : D.O v := hv.elim (fun j => j.last) (fun j => j.last)
    have := D.allD4_zero hd; unfold O at ov; omega
  have hexSin : ∀ u v, S_in u → G.adj u v → S_in v ∨ v = D.z ∨ D.AllD4 v := fun u v hu uv => by
    rcases hu with h3 | h4
    · rcases exK3 u v h3 uv with h | rfl | rfl
      · exact .inl (.inl h)
      · exact .inr (.inr (.inr (.inr (.inl rfl))))
      · exact .inr (.inl rfl)
    · rcases exK4 u v h4 uv with h | rfl | rfl
      · exact .inl (.inr h)
      · exact .inr (.inr (.inr (.inr (.inr rfl))))
      · exact .inr (.inl rfl)
  have hsuppA : ∀ v, 1 ≤ A_in v → S_in v ∨ v = D.z ∨ D.AllD4 v := fun v hv => by
    by_cases sv : S_in v; · exact .inl sv
    exfalso
    have np3 : D.P₃ v = 0 := by
      apply Classical.byContradiction; intro h
      exact sv (.inl ((Join.refl D.O_h₃).tail (G.symm (D.f₃.near v (by omega)))
        (by have := D.f₃.le v; have := D.ff.1 v; simp [O]; omega)))
    have nx4 : v ≠ D.x₄ := fun e => sv (.inr (e ▸ x4K4))
    simp [A_in, addBoard, onSet, single, sv, np3, nx4] at hv
  have hsol : Solves G (A_in ⊞ onSet S_out) r := by
    let U : Board V := (fun v => D.P₃ v / 2) ⊞ single D.x₄ 1
    have hbar := upN_barrier D.up U D.AllE5 D.allE5_nr (by
      have mU : mass G U = 3 := by
        simp only [U, mass_add, mass_single]
        show total G.verts (fun v => D.P₃ v / 2) + 1 = 3
        rw [half_four D.f₃.four D.f₃.even]
      have := D.sites_allE5; omega)
    refine delivers_mono (G := G) (fun v => ?_) hbar
    have h2U : 2 * U v = D.P₃ v + single D.x₄ 2 v := by
      have ev := D.f₃.even v; simp only [U, addBoard, Nat.mul_add, two_mul_single_7b]; omega
    rw [h2U]
    by_cases sv : S_in v
    · have ne5 : ¬ (v = r ∨ D.AllE5 v) := fun h => h.elim (fun e => nrSin (e ▸ sv))
        (fun e => e.elim (fun e => disjSin v sv (.inl e)) (fun e => e.elim (fun e => disjSin v sv (.inr (.inl e)))
          (fun e => e.elim (fun e => disjSin v sv (.inr (.inr (.inl e))))
            (fun e => e.elim (fun e => disjSin v sv (.inr (.inr (.inr e)))) (fun e => nzSin (e ▸ sv))))))
      simp only [A_in, addBoard, onSet, if_neg ne5, if_pos sv]; omega
    · by_cases re5 : v = r ∨ D.AllE5 v
      · simp only [A_in, addBoard, if_pos re5]; omega
      · have so : S_out v := ⟨fun e => re5 (.inl e), sv, fun e => re5 (.inr (.inr (.inr (.inr (.inr e))))),
          fun d => re5 (.inr (d.elim .inl (fun d => d.elim (fun e => .inr (.inl e))
            (fun d => d.elim (fun e => .inr (.inr (.inl e))) (fun e => .inr (.inr (.inr (.inl e))))))))⟩
        simp only [A_in, addBoard, onSet, if_neg re5, if_pos so]; omega
  have hcov_AK : ∀ v, A_in v + onSet D.K v + D.P₁ v + D.P₂ v ≤ C v := fun v => by
    have hc := D.cover v; have h3 := hcov3 v; unfold FFFHs.O at h3
    have hon : onSet S_in v ≤ onSet K₃ v + onSet K₄ v := by
      by_cases a : K₃ v
      · simp [S_in, onSet, a]
      · by_cases b : K₄ v <;> simp [S_in, onSet, a, b]
    simp only [A_in, addBoard]; omega
  -- Helper for `K`-target in Outcomes (3) and (4): `A_in → single z 2 ⊞ T_ext`, `z ~ u_z ∈ K`, `u_t ∈ K, u_t ~ t`!
  have close_z_into_K : ∀ {t : V} {T_ext : Board V},
      (t = r ∨ t = D.w₃ ∨ t = D.w₄) →
      Can G A_in (single D.z 2 ⊞ T_ext) →
      Can G (single t 1 ⊞ T_ext) (single r 1) →
      (t = r → Can G (single t 2 ⊞ T_ext) (single r 2)) →
      ∀ {u_z u_t : V}, D.K u_z → G.adj D.z u_z → D.K u_t → G.adj u_t t → Delivers G C r 2 := by
    intro t T_ext ht_kind hAz2 ht_one ht_two u_z u_t huzK z_uz hutK u_t_t
    have ntK : ¬ D.K t := fun k => by
      have ov := k.last
      rcases ht_kind with rfl | rfl | rfl
      · simp [O, D.root] at ov
      · have := D.f₃.door.2; unfold O at ov; omega
      · have := D.door₄.2; unfold O at ov; omega
    have nh1t : ¬ G.adj D.h₁ t := by
      rcases ht_kind with rfl | rfl | rfl
      · exact D.h₁_nr
      · exact D.h₁_nw D.w₃ (.inr (.inl rfl))
      · exact D.h₁_nw D.w₄ (.inr (.inr rfl))
    have nh2t : ¬ G.adj D.h₂ t := by
      rcases ht_kind with rfl | rfl | rfl
      · exact D.h₂_nr
      · exact D.h₂_nw D.w₃ (.inr (.inl rfl))
      · exact D.h₂_nw D.w₄ (.inr (.inr rfl))
    have hAu : Can G A_in (single u_z 1 ⊞ T_ext) :=
      hAz2.trans ((Can.move z_uz).left T_ext)
    -- Sub-helper when `u_z = h₁` (and symmetrically `h₂` via `D.swap12`):
    have close_uz_h1 : ∀ (D' : FFFHs G r C),
        D'.K u_t → G.adj D.z D'.h₁ → ¬ G.adj D'.h₁ t →
        (∀ v, A_in v + onSet D'.K v + D'.P₁ v + D'.P₂ v ≤ C v) → Delivers G C r 2 := by
      intro D' hut' zh1 nh1t' hcov'
      have h1_4_ext : Can G (A_in ⊞ D'.P₁ ⊞ single D'.h₁ 1) (single D'.h₁ 4 ⊞ T_ext) :=
        (((hAz2.trans ((Can.move zh1).left T_ext)).add
          ((Can.deliver.2 D'.f₁.two).add (Can.refl (G := G) (single D'.h₁ 1)))).more fun v => by
            simp only [addBoard]; omega).less fun v => by
              by_cases e : v = D'.h₁ <;> simp [addBoard, single, e] <;> omega
      let Kr : V → Prop := fun v => D'.K v ∧ v ≠ D'.h₁
      have h2Kr : Kr D'.h₂ := ⟨D'.K_h₂, D'.dh₁₂.symm⟩
      have utKr : Kr u_t := ⟨hut', fun e => nh1t' (e ▸ u_t_t)⟩
      have ntKr : ¬ Kr t := fun h => by
        have ov := h.1.last
        rcases ht_kind with rfl | rfl | rfl
        · simp [O, D'.root] at ov
        · have := D.f₃.door.2; unfold O at ov; omega
        · have := D.door₄.2; unfold O at ov; omega
      have sP2Kr : ∀ v, 1 ≤ D'.P₂ v → Kr v := fun v hv =>
        ⟨D'.sP₂_K v hv, fun e => by have := D'.f₂.le D'.h₁; have := D'.f₂.even D'.h₁; have := D'.f₁.hub; rw [e] at hv; omega⟩
      have hon1 : ∀ v, single D'.h₁ 1 v + onSet Kr v ≤ onSet D'.K v := fun v => by
        by_cases e : v = D'.h₁
        · subst v; simp [onSet, single, Kr, D'.K_h₁]
        · by_cases kv : D'.K v <;> simp [onSet, single, Kr, e, kv]
      by_cases hj2t : Join G Kr D'.h₂ u_t
      · obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair D'.f₂
        have c_t : Can G (onSet Kr ⊞ D'.P₂) (single t 1) :=
          LeafFiveProof.FFFH.comp_send_rim D'.P₂ px₂ (((Join.refl (sP2Kr x₂ (by omega))).tail x₂h₂ h2Kr).trans hj2t) u_t_t ntKr
        have wall : Can G ((A_in ⊞ D'.P₁ ⊞ single D'.h₁ 1) ⊞ (onSet Kr ⊞ D'.P₂)) (single r 2) :=
          ((h1_4_ext.add c_t).trans (((Can.deliver.2 (hub_four_delivers D'.f₁.hw D'.f₁.door.1)).add ht_one).more fun v => by
            simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
        exact Can.deliver.1 (wall.more fun v => by have := hcov' v; have := hon1 v; simp only [addBoard]; omega)
      · let C₂ : V → Prop := Join G Kr D'.h₂
        let C_t : V → Prop := Join G Kr u_t
        have disj2t : ∀ v, C₂ v → ¬ C_t v := fun v a b => hj2t (a.trans b.symm)
        obtain ⟨z₂, h1z2, jz2⟩ := (D'.K_conn D'.h₁ D'.h₂ D'.K_h₁ D'.K_h₂).leave_last D'.dh₁₂
        obtain ⟨z_t, h1zt, jzt⟩ := (D'.K_conn D'.h₁ u_t D'.K_h₁ hut').leave_last utKr.2.symm
        have z2C2 : C₂ z₂ := (jz2.mono fun _ h => h).symm
        have ztCt : C_t z_t := (jzt.mono fun _ h => h).symm
        have w1_c2 : Can G (onSet C₂ ⊞ D'.P₂ ⊞ single D'.h₁ 2) (single r 1) :=
          (((Can.move h1z2).left (onSet C₂ ⊞ D'.P₂)).more fun v => by simp only [addBoard]; omega).trans
            ((LeafFiveProof.full_win_with_extra D'.f₂ (Join.in_comp z2C2.symm z2C2)).more fun v => by
              simp only [addBoard, C₂]; omega)
        have w2_ct : Can G (onSet C_t ⊞ single D'.h₁ 2 ⊞ T_ext) (single r 1) :=
          (((((Can.move h1zt).left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
            ((go (Join.in_comp ztCt.symm ztCt) u_t_t (fun h => ntKr h.last)).more fun v => by
              simp only [addBoard, C_t]; omega)).left T_ext).trans ht_one
        have hsplit4 : Can G (single D'.h₁ 4 ⊞ T_ext) (single D'.h₁ 2 ⊞ (single D'.h₁ 2 ⊞ T_ext)) :=
          Can.of_le fun v => by by_cases e : v = D'.h₁ <;> simp [addBoard, single, e] <;> omega
        have wall : Can G ((A_in ⊞ D'.P₁ ⊞ single D'.h₁ 1) ⊞ (onSet C₂ ⊞ D'.P₂) ⊞ onSet C_t) (single r 2) :=
          (((h1_4_ext.trans hsplit4).left ((onSet C₂ ⊞ D'.P₂) ⊞ onSet C_t)).more fun v => by
            simp only [addBoard]; omega).trans
            (((w1_c2.add w2_ct).more fun v => by simp only [addBoard]; omega).less fun v => by
              by_cases e : v = r <;> simp [addBoard, single, e])
        refine Can.deliver.1 (wall.more fun v => ?_)
        have hon : onSet C₂ v + onSet C_t v ≤ onSet Kr v := by
          by_cases a : C₂ v
          · simp [onSet, a, disj2t v a, a.last]
          · by_cases b : C_t v
            · simp [onSet, a, b, b.last]
            · simp [onSet, a, b]
        have := hcov' v; have := hon1 v; simp only [addBoard]; omega
    by_cases uh1 : u_z = D.h₁
    · subst uh1; exact close_uz_h1 D hutK z_uz nh1t hcov_AK
    by_cases uh2 : u_z = D.h₂
    · subst uh2
      have hKeq : ∀ v, D.swap12.K v ↔ D.K v := fun v => ⟨fun j => D.j12.trans j, fun j => D.j12.symm.trans j⟩
      exact close_uz_h1 D.swap12 ((hKeq u_t).2 hutK) z_uz nh2t fun v => by
        have := hcov_AK v
        have hon : onSet D.swap12.K v = onSet D.K v := by by_cases kv : D.K v <;> simp [onSet, hKeq v, kv]
        change A_in v + onSet D.swap12.K v + D.P₂ v + D.P₁ v ≤ C v; rw [hon]; omega
    -- Now `u_z ≠ h₁` and `u_z ≠ h₂`! Check `Join G (K \ {u_z}) h₁ h₂`!
    let K_nu : V → Prop := fun v => D.K v ∧ v ≠ u_z
    by_cases hj12_nu : Join G K_nu D.h₁ D.h₂
    · -- **APPLY `L4` (`menger_hub_exit_four`) ON `K` WITH `u = u_z, t = t`!**
      let cap_t : Nat := if t = r then 2 else 1
      have hcap : cap_t = 1 ∨ cap_t = 2 := by dsimp only [cap_t]; split <;> simp
      have hfeed : ∀ {T_out : Board V}, Can G (onSet D.K ⊞ D.P₁ ⊞ D.P₂ ⊞ single u_z 1) T_out →
          Can G (A_in ⊞ onSet D.K ⊞ D.P₁ ⊞ D.P₂) (T_out ⊞ T_ext) := fun hcan =>
        ((hAu.left (onSet D.K ⊞ D.P₁ ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
          ((hcan.left T_ext).more fun v => by simp only [addBoard]; omega)
      rcases menger_hub_exit_four D.K_conn D.f₁ D.f₂ D.dh₁₂ D.K_h₁ D.K_h₂ D.sP₁_K D.sP₂_K
          huzK uh1 uh2 hj12_nu ntK ⟨u_t, hutK, u_t_t⟩ nh1t nh2t cap_t hcap with
        w_rt | ⟨hc2, w_t2⟩ | ⟨M, _, y, _, hM_sub, hM_nh1, _, hM_nP1, hM_h2, hM_P2, hM_u, hM_nt,
            hKy, hMy, hyh1, hyh2, hshM, hM_nu2, _⟩
      · have wall : Can G (A_in ⊞ onSet D.K ⊞ D.P₁ ⊞ D.P₂) (single r 2) :=
          ((hfeed w_rt).trans (((Can.refl (G := G) (single r 1)).add ht_one).more fun v => by
            simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
        exact Can.deliver.1 (wall.more fun v => by have := hcov_AK v; simp only [addBoard]; omega)
      · have htr : t = r := by by_cases h : t = r <;> simp [cap_t, h] at hc2; exact h
        exact Can.deliver.1 (((hfeed w_t2).trans (ht_two htr)).more fun v => by have := hcov_AK v; simp only [addBoard]; omega)
      · -- Cut `(M, y)`: `M_u := Join G M u_z` reaches `y` (`+ E y = single y 2`), `M₂ := Join G M h₂` reaches `y`!
        let Mu : V → Prop := Join G M u_z
        let M2 : V → Prop := Join G M D.h₂
        let Kc : V → Prop := fun v => D.K v ∧ ¬ M v
        let Kcy : V → Prop := fun v => Kc v ∧ v ≠ y
        have disj_u2 : ∀ v, Mu v → ¬ M2 v := fun v a b => hM_nu2 (a.trans b.symm)
        have hKc_conn : ∀ a b, Kc a → Kc b → Join G Kc a b := fun a b ha hb =>
          comp_compl_of_shell_one D.K_conn hshM ha.1 ha.2 hb.1 hb.2
        have hMu_sh : ∀ a b, Mu a → G.adj a b → D.K b → ¬ Mu b → b = y := fun a b ha ab kb nb =>
          hshM a b ha.last ab kb fun mb => nb (ha.tail ab mb)
        have hM2_sh : ∀ a b, M2 a → G.adj a b → D.K b → ¬ M2 b → b = y := fun a b ha ab kb nb =>
          hshM a b ha.last ab kb fun mb => nb (ha.tail ab mb)
        obtain ⟨v_u, jvu, vuy⟩ := reach_unique_shell D.K_conn (fun v j => hM_sub v j.last) (.refl hM_u) hKy (fun j => hMy j.last) hMu_sh
        obtain ⟨v_2, jv2, v2y⟩ := reach_unique_shell D.K_conn (fun v j => hM_sub v j.last) (.refl hM_h2) hKy (fun j => hMy j.last) hM2_sh
        have hA_y2 : Can G (A_in ⊞ onSet Mu ⊞ single y 1) (single y 2 ⊞ T_ext) :=
          ((hAu.left (onSet Mu ⊞ single y 1)).more fun v => by simp only [addBoard]; omega).trans
            (((((go jvu vuy (fun j => hMy j.last)).left (single y 1)).less (U := single y 2) fun v => by
              by_cases e : v = y <;> simp [addBoard, single, e]).left T_ext).more fun v => by
                simp only [addBoard, Mu]; omega)
        have hon_all : ∀ v, onSet Mu v + onSet M2 v + single y 1 v + onSet Kcy v ≤ onSet D.K v := fun v => by
          by_cases a : Mu v
          · have n2 : ¬ M2 v := disj_u2 v a
            have ny : v ≠ y := fun e => hMy (e ▸ a.last)
            have nk : ¬ Kcy v := fun k => k.1.2 a.last
            simp [onSet, single, a, n2, ny, nk, hM_sub v a.last]
          · by_cases b : M2 v
            · have ny : v ≠ y := fun e => hMy (e ▸ b.last)
              have nk : ¬ Kcy v := fun k => k.1.2 b.last
              simp [onSet, single, a, b, ny, nk, hM_sub v b.last]
            · by_cases vy : v = y
              · subst v; have nk : ¬ Kcy y := fun k => k.2 rfl
                simp [onSet, single, a, b, nk, hKy]
              · by_cases k : Kcy v
                · simp [onSet, single, a, b, vy, k, k.1.1]
                · simp [onSet, single, a, b, vy, k]
        have h1Kcy : Kcy D.h₁ := ⟨⟨D.K_h₁, hM_nh1⟩, hyh1.symm⟩
        have utKc : Kc u_t := ⟨hutK, fun m => hM_nt u_t m u_t_t⟩
        -- Check `u_t = y` (`y ~ t`) first!
        by_cases uty : u_t = y
        · subst uty
          have w1_y : Can G (A_in ⊞ onSet Mu ⊞ single u_t 1) (single r 1) :=
            hA_y2.trans (((Can.move u_t_t).left T_ext).trans ht_one)
          -- Remaining disjoint `K₁ := Join G Kcy h₁` (`P₁`) and `M2` (`P₂`) → `pigeon_two_comps_5`!
          by_cases p1y : 1 ≤ D.P₁ u_t
          · have p1y2 : 2 ≤ D.P₁ u_t := by have := D.f₁.even u_t; omega
            have w2_y : Can G (D.P₁ ⊞ onSet M2 ⊞ D.P₂) (single r 1) :=
              (((Can.move (G.symm v2y)).left (onSet M2 ⊞ D.P₂)).more fun v => by
                by_cases e : v = u_t
                · subst v; simp [addBoard, single]; omega
                · simp [addBoard, single, e]).trans
                ((LeafFiveProof.full_win_with_extra D.f₂ jv2.symm).more fun v => by
                  simp only [addBoard]; omega)
            exact D.deliver_of_can w1_y w2_y fun v => by
              have hc := hcov_AK v; have ho := hon_all v; simp only [addBoard]; omega
          · let K₁ : V → Prop := Join G Kcy D.h₁
            obtain ⟨z₁, yz1, jz1⟩ := (hKc_conn u_t D.h₁ utKc ⟨D.K_h₁, hM_nh1⟩).leave_last hyh1
            have z1K1 : K₁ z₁ := (jz1.mono fun _ h => h).symm
            have sP1K1 : ∀ v, 1 ≤ D.P₁ v → K₁ v := fun v hv =>
              (Join.refl h1Kcy).tail (G.symm (D.f₁.near v hv)) ⟨⟨D.sP₁_K v hv, hM_nP1 v hv⟩, fun e => p1y (e ▸ hv)⟩
            have sP2M2 : ∀ v, 1 ≤ D.P₂ v → M2 v := fun v hv =>
              (Join.refl hM_h2).tail (G.symm (D.f₂.near v hv)) (hM_P2 v hv)
            have exK1 : ∀ a b, K₁ a → G.adj a b → K₁ b ∨ b = u_t ∨ b = r ∨ D.AllE5 b := fun a b ha ab => by
              by_cases ob : D.O b
              · have kb : D.K b := ha.last.1.1.tail ab ob
                by_cases by' : b = u_t; · exact .inr (.inl by')
                by_cases mb : M b
                · exact absurd (hshM b a mb (G.symm ab) ha.last.1.1 ha.last.1.2) ha.last.2
                · exact .inl (ha.tail ab ⟨⟨kb, mb⟩, by'⟩)
              · have cb0 : C b = 0 := (D.not_O_iff_zero b).1 ob
                rcases D.only_zero b cb0 with rfl | rfl | rfl | rfl | rfl | rfl
                · exact .inr (.inr (.inl rfl))
                · exact .inr (.inr (.inr (.inl rfl)))
                · exact .inr (.inr (.inr (.inr (.inl rfl))))
                · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
                · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
                · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
            have exM2 : ∀ a b, M2 a → G.adj a b → M2 b ∨ b = u_t ∨ b = r ∨ D.AllE5 b := fun a b ha ab => by
              by_cases ob : D.O b
              · have kb : D.K b := (hM_sub a ha.last).tail ab ob
                by_cases mb : M b; · exact .inl (ha.tail ab mb)
                · exact .inr (.inl (hshM a b ha.last ab kb mb))
              · have cb0 : C b = 0 := (D.not_O_iff_zero b).1 ob
                rcases D.only_zero b cb0 with rfl | rfl | rfl | rfl | rfl | rfl
                · exact .inr (.inr (.inl rfl))
                · exact .inr (.inr (.inr (.inl rfl)))
                · exact .inr (.inr (.inr (.inr (.inl rfl))))
                · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
                · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
                · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
            have yr' : u_t ≠ r := fun e => by have := hKy.last; rw [e] at this; simp [O, D.root] at this
            rcases D.pigeon_two_comps_5 (K₁ := K₁) (K₂ := M2) (y := u_t)
                (fun _ j => j.last.1.1) (fun _ j => hM_sub _ j.last) (fun v a b => a.last.1.2 b.last)
                (fun j => j.last.2 rfl) (fun j => hMy j.last) yr' (.refl h1Kcy) (.refl hM_h2)
                (fun _ j => Join.in_comp j.symm j) (fun _ j => Join.in_comp j.symm j)
                sP1K1 sP2M2 exK1 exM2 ⟨z₁, z1K1, yz1⟩ ⟨v_2, jv2.last, G.symm v2y⟩ with
              w2 | ⟨k1w3, m2z⟩ | ⟨m2w3, k1z⟩
            · refine D.deliver_of_can w1_y w2 fun v => ?_
              have hc := hcov_AK v; have ho := hon_all v
              have hk : onSet K₁ v ≤ onSet Kcy v := by
                by_cases a : K₁ v
                · simp [onSet, a, a.last]
                · simp [onSet, a]
              simp only [addBoard]; omega
            · exact close_fork_w3_z K₁ M2 D.P₁ D.P₂ D.h₁ D.w₁ D.h₂ D.w₂ D.f₁ D.f₂
                (fun _ j => j.last.1.1) (fun _ j => hM_sub _ j.last) (fun v a b => a.last.1.2 b.last)
                sP1K1 (fun _ j => Join.in_comp j.symm j) (fun _ j => Join.in_comp j.symm j)
                (fun _ => Nat.le_refl _) k1w3 m2z
            · exact close_fork_w3_z M2 K₁ D.P₂ D.P₁ D.h₂ D.w₂ D.h₁ D.w₁ D.f₂ D.f₁
                (fun _ j => hM_sub _ j.last) (fun _ j => j.last.1.1) (fun v a b => b.last.1.2 a.last)
                sP2M2 (fun _ j => Join.in_comp j.symm j) (fun _ j => Join.in_comp j.symm j)
                (fun _ => by omega) m2w3 k1z
        -- Now `u_t ≠ y` (`utKcy : Kcy u_t`)! Check `1 ≤ P₁ y` first!
        have utKcy : Kcy u_t := ⟨utKc, uty⟩
        by_cases p1y : 1 ≤ D.P₁ y
        · have p1y2 : 2 ≤ D.P₁ y := by have := D.f₁.even y; omega
          obtain ⟨z_t, yzt, jzt⟩ := (hKc_conn y u_t ⟨hKy, hMy⟩ utKc).leave_last (Ne.symm uty)
          let C_t : V → Prop := Join G Kcy u_t
          have ztCt : C_t z_t := (jzt.mono fun _ h => h).symm
          have step_t : Can G (single y 2 ⊞ onSet C_t) (single t 1) :=
            (((Can.move yzt).left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
              ((go (Join.in_comp ztCt.symm ztCt) u_t_t (fun h => ntK h.last.1.1)).more fun v => by
                simp only [addBoard, C_t]; omega)
          have w1_ct : Can G (A_in ⊞ onSet Mu ⊞ single y 1 ⊞ onSet C_t) (single r 1) :=
            ((hA_y2.left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
              (((step_t.left T_ext).more fun v => by simp only [addBoard]; omega).trans ht_one)
          have w2_m2 : Can G (D.P₁ ⊞ onSet M2 ⊞ D.P₂) (single r 1) :=
            (((Can.move (G.symm v2y)).left (onSet M2 ⊞ D.P₂)).more fun v => by
              by_cases e : v = y
              · subst v; simp [addBoard, single]; omega
              · simp [addBoard, single, e]).trans
              ((LeafFiveProof.full_win_with_extra D.f₂ jv2.symm).more fun v => by
                simp only [addBoard]; omega)
          refine D.deliver_of_can w1_ct w2_m2 fun v => ?_
          have hc := hcov_AK v; have ho := hon_all v
          have hk : onSet C_t v ≤ onSet Kcy v := by
            by_cases a : C_t v
            · simp [onSet, a, a.last]
            · simp [onSet, a]
          simp only [addBoard]; omega
        -- `P₁ y = 0`, so `supp P₁ ⊆ Kcy`! Split on `Join G Kcy h₁ u_t`!
        have sP1Kcy : ∀ v, 1 ≤ D.P₁ v → Kcy v := fun v hv =>
          ⟨⟨D.sP₁_K v hv, hM_nP1 v hv⟩, fun e => p1y (e ▸ hv)⟩
        by_cases hj1t : Join G Kcy D.h₁ u_t
        · obtain ⟨x₁, px₁, x₁h₁⟩ := LeafFiveProof.full_some_pair D.f₁
          have c_t : Can G (onSet Kcy ⊞ D.P₁) (single t 1) :=
            LeafFiveProof.FFFH.comp_send_rim D.P₁ px₁ (((Join.refl (sP1Kcy x₁ (by omega))).tail x₁h₁ h1Kcy).trans hj1t)
              u_t_t (fun h => ntK h.1.1)
          have step_m2 : Can G (single y 2 ⊞ onSet M2 ⊞ D.P₂) (single r 1) :=
            (((Can.move (G.symm v2y)).left (onSet M2 ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
              ((LeafFiveProof.full_win_with_extra D.f₂ jv2.symm).more fun v => by
                simp only [addBoard]; omega)
          have w1_ext : Can G (A_in ⊞ onSet Mu ⊞ single y 1 ⊞ (onSet M2 ⊞ D.P₂)) (single r 1 ⊞ T_ext) :=
            ((hA_y2.left (onSet M2 ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
              ((step_m2.left T_ext).more fun v => by simp only [addBoard]; omega)
          have wall : Can G ((A_in ⊞ onSet Mu ⊞ single y 1 ⊞ (onSet M2 ⊞ D.P₂)) ⊞ (onSet Kcy ⊞ D.P₁)) (single r 2) :=
            ((w1_ext.add c_t).trans (((Can.refl (G := G) (single r 1)).add ht_one).more fun v => by
              simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
          exact Can.deliver.1 (wall.more fun v => by have := hcov_AK v; have := hon_all v; simp only [addBoard]; omega)
        · -- `y` separates `K₁ := Join G Kcy h₁` from `C_t := Join G Kcy u_t`!
          let K₁ : V → Prop := Join G Kcy D.h₁
          let C_t : V → Prop := Join G Kcy u_t
          have disj1t : ∀ v, K₁ v → ¬ C_t v := fun v a b => hj1t (a.trans b.symm)
          obtain ⟨z₁, yz1, jz1⟩ := (hKc_conn y D.h₁ ⟨hKy, hMy⟩ ⟨D.K_h₁, hM_nh1⟩).leave_last hyh1
          obtain ⟨z_t, yzt, jzt⟩ := (hKc_conn y u_t ⟨hKy, hMy⟩ utKc).leave_last (Ne.symm uty)
          have z1K1 : K₁ z₁ := (jz1.mono fun _ h => h).symm
          have ztCt : C_t z_t := (jzt.mono fun _ h => h).symm
          have step_t : Can G (single y 2 ⊞ onSet C_t) (single t 1) :=
            (((Can.move yzt).left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
              ((go (Join.in_comp ztCt.symm ztCt) u_t_t (fun h => ntK h.last.1.1)).more fun v => by
                simp only [addBoard, C_t]; omega)
          have w1_ct : Can G (A_in ⊞ onSet Mu ⊞ single y 1 ⊞ onSet C_t) (single r 1) :=
            ((hA_y2.left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
              (((step_t.left T_ext).more fun v => by simp only [addBoard]; omega).trans ht_one)
          have sP1K1 : ∀ v, 1 ≤ D.P₁ v → K₁ v := fun v hv =>
            (Join.refl h1Kcy).tail (G.symm (D.f₁.near v hv)) (sP1Kcy v hv)
          have sP2M2 : ∀ v, 1 ≤ D.P₂ v → M2 v := fun v hv =>
            (Join.refl hM_h2).tail (G.symm (D.f₂.near v hv)) (hM_P2 v hv)
          have exK1 : ∀ a b, K₁ a → G.adj a b → K₁ b ∨ b = y ∨ b = r ∨ D.AllE5 b := fun a b ha ab => by
            by_cases ob : D.O b
            · have kb : D.K b := ha.last.1.1.tail ab ob
              by_cases by' : b = y; · exact .inr (.inl by')
              by_cases mb : M b
              · exact absurd (hshM b a mb (G.symm ab) ha.last.1.1 ha.last.1.2) ha.last.2
              · exact .inl (ha.tail ab ⟨⟨kb, mb⟩, by'⟩)
            · have cb0 : C b = 0 := (D.not_O_iff_zero b).1 ob
              rcases D.only_zero b cb0 with rfl | rfl | rfl | rfl | rfl | rfl
              · exact .inr (.inr (.inl rfl))
              · exact .inr (.inr (.inr (.inl rfl)))
              · exact .inr (.inr (.inr (.inr (.inl rfl))))
              · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
              · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
              · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
          have exM2 : ∀ a b, M2 a → G.adj a b → M2 b ∨ b = y ∨ b = r ∨ D.AllE5 b := fun a b ha ab => by
            by_cases ob : D.O b
            · have kb : D.K b := (hM_sub a ha.last).tail ab ob
              by_cases mb : M b; · exact .inl (ha.tail ab mb)
              · exact .inr (.inl (hshM a b ha.last ab kb mb))
            · have cb0 : C b = 0 := (D.not_O_iff_zero b).1 ob
              rcases D.only_zero b cb0 with rfl | rfl | rfl | rfl | rfl | rfl
              · exact .inr (.inr (.inl rfl))
              · exact .inr (.inr (.inr (.inl rfl)))
              · exact .inr (.inr (.inr (.inr (.inl rfl))))
              · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
              · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
              · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
          have yr' : y ≠ r := fun e => by have := hKy.last; rw [e] at this; simp [O, D.root] at this
          rcases D.pigeon_two_comps_5 (K₁ := K₁) (K₂ := M2) (y := y)
              (fun _ j => j.last.1.1) (fun _ j => hM_sub _ j.last) (fun v a b => a.last.1.2 b.last)
              (fun j => j.last.2 rfl) (fun j => hMy j.last) yr' (.refl h1Kcy) (.refl hM_h2)
              (fun _ j => Join.in_comp j.symm j) (fun _ j => Join.in_comp j.symm j)
              sP1K1 sP2M2 exK1 exM2 ⟨z₁, z1K1, yz1⟩ ⟨v_2, jv2.last, G.symm v2y⟩ with
            w2 | ⟨k1w3, m2z⟩ | ⟨m2w3, k1z⟩
          · refine D.deliver_of_can w1_ct w2 fun v => ?_
            have hc := hcov_AK v; have ho := hon_all v
            have hk : onSet C_t v + onSet K₁ v ≤ onSet Kcy v := by
              by_cases a : K₁ v
              · simp [onSet, a, disj1t v a, a.last]
              · by_cases b : C_t v
                · simp [onSet, a, b, b.last]
                · simp [onSet, a, b]
            simp only [addBoard]; omega
          · exact close_fork_w3_z K₁ M2 D.P₁ D.P₂ D.h₁ D.w₁ D.h₂ D.w₂ D.f₁ D.f₂
              (fun _ j => j.last.1.1) (fun _ j => hM_sub _ j.last) (fun v a b => a.last.1.2 b.last)
              sP1K1 (fun _ j => Join.in_comp j.symm j) (fun _ j => Join.in_comp j.symm j)
              (fun _ => Nat.le_refl _) k1w3 m2z
          · exact close_fork_w3_z M2 K₁ D.P₂ D.P₁ D.h₂ D.w₂ D.h₁ D.w₁ D.f₂ D.f₁
              (fun _ j => hM_sub _ j.last) (fun _ j => j.last.1.1) (fun v a b => b.last.1.2 a.last)
              sP2M2 (fun _ j => Join.in_comp j.symm j) (fun _ j => Join.in_comp j.symm j)
              (fun _ => by omega) m2w3 k1z
    · -- `¬ Join G K_nu h₁ h₂`: `u_z` separates `K₁ := Join G K_nu h₁` and `K₂ := Join G K_nu h₂`!
      let K₁ : V → Prop := Join G K_nu D.h₁
      let K₂ : V → Prop := Join G K_nu D.h₂
      have disj12 : ∀ v, K₁ v → ¬ K₂ v := fun v a b => hj12_nu (a.trans b.symm)
      have h1Knu : K_nu D.h₁ := ⟨D.K_h₁, Ne.symm uh1⟩
      have h2Knu : K_nu D.h₂ := ⟨D.K_h₂, Ne.symm uh2⟩
      obtain ⟨z₁, uzz1, jz1⟩ := (D.K_conn u_z D.h₁ huzK D.K_h₁).leave_last uh1
      obtain ⟨z₂, uzz2, jz2⟩ := (D.K_conn u_z D.h₂ huzK D.K_h₂).leave_last uh2
      have z1K1 : K₁ z₁ := (jz1.mono fun _ h => h).symm
      have z2K2 : K₂ z₂ := (jz2.mono fun _ h => h).symm
      have hA_uz2 : Can G (A_in ⊞ single u_z 1) (single u_z 2 ⊞ T_ext) :=
        ((hAu.left (single u_z 1)).more fun v => by simp only [addBoard]; omega).less fun v => by
          by_cases e : v = u_z <;> simp [addBoard, single, e] <;> omega
      -- First handle `1 ≤ P₁ u_z` (and symmetrically `1 ≤ P₂ u_z`)!
      have close_uz_in_P' : ∀ (D' : FFFHs G r C) (huz' : D'.K u_z) (uh1' : u_z ≠ D'.h₁) (uh2' : u_z ≠ D'.h₂)
          (p1u : 1 ≤ D'.P₁ u_z) (hut' : D'.K u_t)
          (hj12' : ¬ Join G (fun v => D'.K v ∧ v ≠ u_z) D'.h₁ D'.h₂)
          (hcov' : ∀ v, A_in v + onSet D'.K v + D'.P₁ v + D'.P₂ v ≤ C v), Delivers G C r 2 := by
        intro D' huz' uh1' uh2' p1u hut' hj12' hcov'
        let Knu' : V → Prop := fun v => D'.K v ∧ v ≠ u_z
        let K1' : V → Prop := Join G Knu' D'.h₁
        let K2' : V → Prop := Join G Knu' D'.h₂
        have disj' : ∀ v, K1' v → ¬ K2' v := fun v a b => hj12' (a.trans b.symm)
        have p1u2 : 2 ≤ D'.P₁ u_z := by have := D'.f₁.even u_z; omega
        obtain ⟨z2', uzz2', jz2'⟩ := (D'.K_conn u_z D'.h₂ huz' D'.K_h₂).leave_last uh2'
        have z2K2' : K2' z2' := (jz2'.mono fun _ h => h).symm
        have w2_p1K2 : Can G (D'.P₁ ⊞ onSet K2' ⊞ D'.P₂) (single r 1) :=
          (((Can.move uzz2').left (onSet K2' ⊞ D'.P₂)).more fun v => by
            by_cases e : v = u_z
            · subst v; simp [addBoard, single]; omega
            · simp [addBoard, single, e]).trans
            ((LeafFiveProof.full_win_with_extra D'.f₂ (Join.in_comp z2K2'.symm z2K2')).more fun v => by
              simp only [addBoard, K2']; omega)
        have hon_u : ∀ v, single u_z 1 v + onSet Knu' v ≤ onSet D'.K v := fun v => by
          by_cases e : v = u_z
          · subst v; simp [onSet, single, Knu', huz']
          · by_cases kv : D'.K v <;> simp [onSet, single, Knu', e, kv]
        by_cases utu : u_t = u_z
        · subst utu
          have w1 := hA_uz2.trans (((Can.move u_t_t).left T_ext).trans ht_one)
          refine D'.deliver_of_can w1 w2_p1K2 fun v => ?_
          have hc := hcov' v; have ho := hon_u v
          have hk : onSet K2' v ≤ onSet Knu' v := by
            by_cases a : K2' v
            · simp [onSet, a, a.last]
            · simp [onSet, a]
          simp only [addBoard]; omega
        · have utKnu : Knu' u_t := ⟨hut', utu⟩
          have ntKnu : ¬ Knu' t := fun h => by
            have ov := h.1.last
            rcases ht_kind with rfl | rfl | rfl
            · simp [O, D'.root] at ov
            · have := D.f₃.door.2; unfold O at ov; omega
            · have := D.door₄.2; unfold O at ov; omega
          by_cases ut2 : K2' u_t
          · -- `u_t ∈ K2'`: `A_in + single u_z 1 + P₁ + single h₁ 1` puts `4` on `h₁` (first delivery + `T_ext`),
            -- and `K2' ⊞ P₂` sends `1` to `t` (note `P₂ → single h₂ 2` works even if `1 ≤ P₂ u_z`!)!
            have uh1_adj : G.adj u_z D'.h₁ := D'.f₁.near u_z p1u
            have h1_4_ext : Can G (A_in ⊞ single u_z 1 ⊞ D'.P₁ ⊞ single D'.h₁ 1) (single D'.h₁ 4 ⊞ T_ext) :=
              ((hA_uz2.add ((Can.deliver.2 D'.f₁.two).add (Can.refl (G := G) (single D'.h₁ 1)))).more fun v => by
                simp only [addBoard]; omega).trans
                (((((Can.move uh1_adj).add (Can.refl (G := G) (single D'.h₁ 3))).less fun v => by
                  by_cases e : v = D'.h₁ <;> simp [addBoard, single, e]).left T_ext).more fun v => by
                    by_cases e : v = D'.h₁ <;> simp [addBoard, single, e] <;> omega)
            have c_t : Can G (onSet K2' ⊞ D'.P₂) (single t 1) :=
              (((Can.deliver.2 D'.f₂.two).left (onSet K2')).more fun v => by simp only [addBoard]; omega).trans
                ((go (Join.in_comp ut2 (.refl ⟨D'.K_h₂, Ne.symm uh2'⟩)) u_t_t (fun h => ntKnu h.last)).more fun v => by
                  by_cases e : v = D'.h₂
                  · subst v; simp only [addBoard, onSet, single, if_pos (Join.refl (⟨D'.K_h₂, Ne.symm uh2'⟩ : Knu' D'.h₂) : K2' D'.h₂), if_true]; omega
                  · simp only [addBoard, onSet, single, if_neg e]; change onSet K2' v + 0 ≤ 0 + onSet K2' v; omega)
            have wall : Can G ((A_in ⊞ single u_z 1 ⊞ D'.P₁ ⊞ single D'.h₁ 1) ⊞ (onSet K2' ⊞ D'.P₂)) (single r 2) :=
              ((h1_4_ext.add c_t).trans (((Can.deliver.2 (hub_four_delivers D'.f₁.hw D'.f₁.door.1)).add ht_one).more fun v => by
                simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
            refine Can.deliver.1 (wall.more fun v => ?_)
            have hc := hcov' v; have ho := hon_u v
            have hk : single D'.h₁ 1 v + onSet K2' v ≤ onSet Knu' v := by
              by_cases e : v = D'.h₁
              · subst v; have n2 : ¬ K2' D'.h₁ := disj' D'.h₁ (.refl ⟨D'.K_h₁, Ne.symm uh1'⟩)
                simp [onSet, single, n2, Knu', D'.K_h₁, Ne.symm uh1']
              · by_cases a : K2' v
                · simp [onSet, single, e, a, a.last]
                · simp [onSet, single, e, a]
            simp only [addBoard]; omega
          · -- `u_t ∉ K2'`: `C_t := Join G Knu' u_t` is DISJOINT from `K2'`!
            let C_t : V → Prop := Join G Knu' u_t
            have disj_t2 : ∀ v, C_t v → ¬ K2' v := fun v a b => ut2 (b.trans a.symm)
            obtain ⟨z_t, uzzt, jzt⟩ := (D'.K_conn u_z u_t huz' hut').leave_last (Ne.symm utu)
            have ztCt : C_t z_t := (jzt.mono fun _ h => h).symm
            have step_t : Can G (single u_z 2 ⊞ onSet C_t) (single t 1) :=
              (((Can.move uzzt).left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
                ((go (Join.in_comp ztCt.symm ztCt) u_t_t (fun h => ntKnu h.last)).more fun v => by
                  simp only [addBoard, C_t]; omega)
            have w1 : Can G (A_in ⊞ single u_z 1 ⊞ onSet C_t) (single r 1) :=
              ((hA_uz2.left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
                (((step_t.left T_ext).more fun v => by simp only [addBoard]; omega).trans ht_one)
            refine D'.deliver_of_can w1 w2_p1K2 fun v => ?_
            have hc := hcov' v; have ho := hon_u v
            have hk : onSet C_t v + onSet K2' v ≤ onSet Knu' v := by
              by_cases a : C_t v
              · simp [onSet, a, disj_t2 v a, a.last]
              · by_cases b : K2' v
                · simp [onSet, a, b, b.last]
                · simp [onSet, a, b]
            simp only [addBoard]; omega
      by_cases p1u : 1 ≤ D.P₁ u_z
      · exact close_uz_in_P' D huzK uh1 uh2 p1u hutK hj12_nu hcov_AK
      by_cases p2u : 1 ≤ D.P₂ u_z
      · have hKeq : ∀ v, D.swap12.K v ↔ D.K v := fun v => ⟨fun j => D.j12.trans j, fun j => D.j12.symm.trans j⟩
        exact close_uz_in_P' D.swap12 ((hKeq u_z).2 huzK) uh2 uh1 p2u ((hKeq u_t).2 hutK)
          (fun j => hj12_nu (j.symm.mono fun v h => ⟨(hKeq v).1 h.1, h.2⟩)) fun v => by
            have := hcov_AK v
            have hon : onSet D.swap12.K v = onSet D.K v := by by_cases kv : D.K v <;> simp [onSet, hKeq v, kv]
            change A_in v + onSet D.swap12.K v + D.P₂ v + D.P₁ v ≤ C v; rw [hon]; omega
      -- Now `P₁ u_z = 0 ∧ P₂ u_z = 0` → `supp P₁ ⊆ K₁, supp P₂ ⊆ K₂`!
      have sP1K1 : ∀ v, 1 ≤ D.P₁ v → K₁ v := fun v hv =>
        (Join.refl h1Knu).tail (G.symm (D.f₁.near v hv)) ⟨D.sP₁_K v hv, fun e => p1u (e ▸ hv)⟩
      have sP2K2 : ∀ v, 1 ≤ D.P₂ v → K₂ v := fun v hv =>
        (Join.refl h2Knu).tail (G.symm (D.f₂.near v hv)) ⟨D.sP₂_K v hv, fun e => p2u (e ▸ hv)⟩
      have hon_u : ∀ v, single u_z 1 v + onSet K_nu v ≤ onSet D.K v := fun v => by
        by_cases e : v = u_z
        · subst v; simp [onSet, single, K_nu, huzK]
        · by_cases kv : D.K v <;> simp [onSet, single, K_nu, e, kv]
      by_cases ut1 : K₁ u_t
      · obtain ⟨x₁, px₁, x₁h₁⟩ := LeafFiveProof.full_some_pair D.f₁
        have c_t : Can G (onSet K₁ ⊞ D.P₁) (single t 1) :=
          LeafFiveProof.FFFH.comp_send_rim D.P₁ px₁
            (Join.in_comp ((sP1K1 x₁ (by omega)).symm.trans ut1) (sP1K1 x₁ (by omega))) u_t_t (fun h => ntK h.last.1)
        have step2 : Can G (single u_z 2 ⊞ onSet K₂ ⊞ D.P₂) (single r 1) :=
          (((Can.move uzz2).left (onSet K₂ ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
            ((LeafFiveProof.full_win_with_extra D.f₂ (Join.in_comp z2K2.symm z2K2)).more fun v => by
              simp only [addBoard, K₂]; omega)
        have w2_ext : Can G (A_in ⊞ single u_z 1 ⊞ (onSet K₂ ⊞ D.P₂)) (single r 1 ⊞ T_ext) :=
          ((hA_uz2.left (onSet K₂ ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
            ((step2.left T_ext).more fun v => by simp only [addBoard]; omega)
        have wall : Can G ((A_in ⊞ single u_z 1 ⊞ (onSet K₂ ⊞ D.P₂)) ⊞ (onSet K₁ ⊞ D.P₁)) (single r 2) :=
          ((w2_ext.add c_t).trans (((Can.refl (G := G) (single r 1)).add ht_one).more fun v => by
            simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
        refine Can.deliver.1 (wall.more fun v => ?_)
        have hc := hcov_AK v; have ho := hon_u v
        have hk : onSet K₂ v + onSet K₁ v ≤ onSet K_nu v := by
          by_cases a : K₁ v
          · simp [onSet, a, disj12 v a, a.last]
          · by_cases b : K₂ v
            · simp [onSet, a, b, b.last]
            · simp [onSet, a, b]
        simp only [addBoard]; omega
      by_cases ut2 : K₂ u_t
      · obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair D.f₂
        have c_t : Can G (onSet K₂ ⊞ D.P₂) (single t 1) :=
          LeafFiveProof.FFFH.comp_send_rim D.P₂ px₂
            (Join.in_comp ((sP2K2 x₂ (by omega)).symm.trans ut2) (sP2K2 x₂ (by omega))) u_t_t (fun h => ntK h.last.1)
        have step1 : Can G (single u_z 2 ⊞ onSet K₁ ⊞ D.P₁) (single r 1) :=
          (((Can.move uzz1).left (onSet K₁ ⊞ D.P₁)).more fun v => by simp only [addBoard]; omega).trans
            ((LeafFiveProof.full_win_with_extra D.f₁ (Join.in_comp z1K1.symm z1K1)).more fun v => by
              simp only [addBoard, K₁]; omega)
        have w1_ext : Can G (A_in ⊞ single u_z 1 ⊞ (onSet K₁ ⊞ D.P₁)) (single r 1 ⊞ T_ext) :=
          ((hA_uz2.left (onSet K₁ ⊞ D.P₁)).more fun v => by simp only [addBoard]; omega).trans
            ((step1.left T_ext).more fun v => by simp only [addBoard]; omega)
        have wall : Can G ((A_in ⊞ single u_z 1 ⊞ (onSet K₁ ⊞ D.P₁)) ⊞ (onSet K₂ ⊞ D.P₂)) (single r 2) :=
          ((w1_ext.add c_t).trans (((Can.refl (G := G) (single r 1)).add ht_one).more fun v => by
            simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
        refine Can.deliver.1 (wall.more fun v => ?_)
        have hc := hcov_AK v; have ho := hon_u v
        have hk : onSet K₁ v + onSet K₂ v ≤ onSet K_nu v := by
          by_cases a : K₁ v
          · simp [onSet, a, disj12 v a, a.last]
          · by_cases b : K₂ v
            · simp [onSet, a, b, b.last]
            · simp [onSet, a, b]
        simp only [addBoard]; omega
      -- `u_t ∉ K₁ ∪ K₂` (`u_t = u_z` OR `u_t ∈ C_t` disjoint from `K₁, K₂`): `A_in + single u_z 1 + C_t` wins #1, `K₁, K₂` via `pigeon_two_comps_5`!
      have exK1 : ∀ a b, K₁ a → G.adj a b → K₁ b ∨ b = u_z ∨ b = r ∨ D.AllE5 b := fun a b ha ab => by
        by_cases ob : D.O b
        · have kb : D.K b := ha.last.1.tail ab ob
          by_cases bu : b = u_z; · exact .inr (.inl bu)
          · exact .inl (ha.tail ab ⟨kb, bu⟩)
        · have cb0 : C b = 0 := (D.not_O_iff_zero b).1 ob
          rcases D.only_zero b cb0 with rfl | rfl | rfl | rfl | rfl | rfl
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inr (.inl rfl)))
          · exact .inr (.inr (.inr (.inr (.inl rfl))))
          · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
      have exK2 : ∀ a b, K₂ a → G.adj a b → K₂ b ∨ b = u_z ∨ b = r ∨ D.AllE5 b := fun a b ha ab => by
        by_cases ob : D.O b
        · have kb : D.K b := ha.last.1.tail ab ob
          by_cases bu : b = u_z; · exact .inr (.inl bu)
          · exact .inl (ha.tail ab ⟨kb, bu⟩)
        · have cb0 : C b = 0 := (D.not_O_iff_zero b).1 ob
          rcases D.only_zero b cb0 with rfl | rfl | rfl | rfl | rfl | rfl
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inr (.inl rfl)))
          · exact .inr (.inr (.inr (.inr (.inl rfl))))
          · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
      have uzr : u_z ≠ r := fun e => by have := huzK.last; rw [e] at this; simp [O, D.root] at this
      rcases D.pigeon_two_comps_5 (K₁ := K₁) (K₂ := K₂) (y := u_z)
          (fun _ j => j.last.1) (fun _ j => j.last.1) disj12 (fun j => j.last.2 rfl) (fun j => j.last.2 rfl)
          uzr (.refl h1Knu) (.refl h2Knu)
          (fun _ j => Join.in_comp j.symm j) (fun _ j => Join.in_comp j.symm j)
          sP1K1 sP2K2 exK1 exK2 ⟨z₁, z1K1, uzz1⟩ ⟨z₂, z2K2, uzz2⟩ with
        w2 | ⟨k1w3, k2z⟩ | ⟨k2w3, k1z⟩
      · by_cases utu : u_t = u_z
        · subst utu
          have w1 := hA_uz2.trans (((Can.move u_t_t).left T_ext).trans ht_one)
          refine D.deliver_of_can w1 w2 fun v => ?_
          have hc := hcov_AK v; have ho := hon_u v
          have hk : onSet K₁ v + onSet K₂ v ≤ onSet K_nu v := by
            by_cases a : K₁ v
            · simp [onSet, a, disj12 v a, a.last]
            · by_cases b : K₂ v
              · simp [onSet, a, b, b.last]
              · simp [onSet, a, b]
          simp only [addBoard]; omega
        · let C_t : V → Prop := Join G K_nu u_t
          have disj_t1 : ∀ v, C_t v → ¬ K₁ v := fun v a b => ut1 (b.trans a.symm)
          have disj_t2 : ∀ v, C_t v → ¬ K₂ v := fun v a b => ut2 (b.trans a.symm)
          obtain ⟨z_t, uzzt, jzt⟩ := (D.K_conn u_z u_t huzK hutK).leave_last (Ne.symm utu)
          have ztCt : C_t z_t := (jzt.mono fun _ h => h).symm
          have step_t : Can G (single u_z 2 ⊞ onSet C_t) (single t 1) :=
            (((Can.move uzzt).left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
              ((go (Join.in_comp ztCt.symm ztCt) u_t_t (fun h => ntK h.last.1)).more fun v => by
                simp only [addBoard, C_t]; omega)
          have w1 : Can G (A_in ⊞ single u_z 1 ⊞ onSet C_t) (single r 1) :=
            ((hA_uz2.left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
              (((step_t.left T_ext).more fun v => by simp only [addBoard]; omega).trans ht_one)
          refine D.deliver_of_can w1 w2 fun v => ?_
          have hc := hcov_AK v; have ho := hon_u v
          have hk : onSet C_t v + onSet K₁ v + onSet K₂ v ≤ onSet K_nu v := by
            by_cases a : C_t v
            · simp [onSet, a, disj_t1 v a, disj_t2 v a, a.last]
            · by_cases b : K₁ v
              · simp [onSet, a, b, disj12 v b, b.last]
              · by_cases c : K₂ v
                · simp [onSet, a, b, c, c.last]
                · simp [onSet, a, b, c]
          simp only [addBoard]; omega
      · exact close_fork_w3_z K₁ K₂ D.P₁ D.P₂ D.h₁ D.w₁ D.h₂ D.w₂ D.f₁ D.f₂
          (fun _ j => j.last.1) (fun _ j => j.last.1) disj12 sP1K1
          (fun _ j => Join.in_comp j.symm j) (fun _ j => Join.in_comp j.symm j)
          (fun _ => Nat.le_refl _) k1w3 k2z
      · exact close_fork_w3_z K₂ K₁ D.P₂ D.P₁ D.h₂ D.w₂ D.h₁ D.w₁ D.f₂ D.f₁
          (fun _ j => j.last.1) (fun _ j => j.last.1) (fun v a b => disj12 v b a) sP2K2
          (fun _ j => Join.in_comp j.symm j) (fun _ j => Join.in_comp j.symm j)
          (fun _ => by omega) k2w3 k1z
  -- Helper: any walk in `{z} ∪ S_out` starting at `z` and leaving `z` stays inside ONE `O`-component `K_ext`!
  have walk_out_O : ∀ {u}, S_out u → D.O u := fun {u} hu => by
    apply Classical.byContradiction; intro no
    have cz0 : C u = 0 := (D.not_O_iff_zero u).1 no
    rcases D.only_zero u cz0 with e | e | e | e | e | e
    · exact hu.1 e
    · exact hu.2.2.2 (.inl e)
    · exact hu.2.2.2 (.inr (.inl e))
    · exact hu.2.2.2 (.inr (.inr (.inl e)))
    · exact hu.2.2.2 (.inr (.inr (.inr e)))
    · exact hu.2.2.1 e
  -- Now run `L2` (`split_cut_vertex_reach`)!
  rcases split_cut_vertex_reach nrSin D.allD4_nr D.zr nzSin dz4 disjSin hexSin hsuppA hsol with
    ⟨w, hw, hAw⟩ | hAz4 | ⟨hAz2, u, ju, ur⟩ | ⟨w, hw, hAz2w, u, ju, uw⟩
  · -- Outcome (1): `A_in → single w 2 → r (1)` + `K_joined_win`!
    exact D.deliver_of_can (hAw.trans (Can.move (D.allD4_adj_r hw))) D.K_joined_win fun v => by
      have := hcov_AK v; simp only [addBoard]; omega
  · -- Outcome (2): `A_in → single z 4` — IMPOSSIBLE by `pot_z_le`!
    have pz0 : D.P₃ D.z = 0 := by have := D.f₃.le D.z; rw [D.cz] at this; omega
    have x4z : D.x₄ ≠ D.z := fun e => by have := D.O_x₄; rw [e] at this; have := D.cz; unfold O at this; omega
    exact absurd hAz4 (pot_z_le nzSin D.f₃.four D.f₃.even pz0 x4z)
  · -- Outcome (3): `A_in → single z 2` and `z` reaches `r` via `{z} ∪ S_out`!
    by_cases zr : G.adj D.z r
    · exact D.deliver_of_can (hAz2.trans (Can.move zr)) D.K_joined_win fun v => by
        have := hcov_AK v; simp only [addBoard]; omega
    have u_ne_z : u ≠ D.z := fun e => zr (e ▸ ur)
    obtain ⟨u_z, z_uz, juz⟩ := ju.leave_last u_ne_z.symm
    have hO_uz : D.O u_z := walk_out_O (juz.first.1.resolve_left juz.first.2)
    have jO_u : Join G D.O u_z u := juz.mono fun _ h => walk_out_O (h.1.resolve_left h.2)
    by_cases kuz : D.K u_z
    · exact close_z_into_K (t := r) (T_ext := fun _ => 0) (.inl rfl)
        (hAz2.less fun v => by simp [addBoard])
        (Can.of_le fun v => by simp [addBoard])
        (fun _ => Can.of_le fun v => by simp [addBoard])
        kuz z_uz (kuz.trans jO_u) ur
    · -- `u_z ∉ K`: external component `K_ext := Join G D.O u_z` is disjoint from `K` and `S_in`!
      let Kext : V → Prop := Join G D.O u_z
      have disjE_K : ∀ v, Kext v → ¬ D.K v := fun v a b => kuz (b.trans a.symm)
      have disjE_S : ∀ v, Kext v → ¬ S_in v := fun v a b => by
        have hns : ¬ S_in u_z := (juz.first.1.resolve_left juz.first.2).2.1
        rcases b with h3 | h4
        · exact hns (.inl (h3.trans a.symm))
        · exact hns (.inr (h4.trans a.symm))
      have nrE : ¬ Kext r := fun h => by have := h.last; simp [O, D.root] at this
      have w1 : Can G (A_in ⊞ onSet Kext) (single r 1) :=
        (((hAz2.trans (Can.move z_uz)).left (onSet Kext)).more fun v => by simp only [addBoard]; omega).trans
          ((go (Join.in_comp jO_u (.refl hO_uz)) ur nrE).more fun v => by simp only [addBoard, Kext]; omega)
      refine D.deliver_of_can w1 D.K_joined_win fun v => ?_
      have hc := D.cover v
      have hon : onSet S_in v + onSet Kext v + onSet D.K v ≤ onSet D.O v := by
        by_cases a : Kext v
        · simp [onSet, O, a, disjE_K v a, disjE_S v a, a.last]
        · by_cases b : D.K v
          · have nbs : ¬ S_in v := fun s => s.elim (disjK3 v b) (disjK4 v b)
            simp [onSet, O, a, b, nbs, b.last]
          · by_cases s : S_in v
            · have ov : D.O v := s.elim (fun j => j.last) (fun j => j.last)
              simp [onSet, O, a, b, s, ov]
            · simp [onSet, a, b, s]
      unfold FFFHs.O at hon; simp only [A_in, addBoard]; omega
  · -- Outcome (4): `A_in → single z 2 ⊞ single w 1` and `z` reaches `w` via `{z} ∪ S_out`!
    by_cases zw : G.adj D.z w
    · have w1 : Can G A_in (single r 1) :=
        hAz2w.trans (LeafFiveProof.can_join_door (D.allD4_adj_r hw) (Can.move zw) (Can.refl _))
      exact D.deliver_of_can w1 D.K_joined_win fun v => by have := hcov_AK v; simp only [addBoard]; omega
    have u_ne_z : u ≠ D.z := fun e => zw (e ▸ uw)
    obtain ⟨u_z, z_uz, juz⟩ := ju.leave_last u_ne_z.symm
    have hO_uz : D.O u_z := walk_out_O (juz.first.1.resolve_left juz.first.2)
    have jO_u : Join G D.O u_z u := juz.mono fun _ h => walk_out_O (h.1.resolve_left h.2)
    by_cases kuz : D.K u_z
    · -- `u_z ∈ K`! If `w = w₁` (or `w₂`), `P₁` neutral + `single w₁ 1` (first delivery) + `single z 2 → u_z ∈ K` (`P₂`, second delivery)!
      have close_w1_or_w2 : ∀ (D' : FFFHs G r C), D'.K u_z → G.adj D'.z u_z →
          Can G A_in (single D'.z 2 ⊞ single D'.w₁ 1) →
          (∀ v, A_in v + onSet D'.K v + D'.P₁ v + D'.P₂ v ≤ C v) → Delivers G C r 2 := by
        intro D' huz' zuz' hAw1 hcov'
        have w1 : Can G (single D'.w₁ 1 ⊞ single D'.w₁ 1) (single r 1) :=
          LeafFiveProof.can_join_door D'.f₁.door.1 (Can.refl _) (Can.refl _)
        have w2 : Can G (onSet D'.K ⊞ D'.P₂ ⊞ single D'.z 2) (single r 1) :=
          (((Can.move zuz').left (onSet D'.K ⊞ D'.P₂)).more fun v => by simp only [addBoard]; omega).trans
            ((LeafFiveProof.full_win_with_extra D'.f₂ (D'.K_conn u_z D'.h₂ huz' D'.K_h₂)).more fun v => by
              simp only [addBoard]; omega)
        have step1 := (LeafFiveProof.full_neutral D'.f₁).add hAw1
        have step2 : Can G ((D'.P₁ ⊞ single D'.h₁ 1) ⊞ A_in ⊞ (onSet (fun v => D'.K v ∧ v ≠ D'.h₁) ⊞ D'.P₂)) (single r 2) :=
          ((step1.left (onSet (fun v => D'.K v ∧ v ≠ D'.h₁) ⊞ D'.P₂)).more fun v => by simp only [addBoard]; omega).trans
            (((w1.add w2).more fun v => by
              have hon : onSet D'.K v ≤ single D'.h₁ 1 v + onSet (fun v => D'.K v ∧ v ≠ D'.h₁) v := by
                by_cases e : v = D'.h₁
                · subst v; simp [onSet, single, D'.K_h₁]
                · by_cases kv : D'.K v <;> simp [onSet, single, e, kv]
              simp only [addBoard]; omega).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e])
        refine Can.deliver.1 (step2.more fun v => ?_)
        have hc := hcov' v
        have hon : single D'.h₁ 1 v + onSet (fun v => D'.K v ∧ v ≠ D'.h₁) v ≤ onSet D'.K v := by
          by_cases e : v = D'.h₁
          · subst v; simp [onSet, single, D'.K_h₁]
          · by_cases kv : D'.K v <;> simp [onSet, single, e, kv]
        simp only [addBoard]; omega
      rcases hw with rfl | rfl | rfl | rfl
      · exact close_w1_or_w2 D kuz z_uz hAz2w hcov_AK
      · have hKeq : ∀ v, D.swap12.K v ↔ D.K v := fun v => ⟨fun j => D.j12.trans j, fun j => D.j12.symm.trans j⟩
        exact close_w1_or_w2 D.swap12 ((hKeq u_z).2 kuz) z_uz hAz2w fun v => by
          have := hcov_AK v
          have hon : onSet D.swap12.K v = onSet D.K v := by by_cases kv : D.K v <;> simp [onSet, hKeq v, kv]
          change A_in v + onSet D.swap12.K v + D.P₂ v + D.P₁ v ≤ C v; rw [hon]; omega
      · exact close_z_into_K (t := D.w₃) (T_ext := single D.w₃ 1) (.inr (.inl rfl)) hAz2w
          (LeafFiveProof.can_join_door D.f₃.door.1 (Can.refl _) (Can.refl _))
          (fun e => absurd e D.w_ne_r.2.2.1) kuz z_uz (kuz.trans jO_u) uw
      · exact close_z_into_K (t := D.w₄) (T_ext := single D.w₄ 1) (.inr (.inr rfl)) hAz2w
          (LeafFiveProof.can_join_door D.door₄.1 (Can.refl _) (Can.refl _))
          (fun e => absurd e D.w_ne_r.2.2.2) kuz z_uz (kuz.trans jO_u) uw
    · -- `u_z ∉ K`: external `Kext` wins #1 with `A_in` + `K_joined_win`!
      let Kext : V → Prop := Join G D.O u_z
      have disjE_K : ∀ v, Kext v → ¬ D.K v := fun v a b => kuz (b.trans a.symm)
      have disjE_S : ∀ v, Kext v → ¬ S_in v := fun v a b => by
        have hns : ¬ S_in u_z := (juz.first.1.resolve_left juz.first.2).2.1
        rcases b with h3 | h4
        · exact hns (.inl (h3.trans a.symm))
        · exact hns (.inr (h4.trans a.symm))
      have nwE : ¬ Kext w := fun h => by have := h.last; have := D.allD4_zero hw; unfold O at this; omega
      have step_w : Can G (single D.z 2 ⊞ onSet Kext) (single w 1) :=
        (((Can.move z_uz).left (onSet Kext)).more fun v => by simp only [addBoard]; omega).trans
          ((go (Join.in_comp jO_u (.refl hO_uz)) uw nwE).more fun v => by simp only [addBoard, Kext]; omega)
      have w1 : Can G (A_in ⊞ onSet Kext) (single r 1) :=
        ((hAz2w.left (onSet Kext)).more fun v => by simp only [addBoard]; omega).trans
          (((step_w.left (single w 1)).more fun v => by simp only [addBoard]; omega).trans
            (LeafFiveProof.can_join_door (D.allD4_adj_r hw) (Can.refl _) (Can.refl _)))
      refine D.deliver_of_can w1 D.K_joined_win fun v => ?_
      have hc := D.cover v
      have hon : onSet S_in v + onSet Kext v + onSet D.K v ≤ onSet D.O v := by
        by_cases a : Kext v
        · simp [onSet, O, a, disjE_K v a, disjE_S v a, a.last]
        · by_cases b : D.K v
          · have nbs : ¬ S_in v := fun s => s.elim (disjK3 v b) (disjK4 v b)
            simp [onSet, O, a, b, nbs, b.last]
          · by_cases s : S_in v
            · have ov : D.O v := s.elim (fun j => j.last) (fun j => j.last)
              simp [onSet, O, a, b, s, ov]
            · simp [onSet, a, b, s]
      unfold FFFHs.O at hon; simp only [A_in, addBoard]; omega

/-! ## Case `7B-2`: `h₃ ∉ K` and `h₄ ∈ K` -/

/-- A `GoodCut7B2` is a subset `R ⊆ K ∪ {z}` holding `z` and `x₄`, with a single `K`-exit `c ∈ K \ R`,
    missing `r, w₁, w₂`. -/
structure GoodCut7B2 (D : FFFHs G r C) (R : V → Prop) (c : V) : Prop where
  sub : ∀ v, R v → D.K v ∨ v = D.z
  hz : R D.z
  x4 : R D.x₄
  cK : D.K c
  nc : ¬ R c
  exitK : ∀ u v, R u → G.adj u v → D.K v → ¬ R v → v = c
  noR : ∀ u, R u → ¬ G.adj u r
  no1 : ∀ u, R u → ¬ G.adj u D.w₁
  no2 : ∀ u, R u → ¬ G.adj u D.w₂

theorem exists_max_goodCut7B2 (D : FFFHs G r C) (ex : ∃ R c, D.GoodCut7B2 R c) :
    ∃ R c, D.GoodCut7B2 R c ∧ ∀ R' c', D.GoodCut7B2 R' c' → sites G R' ≤ sites G R := by
  classical
  have aux : ∀ k, ∀ R c, D.GoodCut7B2 R c → G.order - sites G R ≤ k →
      ∃ R' c', D.GoodCut7B2 R' c' ∧ ∀ R'' c'', D.GoodCut7B2 R'' c'' → sites G R'' ≤ sites G R' := by
    intro k
    induction k with
    | zero =>
      intro R c g hk
      refine ⟨R, c, g, fun R' c' _ => ?_⟩
      have b1 : sites G R' ≤ G.order := by
        have := total_le_total (xs := G.verts) (f := fun v => if R' v then 1 else 0) (g := fun _ => 1)
          (fun _ _ => by split <;> omega)
        have o := LeafFiveProof.FFFH.total_ones_eq_order (G := G)
        unfold sites; omega
      omega
    | succ k ih =>
      intro R c g hk
      by_cases best : ∀ R' c', D.GoodCut7B2 R' c' → sites G R' ≤ sites G R
      · exact ⟨R, c, g, best⟩
      · have ex' : ∃ R' c', D.GoodCut7B2 R' c' ∧ sites G R < sites G R' := by
          apply Classical.byContradiction; intro no
          exact best fun R' c' g' => Nat.le_of_not_lt fun lt => no ⟨R', c', g', lt⟩
        obtain ⟨R', c', g', lt⟩ := ex'
        exact ih R' c' g' (by omega)
  obtain ⟨R, c, g⟩ := ex
  exact aux (G.order - sites G R) R c g (Nat.le_refl _)

theorem case_7B2 (D : FFFHs G r C) (nh₃ : ¬ D.K D.h₃) (jh₄ : D.K D.h₄) : Delivers G C r 2 := by
  classical
  let K₃ : V → Prop := Join G D.O D.h₃
  have disjK3 : ∀ v, D.K v → ¬ K₃ v := fun v a b => nh₃ (a.trans b.symm)
  obtain ⟨x₃, px₃, x₃h₃⟩ := LeafFiveProof.full_some_pair D.f₃
  have ox₃ : D.O x₃ := by have := D.f₃.le x₃; have := D.ff.1 x₃; simp [O]; omega
  have x3K3 : K₃ x₃ := (Join.refl D.O_h₃).tail (G.symm x₃h₃) ox₃
  have x4K : D.K D.x₄ := jh₄.tail (G.symm D.x₄h₄) D.O_x₄
  have hcov : ∀ v, onSet D.K v + onSet K₃ v ≤ onSet D.O v := fun v => by
    by_cases a : D.K v
    · simp [onSet, O, a, disjK3 v a, a.last]
    · by_cases b : K₃ v
      · simp [onSet, O, a, b, b.last]
      · simp [onSet, a, b]
  -- Step 1: Clear `K₃` winning alone, or touching `w₁`/`w₂`!
  by_cases w3_alone : Can G (onSet K₃ ⊞ D.P₃) (single r 1)
  · exact D.deliver_of_can D.K_joined_win w3_alone fun v => by
      have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; simp only [addBoard]; omega
  have nr3 : ¬ K₃ r := fun h => by have := h.last; simp [O, D.root] at this
  have send3 : ∀ {t : V}, ¬ K₃ t → (∃ u, K₃ u ∧ G.adj u t) → Can G (onSet K₃ ⊞ D.P₃) (single t 1) :=
    fun nt ⟨u, hu, ut⟩ => LeafFiveProof.FFFH.comp_send_rim D.P₃ px₃ (Join.in_comp (x3K3.symm.trans hu) x3K3) ut nt
  have no3_r : ¬ ∃ u, K₃ u ∧ G.adj u r := fun h => w3_alone (send3 nr3 h)
  -- Helper: any external board `B_ext` disjoint from `K` (`P₁, P₂, x₄`) that delivers `single w₁ 1` wins 2 via `P₁` neutral!
  have win_ext_w1 : ∀ (D' : FFFHs G r C) (jh4' : D'.K D'.h₄) {B_ext : Board V},
      (∀ v, B_ext v + onSet D'.K v + D'.P₁ v + D'.P₂ v + single D'.x₄ 2 v ≤ C v) →
      Can G B_ext (single D'.w₁ 1) → Delivers G C r 2 := by
    intro D' jh4' B_ext hcov' s1
    have x4K' : D'.K D'.x₄ := jh4'.tail (G.symm D'.x₄h₄) D'.O_x₄
    have w2 : Can G (onSet D'.K ⊞ D'.P₂ ⊞ single D'.x₄ 2) (single r 1) :=
      (LeafFiveProof.full_win_with_extra D'.f₂ (D'.K_conn D'.x₄ D'.h₂ x4K' D'.K_h₂)).more fun v => by
        by_cases e : v = D'.x₄ <;> simp [addBoard, single, e] <;> omega
    have w1 : Can G (B_ext ⊞ single D'.w₁ 1) (single r 1) := LeafFiveProof.can_join_door D'.f₁.door.1 s1 (Can.refl _)
    have step1 := (LeafFiveProof.full_neutral D'.f₁).left
      (onSet (fun v => D'.K v ∧ v ≠ D'.h₁) ⊞ D'.P₂ ⊞ single D'.x₄ 2 ⊞ B_ext)
    have step2 : Can G ((single D'.h₁ 1 ⊞ single D'.w₁ 1) ⊞
        (onSet (fun v => D'.K v ∧ v ≠ D'.h₁) ⊞ D'.P₂ ⊞ single D'.x₄ 2 ⊞ B_ext)) (single r 2) :=
      ((w2.add w1).more fun v => by
        have hon : onSet D'.K v ≤ single D'.h₁ 1 v + onSet (fun v => D'.K v ∧ v ≠ D'.h₁) v := by
          by_cases e : v = D'.h₁
          · subst v; simp [onSet, single, D'.K_h₁]
          · by_cases kv : D'.K v <;> simp [onSet, single, e, kv]
        simp only [addBoard]; omega).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
    refine Can.deliver.1 ((step1.trans step2).more fun v => ?_)
    have hc := hcov' v
    have hon : single D'.h₁ 1 v + onSet (fun v => D'.K v ∧ v ≠ D'.h₁) v ≤ onSet D'.K v := by
      by_cases e : v = D'.h₁
      · subst v; simp [onSet, single, D'.K_h₁]
      · by_cases kv : D'.K v <;> simp [onSet, single, e, kv]
    simp only [addBoard]; omega
  by_cases h3w1 : ∃ u, K₃ u ∧ G.adj u D.w₁
  · have nw1 : ¬ K₃ D.w₁ := fun h => by have := h.last; have := D.f₁.door.2; unfold O at this; omega
    exact win_ext_w1 D jh₄ (fun v => by have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; simp only [addBoard]; omega)
      (send3 nw1 h3w1)
  by_cases h3w2 : ∃ u, K₃ u ∧ G.adj u D.w₂
  · have nw2 : ¬ K₃ D.w₂ := fun h => by have := h.last; have := D.f₂.door.2; unfold O at this; omega
    have hKeq : ∀ v, D.swap12.K v ↔ D.K v := fun v => ⟨fun j => D.j12.trans j, fun j => D.j12.symm.trans j⟩
    exact win_ext_w1 D.swap12 ((hKeq D.h₄).2 jh₄) (fun v => by
      have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv
      have hon : onSet D.swap12.K v = onSet D.K v := by by_cases kv : D.K v <;> simp [onSet, hKeq v, kv]
      change (onSet K₃ ⊞ D.P₃) v + onSet D.swap12.K v + D.P₂ v + D.P₁ v + single D.x₄ 2 v ≤ C v
      rw [hon]; simp only [addBoard]; omega) (send3 nw2 h3w2)
  -- Step 2: `N(K₃) ⊆ {w₃, w₄, z}` (`|D'| ≤ 3`), so `L1` gives **`K₃ → z (2)`**!
  have hK3_z2 : Can G (onSet K₃ ⊞ D.P₃) (single D.z 2) := by
    let D3 : V → Prop := fun v => v = D.w₃ ∨ v = D.w₄ ∨ v = D.z
    have ex3 : ∀ u v, K₃ u → G.adj u v → K₃ v ∨ D3 v := fun u v hu uv => by
      by_cases ov : D.O v
      · exact .inl (hu.tail uv ov)
      · have cz : C v = 0 := (D.not_O_iff_zero v).1 ov
        rcases D.only_zero v cz with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd ⟨u, hu, uv⟩ no3_r
        · exact absurd ⟨u, hu, uv⟩ h3w1
        · exact absurd ⟨u, hu, uv⟩ h3w2
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr rfl))
    have dr3 : ¬ D3 r := fun h => h.elim D.w_ne_r.2.2.1.symm (fun h => h.elim D.w_ne_r.2.2.2.symm D.zr.symm)
    have dj3 : ∀ v, K₃ v → ¬ D3 v := fun v kv hd => by
      have ov := kv.last
      rcases hd with rfl | rfl | rfl
      · have := D.f₃.door.2; unfold O at ov; omega
      · have := D.door₄.2; unfold O at ov; omega
      · have := D.cz; unfold O at ov; omega
    have few3 : sites G D3 ≤ 3 := by
      have a := sites_or (G := G) (fun v => v = D.w₃) (fun v => v = D.w₄ ∨ v = D.z)
      have b := sites_or (G := G) (fun v => v = D.w₄) (fun v => v = D.z)
      have := sites_eq_one_7b (G := G) D.w₃; have := sites_eq_one_7b (G := G) D.w₄; have := sites_eq_one_7b (G := G) D.z
      dsimp only [D3]; omega
    obtain ⟨d3, hd3, hdel3⟩ := upN_region_two_pairs D.up nr3 dr3 dj3 ex3
      (fun v hv => (Join.refl D.O_h₃).tail (G.symm (D.f₃.near v (by omega)))
        (by have := D.f₃.le v; have := D.ff.1 v; simp [O]; omega))
      (Nat.le_of_eq (half_four D.f₃.four D.f₃.even).symm) few3
    have hcan : Can G (onSet K₃ ⊞ D.P₃) (single d3 2) := (Can.deliver.2 hdel3).more fun v => by
      have ev := D.f₃.even v; simp only [addBoard]; omega
    rcases hd3 with rfl | rfl | rfl
    · exact absurd (hcan.trans (Can.move D.f₃.door.1)) w3_alone
    · exact absurd (hcan.trans (Can.move D.door₄.1)) w3_alone
    · exact hcan
  have noz_r : ¬ G.adj D.z r := fun zr => w3_alone (hK3_z2.trans (Can.move zr))
  -- Step 3: Clear any external `B_ext` (disjoint from `K`) sending `1` to `w₄` via `K \ {h₄}` split!
  -- (Covers `K₃ ~ w₄`, `z ~ w₄`, AND `K_ext ~ w₄` all in ONE helper!)
  have win_ext_w4 : ∀ {B_ext : Board V},
      (∀ v, B_ext v + onSet D.K v + D.P₁ v + D.P₂ v + single D.x₄ 2 v ≤ C v) →
      Can G B_ext (single D.w₄ 1) → Delivers G C r 2 := by
    intro B_ext hcov' s4
    let K' : V → Prop := fun v => D.K v ∧ v ≠ D.h₄
    have h1' : K' D.h₁ := ⟨D.K_h₁, D.dh₁₄⟩
    have h2' : K' D.h₂ := ⟨D.K_h₂, D.dh₂₄⟩
    have x4_nh4 : D.x₄ ≠ D.h₄ := fun e => G.irrefl _ (e ▸ D.x₄h₄)
    have sP1' : ∀ v, 1 ≤ D.P₁ v → K' v := fun v hv =>
      ⟨D.sP₁_K v hv, fun e => by have hle := D.f₁.le D.h₄; have hev := D.f₁.even D.h₄; rw [D.ch₄] at hle; rw [e] at hv; omega⟩
    have sP2' : ∀ v, 1 ≤ D.P₂ v → K' v := fun v hv =>
      ⟨D.sP₂_K v hv, fun e => by have hle := D.f₂.le D.h₄; have hev := D.f₂.even D.h₄; rw [D.ch₄] at hle; rw [e] at hv; omega⟩
    have hon4 : ∀ v, onSet K' v + single D.h₄ 1 v ≤ onSet D.K v := fun v => by
      by_cases e : v = D.h₄
      · subst v; simp [onSet, single, K', jh₄]
      · by_cases kv : D.K v <;> simp [onSet, single, K', e, kv]
    have w1_x4 : Can G (B_ext ⊞ (single D.x₄ 2 ⊞ single D.h₄ 1)) (single r 1) :=
      LeafFiveProof.can_join_door D.door₄.1 s4 (LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄)
    by_cases j12' : Join G K' D.h₁ D.h₂
    · obtain ⟨x₁, px₁, x₁h₁⟩ := LeafFiveProof.full_some_pair D.f₁
      have w2 : Can G (onSet K' ⊞ D.P₁ ⊞ D.P₂) (single r 1) :=
        (LeafFiveProof.full_win_with_extra D.f₂ (((Join.refl (sP1' x₁ (by omega))).tail x₁h₁ h1').trans j12')).more fun v => by
          by_cases e : v = x₁
          · subst v; simp [addBoard, single]; omega
          · simp [addBoard, single, e]
      exact D.deliver_of_can w1_x4 w2 fun v => by have := hcov' v; have := hon4 v; simp only [addBoard]; omega
    let K₁ : V → Prop := Join G K' D.h₁
    let K₂ : V → Prop := Join G K' D.h₂
    have disj12 : ∀ v, K₁ v → ¬ K₂ v := fun v a b => j12' (a.trans b.symm)
    obtain ⟨z₁, jz₁, z₁h4⟩ := (D.K_conn D.h₁ D.h₄ D.K_h₁ jh₄).hit_first D.dh₁₄
    obtain ⟨z₂, jz₂, z₂h4⟩ := (D.K_conn D.h₂ D.h₄ D.K_h₂ jh₄).hit_first D.dh₂₄
    -- If `K₁ ~ z` (or `K₂ ~ z`), use `K₃ → z (2) → K₁` (first delivery) + `x₄, h₄ → h₄ (2) → K₂` (second delivery) — ZERO use of `B_ext`!
    by_cases k1z : ∃ u, K₁ u ∧ G.adj u D.z
    · obtain ⟨u, hu, uz⟩ := k1z
      have w1 : Can G (onSet K₃ ⊞ D.P₃ ⊞ (onSet K₁ ⊞ D.P₁)) (single r 1) :=
        (((hK3_z2.trans (Can.move (G.symm uz))).left (onSet K₁ ⊞ D.P₁)).more fun v => by simp only [addBoard]; omega).trans
          ((LeafFiveProof.full_win_with_extra D.f₁ (Join.in_comp hu.symm hu)).more fun v => by
            simp only [addBoard, K₁]; omega)
      have w2 : Can G (single D.x₄ 2 ⊞ single D.h₄ 1 ⊞ (onSet K₂ ⊞ D.P₂)) (single r 1) :=
        (((((Can.move D.x₄h₄).left (single D.h₄ 1)).less (U := single D.h₄ 2) fun v => by
            by_cases e : v = D.h₄ <;> simp [addBoard, single, e]).trans (Can.move (G.symm z₂h4))).left (onSet K₂ ⊞ D.P₂)
          |>.more fun v => by simp only [addBoard]; omega).trans
          ((LeafFiveProof.full_win_with_extra D.f₂ (Join.in_comp jz₂.symm jz₂)).more fun v => by
            simp only [addBoard, K₂, K']; omega)
      refine D.deliver_of_can w1 w2 fun v => ?_
      have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have ho := hon4 v
      have hk : onSet K₁ v + onSet K₂ v ≤ onSet K' v := by
        by_cases a : K₁ v
        · simp [onSet, a, disj12 v a, a.last]
        · by_cases b : K₂ v
          · simp [onSet, a, b, b.last]
          · simp [onSet, a, b]
      simp only [addBoard]; omega
    by_cases k2z : ∃ u, K₂ u ∧ G.adj u D.z
    · obtain ⟨u, hu, uz⟩ := k2z
      have w1 : Can G (onSet K₃ ⊞ D.P₃ ⊞ (onSet K₂ ⊞ D.P₂)) (single r 1) :=
        (((hK3_z2.trans (Can.move (G.symm uz))).left (onSet K₂ ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
          ((LeafFiveProof.full_win_with_extra D.f₂ (Join.in_comp hu.symm hu)).more fun v => by
            simp only [addBoard, K₂]; omega)
      have w2 : Can G (single D.x₄ 2 ⊞ single D.h₄ 1 ⊞ (onSet K₁ ⊞ D.P₁)) (single r 1) :=
        (((((Can.move D.x₄h₄).left (single D.h₄ 1)).less (U := single D.h₄ 2) fun v => by
            by_cases e : v = D.h₄ <;> simp [addBoard, single, e]).trans (Can.move (G.symm z₁h4))).left (onSet K₁ ⊞ D.P₁)
          |>.more fun v => by simp only [addBoard]; omega).trans
          ((LeafFiveProof.full_win_with_extra D.f₁ (Join.in_comp jz₁.symm jz₁)).more fun v => by
            simp only [addBoard, K₁, K']; omega)
      refine D.deliver_of_can w1 w2 fun v => ?_
      have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have ho := hon4 v
      have hk : onSet K₁ v + onSet K₂ v ≤ onSet K' v := by
        by_cases a : K₁ v
        · simp [onSet, a, disj12 v a, a.last]
        · by_cases b : K₂ v
          · simp [onSet, a, b, b.last]
          · simp [onSet, a, b]
      simp only [addBoard]; omega
    -- Neither `K₁` nor `K₂` touches `z` → `K_12 := K₁ ∪ K₂` exits only to `{h₄, r} ∪ AllD4` → `two_full_win_rest_4` wins #2!
    let K12 : V → Prop := fun v => K₁ v ∨ K₂ v
    have h4r : D.h₄ ≠ r := fun e => by have := D.ch₄; rw [e, D.root] at this; omega
    have w2 : Can G (onSet K12 ⊞ D.P₁ ⊞ D.P₂) (single r 1) := by
      refine D.two_full_win_rest_4 (c := D.h₄) (fun _ h => h.elim (fun j => j.last.1) (fun j => j.last.1))
        (fun h => h.elim (fun j => j.last.2 rfl) (fun j => j.last.2 rfl)) h4r
        (.inl (.refl h1')) (.inr (.refl h2'))
        (fun v hv => .inl ((Join.refl h1').tail (G.symm (D.f₁.near v hv)) (sP1' v hv)))
        (fun v hv => .inr ((Join.refl h2').tail (G.symm (D.f₂.near v hv)) (sP2' v hv)))
        (fun u v hu uv => ?_)
        ⟨z₁, (Join.in_comp jz₁ (.refl h1')).mono fun _ h => .inl h, z₁h4⟩
        ⟨z₂, (Join.in_comp jz₂ (.refl h2')).mono fun _ h => .inr h, G.symm z₂h4⟩
      by_cases ov : D.O v
      · by_cases vh4 : v = D.h₄; · exact .inr (.inl vh4)
        exact .inl (hu.elim (fun j => .inl (j.tail uv ⟨j.last.1.tail uv ov, vh4⟩))
          (fun j => .inr (j.tail uv ⟨j.last.1.tail uv ov, vh4⟩)))
      · have cz0 : C v = 0 := (D.not_O_iff_zero v).1 ov
        rcases D.only_zero v cz0 with rfl | rfl | rfl | rfl | rfl | rfl
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr (.inl rfl)))
        · exact .inr (.inr (.inr (.inr (.inl rfl))))
        · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))
        · exact hu.elim (fun j => absurd ⟨u, j, uv⟩ k1z) (fun j => absurd ⟨u, j, uv⟩ k2z)
    refine D.deliver_of_can w1_x4 w2 fun v => ?_
    have hc := hcov' v; have ho := hon4 v
    have hk : onSet K12 v ≤ onSet K' v := by
      by_cases a : K12 v
      · simp [onSet, a, a.elim (fun j => j.last) (fun j => j.last)]
      · simp [onSet, a]
    simp only [addBoard]; omega
  by_cases h3w4 : ∃ u, K₃ u ∧ G.adj u D.w₄
  · have nw4 : ¬ K₃ D.w₄ := fun h => by have := h.last; have := D.door₄.2; unfold O at this; omega
    exact win_ext_w4 (fun v => by have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; simp only [addBoard]; omega)
      (send3 nw4 h3w4)
  -- Now **`N(K₃) ⊆ {w₃, z}`**!
  have exK3 : ∀ u v, K₃ u → G.adj u v → K₃ v ∨ v = D.w₃ ∨ v = D.z := fun u v hu uv => by
    by_cases ov : D.O v
    · exact .inl (hu.tail uv ov)
    · have cz0 : C v = 0 := (D.not_O_iff_zero v).1 ov
      rcases D.only_zero v cz0 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd ⟨u, hu, uv⟩ no3_r
      · exact absurd ⟨u, hu, uv⟩ h3w1
      · exact absurd ⟨u, hu, uv⟩ h3w2
      · exact .inr (.inl rfl)
      · exact absurd ⟨u, hu, uv⟩ h3w4
      · exact .inr (.inr rfl)
  -- Also clear `z ~ w₁, w₂, w₃, w₄` and external `K_ext` touching `z` and `{r, w₁..w₄}`!
  obtain ⟨a₃, b₃, hleP3, a3h3, b3h3, hb3z⟩ := D.fork_full_door_z D.f₃ rfl exK3 w3_alone
  by_cases hzw1 : G.adj D.z D.w₁
  · exact win_ext_w1 D jh₄ (fun v => by have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; simp only [addBoard]; omega)
      (hK3_z2.trans (Can.move hzw1))
  by_cases hzw2 : G.adj D.z D.w₂
  · have hKeq : ∀ v, D.swap12.K v ↔ D.K v := fun v => ⟨fun j => D.j12.trans j, fun j => D.j12.symm.trans j⟩
    exact win_ext_w1 D.swap12 ((hKeq D.h₄).2 jh₄) (fun v => by
      have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv
      have hon : onSet D.swap12.K v = onSet D.K v := by by_cases kv : D.K v <;> simp [onSet, hKeq v, kv]
      change (onSet K₃ ⊞ D.P₃) v + onSet D.swap12.K v + D.P₂ v + D.P₁ v + single D.x₄ 2 v ≤ C v
      rw [hon]; simp only [addBoard]; omega) (hK3_z2.trans (Can.move hzw2))
  by_cases hzw4 : G.adj D.z D.w₄
  · exact win_ext_w4 (fun v => by have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; simp only [addBoard]; omega)
      (hK3_z2.trans (Can.move hzw4))
  -- Clear external `K_ext` (`O u`, `¬ K u`, `¬ K₃ u`, `z ~ u`) touching `r, w₁, w₂, w₄`!
  have no_ext_hit : ∀ u v t, D.O u → ¬ D.K u → ¬ K₃ u → G.adj D.z u → Join G D.O u v → G.adj v t →
      (t = r ∨ t = D.w₁ ∨ t = D.w₂ ∨ t = D.w₄) → Delivers G C r 2 := by
    intro u v t hou nku nk3u zu juv vt ht
    let Ke : V → Prop := Join G D.O u
    have djEK : ∀ x, Ke x → ¬ D.K x := fun x a b => nku (b.trans a.symm)
    have djE3 : ∀ x, Ke x → ¬ K₃ x := fun x a b => nk3u (b.trans a.symm)
    have hcovE : ∀ x, (onSet K₃ ⊞ D.P₃ ⊞ onSet Ke) x + onSet D.K x + D.P₁ x + D.P₂ x + single D.x₄ 2 x ≤ C x := fun x => by
      have hc := D.cover x
      have hon : onSet K₃ x + onSet Ke x + onSet D.K x ≤ onSet D.O x := by
        by_cases a : Ke x
        · simp [onSet, O, a, djEK x a, djE3 x a, a.last]
        · by_cases b : D.K x
          · simp [onSet, O, a, b, disjK3 x b, b.last]
          · by_cases c : K₃ x
            · simp [onSet, O, a, b, c, c.last]
            · simp [onSet, a, b, c]
      unfold FFFHs.O at hon; simp only [addBoard]; omega
    have ntE : ¬ Ke t := fun h => by
      have ov := h.last
      rcases ht with rfl | rfl | rfl | rfl
      · simp [O, D.root] at ov
      · have := D.f₁.door.2; unfold O at ov; omega
      · have := D.f₂.door.2; unfold O at ov; omega
      · have := D.door₄.2; unfold O at ov; omega
    have sendE : Can G (onSet K₃ ⊞ D.P₃ ⊞ onSet Ke) (single t 1) :=
      (((hK3_z2.trans (Can.move zu)).left (onSet Ke)).more fun x => by simp only [addBoard]; omega).trans
        ((go (Join.in_comp juv (.refl hou)) vt ntE).more fun x => by simp only [addBoard, Ke]; omega)
    rcases ht with rfl | rfl | rfl | rfl
    · exact D.deliver_of_can sendE D.K_joined_win fun x => by have hc := hcovE x; simp only [addBoard] at hc ⊢; omega
    · exact win_ext_w1 D jh₄ hcovE sendE
    · have hKeq : ∀ x, D.swap12.K x ↔ D.K x := fun x => ⟨fun j => D.j12.trans j, fun j => D.j12.symm.trans j⟩
      exact win_ext_w1 D.swap12 ((hKeq D.h₄).2 jh₄) (fun x => by
        have hc := hcovE x
        have hon : onSet D.swap12.K x = onSet D.K x := by by_cases kv : D.K x <;> simp [onSet, hKeq x, kv]
        change (onSet K₃ ⊞ D.P₃ ⊞ onSet Ke) x + onSet D.swap12.K x + D.P₂ x + D.P₁ x + single D.x₄ 2 x ≤ C x
        rw [hon]; omega) sendE
    · exact win_ext_w4 hcovE sendE
  by_cases hex_hit : ∃ u v t, D.O u ∧ ¬ D.K u ∧ ¬ K₃ u ∧ G.adj D.z u ∧ Join G D.O u v ∧ G.adj v t ∧
      (t = r ∨ t = D.w₁ ∨ t = D.w₂ ∨ t = D.w₄)
  · obtain ⟨u, v, t, a, b, c, d, e, f, g⟩ := hex_hit
    exact no_ext_hit u v t a b c d e f g
  -- **Step 4: Clear `K ~ w₃` via `L4` on `K` (`u = x₄, t = w₃`)!**
  have x4h1_ne : D.x₄ ≠ D.h₁ := fun e => by have := D.cover D.h₁; rw [D.f₁.hub, e] at this; simp only [single, if_true] at this; omega
  have x4h2_ne : D.x₄ ≠ D.h₂ := fun e => by have := D.cover D.h₂; rw [D.f₂.hub, e] at this; simp only [single, if_true] at this; omega
  by_cases hKw3 : ∃ u, D.K u ∧ G.adj u D.w₃
  · obtain ⟨u_w3, hu_w3, uw3⟩ := hKw3
    have nw3K : ¬ D.K D.w₃ := fun h => by have := h.last; have := D.f₃.door.2; unfold O at this; omega
    have hK3_w3 : Can G (single a₃ 2 ⊞ single D.h₃ 1) (single D.w₃ 1) := LeafFiveProof.can_half_door a3h3 D.f₃.hw
    have ht_w3 : Can G (single D.w₃ 1 ⊞ (single a₃ 2 ⊞ single D.h₃ 1)) (single r 1) :=
      LeafFiveProof.can_join_door D.f₃.door.1 (Can.refl _) hK3_w3
    -- Helper: disjoint `K₁, K₂ ⊆ K` (`P₁ ⊆ K₁, P₂ ⊆ K₂`) separated by `y ∈ K` that BOTH miss `w₃`
    -- ALWAYS deliver `1` to `r` via `onSet K₁ ⊞ P₁ ⊞ (onSet K₂ ⊞ P₂) ⊞ (onSet (K₃ \ {h₃}) ⊞ single b₃ 2)`!
    have win2_no_w3 : ∀ {K₁ K₂ : V → Prop} {y : V}
        (sub1 : ∀ v, K₁ v → D.K v) (sub2 : ∀ v, K₂ v → D.K v) (disj12 : ∀ v, K₁ v → ¬ K₂ v)
        (ny1 : ¬ K₁ y) (ny2 : ¬ K₂ y) (yr : y ≠ r)
        (h1K : K₁ D.h₁) (h2K : K₂ D.h₂)
        (conn1 : ∀ v, K₁ v → Join G K₁ v D.h₁) (conn2 : ∀ v, K₂ v → Join G K₂ v D.h₂)
        (sP1 : ∀ v, 1 ≤ D.P₁ v → K₁ v) (sP2 : ∀ v, 1 ≤ D.P₂ v → K₂ v)
        (ex1 : ∀ u v, K₁ u → G.adj u v → K₁ v ∨ v = y ∨ v = r ∨ D.AllE5 v)
        (ex2 : ∀ u v, K₂ u → G.adj u v → K₂ v ∨ v = y ∨ v = r ∨ D.AllE5 v)
        (nw3_1 : ¬ ∃ u, K₁ u ∧ G.adj u D.w₃) (nw3_2 : ¬ ∃ u, K₂ u ∧ G.adj u D.w₃)
        (yh1 : ∃ u, K₁ u ∧ G.adj y u) (yh2 : ∃ u, K₂ u ∧ G.adj y u),
        Can G (onSet K₁ ⊞ D.P₁ ⊞ (onSet K₂ ⊞ D.P₂) ⊞ (onSet (fun v => K₃ v ∧ v ≠ D.h₃) ⊞ single b₃ 2)) (single r 1) := by
      intro K₁ K₂ y sub1 sub2 disj12 ny1 ny2 yr h1K h2K conn1 conn2 sP1 sP2 ex1 ex2 nw3_1 nw3_2 yh1 yh2
      by_cases z12 : (∃ u, K₁ u ∧ G.adj u D.z) ∧ (∃ u, K₂ u ∧ G.adj u D.z)
      · obtain ⟨⟨u1, hu1, u1z⟩, ⟨u2, hu2, u2z⟩⟩ := z12
        obtain ⟨x₁, px₁, _⟩ := LeafFiveProof.full_some_pair D.f₁
        have nz1 : ¬ K₁ D.z := fun h => by have := (sub1 D.z h).last; have := D.cz; unfold O at this; omega
        have s1z := LeafFiveProof.FFFH.comp_send_rim D.P₁ px₁ ((conn1 x₁ (sP1 x₁ (by omega))).trans (conn1 u1 hu1).symm) u1z nz1
        have z2 : Can G ((onSet K₁ ⊞ D.P₁) ⊞ (onSet (fun v => K₃ v ∧ v ≠ D.h₃) ⊞ single b₃ 2)) (single D.z 2) :=
          (s1z.add hb3z).less fun v => by by_cases e : v = D.z <;> simp [addBoard, single, e]
        have step1 : Can G (onSet K₁ ⊞ D.P₁ ⊞ (onSet K₂ ⊞ D.P₂) ⊞ (onSet (fun v => K₃ v ∧ v ≠ D.h₃) ⊞ single b₃ 2))
            (onSet K₂ ⊞ D.P₂ ⊞ single u2 1) :=
          ((z2.trans (Can.move (G.symm u2z))).left (onSet K₂ ⊞ D.P₂)).more (fun v => by simp only [addBoard]; omega) |>.less
            (fun v => by simp only [addBoard]; omega)
        exact step1.trans (LeafFiveProof.full_win_with_extra D.f₂ (conn2 u2 hu2))
      · -- At least one of `K₁, K₂` misses `z`! And `pigeon_two_comps_5` CANNOT return `w₃` (both miss `w₃`!)!
        rcases D.pigeon_two_comps_5 sub1 sub2 disj12 ny1 ny2 yr h1K h2K conn1 conn2 sP1 sP2 ex1 ex2 yh1 yh2 with
          w2 | ⟨h1, _⟩ | ⟨h2, _⟩
        · exact w2.more fun v => by simp only [addBoard]; omega
        · exact absurd h1 nw3_1
        · exact absurd h2 nw3_2
    have hcov_b3 : ∀ v, single a₃ 2 v + single D.h₃ 1 v + (onSet (fun v => K₃ v ∧ v ≠ D.h₃) ⊞ single b₃ 2) v ≤
        onSet K₃ v + D.P₃ v := fun v => by
      have hp3 := hleP3 v
      have hon3 : single D.h₃ 1 v + onSet (fun v => K₃ v ∧ v ≠ D.h₃) v ≤ onSet K₃ v := by
        by_cases e : v = D.h₃
        · subst v; simp [onSet, single, K₃, Join.refl D.O_h₃]
        · by_cases k : K₃ v <;> simp [onSet, single, e, k]
      simp only [addBoard]; omega
    let K_nx : V → Prop := fun v => D.K v ∧ v ≠ D.x₄
    by_cases hj12_nx : Join G K_nx D.h₁ D.h₂
    · -- **APPLY `L4` ON `K` WITH `u = x₄, t = w₃, cap_t = 1`!**
      rcases menger_hub_exit_four D.K_conn D.f₁ D.f₂ D.dh₁₂ D.K_h₁ D.K_h₂ D.sP₁_K D.sP₂_K
          x4K x4h1_ne x4h2_ne hj12_nx nw3K ⟨u_w3, hu_w3, uw3⟩ (D.h₁_nw D.w₃ (.inr (.inl rfl)))
          (D.h₂_nw D.w₃ (.inr (.inl rfl))) 1 (.inl rfl) with
        w_rt | ⟨hc2, _⟩ | ⟨M, _, y, _, hM_sub, hM_nh1, _, hM_nP1, hM_h2, hM_P2, hM_x4, hM_nw3,
            hKy, hMy, hyh1, hyh2, hshM, hM_nx2, _⟩
      · have wall : Can G ((onSet D.K ⊞ D.P₁ ⊞ D.P₂ ⊞ single D.x₄ 1) ⊞ (single a₃ 2 ⊞ single D.h₃ 1)) (single r 2) :=
          ((w_rt.left (single a₃ 2 ⊞ single D.h₃ 1)).trans
            (((Can.refl (G := G) (single r 1)).add ht_w3).more fun v => by simp only [addBoard]; omega)).less fun v => by
              by_cases e : v = r <;> simp [addBoard, single, e]
        exact Can.deliver.1 (wall.more fun v => by
          have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have hb := hcov_b3 v
          have hx4 : single D.x₄ 1 v ≤ single D.x₄ 2 v := by by_cases e : v = D.x₄ <;> simp [single, e]
          simp only [addBoard] at hb ⊢; omega)
      · omega
      · -- Cut `(M, y)`: `M4 := Join G M x₄`, `M2 := Join G M h₂`, `Kc := K \ M`, `Kcy := Kc \ {y}`!
        let M4 : V → Prop := Join G M D.x₄
        let M2 : V → Prop := Join G M D.h₂
        let Kc : V → Prop := fun v => D.K v ∧ ¬ M v
        let Kcy : V → Prop := fun v => Kc v ∧ v ≠ y
        have disj_42 : ∀ v, M4 v → ¬ M2 v := fun v a b => hM_nx2 (a.trans b.symm)
        have hKc_conn : ∀ a b, Kc a → Kc b → Join G Kc a b := fun a b ha hb =>
          comp_compl_of_shell_one D.K_conn hshM ha.1 ha.2 hb.1 hb.2
        have hM4_sh : ∀ a b, M4 a → G.adj a b → D.K b → ¬ M4 b → b = y := fun a b ha ab kb nb =>
          hshM a b ha.last ab kb fun mb => nb (ha.tail ab mb)
        have hM2_sh : ∀ a b, M2 a → G.adj a b → D.K b → ¬ M2 b → b = y := fun a b ha ab kb nb =>
          hshM a b ha.last ab kb fun mb => nb (ha.tail ab mb)
        obtain ⟨v_4, jv4, v4y⟩ := reach_unique_shell D.K_conn (fun v j => hM_sub v j.last) (.refl hM_x4) hKy (fun j => hMy j.last) hM4_sh
        obtain ⟨v_2, jv2, v2y⟩ := reach_unique_shell D.K_conn (fun v j => hM_sub v j.last) (.refl hM_h2) hKy (fun j => hMy j.last) hM2_sh
        have hM4_y2 : Can G (onSet M4 ⊞ single D.x₄ 2 ⊞ single y 1) (single y 2) :=
          (((go jv4 v4y (fun j => hMy j.last)).more fun v => by
              by_cases e : v = D.x₄ <;> simp [addBoard, single, M4, e] <;> omega).left (single y 1)).less fun v => by
                by_cases e : v = y <;> simp [addBoard, single, e]
        have w2_M4M2 : Can G (onSet M4 ⊞ single D.x₄ 2 ⊞ single y 1 ⊞ (onSet M2 ⊞ D.P₂)) (single r 1) :=
          ((hM4_y2.left (onSet M2 ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
            ((((Can.move (G.symm v2y)).left (onSet M2 ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
              ((LeafFiveProof.full_win_with_extra D.f₂ jv2.symm).more fun v => by
                simp only [addBoard]; omega))
        have hon_all : ∀ v, onSet M4 v + onSet M2 v + single y 1 v + onSet Kcy v ≤ onSet D.K v := fun v => by
          by_cases a : M4 v
          · have n2 : ¬ M2 v := disj_42 v a
            have ny : v ≠ y := fun e => hMy (e ▸ a.last)
            have nk : ¬ Kcy v := fun k => k.1.2 a.last
            simp [onSet, single, a, n2, ny, nk, hM_sub v a.last]
          · by_cases b : M2 v
            · have ny : v ≠ y := fun e => hMy (e ▸ b.last)
              have nk : ¬ Kcy v := fun k => k.1.2 b.last
              simp [onSet, single, a, b, ny, nk, hM_sub v b.last]
            · by_cases vy : v = y
              · subst v; have nk : ¬ Kcy y := fun k => k.2 rfl
                simp [onSet, single, a, b, nk, hKy]
              · by_cases k : Kcy v
                · simp [onSet, single, a, b, vy, k, k.1.1]
                · simp [onSet, single, a, b, vy, k]
        have h1Kcy : Kcy D.h₁ := ⟨⟨D.K_h₁, hM_nh1⟩, hyh1.symm⟩
        have uw3Kc : Kc u_w3 := ⟨hu_w3, fun m => hM_nw3 u_w3 m uw3⟩
        -- Check `1 ≤ P₁ y` first!
        by_cases p1y : 1 ≤ D.P₁ y
        · have p1y2 : 2 ≤ D.P₁ y := by have := D.f₁.even y; omega
          have w2_p1m2 : Can G (D.P₁ ⊞ onSet M2 ⊞ D.P₂) (single r 1) :=
            (((Can.move (G.symm v2y)).left (onSet M2 ⊞ D.P₂)).more fun v => by
              by_cases e : v = y
              · subst v; simp [addBoard, single]; omega
              · simp [addBoard, single, e]).trans
              ((LeafFiveProof.full_win_with_extra D.f₂ jv2.symm).more fun v => by
                simp only [addBoard]; omega)
          by_cases uy : u_w3 = y
          · subst uy
            have w1 := LeafFiveProof.can_join_door D.f₃.door.1 (hM4_y2.trans (Can.move uw3)) hK3_w3
            exact D.deliver_of_can w1 w2_p1m2 fun v => by
              have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have hb := hcov_b3 v; have ho := hon_all v
              simp only [addBoard] at hb ⊢; omega
          · let C_t : V → Prop := Join G Kcy u_w3
            obtain ⟨z_t, yzt, jzt⟩ := (hKc_conn y u_w3 ⟨hKy, hMy⟩ uw3Kc).leave_last (Ne.symm uy)
            have ztCt : C_t z_t := (jzt.mono fun _ h => h).symm
            have s_w3 : Can G (onSet M4 ⊞ single D.x₄ 2 ⊞ single y 1 ⊞ onSet C_t) (single D.w₃ 1) :=
              (((hM4_y2.trans (Can.move yzt)).left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
                ((go (Join.in_comp ztCt.symm ztCt) uw3 (fun h => nw3K h.last.1.1)).more fun v => by
                  simp only [addBoard, C_t]; omega)
            have w1 := LeafFiveProof.can_join_door D.f₃.door.1 s_w3 hK3_w3
            refine D.deliver_of_can w1 w2_p1m2 fun v => ?_
            have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have hb := hcov_b3 v; have ho := hon_all v
            have hk : onSet C_t v ≤ onSet Kcy v := by
              by_cases a : C_t v
              · simp [onSet, a, a.last]
              · simp [onSet, a]
            simp only [addBoard] at hb ⊢; omega
        -- `P₁ y = 0` → `supp P₁ ⊆ K₁ := Join G Kcy h₁`!
        let K₁ : V → Prop := Join G Kcy D.h₁
        have sP1K1 : ∀ v, 1 ≤ D.P₁ v → K₁ v := fun v hv =>
          (Join.refl h1Kcy).tail (G.symm (D.f₁.near v hv)) ⟨⟨D.sP₁_K v hv, hM_nP1 v hv⟩, fun e => p1y (e ▸ hv)⟩
        by_cases k1w3 : ∃ u, K₁ u ∧ G.adj u D.w₃
        · obtain ⟨u, hu, uw⟩ := k1w3
          obtain ⟨x₁, px₁, _⟩ := LeafFiveProof.full_some_pair D.f₁
          have s1 : Can G (onSet K₁ ⊞ D.P₁) (single D.w₃ 1) := LeafFiveProof.FFFH.comp_send_rim D.P₁ px₁
            (Join.in_comp ((sP1K1 x₁ (by omega)).symm.trans hu) (sP1K1 x₁ (by omega))) uw (fun h => nw3K h.last.1.1)
          have w1 := LeafFiveProof.can_join_door D.f₃.door.1 s1 hK3_w3
          refine D.deliver_of_can w1 w2_M4M2 fun v => ?_
          have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have hb := hcov_b3 v; have ho := hon_all v
          have hk : onSet K₁ v ≤ onSet Kcy v := by
            by_cases a : K₁ v
            · simp [onSet, a, a.last]
            · simp [onSet, a]
          simp only [addBoard] at hb ⊢; omega
        -- BOTH `K₁` and `M2` miss `w₃`! So `win2_no_w3` gives second delivery, and `M4 ⊞ x₄ → y → C_t → w₃` + `a₃, h₃` gives first delivery!
        obtain ⟨z₁, yz1, jz1⟩ := (hKc_conn y D.h₁ ⟨hKy, hMy⟩ ⟨D.K_h₁, hM_nh1⟩).leave_last hyh1
        have z1K1 : K₁ z₁ := (jz1.mono fun _ h => h).symm
        have sP2M2 : ∀ v, 1 ≤ D.P₂ v → M2 v := fun v hv =>
          (Join.refl hM_h2).tail (G.symm (D.f₂.near v hv)) (hM_P2 v hv)
        have exK1 : ∀ a b, K₁ a → G.adj a b → K₁ b ∨ b = y ∨ b = r ∨ D.AllE5 b := fun a b ha ab => by
          by_cases ob : D.O b
          · have kb : D.K b := ha.last.1.1.tail ab ob
            by_cases by' : b = y; · exact .inr (.inl by')
            by_cases mb : M b
            · exact absurd (hshM b a mb (G.symm ab) ha.last.1.1 ha.last.1.2) ha.last.2
            · exact .inl (ha.tail ab ⟨⟨kb, mb⟩, by'⟩)
          · have cb0 : C b = 0 := (D.not_O_iff_zero b).1 ob
            rcases D.only_zero b cb0 with rfl | rfl | rfl | rfl | rfl | rfl
            · exact .inr (.inr (.inl rfl))
            · exact .inr (.inr (.inr (.inl rfl)))
            · exact .inr (.inr (.inr (.inr (.inl rfl))))
            · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
            · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
            · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
        have exM2 : ∀ a b, M2 a → G.adj a b → M2 b ∨ b = y ∨ b = r ∨ D.AllE5 b := fun a b ha ab => by
          by_cases ob : D.O b
          · have kb : D.K b := (hM_sub a ha.last).tail ab ob
            by_cases mb : M b; · exact .inl (ha.tail ab mb)
            · exact .inr (.inl (hshM a b ha.last ab kb mb))
          · have cb0 : C b = 0 := (D.not_O_iff_zero b).1 ob
            rcases D.only_zero b cb0 with rfl | rfl | rfl | rfl | rfl | rfl
            · exact .inr (.inr (.inl rfl))
            · exact .inr (.inr (.inr (.inl rfl)))
            · exact .inr (.inr (.inr (.inr (.inl rfl))))
            · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
            · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
            · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
        have yr' : y ≠ r := fun e => by have := hKy.last; rw [e] at this; simp [O, D.root] at this
        have w2 := win2_no_w3 (K₁ := K₁) (K₂ := M2) (y := y)
          (fun _ j => j.last.1.1) (fun _ j => hM_sub _ j.last) (fun v a b => a.last.1.2 b.last)
          (fun j => j.last.2 rfl) (fun j => hMy j.last) yr' (.refl h1Kcy) (.refl hM_h2)
          (fun _ j => Join.in_comp j.symm j) (fun _ j => Join.in_comp j.symm j)
          sP1K1 sP2M2 exK1 exM2 k1w3 (fun ⟨u, hu, uw⟩ => hM_nw3 u hu.last uw) ⟨z₁, z1K1, yz1⟩ ⟨v_2, jv2.last, G.symm v2y⟩
        by_cases uy : u_w3 = y
        · subst uy
          have w1 := LeafFiveProof.can_join_door D.f₃.door.1 (hM4_y2.trans (Can.move uw3)) hK3_w3
          refine D.deliver_of_can w1 w2 fun v => ?_
          have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have hb := hcov_b3 v; have ho := hon_all v
          have hk : onSet K₁ v ≤ onSet Kcy v := by
            by_cases a : K₁ v
            · simp [onSet, a, a.last]
            · simp [onSet, a]
          simp only [addBoard] at hb ⊢; omega
        · let C_t : V → Prop := Join G Kcy u_w3
          have disj1t : ∀ v, K₁ v → ¬ C_t v := fun v a b => k1w3 ⟨u_w3, a.trans b.symm, uw3⟩
          obtain ⟨z_t, yzt, jzt⟩ := (hKc_conn y u_w3 ⟨hKy, hMy⟩ uw3Kc).leave_last (Ne.symm uy)
          have ztCt : C_t z_t := (jzt.mono fun _ h => h).symm
          have s_w3 : Can G (onSet M4 ⊞ single D.x₄ 2 ⊞ single y 1 ⊞ onSet C_t) (single D.w₃ 1) :=
            (((hM4_y2.trans (Can.move yzt)).left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
              ((go (Join.in_comp ztCt.symm ztCt) uw3 (fun h => nw3K h.last.1.1)).more fun v => by
                simp only [addBoard, C_t]; omega)
          have w1 := LeafFiveProof.can_join_door D.f₃.door.1 s_w3 hK3_w3
          refine D.deliver_of_can w1 w2 fun v => ?_
          have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have hb := hcov_b3 v; have ho := hon_all v
          have hk : onSet C_t v + onSet K₁ v ≤ onSet Kcy v := by
            by_cases a : K₁ v
            · simp [onSet, a, disj1t v a, a.last]
            · by_cases b : C_t v
              · simp [onSet, a, b, b.last]
              · simp [onSet, a, b]
          simp only [addBoard] at hb ⊢; omega
    · -- `¬ Join G (K \ {x₄}) h₁ h₂`: `x₄` separates `K₁, K₂` (and `P₁ x₄ = P₂ x₄ = 0`)!
      let K₁ : V → Prop := Join G K_nx D.h₁
      let K₂ : V → Prop := Join G K_nx D.h₂
      have disj12 : ∀ v, K₁ v → ¬ K₂ v := fun v a b => hj12_nx (a.trans b.symm)
      have h1Knx : K_nx D.h₁ := ⟨D.K_h₁, Ne.symm x4h1_ne⟩
      have h2Knx : K_nx D.h₂ := ⟨D.K_h₂, Ne.symm x4h2_ne⟩
      have sP1K1 : ∀ v, 1 ≤ D.P₁ v → K₁ v := fun v hv =>
        (Join.refl h1Knx).tail (G.symm (D.f₁.near v hv)) ⟨D.sP₁_K v hv, fun e => by rw [e, D.p1x4] at hv; omega⟩
      have sP2K2 : ∀ v, 1 ≤ D.P₂ v → K₂ v := fun v hv =>
        (Join.refl h2Knx).tail (G.symm (D.f₂.near v hv)) ⟨D.sP₂_K v hv, fun e => by rw [e, D.p2x4] at hv; omega⟩
      obtain ⟨z₁, x4z1, jz1⟩ := (D.K_conn D.x₄ D.h₁ x4K D.K_h₁).leave_last x4h1_ne
      obtain ⟨z₂, x4z2, jz2⟩ := (D.K_conn D.x₄ D.h₂ x4K D.K_h₂).leave_last x4h2_ne
      have z1K1 : K₁ z₁ := (jz1.mono fun _ h => h).symm
      have z2K2 : K₂ z₂ := (jz2.mono fun _ h => h).symm
      have hon_x4 : ∀ v, single D.x₄ 1 v + onSet K_nx v ≤ onSet D.K v := fun v => by
        by_cases e : v = D.x₄
        · subst v; simp [onSet, single, K_nx, x4K]
        · by_cases kv : D.K v <;> simp [onSet, single, K_nx, e, kv]
      by_cases k1w3 : ∃ u, K₁ u ∧ G.adj u D.w₃
      · obtain ⟨u, hu, uw⟩ := k1w3
        obtain ⟨x₁, px₁, _⟩ := LeafFiveProof.full_some_pair D.f₁
        have s1 : Can G (onSet K₁ ⊞ D.P₁) (single D.w₃ 1) := LeafFiveProof.FFFH.comp_send_rim D.P₁ px₁
          (Join.in_comp ((sP1K1 x₁ (by omega)).symm.trans hu) (sP1K1 x₁ (by omega))) uw (fun h => nw3K h.last.1)
        have w1 := LeafFiveProof.can_join_door D.f₃.door.1 s1 hK3_w3
        have w2 : Can G (single D.x₄ 2 ⊞ onSet K₂ ⊞ D.P₂) (single r 1) :=
          (((Can.move x4z2).left (onSet K₂ ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
            ((LeafFiveProof.full_win_with_extra D.f₂ (Join.in_comp z2K2.symm z2K2)).more fun v => by
              simp only [addBoard, K₂]; omega)
        refine D.deliver_of_can w1 w2 fun v => ?_
        have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have hb := hcov_b3 v; have ho := hon_x4 v
        have hk : onSet K₁ v + onSet K₂ v ≤ onSet K_nx v := by
          by_cases a : K₁ v
          · simp [onSet, a, disj12 v a, a.last]
          · by_cases b : K₂ v
            · simp [onSet, a, b, b.last]
            · simp [onSet, a, b]
        simp only [addBoard] at hb ⊢; omega
      by_cases k2w3 : ∃ u, K₂ u ∧ G.adj u D.w₃
      · obtain ⟨u, hu, uw⟩ := k2w3
        obtain ⟨x₂, px₂, _⟩ := LeafFiveProof.full_some_pair D.f₂
        have s2 : Can G (onSet K₂ ⊞ D.P₂) (single D.w₃ 1) := LeafFiveProof.FFFH.comp_send_rim D.P₂ px₂
          (Join.in_comp ((sP2K2 x₂ (by omega)).symm.trans hu) (sP2K2 x₂ (by omega))) uw (fun h => nw3K h.last.1)
        have w1 := LeafFiveProof.can_join_door D.f₃.door.1 s2 hK3_w3
        have w2 : Can G (single D.x₄ 2 ⊞ onSet K₁ ⊞ D.P₁) (single r 1) :=
          (((Can.move x4z1).left (onSet K₁ ⊞ D.P₁)).more fun v => by simp only [addBoard]; omega).trans
            ((LeafFiveProof.full_win_with_extra D.f₁ (Join.in_comp z1K1.symm z1K1)).more fun v => by
              simp only [addBoard, K₁]; omega)
        refine D.deliver_of_can w1 w2 fun v => ?_
        have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have hb := hcov_b3 v; have ho := hon_x4 v
        have hk : onSet K₁ v + onSet K₂ v ≤ onSet K_nx v := by
          by_cases a : K₁ v
          · simp [onSet, a, disj12 v a, a.last]
          · by_cases b : K₂ v
            · simp [onSet, a, b, b.last]
            · simp [onSet, a, b]
        simp only [addBoard] at hb ⊢; omega
      -- Both `K₁, K₂` miss `w₃` → `win2_no_w3` gives second delivery!
      have exK1 : ∀ a b, K₁ a → G.adj a b → K₁ b ∨ b = D.x₄ ∨ b = r ∨ D.AllE5 b := fun a b ha ab => by
        by_cases ob : D.O b
        · have kb : D.K b := ha.last.1.tail ab ob
          by_cases bx : b = D.x₄; · exact .inr (.inl bx)
          · exact .inl (ha.tail ab ⟨kb, bx⟩)
        · have cb0 : C b = 0 := (D.not_O_iff_zero b).1 ob
          rcases D.only_zero b cb0 with rfl | rfl | rfl | rfl | rfl | rfl
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inr (.inl rfl)))
          · exact .inr (.inr (.inr (.inr (.inl rfl))))
          · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
      have exK2 : ∀ a b, K₂ a → G.adj a b → K₂ b ∨ b = D.x₄ ∨ b = r ∨ D.AllE5 b := fun a b ha ab => by
        by_cases ob : D.O b
        · have kb : D.K b := ha.last.1.tail ab ob
          by_cases bx : b = D.x₄; · exact .inr (.inl bx)
          · exact .inl (ha.tail ab ⟨kb, bx⟩)
        · have cb0 : C b = 0 := (D.not_O_iff_zero b).1 ob
          rcases D.only_zero b cb0 with rfl | rfl | rfl | rfl | rfl | rfl
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inr (.inl rfl)))
          · exact .inr (.inr (.inr (.inr (.inl rfl))))
          · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
      have x4r : D.x₄ ≠ r := fun e => by have := D.O_x₄; rw [e] at this; simp [O, D.root] at this
      have w2 := win2_no_w3 (K₁ := K₁) (K₂ := K₂) (y := D.x₄)
        (fun _ j => j.last.1) (fun _ j => j.last.1) disj12 (fun j => j.last.2 rfl) (fun j => j.last.2 rfl) x4r
        (.refl h1Knx) (.refl h2Knx) (fun _ j => Join.in_comp j.symm j) (fun _ j => Join.in_comp j.symm j)
        sP1K1 sP2K2 exK1 exK2 k1w3 k2w3 ⟨z₁, z1K1, x4z1⟩ ⟨z₂, z2K2, x4z2⟩
      by_cases ux : u_w3 = D.x₄
      · subst ux
        have w1 := LeafFiveProof.can_join_door D.f₃.door.1 (Can.move uw3) hK3_w3
        refine D.deliver_of_can w1 w2 fun v => ?_
        have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have hb := hcov_b3 v; have ho := hon_x4 v
        have hk : onSet K₁ v + onSet K₂ v ≤ onSet K_nx v := by
          by_cases a : K₁ v
          · simp [onSet, a, disj12 v a, a.last]
          · by_cases b : K₂ v
            · simp [onSet, a, b, b.last]
            · simp [onSet, a, b]
        simp only [addBoard] at hb ⊢; omega
      · let C_t : V → Prop := Join G K_nx u_w3
        have disj1t : ∀ v, K₁ v → ¬ C_t v := fun v a b => k1w3 ⟨u_w3, a.trans b.symm, uw3⟩
        have disj2t : ∀ v, K₂ v → ¬ C_t v := fun v a b => k2w3 ⟨u_w3, a.trans b.symm, uw3⟩
        obtain ⟨z_t, x4zt, jzt⟩ := (D.K_conn D.x₄ u_w3 x4K hu_w3).leave_last (Ne.symm ux)
        have ztCt : C_t z_t := (jzt.mono fun _ h => h).symm
        have s_w3 : Can G (single D.x₄ 2 ⊞ onSet C_t) (single D.w₃ 1) :=
          (((Can.move x4zt).left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
            ((go (Join.in_comp ztCt.symm ztCt) uw3 (fun h => nw3K h.last.1)).more fun v => by
              simp only [addBoard, C_t]; omega)
        have w1 := LeafFiveProof.can_join_door D.f₃.door.1 s_w3 hK3_w3
        refine D.deliver_of_can w1 w2 fun v => ?_
        have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have hb := hcov_b3 v; have ho := hon_x4 v
        have hk : onSet C_t v + onSet K₁ v + onSet K₂ v ≤ onSet K_nx v := by
          by_cases a : C_t v
          · have n1 : ¬ K₁ v := fun h => disj1t v h a
            have n2 : ¬ K₂ v := fun h => disj2t v h a
            simp [onSet, a, n1, n2, a.last]
          · by_cases b : K₁ v
            · simp [onSet, a, b, disj12 v b, b.last]
            · by_cases c : K₂ v
              · simp [onSet, a, b, c, c.last]
              · simp [onSet, a, b, c]
        simp only [addBoard] at hb ⊢; omega
  -- **Step 5: `K` MISSES `w₃`! Prove `∃ u_z, D.K u_z ∧ G.adj u_z D.z` by 2-connectedness at `w₃`!**
  let K_ext : V → Prop := fun v => D.O v ∧ ¬ D.K v ∧ ¬ K₃ v ∧ ∃ u, Join G D.O u v ∧ G.adj D.z u
  have hKz : ∃ u, D.K u ∧ G.adj u D.z := by
    apply Classical.byContradiction; intro nKz
    let Sz : V → Prop := fun v => K₃ v ∨ v = D.z ∨ K_ext v
    have nrSz : ¬ Sz r := fun h => h.elim nr3 (fun h => h.elim D.zr.symm (fun k => by have := k.1; simp [O, D.root] at this))
    obtain ⟨u, t, hu, nt, ut, tw3, _⟩ := cutless_of_two D.conn Sz D.w₃ D.w_ne_r.2.2.1 ⟨D.h₃, .inl (.refl D.O_h₃)⟩ nrSz (fun _ _ => id)
    rcases hu with h3 | rfl | he
    · rcases exK3 u t h3 ut with h | rfl | rfl
      · exact nt (.inl h)
      · exact tw3 rfl
      · exact nt (.inr (.inl rfl))
    · by_cases ot : D.O t
      · by_cases kt : D.K t; · exact nKz ⟨t, kt, G.symm ut⟩
        by_cases k3t : K₃ t; · exact nt (.inl k3t)
        exact nt (.inr (.inr ⟨ot, kt, k3t, t, .refl ot, ut⟩))
      · have ct0 : C t = 0 := (D.not_O_iff_zero t).1 ot
        rcases D.only_zero t ct0 with rfl | rfl | rfl | rfl | rfl | rfl
        · exact noz_r ut
        · exact hzw1 ut
        · exact hzw2 ut
        · exact tw3 rfl
        · exact hzw4 ut
        · exact G.irrefl _ ut
    · obtain ⟨u0, ju0, zu0⟩ := he.2.2.2
      by_cases ot : D.O t
      · have jut : Join G D.O u0 t := ju0.tail ut ot
        have nkt : ¬ D.K t := fun kt => he.2.1 (kt.trans (Join.refl he.1 |>.tail ut ot).symm)
        have nk3t : ¬ K₃ t := fun k3t => he.2.2.1 (k3t.trans (Join.refl he.1 |>.tail ut ot).symm)
        exact nt (.inr (.inr ⟨ot, nkt, nk3t, u0, jut, zu0⟩))
      · have ct0 : C t = 0 := (D.not_O_iff_zero t).1 ot
        have nku0 : ¬ D.K u0 := fun k => he.2.1 (k.trans ju0)
        have nk3u0 : ¬ K₃ u0 := fun k => he.2.2.1 (k.trans ju0)
        rcases D.only_zero t ct0 with et | ew1 | ew2 | ew3 | ew4 | ez
        · subst t; exact hex_hit ⟨u0, u, r, ju0.first, nku0, nk3u0, zu0, ju0, ut, .inl rfl⟩
        · subst t; exact hex_hit ⟨u0, u, D.w₁, ju0.first, nku0, nk3u0, zu0, ju0, ut, .inr (.inl rfl)⟩
        · subst t; exact hex_hit ⟨u0, u, D.w₂, ju0.first, nku0, nk3u0, zu0, ju0, ut, .inr (.inr (.inl rfl))⟩
        · exact tw3 ew3
        · subst t; exact hex_hit ⟨u0, u, D.w₄, ju0.first, nku0, nk3u0, zu0, ju0, ut, .inr (.inr (.inr rfl))⟩
        · exact nt (.inr (.inl ez))
  -- **Step 5b: Clear `K ~ r` (`∃ u, K u ∧ G.adj u r`) cleanly using `K₃ → z (2)` + `L4` + `x₄`!**
  by_cases hKr : ∃ u, D.K u ∧ G.adj u r
  · obtain ⟨u_z, huzK, uz_z⟩ := hKz
    obtain ⟨u_r, hurK, ur_r⟩ := hKr
    have nrK : ¬ D.K r := fun h => by have := h.last; simp [O, D.root] at this
    have hK3_uz : Can G (onSet K₃ ⊞ D.P₃) (single u_z 1) := hK3_z2.trans (Can.move (G.symm uz_z))
    have close_uz_h1_r : ∀ (D' : FFFHs G r C), D'.K u_r → G.adj D.z D'.h₁ →
        (∀ v, (onSet K₃ ⊞ D.P₃) v + onSet D'.K v + D'.P₁ v + D'.P₂ v + single D'.x₄ 2 v ≤ C v) →
        Delivers G C r 2 := by
      intro D' hur' zh1 hcov'
      have h1_4 : Can G (onSet K₃ ⊞ D.P₃ ⊞ D'.P₁ ⊞ single D'.h₁ 1) (single D'.h₁ 4) :=
        (((hK3_z2.trans (Can.move zh1)).add ((Can.deliver.2 D'.f₁.two).add (Can.refl (G := G) (single D'.h₁ 1)))).more fun v => by
          simp only [addBoard]; omega).less fun v => by by_cases e : v = D'.h₁ <;> simp [addBoard, single, e]
      let Kr : V → Prop := fun v => D'.K v ∧ v ≠ D'.h₁
      have h2Kr : Kr D'.h₂ := ⟨D'.K_h₂, D'.dh₁₂.symm⟩
      have urKr : Kr u_r := ⟨hur', fun e => D'.h₁_nr (e ▸ ur_r)⟩
      have nrKr : ¬ Kr r := fun h => by have := h.1.last; simp [O, D'.root] at this
      have sP2Kr : ∀ v, 1 ≤ D'.P₂ v → Kr v := fun v hv =>
        ⟨D'.sP₂_K v hv, fun e => by have hle := D'.f₂.le D'.h₁; have hev := D'.f₂.even D'.h₁; rw [D'.f₁.hub] at hle; rw [e] at hv; omega⟩
      have hon1 : ∀ v, single D'.h₁ 1 v + onSet Kr v ≤ onSet D'.K v := fun v => by
        by_cases e : v = D'.h₁
        · subst v; simp [onSet, single, Kr, D'.K_h₁]
        · by_cases kv : D'.K v <;> simp [onSet, single, Kr, e, kv]
      by_cases hj2r : Join G Kr D'.h₂ u_r
      · obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair D'.f₂
        have w2 := LeafFiveProof.FFFH.comp_send_rim D'.P₂ px₂ (((Join.refl (sP2Kr x₂ (by omega))).tail x₂h₂ h2Kr).trans hj2r) ur_r nrKr
        exact D'.deliver_of_can (h1_4.trans (Can.deliver.2 (hub_four_delivers D'.f₁.hw D'.f₁.door.1))) w2 fun v => by
          have hc := hcov' v; have ho := hon1 v; simp only [addBoard] at hc ⊢; omega
      · let C₂ : V → Prop := Join G Kr D'.h₂
        let Cr : V → Prop := Join G Kr u_r
        have disj2r : ∀ v, C₂ v → ¬ Cr v := fun v a b => hj2r (a.trans b.symm)
        obtain ⟨z₂, h1z2, jz2⟩ := (D'.K_conn D'.h₁ D'.h₂ D'.K_h₁ D'.K_h₂).leave_last D'.dh₁₂
        obtain ⟨z_r, h1zr, jzr⟩ := (D'.K_conn D'.h₁ u_r D'.K_h₁ hur').leave_last urKr.2.symm
        have z2C2 : C₂ z₂ := (jz2.mono fun _ h => h).symm
        have zrCr : Cr z_r := (jzr.mono fun _ h => h).symm
        have w1_c2 : Can G (onSet C₂ ⊞ D'.P₂ ⊞ single D'.h₁ 2) (single r 1) :=
          (((Can.move h1z2).left (onSet C₂ ⊞ D'.P₂)).more fun v => by simp only [addBoard]; omega).trans
            ((LeafFiveProof.full_win_with_extra D'.f₂ (Join.in_comp z2C2.symm z2C2)).more fun v => by
              simp only [addBoard, C₂]; omega)
        have w2_cr : Can G (onSet Cr ⊞ single D'.h₁ 2) (single r 1) :=
          (((Can.move h1zr).left (onSet Cr)).more fun v => by simp only [addBoard]; omega).trans
            ((go (Join.in_comp zrCr.symm zrCr) ur_r (fun h => nrKr h.last)).more fun v => by
              simp only [addBoard, Cr]; omega)
        have wall : Can G ((onSet K₃ ⊞ D.P₃ ⊞ D'.P₁ ⊞ single D'.h₁ 1) ⊞ (onSet C₂ ⊞ D'.P₂) ⊞ onSet Cr) (single r 2) :=
          (((h1_4.less (U := single D'.h₁ 2 ⊞ single D'.h₁ 2) fun v => by
              by_cases e : v = D'.h₁ <;> simp [addBoard, single, e]).left ((onSet C₂ ⊞ D'.P₂) ⊞ onSet Cr)).more fun v => by
                simp only [addBoard]; omega).trans
            (((w1_c2.add w2_cr).more fun v => by simp only [addBoard]; omega).less fun v => by
              by_cases e : v = r <;> simp [addBoard, single, e])
        refine Can.deliver.1 (wall.more fun v => ?_)
        have hc := hcov' v; have ho := hon1 v
        have hk : onSet C₂ v + onSet Cr v ≤ onSet Kr v := by
          by_cases a : C₂ v
          · simp [onSet, a, disj2r v a, a.last]
          · by_cases b : Cr v
            · simp [onSet, a, b, b.last]
            · simp [onSet, a, b]
        simp only [addBoard] at hc ⊢; omega
    by_cases uh1 : u_z = D.h₁
    · subst uh1
      exact close_uz_h1_r D hurK (G.symm uz_z) fun v => by
        have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; simp only [addBoard]; omega
    by_cases uh2 : u_z = D.h₂
    · subst uh2
      have hKeq : ∀ v, D.swap12.K v ↔ D.K v := fun v => ⟨fun j => D.j12.trans j, fun j => D.j12.symm.trans j⟩
      exact close_uz_h1_r D.swap12 ((hKeq u_r).2 hurK) (G.symm uz_z) fun v => by
        have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv
        have hon : onSet D.swap12.K v = onSet D.K v := by by_cases kv : D.K v <;> simp [onSet, hKeq v, kv]
        change (onSet K₃ ⊞ D.P₃) v + onSet D.swap12.K v + D.P₂ v + D.P₁ v + single D.x₄ 2 v ≤ C v
        rw [hon]; simp only [addBoard]; omega
    let K_nu : V → Prop := fun v => D.K v ∧ v ≠ u_z
    by_cases hj12_nu : Join G K_nu D.h₁ D.h₂
    · rcases menger_hub_exit_four_r D.K_conn D.f₁ D.f₂ D.dh₁₂ D.K_h₁ D.K_h₂ D.sP₁_K D.sP₂_K
          huzK uh1 uh2 hj12_nu nrK ⟨u_r, hurK, ur_r⟩ D.h₁_nr D.h₂_nr with
        w_r2 | ⟨M, _, y, _, hM_sub, hM_nh1, _, hM_nP1, hM_h2, hM_P2, hM_u, hM_nr,
            hKy, hMy, hyh1, hyh2, hshM, hM_nu2, _⟩
      · exact Can.deliver.1 (((hK3_uz.left (onSet D.K ⊞ D.P₁ ⊞ D.P₂)).trans
          ((Can.deliver.2 w_r2).more fun v => by simp only [addBoard]; omega)).more fun v => by
            have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; simp only [addBoard]; omega)
      · let Mu : V → Prop := Join G M u_z
        let M2 : V → Prop := Join G M D.h₂
        let Kc : V → Prop := fun v => D.K v ∧ ¬ M v
        let Kcy : V → Prop := fun v => Kc v ∧ v ≠ y
        have disj_u2 : ∀ v, Mu v → ¬ M2 v := fun v a b => hM_nu2 (a.trans b.symm)
        have hKc_conn : ∀ a b, Kc a → Kc b → Join G Kc a b := fun a b ha hb =>
          comp_compl_of_shell_one D.K_conn hshM ha.1 ha.2 hb.1 hb.2
        have hMu_sh : ∀ a b, Mu a → G.adj a b → D.K b → ¬ Mu b → b = y := fun a b ha ab kb nb =>
          hshM a b ha.last ab kb fun mb => nb (ha.tail ab mb)
        have hM2_sh : ∀ a b, M2 a → G.adj a b → D.K b → ¬ M2 b → b = y := fun a b ha ab kb nb =>
          hshM a b ha.last ab kb fun mb => nb (ha.tail ab mb)
        obtain ⟨v_u, jvu, vuy⟩ := reach_unique_shell D.K_conn (fun v j => hM_sub v j.last) (.refl hM_u) hKy (fun j => hMy j.last) hMu_sh
        obtain ⟨v_2, jv2, v2y⟩ := reach_unique_shell D.K_conn (fun v j => hM_sub v j.last) (.refl hM_h2) hKy (fun j => hMy j.last) hM2_sh
        have hK3_y2 : Can G (onSet K₃ ⊞ D.P₃ ⊞ onSet Mu ⊞ single y 1) (single y 2) :=
          (((hK3_uz.left (onSet Mu)).more fun v => by simp only [addBoard]; omega).trans
            ((go jvu vuy (fun j => hMy j.last)).more fun v => by simp only [addBoard, Mu]; omega) |>.left (single y 1)).less fun v => by
              by_cases e : v = y <;> simp [addBoard, single, e]
        have w2_M2 : Can G (onSet K₃ ⊞ D.P₃ ⊞ onSet Mu ⊞ single y 1 ⊞ (onSet M2 ⊞ D.P₂)) (single r 1) :=
          ((hK3_y2.left (onSet M2 ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
            ((((Can.move (G.symm v2y)).left (onSet M2 ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
              ((LeafFiveProof.full_win_with_extra D.f₂ jv2.symm).more fun v => by
                simp only [addBoard]; omega))
        have hon_all : ∀ v, onSet Mu v + onSet M2 v + single y 1 v + onSet Kcy v ≤ onSet D.K v := fun v => by
          by_cases a : Mu v
          · have n2 : ¬ M2 v := disj_u2 v a
            have ny : v ≠ y := fun e => hMy (e ▸ a.last)
            have nk : ¬ Kcy v := fun k => k.1.2 a.last
            simp [onSet, single, a, n2, ny, nk, hM_sub v a.last]
          · by_cases b : M2 v
            · have ny : v ≠ y := fun e => hMy (e ▸ b.last)
              have nk : ¬ Kcy v := fun k => k.1.2 b.last
              simp [onSet, single, a, b, ny, nk, hM_sub v b.last]
            · by_cases vy : v = y
              · subst v; have nk : ¬ Kcy y := fun k => k.2 rfl
                simp [onSet, single, a, b, nk, hKy]
              · by_cases k : Kcy v
                · simp [onSet, single, a, b, vy, k, k.1.1]
                · simp [onSet, single, a, b, vy, k]
        have h1Kcy : Kcy D.h₁ := ⟨⟨D.K_h₁, hM_nh1⟩, hyh1.symm⟩
        have urKc : Kc u_r := ⟨hurK, fun m => hM_nr u_r m ur_r⟩
        -- Build `Cr` (`Join G Kcy u_r` if `u_r ≠ y`, else empty) + `y → r` step:
        by_cases p1y : 1 ≤ D.P₁ y
        · have p1y2 : 2 ≤ D.P₁ y := by have := D.f₁.even y; omega
          have w2_p1 : Can G (D.P₁ ⊞ onSet M2 ⊞ D.P₂) (single r 1) :=
            (((Can.move (G.symm v2y)).left (onSet M2 ⊞ D.P₂)).more fun v => by
              by_cases e : v = y
              · subst v; simp [addBoard, single]; omega
              · simp [addBoard, single, e]).trans
              ((LeafFiveProof.full_win_with_extra D.f₂ jv2.symm).more fun v => by
                simp only [addBoard]; omega)
          by_cases uy : u_r = y
          · subst uy
            exact D.deliver_of_can (hK3_y2.trans (Can.move ur_r)) w2_p1 fun v => by
              have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have ho := hon_all v; simp only [addBoard]; omega
          · let Cr : V → Prop := Join G Kcy u_r
            obtain ⟨z_r, yzr, jzr⟩ := (hKc_conn y u_r ⟨hKy, hMy⟩ urKc).leave_last (Ne.symm uy)
            have zrCr : Cr z_r := (jzr.mono fun _ h => h).symm
            have w1 : Can G (onSet K₃ ⊞ D.P₃ ⊞ onSet Mu ⊞ single y 1 ⊞ onSet Cr) (single r 1) :=
              (((hK3_y2.trans (Can.move yzr)).left (onSet Cr)).more fun v => by simp only [addBoard]; omega).trans
                ((go (Join.in_comp zrCr.symm zrCr) ur_r (fun h => nrK h.last.1.1)).more fun v => by
                  simp only [addBoard, Cr]; omega)
            refine D.deliver_of_can w1 w2_p1 fun v => ?_
            have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have ho := hon_all v
            have hk : onSet Cr v ≤ onSet Kcy v := by
              by_cases a : Cr v
              · simp [onSet, a, a.last]
              · simp [onSet, a]
            simp only [addBoard]; omega
        let K₁ : V → Prop := Join G Kcy D.h₁
        have sP1K1 : ∀ v, 1 ≤ D.P₁ v → K₁ v := fun v hv =>
          (Join.refl h1Kcy).tail (G.symm (D.f₁.near v hv)) ⟨⟨D.sP₁_K v hv, hM_nP1 v hv⟩, fun e => p1y (e ▸ hv)⟩
        by_cases k1r : ∃ u, K₁ u ∧ G.adj u r
        · obtain ⟨u, hu, ur⟩ := k1r
          obtain ⟨x₁, px₁, _⟩ := LeafFiveProof.full_some_pair D.f₁
          have w1 : Can G (onSet K₁ ⊞ D.P₁) (single r 1) := LeafFiveProof.FFFH.comp_send_rim D.P₁ px₁
            (Join.in_comp ((sP1K1 x₁ (by omega)).symm.trans hu) (sP1K1 x₁ (by omega))) ur (fun h => nrK h.last.1.1)
          refine D.deliver_of_can w1 w2_M2 fun v => ?_
          have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have ho := hon_all v
          have hk : onSet K₁ v ≤ onSet Kcy v := by
            by_cases a : K₁ v
            · simp [onSet, a, a.last]
            · simp [onSet, a]
          simp only [addBoard]; omega
        -- `K₁` misses `r`, so `u_r ∉ K₁`! Let `Cr` be `Join G Kcy u_r` (if `u_r ≠ y`) or `False` (if `u_r = y`),
        -- so `onSet Cr ⊞ single y 2 → r (1)`!
        let Cr : V → Prop := fun v => u_r ≠ y ∧ Join G Kcy u_r v
        have disj1r : ∀ v, K₁ v → ¬ Cr v := fun v a b => k1r ⟨u_r, a.trans b.2.symm, ur_r⟩
        have h_y2_Cr_r : Can G (single y 2 ⊞ onSet Cr) (single r 1) := by
          by_cases uy : u_r = y
          · subst uy; exact (Can.move ur_r).more fun v => by simp only [addBoard]; omega
          · obtain ⟨z_r, yzr, jzr⟩ := (hKc_conn y u_r ⟨hKy, hMy⟩ urKc).leave_last (Ne.symm uy)
            have zrCr : Join G Kcy u_r z_r := (jzr.mono fun _ h => h).symm
            exact (((Can.move yzr).left (onSet Cr)).more fun v => by simp only [addBoard]; omega).trans
              ((go ((Join.in_comp zrCr.symm zrCr).mono (Q := Cr) fun _ h => ⟨uy, h⟩) ur_r (fun h => nrK h.2.last.1.1)).more fun v => by
                simp only [addBoard, Cr]; omega)
        have w1_k3r : Can G (onSet K₃ ⊞ D.P₃ ⊞ onSet Mu ⊞ single y 1 ⊞ onSet Cr) (single r 1) :=
          ((hK3_y2.left (onSet Cr)).more fun v => by simp only [addBoard]; omega).trans h_y2_Cr_r
        have hon_1r : ∀ v, onSet K₁ v + onSet Cr v ≤ onSet Kcy v := fun v => by
          by_cases a : K₁ v
          · simp [onSet, a, disj1r v a, a.last]
          · by_cases b : Cr v
            · simp [onSet, a, b, b.2.last]
            · simp [onSet, a, b]
        -- Now locate `x₄`!
        by_cases x4K1 : K₁ D.x₄
        · have w2 : Can G (onSet K₁ ⊞ D.P₁ ⊞ single D.x₄ 2) (single r 1) :=
            (LeafFiveProof.full_win_with_extra D.f₁ (Join.in_comp x4K1.symm x4K1)).more fun v => by
              by_cases e : v = D.x₄ <;> simp [addBoard, single, K₁, e] <;> omega
          exact D.deliver_of_can w1_k3r w2 fun v => by
            have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have ho := hon_all v; have h1r := hon_1r v
            simp only [addBoard]; omega
        by_cases x4M2 : M2 D.x₄
        · have w2 : Can G (onSet M2 ⊞ D.P₂ ⊞ single D.x₄ 2) (single r 1) :=
            (LeafFiveProof.full_win_with_extra D.f₂ (Join.in_comp x4M2.symm x4M2)).more fun v => by
              by_cases e : v = D.x₄ <;> simp [addBoard, single, M2, e] <;> omega
          exact D.deliver_of_can w1_k3r w2 fun v => by
            have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have ho := hon_all v; have h1r := hon_1r v
            simp only [addBoard]; omega
        by_cases x4y : D.x₄ = y
        · have w1 : Can G (single D.x₄ 2 ⊞ onSet Cr) (single r 1) := x4y ▸ h_y2_Cr_r
          exact D.deliver_of_can w1 w2_M2 fun v => by
            have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have ho := hon_all v; have h1r := hon_1r v
            simp only [addBoard]; omega
        by_cases x4Cr : Cr D.x₄
        · have w1 : Can G (onSet Cr ⊞ single D.x₄ 2) (single r 1) :=
            (go ((Join.in_comp x4Cr.2.symm x4Cr.2).mono (Q := Cr) fun _ h => ⟨x4Cr.1, h⟩) ur_r (fun h => nrK h.2.last.1.1)).more fun v => by
              by_cases e : v = D.x₄ <;> simp [addBoard, single, Cr, e] <;> omega
          exact D.deliver_of_can w1 w2_M2 fun v => by
            have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have ho := hon_all v; have h1r := hon_1r v
            simp only [addBoard]; omega
        -- `x₄ ∉ K₁ ∪ M2 ∪ {y} ∪ Cr`: split `M D.x₄` vs `Kc D.x₄`!
        have h_x4_y1 : ∃ S4 : V → Prop, (∀ v, S4 v → D.K v ∧ v ≠ y ∧ ¬ K₁ v ∧ ¬ M2 v ∧ ¬ Cr v) ∧
            Can G (onSet S4 ⊞ single D.x₄ 2) (single y 1) := by
          by_cases xm : M D.x₄
          · let M4' : V → Prop := Join G M D.x₄
            have disj42' : ∀ v, M4' v → ¬ M2 v := fun v a b => x4M2 (b.trans a.symm)
            have hM4'_sh : ∀ a b, M4' a → G.adj a b → D.K b → ¬ M4' b → b = y := fun a b ha ab kb nb =>
              hshM a b ha.last ab kb fun mb => nb (ha.tail ab mb)
            obtain ⟨v4, jv4, v4y⟩ := reach_unique_shell D.K_conn (fun v j => hM_sub v j.last) (.refl xm) hKy (fun j => hMy j.last) hM4'_sh
            refine ⟨M4', fun v hv => ⟨hM_sub v hv.last, fun e => hMy (e ▸ hv.last),
              fun k1 => k1.last.1.2 hv.last, disj42' v hv, fun cr => cr.2.last.1.2 hv.last⟩,
              (go jv4 v4y (fun h => hMy h.last)).more fun v => by
                by_cases e : v = D.x₄
                · subst v; simp only [addBoard, onSet, single, if_pos (Join.refl xm : M4' D.x₄), if_true]; omega
                · simp only [addBoard, onSet, single, if_neg e]; change onSet M4' v + 0 ≤ onSet M4' v + 0; omega⟩
          · let C4 : V → Prop := Join G Kcy D.x₄
            have x4Kcy : Kcy D.x₄ := ⟨⟨x4K, xm⟩, x4y⟩
            have dj41 : ∀ v, C4 v → ¬ K₁ v := fun v a b => x4K1 (b.trans a.symm)
            have dj4r : ∀ v, C4 v → ¬ Cr v := fun v a b => x4Cr ⟨b.1, b.2.trans a.symm⟩
            obtain ⟨v4, jv4, v4y⟩ := (hKc_conn D.x₄ y ⟨x4K, xm⟩ ⟨hKy, hMy⟩).hit_first x4y
            refine ⟨C4, fun v hv => ⟨hv.last.1.1, hv.last.2, dj41 v hv, fun m2 => hv.last.1.2 m2.last, dj4r v hv⟩,
              (go (Join.in_comp (jv4.mono fun _ h => h) (.refl x4Kcy)) v4y (fun h => h.last.2 rfl)).more fun v => by
                by_cases e : v = D.x₄
                · subst v; simp only [addBoard, onSet, single, if_true]; dsimp only [C4, Kcy]; omega
                · simp only [addBoard, onSet, single, if_neg e]; dsimp only [C4, Kcy]; omega⟩
        obtain ⟨S4, hS4_sub, hS4_y1⟩ := h_x4_y1
        have w1_x4r : Can G (onSet S4 ⊞ single D.x₄ 2 ⊞ single y 1 ⊞ onSet Cr) (single r 1) :=
          (((hS4_y1.left (single y 1)).less (U := single y 2) fun v => by
            by_cases e : v = y <;> simp [addBoard, single, e]).left (onSet Cr) |>.more fun v => by
              simp only [addBoard]; omega).trans h_y2_Cr_r
        have hon_S4 : ∀ v, onSet S4 v + single y 1 v + onSet Cr v + onSet K₁ v + onSet M2 v ≤ onSet D.K v := fun v => by
          by_cases s : S4 v
          · have hs := hS4_sub v s
            simp [onSet, single, s, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2, hs.1]
          · by_cases vy : v = y
            · subst v; have n1 : ¬ K₁ y := fun k => k.last.2 rfl
              have n2 : ¬ M2 y := fun m => hMy m.last
              have nr' : ¬ Cr y := fun c => c.2.last.2 rfl
              simp [onSet, single, s, n1, n2, nr', hKy]
            · by_cases cr : Cr v
              · have n1 : ¬ K₁ v := fun k => disj1r v k cr
                have n2 : ¬ M2 v := fun m => cr.2.last.1.2 m.last
                simp [onSet, single, s, vy, cr, n1, n2, cr.2.last.1.1]
              · by_cases k1 : K₁ v
                · have n2 : ¬ M2 v := fun m => k1.last.1.2 m.last
                  simp [onSet, single, s, vy, cr, k1, n2, k1.last.1.1]
                · by_cases m2 : M2 v
                  · simp [onSet, single, s, vy, cr, k1, m2, hM_sub v m2.last]
                  · simp [onSet, single, s, vy, cr, k1, m2]
        -- Check `K₁ ~ z` or `M2 ~ z`, else `two_full_win_rest_4` on `K₁ ∪ M2`!
        by_cases k1z : ∃ u, K₁ u ∧ G.adj u D.z
        · obtain ⟨u, hu, uz⟩ := k1z
          have w2 : Can G (onSet K₃ ⊞ D.P₃ ⊞ (onSet K₁ ⊞ D.P₁)) (single r 1) :=
            (((hK3_z2.trans (Can.move (G.symm uz))).left (onSet K₁ ⊞ D.P₁)).more fun v => by simp only [addBoard]; omega).trans
              ((LeafFiveProof.full_win_with_extra D.f₁ (Join.in_comp hu.symm hu)).more fun v => by
                simp only [addBoard, K₁]; omega)
          exact D.deliver_of_can w1_x4r w2 fun v => by
            have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have ho := hon_S4 v; simp only [addBoard]; omega
        by_cases m2z : ∃ u, M2 u ∧ G.adj u D.z
        · obtain ⟨u, hu, uz⟩ := m2z
          have w2 : Can G (onSet K₃ ⊞ D.P₃ ⊞ (onSet M2 ⊞ D.P₂)) (single r 1) :=
            (((hK3_z2.trans (Can.move (G.symm uz))).left (onSet M2 ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
              ((LeafFiveProof.full_win_with_extra D.f₂ (Join.in_comp hu.symm hu)).more fun v => by
                simp only [addBoard, M2]; omega)
          exact D.deliver_of_can w1_x4r w2 fun v => by
            have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have ho := hon_S4 v; simp only [addBoard]; omega
        -- Neither `K₁` nor `M2` touches `z` → `two_full_win_rest_4` on `K₁ ∪ M2`!
        let KM : V → Prop := fun v => K₁ v ∨ M2 v
        obtain ⟨z₁, yz1, jz1⟩ := (hKc_conn y D.h₁ ⟨hKy, hMy⟩ ⟨D.K_h₁, hM_nh1⟩).leave_last hyh1
        have z1K1 : K₁ z₁ := (jz1.mono fun _ h => h).symm
        have yr' : y ≠ r := fun e => nrK (e ▸ hKy)
        have w2 : Can G (onSet KM ⊞ D.P₁ ⊞ D.P₂) (single r 1) := by
          refine D.two_full_win_rest_4 (c := y) (fun _ h => h.elim (fun j => j.last.1.1) (fun j => hM_sub _ j.last))
            (fun h => h.elim (fun j => j.last.2 rfl) (fun j => hMy j.last)) yr'
            (.inl (.refl h1Kcy)) (.inr (.refl hM_h2))
            (fun v hv => .inl (sP1K1 v hv))
            (fun v hv => .inr ((Join.refl hM_h2).tail (G.symm (D.f₂.near v hv)) (hM_P2 v hv)))
            (fun u v hu uv => ?_)
            ⟨z₁, (Join.in_comp z1K1 (.refl h1Kcy)).mono fun _ h => .inl h, G.symm yz1⟩
            ⟨v_2, jv2.mono fun _ h => .inr h, G.symm v2y⟩
          by_cases ov : D.O v
          · rcases hu with j1 | j2
            · have kv : D.K v := j1.last.1.1.tail uv ov
              by_cases vy : v = y; · exact .inr (.inl vy)
              by_cases mv : M v
              · exact absurd (hshM v u mv (G.symm uv) j1.last.1.1 j1.last.1.2) j1.last.2
              · exact .inl (.inl (j1.tail uv ⟨⟨kv, mv⟩, vy⟩))
            · have kv : D.K v := (hM_sub u j2.last).tail uv ov
              by_cases mv : M v; · exact .inl (.inr (j2.tail uv mv))
              · exact .inr (.inl (hshM u v j2.last uv kv mv))
          · have cv0 : C v = 0 := (D.not_O_iff_zero v).1 ov
            rcases D.only_zero v cv0 with rfl | rfl | rfl | rfl | rfl | rfl
            · exact .inr (.inr (.inl rfl))
            · exact .inr (.inr (.inr (.inl rfl)))
            · exact .inr (.inr (.inr (.inr (.inl rfl))))
            · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
            · exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))
            · exact hu.elim (fun j => absurd ⟨u, j, uv⟩ k1z) (fun j => absurd ⟨u, j, uv⟩ m2z)
        refine D.deliver_of_can w1_x4r w2 fun v => ?_
        have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have ho := hon_S4 v
        have hkm : onSet KM v ≤ onSet K₁ v + onSet M2 v := by
          by_cases a : K₁ v <;> by_cases b : M2 v <;> simp [KM, onSet, a, b]
        simp only [addBoard]; omega
    · -- `¬ Join G (K \ {u_z}) h₁ h₂` with `K ~ r`!
      let K₁ : V → Prop := Join G K_nu D.h₁
      let K₂ : V → Prop := Join G K_nu D.h₂
      have disj12 : ∀ v, K₁ v → ¬ K₂ v := fun v a b => hj12_nu (a.trans b.symm)
      have h1Knu : K_nu D.h₁ := ⟨D.K_h₁, Ne.symm uh1⟩
      have h2Knu : K_nu D.h₂ := ⟨D.K_h₂, Ne.symm uh2⟩
      obtain ⟨z₁, uzz1, jz1⟩ := (D.K_conn u_z D.h₁ huzK D.K_h₁).leave_last uh1
      obtain ⟨z₂, uzz2, jz2⟩ := (D.K_conn u_z D.h₂ huzK D.K_h₂).leave_last uh2
      have z1K1 : K₁ z₁ := (jz1.mono fun _ h => h).symm
      have z2K2 : K₂ z₂ := (jz2.mono fun _ h => h).symm
      have hK3_uz2 : Can G (onSet K₃ ⊞ D.P₃ ⊞ single u_z 1) (single u_z 2) :=
        (hK3_uz.left (single u_z 1)).less fun v => by by_cases e : v = u_z <;> simp [addBoard, single, e]
      have hon_u : ∀ v, single u_z 1 v + onSet K_nu v ≤ onSet D.K v := fun v => by
        by_cases e : v = u_z
        · subst v; simp [onSet, single, K_nu, huzK]
        · by_cases kv : D.K v <;> simp [onSet, single, K_nu, e, kv]
      have close_uz_P_r : ∀ (D' : FFFHs G r C) (huz' : D'.K u_z) (uh1' : u_z ≠ D'.h₁) (uh2' : u_z ≠ D'.h₂)
          (p1u : 1 ≤ D'.P₁ u_z) (hur' : D'.K u_r)
          (hj12' : ¬ Join G (fun v => D'.K v ∧ v ≠ u_z) D'.h₁ D'.h₂)
          (hcov' : ∀ v, (onSet K₃ ⊞ D.P₃) v + onSet D'.K v + D'.P₁ v + D'.P₂ v + single D'.x₄ 2 v ≤ C v),
          Delivers G C r 2 := by
        intro D' huz' uh1' uh2' p1u hur' hj12' hcov'
        let Knu' : V → Prop := fun v => D'.K v ∧ v ≠ u_z
        let K2' : V → Prop := Join G Knu' D'.h₂
        have p1u2 : 2 ≤ D'.P₁ u_z := by have := D'.f₁.even u_z; omega
        obtain ⟨z2', uzz2', jz2'⟩ := (D'.K_conn u_z D'.h₂ huz' D'.K_h₂).leave_last uh2'
        have z2K2' : K2' z2' := (jz2'.mono fun _ h => h).symm
        have w2_p1K2 : Can G (D'.P₁ ⊞ onSet K2' ⊞ D'.P₂) (single r 1) :=
          (((Can.move uzz2').left (onSet K2' ⊞ D'.P₂)).more fun v => by
            by_cases e : v = u_z
            · subst v; simp [addBoard, single]; omega
            · simp [addBoard, single, e]).trans
            ((LeafFiveProof.full_win_with_extra D'.f₂ (Join.in_comp z2K2'.symm z2K2')).more fun v => by
              simp only [addBoard, K2']; omega)
        have hon' : ∀ v, single u_z 1 v + onSet Knu' v ≤ onSet D'.K v := fun v => by
          by_cases e : v = u_z
          · subst v; simp [onSet, single, Knu', huz']
          · by_cases kv : D'.K v <;> simp [onSet, single, Knu', e, kv]
        by_cases uru : u_r = u_z
        · subst uru
          refine D'.deliver_of_can (hK3_uz2.trans (Can.move ur_r)) w2_p1K2 fun v => ?_
          have hc := hcov' v; have ho := hon' v
          have hk : onSet K2' v ≤ onSet Knu' v := by
            by_cases a : K2' v
            · simp [onSet, a, a.last]
            · simp [onSet, a]
          simp only [addBoard] at hc ⊢; omega
        · by_cases ur2 : K2' u_r
          · have h1_4 : Can G (onSet K₃ ⊞ D.P₃ ⊞ single u_z 1 ⊞ D'.P₁ ⊞ single D'.h₁ 1) (single D'.h₁ 4) :=
              (((hK3_uz2.trans (Can.move (D'.f₁.near u_z p1u))).add ((Can.deliver.2 D'.f₁.two).add (Can.refl (G := G) (single D'.h₁ 1)))).more fun v => by
                simp only [addBoard]; omega).less fun v => by by_cases e : v = D'.h₁ <;> simp [addBoard, single, e]
            have w2 : Can G (onSet K2' ⊞ D'.P₂) (single r 1) :=
              (((Can.deliver.2 D'.f₂.two).left (onSet K2')).more fun v => by simp only [addBoard]; omega).trans
                ((go (Join.in_comp ur2 (.refl ⟨D'.K_h₂, Ne.symm uh2'⟩)) ur_r (fun h => by have := h.last.1.last; simp [O, D'.root] at this)).more fun v => by
                  by_cases e : v = D'.h₂
                  · subst v; simp only [addBoard, onSet, single, if_pos (Join.refl (⟨D'.K_h₂, Ne.symm uh2'⟩ : Knu' D'.h₂) : K2' D'.h₂), if_true]; omega
                  · simp only [addBoard, onSet, single, if_neg e]; change onSet K2' v + 0 ≤ 0 + onSet K2' v; omega)
            refine D'.deliver_of_can (h1_4.trans (Can.deliver.2 (hub_four_delivers D'.f₁.hw D'.f₁.door.1))) w2 fun v => ?_
            have hc := hcov' v; have ho := hon' v
            have hk : single D'.h₁ 1 v + onSet K2' v ≤ onSet Knu' v := by
              by_cases e : v = D'.h₁
              · subst v; have n2 : ¬ K2' D'.h₁ := fun h => hj12' h.symm
                simp [onSet, single, n2, Knu', D'.K_h₁, Ne.symm uh1']
              · by_cases a : K2' v
                · simp [onSet, single, e, a, a.last]
                · simp [onSet, single, e, a]
            simp only [addBoard] at hc ⊢; omega
          · let Cr : V → Prop := Join G Knu' u_r
            have disj_r2 : ∀ v, Cr v → ¬ K2' v := fun v a b => ur2 (b.trans a.symm)
            obtain ⟨z_r, uzzr, jzr⟩ := (D'.K_conn u_z u_r huz' hur').leave_last (Ne.symm uru)
            have zrCr : Cr z_r := (jzr.mono fun _ h => h).symm
            have w1 : Can G (onSet K₃ ⊞ D.P₃ ⊞ single u_z 1 ⊞ onSet Cr) (single r 1) :=
              (((hK3_uz2.trans (Can.move uzzr)).left (onSet Cr)).more fun v => by simp only [addBoard]; omega).trans
                ((go (Join.in_comp zrCr.symm zrCr) ur_r (fun h => by have := h.last.1.last; simp [O, D'.root] at this)).more fun v => by
                  simp only [addBoard, Cr]; omega)
            refine D'.deliver_of_can w1 w2_p1K2 fun v => ?_
            have hc := hcov' v; have ho := hon' v
            have hk : onSet Cr v + onSet K2' v ≤ onSet Knu' v := by
              by_cases a : Cr v
              · simp [onSet, a, disj_r2 v a, a.last]
              · by_cases b : K2' v
                · simp [onSet, a, b, b.last]
                · simp [onSet, a, b]
            simp only [addBoard] at hc ⊢; omega
      by_cases p1u : 1 ≤ D.P₁ u_z
      · exact close_uz_P_r D huzK uh1 uh2 p1u hurK hj12_nu fun v => by
          have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; simp only [addBoard]; omega
      by_cases p2u : 1 ≤ D.P₂ u_z
      · have hKeq : ∀ v, D.swap12.K v ↔ D.K v := fun v => ⟨fun j => D.j12.trans j, fun j => D.j12.symm.trans j⟩
        exact close_uz_P_r D.swap12 ((hKeq u_z).2 huzK) uh2 uh1 p2u ((hKeq u_r).2 hurK)
          (fun j => hj12_nu (j.symm.mono fun v h => ⟨(hKeq v).1 h.1, h.2⟩)) fun v => by
            have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv
            have hon : onSet D.swap12.K v = onSet D.K v := by by_cases kv : D.K v <;> simp [onSet, hKeq v, kv]
            change (onSet K₃ ⊞ D.P₃) v + onSet D.swap12.K v + D.P₂ v + D.P₁ v + single D.x₄ 2 v ≤ C v
            rw [hon]; simp only [addBoard]; omega
      have sP1K1 : ∀ v, 1 ≤ D.P₁ v → K₁ v := fun v hv =>
        (Join.refl h1Knu).tail (G.symm (D.f₁.near v hv)) ⟨D.sP₁_K v hv, fun e => p1u (e ▸ hv)⟩
      have sP2K2 : ∀ v, 1 ≤ D.P₂ v → K₂ v := fun v hv =>
        (Join.refl h2Knu).tail (G.symm (D.f₂.near v hv)) ⟨D.sP₂_K v hv, fun e => p2u (e ▸ hv)⟩
      by_cases ur1 : K₁ u_r
      · obtain ⟨x₁, px₁, _⟩ := LeafFiveProof.full_some_pair D.f₁
        have w1 : Can G (onSet K₁ ⊞ D.P₁) (single r 1) := LeafFiveProof.FFFH.comp_send_rim D.P₁ px₁
          (Join.in_comp ((sP1K1 x₁ (by omega)).symm.trans ur1) (sP1K1 x₁ (by omega))) ur_r (fun h => nrK h.last.1)
        have w2 : Can G (onSet K₃ ⊞ D.P₃ ⊞ single u_z 1 ⊞ (onSet K₂ ⊞ D.P₂)) (single r 1) :=
          (((hK3_uz2.trans (Can.move uzz2)).left (onSet K₂ ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
            ((LeafFiveProof.full_win_with_extra D.f₂ (Join.in_comp z2K2.symm z2K2)).more fun v => by
              simp only [addBoard, K₂]; omega)
        refine D.deliver_of_can w1 w2 fun v => ?_
        have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have ho := hon_u v
        have hk : onSet K₁ v + onSet K₂ v ≤ onSet K_nu v := by
          by_cases a : K₁ v
          · simp [onSet, a, disj12 v a, a.last]
          · by_cases b : K₂ v
            · simp [onSet, a, b, b.last]
            · simp [onSet, a, b]
        simp only [addBoard]; omega
      by_cases ur2 : K₂ u_r
      · obtain ⟨x₂, px₂, _⟩ := LeafFiveProof.full_some_pair D.f₂
        have w1 : Can G (onSet K₂ ⊞ D.P₂) (single r 1) := LeafFiveProof.FFFH.comp_send_rim D.P₂ px₂
          (Join.in_comp ((sP2K2 x₂ (by omega)).symm.trans ur2) (sP2K2 x₂ (by omega))) ur_r (fun h => nrK h.last.1)
        have w2 : Can G (onSet K₃ ⊞ D.P₃ ⊞ single u_z 1 ⊞ (onSet K₁ ⊞ D.P₁)) (single r 1) :=
          (((hK3_uz2.trans (Can.move uzz1)).left (onSet K₁ ⊞ D.P₁)).more fun v => by simp only [addBoard]; omega).trans
            ((LeafFiveProof.full_win_with_extra D.f₁ (Join.in_comp z1K1.symm z1K1)).more fun v => by
              simp only [addBoard, K₁]; omega)
        refine D.deliver_of_can w1 w2 fun v => ?_
        have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have ho := hon_u v
        have hk : onSet K₁ v + onSet K₂ v ≤ onSet K_nu v := by
          by_cases a : K₁ v
          · simp [onSet, a, disj12 v a, a.last]
          · by_cases b : K₂ v
            · simp [onSet, a, b, b.last]
            · simp [onSet, a, b]
        simp only [addBoard]; omega
      -- `u_r ∉ K₁ ∪ K₂` → locate `x₄` (`K₁`, `K₂`, `u_z`, `Cr`, or another comp of `K_nu`)!
      let Cr : V → Prop := fun v => u_r ≠ u_z ∧ Join G K_nu u_r v
      have disj1r : ∀ v, K₁ v → ¬ Cr v := fun v a b => ur1 (a.trans b.2.symm)
      have disj2r : ∀ v, K₂ v → ¬ Cr v := fun v a b => ur2 (a.trans b.2.symm)
      have h_u2_Cr_r : Can G (single u_z 2 ⊞ onSet Cr) (single r 1) := by
        by_cases uru : u_r = u_z
        · subst uru; exact (Can.move ur_r).more fun v => by simp only [addBoard]; omega
        · obtain ⟨z_r, uzzr, jzr⟩ := (D.K_conn u_z u_r huzK hurK).leave_last (Ne.symm uru)
          have zrCr : Join G K_nu u_r z_r := (jzr.mono fun _ h => h).symm
          exact (((Can.move uzzr).left (onSet Cr)).more fun v => by simp only [addBoard]; omega).trans
            ((go ((Join.in_comp zrCr.symm zrCr).mono (Q := Cr) fun _ h => ⟨uru, h⟩) ur_r (fun h => nrK h.2.last.1)).more fun v => by
              simp only [addBoard, Cr]; omega)
      have w1_k3r : Can G (onSet K₃ ⊞ D.P₃ ⊞ single u_z 1 ⊞ onSet Cr) (single r 1) :=
        ((hK3_uz2.left (onSet Cr)).more fun v => by simp only [addBoard]; omega).trans h_u2_Cr_r
      have hon_12r : ∀ v, onSet K₁ v + onSet K₂ v + onSet Cr v ≤ onSet K_nu v := fun v => by
        by_cases a : K₁ v
        · simp [onSet, a, disj12 v a, disj1r v a, a.last]
        · by_cases b : K₂ v
          · simp [onSet, a, b, disj2r v b, b.last]
          · by_cases c : Cr v
            · simp [onSet, a, b, c, c.2.last]
            · simp [onSet, a, b, c]
      by_cases x4K1 : K₁ D.x₄
      · have w2 : Can G (onSet K₁ ⊞ D.P₁ ⊞ single D.x₄ 2) (single r 1) :=
          (LeafFiveProof.full_win_with_extra D.f₁ (Join.in_comp x4K1.symm x4K1)).more fun v => by
            by_cases e : v = D.x₄ <;> simp [addBoard, single, K₁, e] <;> omega
        exact D.deliver_of_can w1_k3r w2 fun v => by
          have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have ho := hon_u v; have h12r := hon_12r v
          simp only [addBoard]; omega
      by_cases x4K2 : K₂ D.x₄
      · have w2 : Can G (onSet K₂ ⊞ D.P₂ ⊞ single D.x₄ 2) (single r 1) :=
          (LeafFiveProof.full_win_with_extra D.f₂ (Join.in_comp x4K2.symm x4K2)).more fun v => by
            by_cases e : v = D.x₄ <;> simp [addBoard, single, K₂, e] <;> omega
        exact D.deliver_of_can w1_k3r w2 fun v => by
          have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have ho := hon_u v; have h12r := hon_12r v
          simp only [addBoard]; omega
      have w2_k3_K2 : Can G (onSet K₃ ⊞ D.P₃ ⊞ single u_z 1 ⊞ (onSet K₂ ⊞ D.P₂)) (single r 1) :=
        (((hK3_uz2.trans (Can.move uzz2)).left (onSet K₂ ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
          ((LeafFiveProof.full_win_with_extra D.f₂ (Join.in_comp z2K2.symm z2K2)).more fun v => by
            simp only [addBoard, K₂]; omega)
      by_cases x4u : D.x₄ = u_z
      · exact D.deliver_of_can (x4u ▸ h_u2_Cr_r) w2_k3_K2 fun v => by
          have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have ho := hon_u v; have h12r := hon_12r v
          simp only [addBoard]; omega
      by_cases x4Cr : Cr D.x₄
      · have w1 : Can G (onSet Cr ⊞ single D.x₄ 2) (single r 1) :=
          (go ((Join.in_comp x4Cr.2.symm x4Cr.2).mono (Q := Cr) fun _ h => ⟨x4Cr.1, h⟩) ur_r (fun h => nrK h.2.last.1)).more fun v => by
            by_cases e : v = D.x₄ <;> simp [addBoard, single, Cr, e] <;> omega
        exact D.deliver_of_can w1 w2_k3_K2 fun v => by
          have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have ho := hon_u v; have h12r := hon_12r v
          simp only [addBoard]; omega
      -- `x₄ ∈ C4` (comp of `K_nu` disjoint from `K₁, K₂, Cr`): `C4 ⊞ single x₄ 2 → u_z (+ E u_z = 2) → Cr → r` + `K₁, K₂`!
      let C4 : V → Prop := Join G K_nu D.x₄
      have dj41 : ∀ v, C4 v → ¬ K₁ v := fun v a b => x4K1 (b.trans a.symm)
      have dj42 : ∀ v, C4 v → ¬ K₂ v := fun v a b => x4K2 (b.trans a.symm)
      have dj4r : ∀ v, C4 v → ¬ Cr v := fun v a b => x4Cr ⟨b.1, b.2.trans a.symm⟩
      obtain ⟨v4, jv4, v4u⟩ := (D.K_conn D.x₄ u_z x4K huzK).hit_first x4u
      have s4_uz : Can G (onSet C4 ⊞ single D.x₄ 2) (single u_z 1) :=
        (go (Join.in_comp (jv4.mono fun _ h => h) (.refl ⟨x4K, x4u⟩)) v4u (fun h => h.last.2 rfl)).more fun v => by
          by_cases e : v = D.x₄
          · subst v; simp only [addBoard, onSet, single, if_true]; dsimp only [C4, K_nu]; omega
          · simp only [addBoard, onSet, single, if_neg e]; dsimp only [C4, K_nu]; omega
      have w1_x4r : Can G (onSet C4 ⊞ single D.x₄ 2 ⊞ single u_z 1 ⊞ onSet Cr) (single r 1) :=
        (((s4_uz.left (single u_z 1)).less (U := single u_z 2) fun v => by
          by_cases e : v = u_z <;> simp [addBoard, single, e]).left (onSet Cr) |>.more fun v => by
            simp only [addBoard]; omega).trans h_u2_Cr_r
      have hon_4 : ∀ v, onSet C4 v + onSet K₁ v + onSet K₂ v + onSet Cr v ≤ onSet K_nu v := fun v => by
        by_cases a : C4 v
        · simp [onSet, a, dj41 v a, dj42 v a, dj4r v a, a.last]
        · by_cases b : K₁ v
          · simp [onSet, a, b, disj12 v b, disj1r v b, b.last]
          · by_cases c : K₂ v
            · simp [onSet, a, b, c, disj2r v c, c.last]
            · by_cases d : Cr v
              · simp [onSet, a, b, c, d, d.2.last]
              · simp [onSet, a, b, c, d]
      by_cases k1z : ∃ u, K₁ u ∧ G.adj u D.z
      · obtain ⟨u, hu, uz⟩ := k1z
        have w2 : Can G (onSet K₃ ⊞ D.P₃ ⊞ (onSet K₁ ⊞ D.P₁)) (single r 1) :=
          (((hK3_z2.trans (Can.move (G.symm uz))).left (onSet K₁ ⊞ D.P₁)).more fun v => by simp only [addBoard]; omega).trans
            ((LeafFiveProof.full_win_with_extra D.f₁ (Join.in_comp hu.symm hu)).more fun v => by
              simp only [addBoard, K₁]; omega)
        exact D.deliver_of_can w1_x4r w2 fun v => by
          have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have ho := hon_u v; have h4 := hon_4 v
          simp only [addBoard]; omega
      by_cases k2z : ∃ u, K₂ u ∧ G.adj u D.z
      · obtain ⟨u, hu, uz⟩ := k2z
        have w2 : Can G (onSet K₃ ⊞ D.P₃ ⊞ (onSet K₂ ⊞ D.P₂)) (single r 1) :=
          (((hK3_z2.trans (Can.move (G.symm uz))).left (onSet K₂ ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
            ((LeafFiveProof.full_win_with_extra D.f₂ (Join.in_comp hu.symm hu)).more fun v => by
              simp only [addBoard, K₂]; omega)
        exact D.deliver_of_can w1_x4r w2 fun v => by
          have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have ho := hon_u v; have h4 := hon_4 v
          simp only [addBoard]; omega
      let K12 : V → Prop := fun v => K₁ v ∨ K₂ v
      have uzr : u_z ≠ r := fun e => nrK (e ▸ huzK)
      have w2 : Can G (onSet K12 ⊞ D.P₁ ⊞ D.P₂) (single r 1) := by
        refine D.two_full_win_rest_4 (c := u_z) (fun _ h => h.elim (fun j => j.last.1) (fun j => j.last.1))
          (fun h => h.elim (fun j => j.last.2 rfl) (fun j => j.last.2 rfl)) uzr
          (.inl (.refl h1Knu)) (.inr (.refl h2Knu)) (fun v hv => .inl (sP1K1 v hv)) (fun v hv => .inr (sP2K2 v hv))
          (fun u v hu uv => ?_)
          ⟨z₁, (Join.in_comp z1K1 (.refl h1Knu)).mono fun _ h => .inl h, G.symm uzz1⟩
          ⟨z₂, (Join.in_comp z2K2 (.refl h2Knu)).mono fun _ h => .inr h, uzz2⟩
        by_cases ov : D.O v
        · by_cases vu : v = u_z; · exact .inr (.inl vu)
          exact .inl (hu.elim (fun j => .inl (j.tail uv ⟨j.last.1.tail uv ov, vu⟩))
            (fun j => .inr (j.tail uv ⟨j.last.1.tail uv ov, vu⟩)))
        · have cv0 : C v = 0 := (D.not_O_iff_zero v).1 ov
          rcases D.only_zero v cv0 with rfl | rfl | rfl | rfl | rfl | rfl
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inr (.inl rfl)))
          · exact .inr (.inr (.inr (.inr (.inl rfl))))
          · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))
          · exact hu.elim (fun j => absurd ⟨u, j, uv⟩ k1z) (fun j => absurd ⟨u, j, uv⟩ k2z)
      refine D.deliver_of_can w1_x4r w2 fun v => ?_
      have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; have ho := hon_u v; have h4 := hon_4 v
      have h12 : onSet K12 v ≤ onSet K₁ v + onSet K₂ v := by
        by_cases a : K₁ v <;> by_cases b : K₂ v <;> simp [K12, onSet, a, b]
      simp only [addBoard]; omega
  -- **Step 6: `K` misses `r` AND `w₃`, and `K ~ z`! Handle unified `K₃_prime` (`Can (onSet S ⊞ P₃ ⊞ single z 1) (single r 1)`)!**
  have close_K3_prime : ∀ {S : V → Prop}, (∀ v, S v → D.O v ∧ ¬ D.K v) →
      Can G (onSet S ⊞ D.P₃ ⊞ single D.z 1) (single r 1) → Delivers G C r 2 := by
    intro S hS_sub hS_win
    have hcovS : ∀ v, onSet D.K v + onSet S v ≤ onSet D.O v := fun v => by
      by_cases a : D.K v
      · have ns : ¬ S v := fun s => (hS_sub v s).2 a
        simp [onSet, O, a, ns, a.last]
      · by_cases b : S v
        · simp [onSet, O, a, b, (hS_sub v b).1]
        · simp [onSet, a, b]
    by_cases h1z : G.adj D.h₁ D.z
    · have w1 : Can G (onSet S ⊞ D.P₃ ⊞ D.P₁) (single r 1) :=
        (((Can.deliver.2 D.f₁.two).trans (Can.move h1z)).left (onSet S ⊞ D.P₃) |>.more fun v => by
          simp only [addBoard]; omega).trans (hS_win.more fun v => by simp only [addBoard]; omega)
      have w2 : Can G (onSet D.K ⊞ D.P₂ ⊞ single D.x₄ 2) (single r 1) :=
        (LeafFiveProof.full_win_with_extra D.f₂ (D.K_conn D.x₄ D.h₂ x4K D.K_h₂)).more fun v => by
          by_cases e : v = D.x₄ <;> simp [addBoard, single, e] <;> omega
      exact D.deliver_of_can w1 w2 fun v => by
        have hc := D.cover v; have hs := hcovS v; unfold FFFHs.O at hs; simp only [addBoard]; omega
    by_cases h2z : G.adj D.h₂ D.z
    · have w1 : Can G (onSet S ⊞ D.P₃ ⊞ D.P₂) (single r 1) :=
        (((Can.deliver.2 D.f₂.two).trans (Can.move h2z)).left (onSet S ⊞ D.P₃) |>.more fun v => by
          simp only [addBoard]; omega).trans (hS_win.more fun v => by simp only [addBoard]; omega)
      have w2 : Can G (onSet D.K ⊞ D.P₁ ⊞ single D.x₄ 2) (single r 1) :=
        (LeafFiveProof.full_win_with_extra D.f₁ (D.K_conn D.x₄ D.h₁ x4K D.K_h₁)).more fun v => by
          by_cases e : v = D.x₄ <;> simp [addBoard, single, e] <;> omega
      exact D.deliver_of_can w1 w2 fun v => by
        have hc := D.cover v; have hs := hcovS v; unfold FFFHs.O at hs; simp only [addBoard]; omega
    obtain ⟨u_z, huzK, uz_z⟩ := hKz
    have nzK : ¬ D.K D.z := fun h => by have := h.last; have := D.cz; unfold O at this; omega
    let K_nx : V → Prop := fun v => D.K v ∧ v ≠ D.x₄
    by_cases hj12_nx : Join G K_nx D.h₁ D.h₂
    · rcases menger_hub_exit_four D.K_conn D.f₁ D.f₂ D.dh₁₂ D.K_h₁ D.K_h₂ D.sP₁_K D.sP₂_K
          x4K x4h1_ne x4h2_ne hj12_nx nzK ⟨u_z, huzK, uz_z⟩ h1z h2z 1 (.inl rfl) with
        w_rz | ⟨hc2, _⟩ | ⟨M, _, y, _, hM_sub, hM_nh1, _, hM_nP1, hM_h2, hM_P2, hM_x4, hM_nz,
            hKy, hMy, hyh1, hyh2, hshM, hM_nx2, _⟩
      · have wall : Can G ((onSet D.K ⊞ D.P₁ ⊞ D.P₂ ⊞ single D.x₄ 1) ⊞ (onSet S ⊞ D.P₃)) (single r 2) :=
          ((w_rz.left (onSet S ⊞ D.P₃)).trans (((Can.refl (G := G) (single r 1)).add hS_win).more fun v => by
            simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
        exact Can.deliver.1 (wall.more fun v => by
          have hc := D.cover v; have hs := hcovS v; unfold FFFHs.O at hs
          have hx4 : single D.x₄ 1 v ≤ single D.x₄ 2 v := by by_cases e : v = D.x₄ <;> simp [single, e]
          simp only [addBoard]; omega)
      · omega
      · let M4 : V → Prop := Join G M D.x₄
        let M2 : V → Prop := Join G M D.h₂
        let Kc : V → Prop := fun v => D.K v ∧ ¬ M v
        let Kcy : V → Prop := fun v => Kc v ∧ v ≠ y
        have disj_42 : ∀ v, M4 v → ¬ M2 v := fun v a b => hM_nx2 (a.trans b.symm)
        have hKc_conn : ∀ a b, Kc a → Kc b → Join G Kc a b := fun a b ha hb =>
          comp_compl_of_shell_one D.K_conn hshM ha.1 ha.2 hb.1 hb.2
        have hM4_sh : ∀ a b, M4 a → G.adj a b → D.K b → ¬ M4 b → b = y := fun a b ha ab kb nb =>
          hshM a b ha.last ab kb fun mb => nb (ha.tail ab mb)
        have hM2_sh : ∀ a b, M2 a → G.adj a b → D.K b → ¬ M2 b → b = y := fun a b ha ab kb nb =>
          hshM a b ha.last ab kb fun mb => nb (ha.tail ab mb)
        obtain ⟨v_4, jv4, v4y⟩ := reach_unique_shell D.K_conn (fun v j => hM_sub v j.last) (.refl hM_x4) hKy (fun j => hMy j.last) hM4_sh
        obtain ⟨v_2, jv2, v2y⟩ := reach_unique_shell D.K_conn (fun v j => hM_sub v j.last) (.refl hM_h2) hKy (fun j => hMy j.last) hM2_sh
        have hM4_y2 : Can G (onSet M4 ⊞ single D.x₄ 2 ⊞ single y 1) (single y 2) :=
          (((go jv4 v4y (fun j => hMy j.last)).more fun v => by
              by_cases e : v = D.x₄ <;> simp [addBoard, single, M4, e] <;> omega).left (single y 1)).less fun v => by
                by_cases e : v = y <;> simp [addBoard, single, e]
        have w2_M4M2 : Can G (onSet M4 ⊞ single D.x₄ 2 ⊞ single y 1 ⊞ (onSet M2 ⊞ D.P₂)) (single r 1) :=
          ((hM4_y2.left (onSet M2 ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
            ((((Can.move (G.symm v2y)).left (onSet M2 ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
              ((LeafFiveProof.full_win_with_extra D.f₂ jv2.symm).more fun v => by
                simp only [addBoard]; omega))
        have hon_all : ∀ v, onSet M4 v + onSet M2 v + single y 1 v + onSet Kcy v ≤ onSet D.K v := fun v => by
          by_cases a : M4 v
          · have n2 : ¬ M2 v := disj_42 v a
            have ny : v ≠ y := fun e => hMy (e ▸ a.last)
            have nk : ¬ Kcy v := fun k => k.1.2 a.last
            simp [onSet, single, a, n2, ny, nk, hM_sub v a.last]
          · by_cases b : M2 v
            · have ny : v ≠ y := fun e => hMy (e ▸ b.last)
              have nk : ¬ Kcy v := fun k => k.1.2 b.last
              simp [onSet, single, a, b, ny, nk, hM_sub v b.last]
            · by_cases vy : v = y
              · subst v; have nk : ¬ Kcy y := fun k => k.2 rfl
                simp [onSet, single, a, b, nk, hKy]
              · by_cases k : Kcy v
                · simp [onSet, single, a, b, vy, k, k.1.1]
                · simp [onSet, single, a, b, vy, k]
        have h1Kcy : Kcy D.h₁ := ⟨⟨D.K_h₁, hM_nh1⟩, hyh1.symm⟩
        have uzKc : Kc u_z := ⟨huzK, fun m => hM_nz u_z m uz_z⟩
        by_cases p1y : 1 ≤ D.P₁ y
        · have p1y2 : 2 ≤ D.P₁ y := by have := D.f₁.even y; omega
          have w2_p1m2 : Can G (D.P₁ ⊞ onSet M2 ⊞ D.P₂) (single r 1) :=
            (((Can.move (G.symm v2y)).left (onSet M2 ⊞ D.P₂)).more fun v => by
              by_cases e : v = y
              · subst v; simp [addBoard, single]; omega
              · simp [addBoard, single, e]).trans
              ((LeafFiveProof.full_win_with_extra D.f₂ jv2.symm).more fun v => by
                simp only [addBoard]; omega)
          by_cases uy : u_z = y
          · subst uy
            have w1 : Can G (onSet M4 ⊞ single D.x₄ 2 ⊞ single u_z 1 ⊞ (onSet S ⊞ D.P₃)) (single r 1) :=
              (((hM4_y2.trans (Can.move uz_z)).left (onSet S ⊞ D.P₃)).more fun v => by simp only [addBoard]; omega).trans
                (hS_win.more fun v => by simp only [addBoard]; omega)
            exact D.deliver_of_can w1 w2_p1m2 fun v => by
              have hc := D.cover v; have hs := hcovS v; unfold FFFHs.O at hs; have ho := hon_all v; simp only [addBoard]; omega
          · let Cz : V → Prop := Join G Kcy u_z
            obtain ⟨z_t, yzt, jzt⟩ := (hKc_conn y u_z ⟨hKy, hMy⟩ uzKc).leave_last (Ne.symm uy)
            have ztCz : Cz z_t := (jzt.mono fun _ h => h).symm
            have s_z : Can G (onSet M4 ⊞ single D.x₄ 2 ⊞ single y 1 ⊞ onSet Cz) (single D.z 1) :=
              (((hM4_y2.trans (Can.move yzt)).left (onSet Cz)).more fun v => by simp only [addBoard]; omega).trans
                ((go (Join.in_comp ztCz.symm ztCz) uz_z (fun h => nzK h.last.1.1)).more fun v => by
                  simp only [addBoard, Cz]; omega)
            have w1 : Can G (onSet M4 ⊞ single D.x₄ 2 ⊞ single y 1 ⊞ onSet Cz ⊞ (onSet S ⊞ D.P₃)) (single r 1) :=
              ((s_z.left (onSet S ⊞ D.P₃)).more fun v => by simp only [addBoard]; omega).trans
                (hS_win.more fun v => by simp only [addBoard]; omega)
            refine D.deliver_of_can w1 w2_p1m2 fun v => ?_
            have hc := D.cover v; have hs := hcovS v; unfold FFFHs.O at hs; have ho := hon_all v
            have hk : onSet Cz v ≤ onSet Kcy v := by
              by_cases a : Cz v
              · simp [onSet, a, a.last]
              · simp [onSet, a]
            simp only [addBoard]; omega
        let K₁ : V → Prop := Join G Kcy D.h₁
        have sP1K1 : ∀ v, 1 ≤ D.P₁ v → K₁ v := fun v hv =>
          (Join.refl h1Kcy).tail (G.symm (D.f₁.near v hv)) ⟨⟨D.sP₁_K v hv, hM_nP1 v hv⟩, fun e => p1y (e ▸ hv)⟩
        by_cases k1z : ∃ u, K₁ u ∧ G.adj u D.z
        · obtain ⟨u, hu, uz⟩ := k1z
          obtain ⟨x₁, px₁, _⟩ := LeafFiveProof.full_some_pair D.f₁
          have s1 : Can G (onSet K₁ ⊞ D.P₁) (single D.z 1) := LeafFiveProof.FFFH.comp_send_rim D.P₁ px₁
            (Join.in_comp ((sP1K1 x₁ (by omega)).symm.trans hu) (sP1K1 x₁ (by omega))) uz (fun h => nzK h.last.1.1)
          have w1 : Can G (onSet K₁ ⊞ D.P₁ ⊞ (onSet S ⊞ D.P₃)) (single r 1) :=
            ((s1.left (onSet S ⊞ D.P₃)).more fun v => by simp only [addBoard]; omega).trans
              (hS_win.more fun v => by simp only [addBoard]; omega)
          refine D.deliver_of_can w1 w2_M4M2 fun v => ?_
          have hc := D.cover v; have hs := hcovS v; unfold FFFHs.O at hs; have ho := hon_all v
          have hk : onSet K₁ v ≤ onSet Kcy v := by
            by_cases a : K₁ v
            · simp [onSet, a, a.last]
            · simp [onSet, a]
          simp only [addBoard]; omega
        -- BOTH `K₁` and `M2` miss `z` → `two_full_win_rest_4` on `K₁ ∪ M2`!
        let KM : V → Prop := fun v => K₁ v ∨ M2 v
        obtain ⟨z₁, yz1, jz1⟩ := (hKc_conn y D.h₁ ⟨hKy, hMy⟩ ⟨D.K_h₁, hM_nh1⟩).leave_last hyh1
        have z1K1 : K₁ z₁ := (jz1.mono fun _ h => h).symm
        have yr' : y ≠ r := fun e => by have := hKy.last; rw [e] at this; simp [O, D.root] at this
        have w2 : Can G (onSet KM ⊞ D.P₁ ⊞ D.P₂) (single r 1) := by
          refine D.two_full_win_rest_4 (c := y) (fun _ h => h.elim (fun j => j.last.1.1) (fun j => hM_sub _ j.last))
            (fun h => h.elim (fun j => j.last.2 rfl) (fun j => hMy j.last)) yr'
            (.inl (.refl h1Kcy)) (.inr (.refl hM_h2)) (fun v hv => .inl (sP1K1 v hv))
            (fun v hv => .inr ((Join.refl hM_h2).tail (G.symm (D.f₂.near v hv)) (hM_P2 v hv)))
            (fun u v hu uv => ?_)
            ⟨z₁, (Join.in_comp z1K1 (.refl h1Kcy)).mono fun _ h => .inl h, G.symm yz1⟩
            ⟨v_2, jv2.mono fun _ h => .inr h, G.symm v2y⟩
          by_cases ov : D.O v
          · rcases hu with j1 | j2
            · have kv : D.K v := j1.last.1.1.tail uv ov
              by_cases vy : v = y; · exact .inr (.inl vy)
              by_cases mv : M v
              · exact absurd (hshM v u mv (G.symm uv) j1.last.1.1 j1.last.1.2) j1.last.2
              · exact .inl (.inl (j1.tail uv ⟨⟨kv, mv⟩, vy⟩))
            · have kv : D.K v := (hM_sub u j2.last).tail uv ov
              by_cases mv : M v; · exact .inl (.inr (j2.tail uv mv))
              · exact .inr (.inl (hshM u v j2.last uv kv mv))
          · have cv0 : C v = 0 := (D.not_O_iff_zero v).1 ov
            rcases D.only_zero v cv0 with rfl | rfl | rfl | rfl | rfl | rfl
            · exact .inr (.inr (.inl rfl))
            · exact .inr (.inr (.inr (.inl rfl)))
            · exact .inr (.inr (.inr (.inr (.inl rfl))))
            · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
            · exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))
            · exact hu.elim (fun j => absurd ⟨u, j, uv⟩ k1z) (fun j => absurd uv (hM_nz u j.last))
        by_cases uy : u_z = y
        · subst uy
          have w1 : Can G (onSet M4 ⊞ single D.x₄ 2 ⊞ single u_z 1 ⊞ (onSet S ⊞ D.P₃)) (single r 1) :=
            (((hM4_y2.trans (Can.move uz_z)).left (onSet S ⊞ D.P₃)).more fun v => by simp only [addBoard]; omega).trans
              (hS_win.more fun v => by simp only [addBoard]; omega)
          refine D.deliver_of_can w1 w2 fun v => ?_
          have hc := D.cover v; have hs := hcovS v; unfold FFFHs.O at hs; have ho := hon_all v
          have hk : onSet KM v ≤ onSet Kcy v + onSet M2 v := by
            by_cases a : K₁ v
            · simp [KM, onSet, a, a.last]
            · by_cases b : M2 v <;> simp [KM, onSet, a, b]
          simp only [addBoard]; omega
        · let Cz : V → Prop := Join G Kcy u_z
          have disj1z : ∀ v, K₁ v → ¬ Cz v := fun v a b => k1z ⟨u_z, a.trans b.symm, uz_z⟩
          obtain ⟨z_t, yzt, jzt⟩ := (hKc_conn y u_z ⟨hKy, hMy⟩ uzKc).leave_last (Ne.symm uy)
          have ztCz : Cz z_t := (jzt.mono fun _ h => h).symm
          have s_z : Can G (onSet M4 ⊞ single D.x₄ 2 ⊞ single y 1 ⊞ onSet Cz) (single D.z 1) :=
            (((hM4_y2.trans (Can.move yzt)).left (onSet Cz)).more fun v => by simp only [addBoard]; omega).trans
              ((go (Join.in_comp ztCz.symm ztCz) uz_z (fun h => nzK h.last.1.1)).more fun v => by
                simp only [addBoard, Cz]; omega)
          have w1 : Can G (onSet M4 ⊞ single D.x₄ 2 ⊞ single y 1 ⊞ onSet Cz ⊞ (onSet S ⊞ D.P₃)) (single r 1) :=
            ((s_z.left (onSet S ⊞ D.P₃)).more fun v => by simp only [addBoard]; omega).trans
              (hS_win.more fun v => by simp only [addBoard]; omega)
          refine D.deliver_of_can w1 w2 fun v => ?_
          have hc := D.cover v; have hs := hcovS v; unfold FFFHs.O at hs; have ho := hon_all v
          have hk : onSet Cz v + onSet KM v ≤ onSet Kcy v + onSet M2 v := by
            by_cases a : K₁ v
            · have nc : ¬ Cz v := disj1z v a
              have nm : ¬ M2 v := fun m => a.last.1.2 m.last
              simp [KM, onSet, a, nc, nm, a.last]
            · by_cases b : M2 v
              · have nc : ¬ Cz v := fun c => c.last.1.2 b.last
                simp [KM, onSet, a, b, nc]
              · by_cases c : Cz v
                · simp [KM, onSet, a, b, c, c.last]
                · simp [KM, onSet, a, b, c]
          simp only [addBoard]; omega
    · -- `¬ Join G (K \ {x₄}) h₁ h₂` with `K₃_prime`!
      let K₁ : V → Prop := Join G K_nx D.h₁
      let K₂ : V → Prop := Join G K_nx D.h₂
      have disj12 : ∀ v, K₁ v → ¬ K₂ v := fun v a b => hj12_nx (a.trans b.symm)
      have h1Knx : K_nx D.h₁ := ⟨D.K_h₁, Ne.symm x4h1_ne⟩
      have h2Knx : K_nx D.h₂ := ⟨D.K_h₂, Ne.symm x4h2_ne⟩
      have sP1K1 : ∀ v, 1 ≤ D.P₁ v → K₁ v := fun v hv =>
        (Join.refl h1Knx).tail (G.symm (D.f₁.near v hv)) ⟨D.sP₁_K v hv, fun e => by rw [e, D.p1x4] at hv; omega⟩
      have sP2K2 : ∀ v, 1 ≤ D.P₂ v → K₂ v := fun v hv =>
        (Join.refl h2Knx).tail (G.symm (D.f₂.near v hv)) ⟨D.sP₂_K v hv, fun e => by rw [e, D.p2x4] at hv; omega⟩
      obtain ⟨z₁, x4z1, jz1⟩ := (D.K_conn D.x₄ D.h₁ x4K D.K_h₁).leave_last x4h1_ne
      obtain ⟨z₂, x4z2, jz2⟩ := (D.K_conn D.x₄ D.h₂ x4K D.K_h₂).leave_last x4h2_ne
      have z1K1 : K₁ z₁ := (jz1.mono fun _ h => h).symm
      have z2K2 : K₂ z₂ := (jz2.mono fun _ h => h).symm
      have hon_x4 : ∀ v, single D.x₄ 1 v + onSet K_nx v ≤ onSet D.K v := fun v => by
        by_cases e : v = D.x₄
        · subst v; simp [onSet, single, K_nx, x4K]
        · by_cases kv : D.K v <;> simp [onSet, single, K_nx, e, kv]
      by_cases k1z : ∃ u, K₁ u ∧ G.adj u D.z
      · obtain ⟨u, hu, uz⟩ := k1z
        obtain ⟨x₁, px₁, _⟩ := LeafFiveProof.full_some_pair D.f₁
        have s1 : Can G (onSet K₁ ⊞ D.P₁) (single D.z 1) := LeafFiveProof.FFFH.comp_send_rim D.P₁ px₁
          (Join.in_comp ((sP1K1 x₁ (by omega)).symm.trans hu) (sP1K1 x₁ (by omega))) uz (fun h => nzK h.last.1)
        have w1 : Can G (onSet K₁ ⊞ D.P₁ ⊞ (onSet S ⊞ D.P₃)) (single r 1) :=
          ((s1.left (onSet S ⊞ D.P₃)).more fun v => by simp only [addBoard]; omega).trans
            (hS_win.more fun v => by simp only [addBoard]; omega)
        have w2 : Can G (single D.x₄ 2 ⊞ onSet K₂ ⊞ D.P₂) (single r 1) :=
          (((Can.move x4z2).left (onSet K₂ ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
            ((LeafFiveProof.full_win_with_extra D.f₂ (Join.in_comp z2K2.symm z2K2)).more fun v => by
              simp only [addBoard, K₂]; omega)
        refine D.deliver_of_can w1 w2 fun v => ?_
        have hc := D.cover v; have hs := hcovS v; unfold FFFHs.O at hs; have ho := hon_x4 v
        have hk : onSet K₁ v + onSet K₂ v ≤ onSet K_nx v := by
          by_cases a : K₁ v
          · simp [onSet, a, disj12 v a, a.last]
          · by_cases b : K₂ v
            · simp [onSet, a, b, b.last]
            · simp [onSet, a, b]
        simp only [addBoard]; omega
      by_cases k2z : ∃ u, K₂ u ∧ G.adj u D.z
      · obtain ⟨u, hu, uz⟩ := k2z
        obtain ⟨x₂, px₂, _⟩ := LeafFiveProof.full_some_pair D.f₂
        have s2 : Can G (onSet K₂ ⊞ D.P₂) (single D.z 1) := LeafFiveProof.FFFH.comp_send_rim D.P₂ px₂
          (Join.in_comp ((sP2K2 x₂ (by omega)).symm.trans hu) (sP2K2 x₂ (by omega))) uz (fun h => nzK h.last.1)
        have w1 : Can G (onSet K₂ ⊞ D.P₂ ⊞ (onSet S ⊞ D.P₃)) (single r 1) :=
          ((s2.left (onSet S ⊞ D.P₃)).more fun v => by simp only [addBoard]; omega).trans
            (hS_win.more fun v => by simp only [addBoard]; omega)
        have w2 : Can G (single D.x₄ 2 ⊞ onSet K₁ ⊞ D.P₁) (single r 1) :=
          (((Can.move x4z1).left (onSet K₁ ⊞ D.P₁)).more fun v => by simp only [addBoard]; omega).trans
            ((LeafFiveProof.full_win_with_extra D.f₁ (Join.in_comp z1K1.symm z1K1)).more fun v => by
              simp only [addBoard, K₁]; omega)
        refine D.deliver_of_can w1 w2 fun v => ?_
        have hc := D.cover v; have hs := hcovS v; unfold FFFHs.O at hs; have ho := hon_x4 v
        have hk : onSet K₁ v + onSet K₂ v ≤ onSet K_nx v := by
          by_cases a : K₁ v
          · simp [onSet, a, disj12 v a, a.last]
          · by_cases b : K₂ v
            · simp [onSet, a, b, b.last]
            · simp [onSet, a, b]
        simp only [addBoard]; omega
      let K12 : V → Prop := fun v => K₁ v ∨ K₂ v
      have x4r : D.x₄ ≠ r := fun e => by have := D.O_x₄; rw [e] at this; simp [O, D.root] at this
      have w2 : Can G (onSet K12 ⊞ D.P₁ ⊞ D.P₂) (single r 1) := by
        refine D.two_full_win_rest_4 (c := D.x₄) (fun _ h => h.elim (fun j => j.last.1) (fun j => j.last.1))
          (fun h => h.elim (fun j => j.last.2 rfl) (fun j => j.last.2 rfl)) x4r
          (.inl (.refl h1Knx)) (.inr (.refl h2Knx)) (fun v hv => .inl (sP1K1 v hv)) (fun v hv => .inr (sP2K2 v hv))
          (fun u v hu uv => ?_)
          ⟨z₁, (Join.in_comp z1K1 (.refl h1Knx)).mono fun _ h => .inl h, G.symm x4z1⟩
          ⟨z₂, (Join.in_comp z2K2 (.refl h2Knx)).mono fun _ h => .inr h, x4z2⟩
        by_cases ov : D.O v
        · by_cases vx : v = D.x₄; · exact .inr (.inl vx)
          exact .inl (hu.elim (fun j => .inl (j.tail uv ⟨j.last.1.tail uv ov, vx⟩))
            (fun j => .inr (j.tail uv ⟨j.last.1.tail uv ov, vx⟩)))
        · have cv0 : C v = 0 := (D.not_O_iff_zero v).1 ov
          rcases D.only_zero v cv0 with rfl | rfl | rfl | rfl | rfl | rfl
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inr (.inl rfl)))
          · exact .inr (.inr (.inr (.inr (.inl rfl))))
          · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))
          · exact hu.elim (fun j => absurd ⟨u, j, uv⟩ k1z) (fun j => absurd ⟨u, j, uv⟩ k2z)
      by_cases ux : u_z = D.x₄
      · subst ux
        have w1 : Can G (single D.x₄ 2 ⊞ (onSet S ⊞ D.P₃)) (single r 1) :=
          (((Can.move uz_z).left (onSet S ⊞ D.P₃)).more fun v => by simp only [addBoard]; omega).trans
            (hS_win.more fun v => by simp only [addBoard]; omega)
        refine D.deliver_of_can w1 w2 fun v => ?_
        have hc := D.cover v; have hs := hcovS v; unfold FFFHs.O at hs; have ho := hon_x4 v
        have h12 : onSet K12 v ≤ onSet K_nx v := by
          by_cases a : K12 v
          · simp [onSet, a, a.elim (fun j => j.last) (fun j => j.last)]
          · simp [onSet, a]
        simp only [addBoard]; omega
      · let Cz : V → Prop := Join G K_nx u_z
        have dj1z : ∀ v, K₁ v → ¬ Cz v := fun v a b => k1z ⟨u_z, a.trans b.symm, uz_z⟩
        have dj2z : ∀ v, K₂ v → ¬ Cz v := fun v a b => k2z ⟨u_z, a.trans b.symm, uz_z⟩
        obtain ⟨z_t, x4zt, jzt⟩ := (D.K_conn D.x₄ u_z x4K huzK).leave_last (Ne.symm ux)
        have ztCz : Cz z_t := (jzt.mono fun _ h => h).symm
        have s_z : Can G (single D.x₄ 2 ⊞ onSet Cz) (single D.z 1) :=
          (((Can.move x4zt).left (onSet Cz)).more fun v => by simp only [addBoard]; omega).trans
            ((go (Join.in_comp ztCz.symm ztCz) uz_z (fun h => nzK h.last.1)).more fun v => by
              simp only [addBoard, Cz]; omega)
        have w1 : Can G (single D.x₄ 2 ⊞ onSet Cz ⊞ (onSet S ⊞ D.P₃)) (single r 1) :=
          ((s_z.left (onSet S ⊞ D.P₃)).more fun v => by simp only [addBoard]; omega).trans
            (hS_win.more fun v => by simp only [addBoard]; omega)
        refine D.deliver_of_can w1 w2 fun v => ?_
        have hc := D.cover v; have hs := hcovS v; unfold FFFHs.O at hs; have ho := hon_x4 v
        have h12 : onSet Cz v + onSet K12 v ≤ onSet K_nx v := by
          by_cases a : Cz v
          · have n12 : ¬ K12 v := fun h => h.elim (fun h => dj1z v h a) (fun h => dj2z v h a)
            simp [onSet, a, n12, a.last]
          · by_cases b : K12 v
            · simp [onSet, a, b, b.elim (fun j => j.last) (fun j => j.last)]
            · simp [onSet, a, b]
        simp only [addBoard]; omega
  -- Apply `close_K3_prime` to `z ~ w₃`, `K_ext ~ w₃`, and `K₃` PRIME!
  by_cases hzw3 : G.adj D.z D.w₃
  · refine close_K3_prime (S := K₃) (fun v hv => ⟨hv.last, fun k => disjK3 v k hv⟩) ?_
    have z2 : Can G (onSet (fun v => K₃ v ∧ v ≠ D.h₃) ⊞ single b₃ 2 ⊞ single D.z 1) (single D.z 2) :=
      (hb3z.left (single D.z 1)).less fun v => by by_cases e : v = D.z <;> simp [addBoard, single, e]
    refine (LeafFiveProof.can_join_door D.f₃.door.1 (z2.trans (Can.move hzw3))
      (LeafFiveProof.can_half_door a3h3 D.f₃.hw)).more fun v => ?_
    have hp3 := hleP3 v
    have hon3 : onSet (fun v => K₃ v ∧ v ≠ D.h₃) v + single D.h₃ 1 v ≤ onSet K₃ v := by
      by_cases e : v = D.h₃
      · subst v; simp [onSet, single, K₃, Join.refl D.O_h₃]
      · by_cases k : K₃ v <;> simp [onSet, single, e, k]
    simp only [addBoard]; omega
  by_cases hex_w3 : ∃ u v, D.O u ∧ ¬ D.K u ∧ ¬ K₃ u ∧ G.adj D.z u ∧ Join G D.O u v ∧ G.adj v D.w₃
  · obtain ⟨u, v, hou, nku, nk3u, zu, juv, vw3⟩ := hex_w3
    let Ke : V → Prop := Join G D.O u
    let S : V → Prop := fun x => K₃ x ∨ Ke x
    have djE3 : ∀ x, Ke x → ¬ K₃ x := fun x a b => nk3u (b.trans a.symm)
    have nw3E : ¬ Ke D.w₃ := fun h => by have := h.last; have := D.f₃.door.2; unfold O at this; omega
    refine close_K3_prime (S := S) (fun x hx => hx.elim (fun h => ⟨h.last, fun k => disjK3 x k h⟩)
      (fun h => ⟨h.last, fun k => nku (k.trans h.symm)⟩)) ?_
    have z2 : Can G (onSet (fun x => K₃ x ∧ x ≠ D.h₃) ⊞ single b₃ 2 ⊞ single D.z 1) (single D.z 2) :=
      (hb3z.left (single D.z 1)).less fun x => by by_cases e : x = D.z <;> simp [addBoard, single, e]
    have s_w3 : Can G (onSet (fun x => K₃ x ∧ x ≠ D.h₃) ⊞ single b₃ 2 ⊞ single D.z 1 ⊞ onSet Ke) (single D.w₃ 1) :=
      (((z2.trans (Can.move zu)).left (onSet Ke)).more fun x => by simp only [addBoard]; omega).trans
        ((go (Join.in_comp juv (.refl hou)) vw3 nw3E).more fun x => by simp only [addBoard, Ke]; omega)
    refine (LeafFiveProof.can_join_door D.f₃.door.1 s_w3 (LeafFiveProof.can_half_door a3h3 D.f₃.hw)).more fun x => ?_
    have hp3 := hleP3 x
    have honS : onSet (fun x => K₃ x ∧ x ≠ D.h₃) x + onSet Ke x + single D.h₃ 1 x ≤ onSet S x := by
      by_cases e : x = D.h₃
      · subst x; have nke : ¬ Ke D.h₃ := fun h => djE3 D.h₃ h (.refl D.O_h₃)
        simp [S, onSet, single, nke, K₃, Join.refl D.O_h₃]
      · by_cases k : K₃ x
        · have nke : ¬ Ke x := fun h => djE3 x h k
          simp [S, onSet, single, e, k, nke]
        · by_cases ke : Ke x <;> simp [S, onSet, single, e, k, ke]
    simp only [addBoard]; omega
  -- Test `send_or_cut` on `K₃ ∪ {z}` into `w₃`: either `K₃` PRIME (`close_K3_prime`) OR `R₃` WEAK!
  let P3z : V → Prop := fun v => K₃ v ∨ v = D.z
  have a3K3 : K₃ a₃ := (Join.refl D.O_h₃).tail (G.symm a3h3) (by have h1 := hleP3 a₃; have h2 := D.f₃.le a₃; have h3 := D.ff.1 a₃; simp [single] at h1; simp [O]; omega)
  have b3K3 : K₃ b₃ := (Join.refl D.O_h₃).tail (G.symm b3h3) (by have h1 := hleP3 b₃; have h2 := D.f₃.le b₃; have h3 := D.ff.1 b₃; simp [single] at h1; simp [O]; omega)
  have nw3_P3z : ¬ P3z D.w₃ := fun h => h.elim (fun k => by have := k.last; have := D.f₃.door.2; unfold O at this; omega) D.dz₃.symm
  have a3w3_ne : a₃ ≠ D.w₃ := fun e => nw3_P3z (.inl (e ▸ a3K3))
  have b3w3_ne : b₃ ≠ D.w₃ := fun e => nw3_P3z (.inl (e ▸ b3K3))
  have off_w3 : held P3z a₃ b₃ D.w₃ = 0 := by simp [held, addBoard, onSet, single, nw3_P3z, a3w3_ne.symm, b3w3_ne.symm]
  rcases send_or_cut (G := G) (held P3z a₃ b₃) D.w₃ 2 off_w3 with hprime | ⟨R₃_raw, _, farR3, fewR3⟩
  · refine close_K3_prime (S := K₃) (fun v hv => ⟨hv.last, fun k => disjK3 v k hv⟩) ?_
    refine ((Can.deliver.2 hprime).more fun v => ?_).trans (Can.move D.f₃.door.1)
    have hp3 := hleP3 v
    have hon : onSet P3z v ≤ onSet K₃ v + single D.z 1 v := by
      by_cases k : K₃ v
      · simp [P3z, onSet, k]
      · by_cases vz : v = D.z <;> simp [P3z, onSet, single, k, vz]
    simp only [held, addBoard] at hp3 ⊢; omega
  -- **Step 7 (`K₃` WEAK):** Extract `R₃ ⊆ K₃ ∪ {z}` (`a₃, b₃, z ∈ R₃, h₃ ∉ R₃, R₃` misses `w₃`, `Shell = {h₃}`)!
  have in1 := (held_units (G := G) (U := P3z) (a := a₃) (b := b₃) (R := R₃_raw) (n := 0) (by omega)).1
  have nh3_R3 : ¬ R₃_raw D.h₃ := fun h => farR3 D.h₃ h D.f₃.hw
  have oh3_ex : OddExit G (held P3z a₃ b₃) R₃_raw D.h₃ := by
    rcases in1 with h | h
    · exact ⟨nh3_R3, held_odd.2 (.inl (.refl D.O_h₃)), a₃, h, a3h3⟩
    · exact ⟨nh3_R3, held_odd.2 (.inl (.refl D.O_h₃)), b₃, h, b3h3⟩
  have c1_h3 := card_one (G := G) oh3_ex
  have both3 := (held_units (G := G) (U := P3z) (a := a₃) (b := b₃) (R := R₃_raw)
    (n := card G (OddExit G (held P3z a₃ b₃) R₃_raw)) (by omega)).2 c1_h3
  have exR3_raw : ∀ u v, R₃_raw u → G.adj u v → P3z v → R₃_raw v ∨ v = D.h₃ := fun u v hu uv pv =>
    Classical.byContradiction fun n => by
      obtain ⟨n1, n2⟩ := not_or.1 n
      have := card_two (G := G) (A := OddExit G (held P3z a₃ b₃) R₃_raw) n2 ⟨n1, held_odd.2 pv, u, hu, uv⟩ oh3_ex
      omega
  have hz_R3 : R₃_raw D.z := Classical.byContradiction fun nz => by
    have h3r : D.h₃ ≠ r := fun e => by have := D.f₃.hub; rw [e, D.root] at this; omega
    obtain ⟨u, v, hu, hv, uv, vh, _⟩ := cutless_of_two D.conn (fun v => R₃_raw v ∧ K₃ v) D.h₃ h3r
      ⟨a₃, both3.1, a3K3⟩ (fun h => nr3 h.2) (fun _ _ => id)
    rcases exK3 u v hu.2 uv with k3v | rfl | rfl
    · exact hv ⟨(exR3_raw u v hu.1 uv (.inl k3v)).resolve_right vh, k3v⟩
    · exact farR3 u hu.1 uv
    · exact nz ((exR3_raw u D.z hu.1 uv (.inr rfl)).resolve_right vh)
  let R₃ : V → Prop := fun v => R₃_raw v ∧ P3z v
  have R3_a3 : R₃ a₃ := ⟨both3.1, .inl a3K3⟩
  have R3_z : R₃ D.z := ⟨hz_R3, .inr rfl⟩
  have R3_nh3 : ¬ R₃ D.h₃ := fun h => nh3_R3 h.1
  have R3_nw3 : ∀ u, R₃ u → ¬ G.adj u D.w₃ := fun u hu => farR3 u hu.1
  have R3_ex : ∀ u v, R₃ u → G.adj u v → P3z v → R₃ v ∨ v = D.h₃ := fun u v hu uv pv =>
    (exR3_raw u v hu.1 uv pv).imp (fun h => ⟨h, pv⟩) id
  -- **Step 7b: Run `flow2_wins` on `K ∪ {z}` (`sup = single x₄ 1 ⊞ single z 1`, `Sink = {r (2), w₁ (1), w₂ (1)}`, `k = 2`)!**
  have goodCut7B2_or_win : Delivers G C r 2 ∨ ∃ R c, D.GoodCut7B2 R c := by
    let Pass : V → Prop := D.K
    let Sink : V → Prop := fun v => v = r ∨ v = D.w₁ ∨ v = D.w₂
    let cs : V → Nat := fun v => if v = r then 2 else 1
    let sup : V → Nat := single D.x₄ 1 ⊞ single D.z 1
    have nSink_K : ∀ v, D.K v → ¬ Sink v := fun v kv hs => by
      have ov := kv.last
      rcases hs with rfl | rfl | rfl
      · simp [O, D.root] at ov
      · have := D.f₁.door.2; unfold O at ov; omega
      · have := D.f₂.door.2; unfold O at ov; omega
    have sup0 : ∀ v, Sink v → sup v = 0 := fun v hs => by
      have nx4 : v ≠ D.x₄ := fun e => nSink_K D.x₄ x4K (e ▸ hs)
      have nz : v ≠ D.z := fun e => hs.elim (e ▸ D.zr) (fun h => h.elim (e ▸ D.dz₁) (e ▸ D.dz₂))
      simp [sup, addBoard, single, nx4, nz]
    rcases menger_cap (G := G) sup cs Pass Sink 2 sup0 with ⟨m, madj, mstop, mhit, mcap, mbal⟩ | ⟨R_m, hR0, hcut⟩
    · left
      have mhit' : total G.verts (fun v => if v = r ∨ v = D.w₁ ∨ v = D.w₂ then into G m v else 0) = 2 :=
        (total_congr fun v _ => by by_cases h : v = r ∨ v = D.w₁ ∨ v = D.w₂ <;> simp [Sink, h]).trans mhit
      have hwin_board : Delivers G (D.P₁ ⊞ D.P₂ ⊞ (fun v => 2 * sup v + if Pass v then 1 else 0)) r 2 :=
        LeafFiveProof.flow2_wins D.f₁ D.f₂ D.dw₁₂ D.dh₁₂ D.root sup Pass (fun _ => by simp only [addBoard]; omega)
          m madj mstop mhit' mcap mbal
      have htot := (hK3_z2.left (onSet D.K ⊞ D.P₁ ⊞ D.P₂ ⊞ single D.x₄ 2)).trans
        ((Can.deliver.2 hwin_board).more fun v => by
          have h2 : 2 * sup v = single D.x₄ 2 v + single D.z 2 v := by
            simp only [sup, addBoard, Nat.mul_add, two_mul_single_7b]
          simp only [addBoard, Pass, onSet]; rw [h2]; omega)
      exact Can.deliver.1 (htot.more fun v => by
        have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv; simp only [addBoard]; omega)
    · right
      let U : V → Prop := fun v => R_m v ∧ (D.K v ∨ v = D.z)
      have cutU : total G.verts (fun v => if ¬ U v then sup v else 0) +
          sites G (fun w => ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w) +
          (if ∃ u, U u ∧ G.adj u r then 2 else 0) +
          (if ∃ u, U u ∧ G.adj u D.w₁ then 1 else 0) +
          (if ∃ u, U u ∧ G.adj u D.w₂ then 1 else 0) ≤ 1 := by
        have hsup : total G.verts (fun v => if ¬ U v then sup v else 0) =
            total G.verts (fun v => if ¬ R_m v then sup v else 0) :=
          total_congr fun v _ => by
            by_cases kz : D.K v ∨ v = D.z
            · by_cases rv : R_m v <;> simp [U, rv, kz]
            · have nx4 : v ≠ D.x₄ := fun e => kz (.inl (e ▸ x4K))
              have nz : v ≠ D.z := fun e => kz (.inr e)
              simp [sup, addBoard, single, nx4, nz]
        have eq_rhs : sites G (fun w => ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w) +
            (if ∃ u, U u ∧ G.adj u r then 2 else 0) +
            (if ∃ u, U u ∧ G.adj u D.w₁ then 1 else 0) +
            (if ∃ u, U u ∧ G.adj u D.w₂ then 1 else 0) =
            total G.verts (fun w =>
              (if ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w then 1 else 0) +
              (if w = r then (if ∃ u, U u ∧ G.adj u r then 2 else 0) else 0) +
              (if w = D.w₁ then (if ∃ u, U u ∧ G.adj u D.w₁ then 1 else 0) else 0) +
              (if w = D.w₂ then (if ∃ u, U u ∧ G.adj u D.w₂ then 1 else 0) else 0)) := by
          rw [total_add, total_add, total_add,
            total_ite_eq G.nodup (G.complete r), total_ite_eq G.nodup (G.complete D.w₁),
            total_ite_eq G.nodup (G.complete D.w₂)]
          unfold sites; congr 3
          exact total_congr fun w _ => by by_cases h : ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w <;> simp [h]
        have le_cut : total G.verts (fun w =>
              (if ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w then 1 else 0) +
              (if w = r then (if ∃ u, U u ∧ G.adj u r then 2 else 0) else 0) +
              (if w = D.w₁ then (if ∃ u, U u ∧ G.adj u D.w₁ then 1 else 0) else 0) +
              (if w = D.w₂ then (if ∃ u, U u ∧ G.adj u D.w₂ then 1 else 0) else 0)) ≤
            total G.verts (fun w => if ¬ R_m w ∧ ∃ u, R_m u ∧ G.adj u w then
              (@ite _ (Sink w) (Classical.propDecidable _) (cs w) (@ite _ (Pass w) (Classical.propDecidable _) 1 0)) else 0) := by
          refine total_le_total fun w _ => ?_
          have nrK : ¬ D.K r := fun k => nSink_K r k (.inl rfl)
          have nw1K : ¬ D.K D.w₁ := fun k => nSink_K D.w₁ k (.inr (.inl rfl))
          have nw2K : ¬ D.K D.w₂ := fun k => nSink_K D.w₂ k (.inr (.inr rfl))
          by_cases wr : w = r
          · subst w; have hnr : ¬ R_m r := fun hr => hR0 r hr (.inl rfl)
            simp only [nrK, D.w_ne_r.1.symm, D.w_ne_r.2.1.symm, false_and, and_false, if_false, ite_true]
            by_cases ex : ∃ u, U u ∧ G.adj u r
            · obtain ⟨u, hu, ur⟩ := ex
              have h1 : ∃ u, U u ∧ G.adj u r := ⟨u, hu, ur⟩
              have h2 : ¬ R_m r ∧ ∃ u, R_m u ∧ G.adj u r := ⟨hnr, u, hu.1, ur⟩
              have hs : Sink r := .inl rfl
              simp only [if_pos h1, if_pos h2, if_pos hs, cs, if_pos rfl]; omega
            · simp only [if_neg ex]; omega
          · by_cases ww1 : w = D.w₁
            · subst w; have hnw : ¬ R_m D.w₁ := fun hr => hR0 D.w₁ hr (.inr (.inl rfl))
              simp only [nw1K, D.w_ne_r.1, D.dw₁₂, false_and, and_false, if_false, ite_true]
              by_cases ex : ∃ u, U u ∧ G.adj u D.w₁
              · obtain ⟨u, hu, uw⟩ := ex
                have h1 : ∃ u, U u ∧ G.adj u D.w₁ := ⟨u, hu, uw⟩
                have h2 : ¬ R_m D.w₁ ∧ ∃ u, R_m u ∧ G.adj u D.w₁ := ⟨hnw, u, hu.1, uw⟩
                have hs : Sink D.w₁ := .inr (.inl rfl)
                simp only [if_pos h1, if_pos h2, if_pos hs, cs, if_neg D.w_ne_r.1]; omega
              · simp only [if_neg ex]; omega
            · by_cases ww2 : w = D.w₂
              · subst w; have hnw : ¬ R_m D.w₂ := fun hr => hR0 D.w₂ hr (.inr (.inr rfl))
                simp only [nw2K, D.w_ne_r.2.1, D.dw₁₂.symm, false_and, and_false, if_false, ite_true]
                by_cases ex : ∃ u, U u ∧ G.adj u D.w₂
                · obtain ⟨u, hu, uw⟩ := ex
                  have h1 : ∃ u, U u ∧ G.adj u D.w₂ := ⟨u, hu, uw⟩
                  have h2 : ¬ R_m D.w₂ ∧ ∃ u, R_m u ∧ G.adj u D.w₂ := ⟨hnw, u, hu.1, uw⟩
                  have hs : Sink D.w₂ := .inr (.inr rfl)
                  simp only [if_pos h1, if_pos h2, if_pos hs, cs, if_neg D.w_ne_r.2.1]; omega
                · simp only [if_neg ex]; omega
              · simp only [wr, ww1, ww2, if_false]
                by_cases hw : ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w
                · obtain ⟨nuw, kw, u, hu, uw⟩ := hw
                  have h1 : ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w := ⟨nuw, kw, u, hu, uw⟩
                  have nrw : ¬ R_m w := fun hr => nuw ⟨hr, .inl kw⟩
                  have h2 : ¬ R_m w ∧ ∃ u, R_m u ∧ G.adj u w := ⟨nrw, u, hu.1, uw⟩
                  have ns : ¬ Sink w := fun hs => hs.elim wr (fun hs => hs.elim ww1 ww2)
                  have hp : Pass w := kw
                  simp only [if_pos h1, if_pos h2, if_neg ns, if_pos hp]; omega
                · simp only [if_neg hw]; omega
        omega
      -- `U` must contain at least one of `{x₄, z}` (total `sup = 2`, `sup_out ≤ 1`)!
      have u_some : U D.x₄ ∨ U D.z := by
        apply Classical.byContradiction; intro no
        obtain ⟨nx4, nz⟩ := not_or.1 no
        have h2 : total G.verts sup ≤ total G.verts (fun v => if ¬ U v then sup v else 0) :=
          total_le_total fun v _ => by
            by_cases e1 : v = D.x₄
            · subst v; rw [if_pos nx4]; exact Nat.le_refl _
            · by_cases e2 : v = D.z
              · subst v; rw [if_pos nz]; exact Nat.le_refl _
              · simp [sup, addBoard, single, e1, e2]
        have ms : total G.verts sup = 2 := by
          show mass G (single D.x₄ 1 ⊞ single D.z 1) = 2; simp only [mass_add, mass_single]
        omega
      have not_both : ¬ (U D.h₁ ∧ U D.h₂) := fun ⟨a, b⟩ => by
        have t1 : ∃ u, U u ∧ G.adj u D.w₁ := ⟨D.h₁, a, D.f₁.hw⟩
        have t2 : ∃ u, U u ∧ G.adj u D.w₂ := ⟨D.h₂, b, D.f₂.hw⟩
        rw [if_pos t1, if_pos t2] at cutU; omega
      obtain ⟨y, hyK, nyU⟩ : ∃ y, D.K y ∧ ¬ U y := by
        by_cases h1 : U D.h₁
        · exact ⟨D.h₂, D.K_h₂, fun h2 => not_both ⟨h1, h2⟩⟩
        · exact ⟨D.h₁, D.K_h₁, h1⟩
      -- Find `c ∈ K \ U` touched by `U`!
      have hc_ex : ∃ c, ¬ U c ∧ D.K c ∧ ∃ u, U u ∧ G.adj u c := by
        rcases u_some with ux4 | uz
        · obtain ⟨u₀, c, _, u0U, cK, ncU, u0c⟩ := (D.K_conn D.x₄ y x4K hyK).cross ux4 nyU
          exact ⟨c, ncU, cK, u₀, u0U, u0c⟩
        · obtain ⟨u_z, huzK, uz_z⟩ := hKz
          by_cases uuz : U u_z
          · obtain ⟨u₀, c, _, u0U, cK, ncU, u0c⟩ := (D.K_conn u_z y huzK hyK).cross uuz nyU
            exact ⟨c, ncU, cK, u₀, u0U, u0c⟩
          · exact ⟨u_z, uuz, huzK, D.z, uz, G.symm uz_z⟩
      obtain ⟨c, c_bd⟩ := hc_ex
      have bd1 : 1 ≤ sites G (fun w => ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w) := by
        have := sites_drop (G := G) (p := fun w => ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w) c_bd; omega
      have sup0_out : ∀ v, ¬ U v → sup v = 0 := fun v nv => by
        have := le_total_of_mem (f := fun v => if ¬ U v then sup v else 0) (G.complete v)
        rw [if_pos nv] at this; omega
      refine ⟨U, c, fun _ h => h.2, ?_, ?_, c_bd.2.1, c_bd.1, ?_, ?_, ?_, ?_⟩
      · apply Classical.byContradiction; intro n; have := sup0_out D.z n; simp [sup, addBoard, single] at this
      · apply Classical.byContradiction; intro n; have := sup0_out D.x₄ n; simp [sup, addBoard, single] at this
      · intro u v hu uv kv nv
        apply Classical.byContradiction; intro vc
        have h1 := sites_drop (G := G) (p := fun w => ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w) c_bd
        have h2 := sites_drop (G := G)
          (p := fun w => (¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w) ∧ w ≠ c) (a := v) ⟨⟨nv, kv, u, hu, uv⟩, vc⟩
        omega
      · intro u hu ur; have h : ∃ u, U u ∧ G.adj u r := ⟨u, hu, ur⟩; rw [if_pos h] at cutU; omega
      · intro u hu uw; have h : ∃ u, U u ∧ G.adj u D.w₁ := ⟨u, hu, uw⟩; rw [if_pos h] at cutU; omega
      · intro u hu uw; have h : ∃ u, U u ∧ G.adj u D.w₂ := ⟨u, hu, uw⟩; rw [if_pos h] at cutU; omega
  rcases goodCut7B2_or_win with win | ex
  · exact win
  obtain ⟨R, c, g, hmax⟩ := D.exists_max_goodCut7B2 ex
  -- Maximality (`R ∪ M'` cannot enlarge `R`) + `Y_z' := Join G ((K ∪ {z}) \ {h₄}) z`!
  let K_out : V → Prop := fun v => D.K v ∧ ¬ R v
  let K_rest : V → Prop := fun v => D.K v ∧ ¬ R v ∧ v ≠ c
  have h1_nR : ¬ R D.h₁ := fun h => g.no1 D.h₁ h D.f₁.hw
  have h2_nR : ¬ R D.h₂ := fun h => g.no2 D.h₂ h D.f₂.hw
  have hKout_conn : ∀ a b, K_out a → K_out b → Join G K_out a b := fun a b ha hb =>
    comp_compl_of_shell_one D.K_conn (fun u v hu uv kv nv => g.exitK u v hu uv kv nv) ha.1 ha.2 hb.1 hb.2
  -- Notice `z ∉ K_out` and `z` NEVER touches `K_rest` (since `z ∈ R` and `g.exitK` sends all `K`-exits of `R` to `c`!)!
  have noz_Krest : ∀ u, K_rest u → ¬ G.adj u D.z := fun u hu uz =>
    hu.2.2 (g.exitK D.z u g.hz (G.symm uz) hu.1 hu.2.1)
  have cr : c ≠ r := fun e => by have := g.cK.last; rw [e] at this; simp [O, D.root] at this
  -- Helper: `K_rest ⊞ P₁ ⊞ P₂` ALWAYS delivers `1` to `r` (exact clone of `rest_wins_one` in `7A`, using `two_full_win_rest_4`!)!
  have rest_wins_one : Can G (onSet K_rest ⊞ D.P₁ ⊞ D.P₂) (single r 1) := by
    by_cases ch1 : c = D.h₁
    · obtain ⟨z₂, h1z₂, jz₂⟩ := (hKout_conn D.h₁ D.h₂ ⟨D.K_h₁, h1_nR⟩ ⟨D.K_h₂, h2_nR⟩).leave_last D.dh₁₂
      have jz₂' : Join G K_rest z₂ D.h₂ := jz₂.mono fun v hv => ⟨hv.1.1, hv.1.2, ch1.symm ▸ hv.2⟩
      exact (((Can.deliver.2 D.f₁.two).trans (Can.move h1z₂)).left (onSet K_rest ⊞ D.P₂)).trans
        ((LeafFiveProof.full_win_with_extra D.f₂ jz₂').more fun v => by simp only [addBoard]; omega) |>.more fun v => by
          simp only [addBoard]; omega
    by_cases ch2 : c = D.h₂
    · obtain ⟨z₁, h2z₁, jz₁⟩ := (hKout_conn D.h₂ D.h₁ ⟨D.K_h₂, h2_nR⟩ ⟨D.K_h₁, h1_nR⟩).leave_last D.dh₁₂.symm
      have jz₁' : Join G K_rest z₁ D.h₁ := jz₁.mono fun v hv => ⟨hv.1.1, hv.1.2, ch2.symm ▸ hv.2⟩
      exact (((Can.deliver.2 D.f₂.two).trans (Can.move h2z₁)).left (onSet K_rest ⊞ D.P₁)).trans
        ((LeafFiveProof.full_win_with_extra D.f₁ jz₁').more fun v => by simp only [addBoard]; omega) |>.more fun v => by
          simp only [addBoard]; omega
    by_cases p1c : 1 ≤ D.P₁ c
    · have p1c2 : 2 ≤ D.P₁ c := by have := D.f₁.even c; omega
      obtain ⟨z₂, cz₂, jz₂⟩ := (hKout_conn c D.h₂ ⟨g.cK, g.nc⟩ ⟨D.K_h₂, h2_nR⟩).leave_last ch2
      have jz₂' : Join G K_rest z₂ D.h₂ := jz₂.mono fun v hv => ⟨hv.1.1, hv.1.2, hv.2⟩
      exact (((Can.move cz₂).left (onSet K_rest ⊞ D.P₂)).more fun v => by
        by_cases e : v = c
        · subst v; simp [addBoard, single]; omega
        · simp [addBoard, single, e]).trans
        ((LeafFiveProof.full_win_with_extra D.f₂ jz₂').more fun v => by simp only [addBoard]; omega)
    by_cases p2c : 1 ≤ D.P₂ c
    · have p2c2 : 2 ≤ D.P₂ c := by have := D.f₂.even c; omega
      obtain ⟨z₁, cz₁, jz₁⟩ := (hKout_conn c D.h₁ ⟨g.cK, g.nc⟩ ⟨D.K_h₁, h1_nR⟩).leave_last ch1
      have jz₁' : Join G K_rest z₁ D.h₁ := jz₁.mono fun v hv => ⟨hv.1.1, hv.1.2, hv.2⟩
      exact (((Can.move cz₁).left (onSet K_rest ⊞ D.P₁)).more fun v => by
        by_cases e : v = c
        · subst v; simp [addBoard, single]; omega
        · simp [addBoard, single, e]).trans
        ((LeafFiveProof.full_win_with_extra D.f₁ jz₁').more fun v => by simp only [addBoard]; omega)
    have sP1_r : ∀ v, 1 ≤ D.P₁ v → K_rest v := fun v hv =>
      ⟨D.sP₁_K v hv, fun rv => ch1 (g.exitK v D.h₁ rv (D.f₁.near v hv) D.K_h₁ h1_nR).symm, fun e => p1c (e ▸ hv)⟩
    have sP2_r : ∀ v, 1 ≤ D.P₂ v → K_rest v := fun v hv =>
      ⟨D.sP₂_K v hv, fun rv => ch2 (g.exitK v D.h₂ rv (D.f₂.near v hv) D.K_h₂ h2_nR).symm, fun e => p2c (e ▸ hv)⟩
    have exR : ∀ u v, K_rest u → G.adj u v → K_rest v ∨ v = c ∨ v = r ∨ D.AllD4 v := fun u v hu uv => by
      by_cases ov : D.O v
      · have kv : D.K v := hu.1.tail uv ov
        by_cases vc : v = c; · exact .inr (.inl vc)
        by_cases rv : R v; · exact absurd (g.exitK v u rv (G.symm uv) hu.1 hu.2.1) hu.2.2
        exact .inl ⟨kv, rv, vc⟩
      · have cz0 : C v = 0 := (D.not_O_iff_zero v).1 ov
        rcases D.only_zero v cz0 with rfl | rfl | rfl | rfl | rfl | rfl
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr (.inl rfl)))
        · exact .inr (.inr (.inr (.inr (.inl rfl))))
        · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))
        · exact absurd uv (noz_Krest u hu)
    obtain ⟨z₁, jz₁, z₁c⟩ := (hKout_conn D.h₁ c ⟨D.K_h₁, h1_nR⟩ ⟨g.cK, g.nc⟩).hit_first (Ne.symm ch1)
    obtain ⟨z₂, cz₂, jz₂⟩ := (hKout_conn c D.h₂ ⟨g.cK, g.nc⟩ ⟨D.K_h₂, h2_nR⟩).leave_last ch2
    exact D.two_full_win_rest_4 (fun _ h => h.1) (fun h => h.2.2 rfl) cr
      ⟨D.K_h₁, h1_nR, Ne.symm ch1⟩ ⟨D.K_h₂, h2_nR, Ne.symm ch2⟩ sP1_r sP2_r exR
      ⟨z₁, jz₁.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩, z₁c⟩
      ⟨z₂, (jz₂.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩).symm, cz₂⟩
  -- Now define `Y_z' := Join G (fun v => (D.K v ∨ v = D.z) ∧ v ≠ D.h₄) D.z`!
  let Kz_nh4 : V → Prop := fun v => (D.K v ∨ v = D.z) ∧ v ≠ D.h₄
  let Yz' : V → Prop := Join G Kz_nh4 D.z
  have zh4_ne : D.z ≠ D.h₄ := fun e => by have := D.O_h₄; rw [← e] at this; have := D.cz; unfold O at this; omega
  have zYz' : Yz' D.z := .refl ⟨.inr rfl, zh4_ne⟩
  -- **Check if `Yz' ~ w₄`!**
  by_cases hYz'_w4 : ∃ u, Yz' u ∧ G.adj u D.w₄
  · obtain ⟨u_w, hu_w, uw4⟩ := hYz'_w4
    have uw_nz : u_w ≠ D.z := fun e => hzw4 (e ▸ uw4)
    -- Walk in `Kz_nh4` from `z` to `u_w`, leaving `z`!
    -- Split on whether the walk stays in `R` (`∀ v`, stays in `R \ {h₄}`) OR hits `c`!
    let R_nh4 : V → Prop := fun v => R v ∧ v ≠ D.h₄
    let Yz : V → Prop := Join G R_nh4 D.z
    by_cases hYz_w4 : ∃ u, Yz u ∧ G.adj u D.w₄
    · -- Case 1: `Yz` reaches `w₄` inside `R \ {h₄}`!
      obtain ⟨u, hu, uw⟩ := hYz_w4
      have u_nz : u ≠ D.z := fun e => hzw4 (e ▸ uw)
      obtain ⟨v0, zv0, jv0⟩ := hu.leave_last u_nz.symm
      have jv0_K : Join G (fun v => R v ∧ v ≠ D.h₄ ∧ v ≠ D.z) v0 u := jv0.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩
      have s_w4 : Can G (onSet K₃ ⊞ D.P₃ ⊞ onSet (fun v => R v ∧ v ≠ D.h₄ ∧ v ≠ D.z)) (single D.w₄ 1) :=
        (((hK3_z2.trans (Can.move zv0)).left (onSet (fun v => R v ∧ v ≠ D.h₄ ∧ v ≠ D.z))).more fun v => by
          simp only [addBoard]; omega).trans
          ((go jv0_K uw (fun h => by
            rcases g.sub D.w₄ h.1 with k | e
            · have := k.last; have := D.door₄.2; unfold O at this; omega
            · exact D.dz₄ e.symm)).more fun v => by simp only [addBoard]; omega)
      have w1 : Can G (onSet K₃ ⊞ D.P₃ ⊞ onSet (fun v => R v ∧ v ≠ D.h₄ ∧ v ≠ D.z) ⊞ (single D.x₄ 2 ⊞ single D.h₄ 1)) (single r 1) :=
        LeafFiveProof.can_join_door D.door₄.1 s_w4 (LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄)
      -- Note `h₄ ∈ R ∨ h₄ = c` (since `x₄ ∈ R, x₄ ~ h₄`): in BOTH cases `h₄ ∉ K_rest`!
      have h4_nKrest : ¬ K_rest D.h₄ := fun h => h.2.2 (g.exitK D.x₄ D.h₄ g.x4 D.x₄h₄ jh₄ h.2.1)
      refine D.deliver_of_can w1 rest_wins_one fun v => ?_
      have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv
      have hon : onSet (fun v => R v ∧ v ≠ D.h₄ ∧ v ≠ D.z) v + single D.h₄ 1 v + onSet K_rest v ≤ onSet D.K v := by
        by_cases e : v = D.h₄
        · subst v; simp [onSet, single, h4_nKrest, jh₄]
        · by_cases a : R v ∧ v ≠ D.h₄ ∧ v ≠ D.z
          · have nk : ¬ K_rest v := fun k => k.2.1 a.1
            have kv : D.K v := (g.sub v a.1).resolve_right a.2.2
            simp [onSet, single, e, a, nk, kv]
          · have na : ¬ (R v ∧ v ≠ D.z) := fun h => a ⟨h.1, e, h.2⟩
            by_cases k : K_rest v
            · simp [onSet, single, e, a, na, k, k.1]
            · simp [onSet, single, e, a, na, k]
      simp only [addBoard]; omega
    · -- `Yz` misses `w₄`, while `Yz' ~ w₄`! So `hu_w` MUST cross out of `R` into `K_out`, hence hits `c` (`c ≠ h₄`, `h₄ ∈ R`)!
      have hc_nh4 : c ≠ D.h₄ := fun e => by
        -- If `c = h₄`, then `R_nh4` has NO exit in `Kz_nh4` at all, so `Yz' ⊆ Yz`, contradicting `¬ hYz_w4`!
        have sub_Yz : ∀ {v}, Yz' v → Yz v := fun {v} j => by
          induction j with
          | refl _ => exact .refl ⟨g.hz, zh4_ne⟩
          | @tail a b _ ab hb ih =>
            by_cases rb : R b
            · exact ih.tail ab ⟨rb, hb.2⟩
            · rcases hb.1 with kb | rfl
              · exact absurd (g.exitK a b ih.last.1 ab kb rb) (e ▸ hb.2)
              · exact absurd g.hz rb
        exact hYz_w4 ⟨u_w, sub_Yz hu_w, uw4⟩
      have h4R : R D.h₄ := Classical.byContradiction fun n => hc_nh4 (g.exitK D.x₄ D.h₄ g.x4 D.x₄h₄ jh₄ n).symm
      -- Find `p_c ∈ Yz` with `p_c ~ c` via `Join.cross` on `hu_w`!
      have hc_hit : ∃ u, Yz u ∧ G.adj u c := by
        obtain ⟨p, q, _, py, hq, nq, pq⟩ := hu_w.cross (.refl ⟨g.hz, zh4_ne⟩) (fun yu => hYz_w4 ⟨u_w, yu, uw4⟩)
        have nrq : ¬ R q := fun rq => nq (py.tail pq ⟨rq, hq.2⟩)
        rcases hq.1 with kq | rfl
        · exact ⟨p, py, g.exitK p q py.last.1 pq kq nrq ▸ pq⟩
        · exact absurd g.hz nrq
      obtain ⟨p_c, hp_c, pc_c⟩ := hc_hit
      -- Build `A_in := onSet K₃ ⊞ P₃ ⊞ onSet (Yz \ {z}) ⊞ single c 1 ⊞ single x₄ 2 ⊞ single h₄ 1 → single c 2 ⊞ single w₄ 1`!
      let Yz_nz : V → Prop := fun v => Yz v ∧ v ≠ D.z
      let A_in : Board V := onSet K₃ ⊞ D.P₃ ⊞ onSet Yz_nz ⊞ single c 1 ⊞ single D.x₄ 2 ⊞ single D.h₄ 1
      have hAc2w : Can G A_in (single c 2 ⊞ single D.w₄ 1) := by
        have s_c : Can G (onSet K₃ ⊞ D.P₃ ⊞ onSet Yz_nz) (single c 1) := by
          by_cases pz : p_c = D.z
          · subst pz; exact (hK3_z2.trans (Can.move pc_c)).more fun v => by simp only [addBoard]; omega
          · obtain ⟨v0, zv0, jv0⟩ := (Join.in_comp hp_c (.refl ⟨g.hz, zh4_ne⟩)).leave_last (Ne.symm pz)
            exact (((hK3_z2.trans (Can.move zv0)).left (onSet Yz_nz)).more fun v => by simp only [addBoard]; omega).trans
              ((go jv0 pc_c (fun h => g.nc h.1.last.1)).more fun v => by simp only [addBoard, Yz_nz, Yz]; omega)
        exact ((s_c.left (single c 1)).less (U := single c 2) fun v => by
          by_cases e : v = c <;> simp [addBoard, single, e]).add (LeafFiveProof.can_half_door D.x₄h₄ D.h₄w₄)
          |>.more fun v => by simp only [A_in, addBoard]; omega
      have hcov_A_Krest : ∀ v, A_in v + onSet K_rest v + D.P₁ v + D.P₂ v ≤ C v := fun v => by
        have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv
        have hon : onSet Yz_nz v + single c 1 v + single D.h₄ 1 v + onSet K_rest v ≤ onSet D.K v := by
          by_cases a : Yz_nz v
          · have nvc : v ≠ c := fun e => g.nc (e ▸ a.1.last.1)
            have nvh : v ≠ D.h₄ := a.1.last.2
            have nkr : ¬ K_rest v := fun k => k.2.1 a.1.last.1
            have kv : D.K v := (g.sub v a.1.last.1).resolve_right a.2
            simp [onSet, single, a, nvc, nvh, nkr, kv]
          · by_cases vc : v = c
            · subst v; have nkr : ¬ K_rest c := fun k => k.2.2 rfl
              simp [onSet, single, a, hc_nh4, nkr, g.cK]
            · by_cases vh : v = D.h₄
              · subst v; have nkr : ¬ K_rest D.h₄ := fun k => k.2.1 h4R
                simp [onSet, single, a, vc, nkr, jh₄]
              · by_cases kr : K_rest v
                · simp [onSet, single, a, vc, vh, kr, kr.1]
                · simp [onSet, single, a, vc, vh, kr]
        simp only [A_in, addBoard]; omega
      -- Now split on whether `hu_w` ends inside `R_nh4 \ Yz` after its last visit to `c`, OR yields `K_out ~ w₄`!
      have hKout_or_win : Delivers G C r 2 ∨ ∃ u_t, K_out u_t ∧ G.adj u_t D.w₄ := by
        by_cases uwc : u_w = c
        · exact .inr ⟨c, ⟨g.cK, g.nc⟩, uwc ▸ uw4⟩
        · rcases hu_w.suffix_out (P := fun v => v = c) uwc with ⟨_, jnc⟩ | ⟨p, q, _, hp, pq, jq⟩
          · -- Cannot avoid `c`: every exit of `R_nh4` in `Kz_nh4` is `c`, so `u_w ∈ Yz`, contradiction!
            exfalso
            have stay_R : ∀ {v}, Join G (fun w => Kz_nh4 w ∧ w ≠ c) D.z v → Yz v := fun {v} j => by
              induction j with
              | refl _ => exact .refl ⟨g.hz, zh4_ne⟩
              | @tail a b _ ab hb ih =>
                by_cases rb : R b
                · exact ih.tail ab ⟨rb, hb.1.2⟩
                · rcases hb.1.1 with kb | rfl
                  · exact absurd (g.exitK a b ih.last.1 ab kb rb) hb.2
                  · exact absurd g.hz rb
            exact hYz_w4 ⟨u_w, stay_R jnc, uw4⟩
          · subst p
            by_cases rq : R q
            · left
              -- Entire suffix `jq` stays in `R_rem := fun v => R v ∧ v ≠ h₄ ∧ ¬ Yz v`!
              have jq_R : Join G R_nh4 q u_w := by
                have aux : ∀ {v}, Join G (fun w => Kz_nh4 w ∧ w ≠ c) q v → Join G R_nh4 q v := fun {v} j => by
                  induction j with
                  | refl hq => exact .refl ⟨rq, hq.1.2⟩
                  | @tail a b _ ab hb ih =>
                    by_cases rb : R b
                    · exact ih.tail ab ⟨rb, hb.1.2⟩
                    · rcases hb.1.1 with kb | rfl
                      · exact absurd (g.exitK a b ih.last.1 ab kb rb) hb.2
                      · exact absurd g.hz rb
                exact aux jq
              let R_rem : V → Prop := fun v => R v ∧ v ≠ D.h₄ ∧ ¬ Yz v
              have jq_rem : Join G R_rem q u_w := by
                have hback : ∀ {v}, Join G R_nh4 u_w v → Join G R_rem u_w v := fun {v} j => by
                  induction j with
                  | refl hu => exact .refl ⟨hu.1, hu.2, fun yu => hYz_w4 ⟨u_w, yu, uw4⟩⟩
                  | @tail a b _ ab hb ih =>
                    exact ih.tail ab ⟨hb.1, hb.2, fun yb => ih.last.2.2 (yb.tail (G.symm ab) ⟨ih.last.1, ih.last.2.1⟩)⟩
                exact (hback jq_R.symm).symm
              have nw4_rem : ¬ R_rem D.w₄ := fun h => by
                rcases g.sub D.w₄ h.1 with kw | ez
                · have := kw.last; have := D.door₄.2; unfold O at this; omega
                · exact D.dz₄ ez.symm
              have s_w4 : Can G (single c 2 ⊞ onSet R_rem) (single D.w₄ 1) :=
                (((Can.move pq).left (onSet R_rem)).more fun v => by simp only [addBoard]; omega).trans
                  ((go jq_rem uw4 nw4_rem).more fun v => by simp only [addBoard]; omega)
              have w1 : Can G (A_in ⊞ onSet R_rem) (single r 1) :=
                ((hAc2w.left (onSet R_rem)).more fun v => by simp only [addBoard]; omega).trans
                  (((s_w4.left (single D.w₄ 1)).more fun v => by simp only [addBoard]; omega).trans
                    (LeafFiveProof.can_join_door D.door₄.1 (Can.refl _) (Can.refl _)))
              refine D.deliver_of_can w1 rest_wins_one fun v => ?_
              have hc := D.cover v; have hcv := hcov v; unfold FFFHs.O at hcv
              have hon : onSet Yz_nz v + single c 1 v + single D.h₄ 1 v + onSet R_rem v + onSet K_rest v ≤ onSet D.K v := by
                by_cases a : Yz_nz v
                · have nvc : v ≠ c := fun e => g.nc (e ▸ a.1.last.1)
                  have nvh : v ≠ D.h₄ := a.1.last.2
                  have nrem : ¬ R_rem v := fun h => h.2.2 a.1
                  have nkr : ¬ K_rest v := fun k => k.2.1 a.1.last.1
                  have kv : D.K v := (g.sub v a.1.last.1).resolve_right a.2
                  simp [onSet, single, a, nvc, nvh, nrem, nkr, kv]
                · by_cases vc : v = c
                  · subst v; have nrem : ¬ R_rem c := fun h => g.nc h.1
                    have nkr : ¬ K_rest c := fun k => k.2.2 rfl
                    simp [onSet, single, a, hc_nh4, nrem, nkr, g.cK]
                  · by_cases vh : v = D.h₄
                    · subst v; have nrem : ¬ R_rem D.h₄ := fun h => h.2.1 rfl
                      have nkr : ¬ K_rest D.h₄ := fun k => k.2.1 h4R
                      simp [onSet, single, a, vc, nrem, nkr, jh₄]
                    · by_cases rem : R_rem v
                      · have nkr : ¬ K_rest v := fun k => k.2.1 rem.1
                        have nz : v ≠ D.z := fun e => rem.2.2 (e ▸ .refl ⟨g.hz, zh4_ne⟩)
                        have kv : D.K v := (g.sub v rem.1).resolve_right nz
                        simp [onSet, single, a, vc, vh, rem, nkr, kv]
                      · by_cases kr : K_rest v
                        · simp [onSet, single, a, vc, vh, rem, kr, kr.1]
                        · simp [onSet, single, a, vc, vh, rem, kr]
              simp only [A_in, addBoard]; omega
            · -- `¬ R q`: entire suffix `jq` stays in `K_rest` (since `c` is unique `K`-exit of `R`), so `u_w ∈ K_out`!
              right
              have uw_Kout : K_out u_w := by
                have aux : ∀ {v}, Join G (fun w => Kz_nh4 w ∧ w ≠ c) q v → K_rest v := fun {v} j => by
                  induction j with
                  | refl hq => exact ⟨hq.1.1.resolve_right (fun e => rq (e ▸ g.hz)), rq, hq.2⟩
                  | @tail a b _ ab hb ih =>
                    have nrb : ¬ R b := fun rb => ih.2.2 (g.exitK b a rb (G.symm ab) ih.1 ih.2.1)
                    exact ⟨hb.1.1.resolve_right (fun e => nrb (e ▸ g.hz)), nrb, hb.2⟩
                have kr := aux jq
                exact ⟨kr.1, kr.2.1⟩
              exact ⟨u_w, uw_Kout, uw4⟩
      rcases hKout_or_win with win | ⟨u_t, hu_t, u_t_w4⟩
      · exact win
      -- Now **`A_in → single c 2 ⊞ single w₄ 1`** AND **`K_out ~ w₄`** (`u_t ∈ K_out, u_t ~ w₄`)!
      -- Clone `close_c2_target` (specialized to `t = D.w₄, T_ext = single D.w₄ 1, cap_t = 1`)!
      have ht_one : Can G (single D.w₄ 1 ⊞ single D.w₄ 1) (single r 1) :=
        LeafFiveProof.can_join_door D.door₄.1 (Can.refl _) (Can.refl _)
      have nw4_Kout : ¬ K_out D.w₄ := fun h => by have := h.1.last; have := D.door₄.2; unfold O at this; omega
      have nh1w4 : ¬ G.adj D.h₁ D.w₄ := D.h₁_nw D.w₄ (.inr (.inr rfl))
      have nh2w4 : ¬ G.adj D.h₂ D.w₄ := D.h₂_nw D.w₄ (.inr (.inr rfl))
      by_cases ut_c : u_t = c
      · subst ut_c
        have w1 : Can G A_in (single r 1) :=
          hAc2w.trans (LeafFiveProof.can_join_door D.door₄.1 (Can.move u_t_w4) (Can.refl _))
        exact D.deliver_of_can w1 rest_wins_one fun v => by have := hcov_A_Krest v; simp only [addBoard]; omega
      have ut_rest : K_rest u_t := ⟨hu_t.1, hu_t.2, ut_c⟩
      -- Helper for `c = h₁` (and `c = h₂` via `swap12`)!
      have close_c_eq_h : ∀ (D' : FFFHs G r C) (R' : V → Prop) (g' : D'.GoodCut7B2 R' c)
          (ceqh : c = D'.h₁)
          (hcov' : ∀ v, A_in v + onSet (fun v => D'.K v ∧ ¬ R' v ∧ v ≠ c) v + D'.P₁ v + D'.P₂ v ≤ C v)
          (hut' : D'.K u_t ∧ ¬ R' u_t ∧ u_t ≠ c), Delivers G C r 2 := by
        intro D' R' g' ceqh hcov' hut'
        subst ceqh
        let Kout' : V → Prop := fun v => D'.K v ∧ ¬ R' v
        let Kr : V → Prop := fun v => D'.K v ∧ ¬ R' v ∧ v ≠ D'.h₁
        have h2nR' : ¬ R' D'.h₂ := fun h => g'.no2 D'.h₂ h D'.f₂.hw
        have h2Kr : Kr D'.h₂ := ⟨D'.K_h₂, h2nR', D'.dh₁₂.symm⟩
        have hKout'_conn : ∀ a b, Kout' a → Kout' b → Join G Kout' a b := fun a b ha hb =>
          comp_compl_of_shell_one D'.K_conn g'.exitK ha.1 ha.2 hb.1 hb.2
        have sP2_Kr : ∀ v, 1 ≤ D'.P₂ v → Kr v := fun v hv =>
          ⟨D'.sP₂_K v hv, fun rv => D'.dh₁₂ (g'.exitK v D'.h₂ rv (D'.f₂.near v hv) D'.K_h₂ h2nR').symm,
           fun e => by have := D'.f₂.le D'.h₁; have := D'.f₂.even D'.h₁; have := D'.f₁.hub; rw [e] at hv; omega⟩
        have nw4_Kr : ¬ Kr D.w₄ := fun h => by have := h.1.last; have := D.door₄.2; unfold O at this; omega
        have h4_ext : Can G (A_in ⊞ D'.P₁) (single D'.h₁ 4 ⊞ single D.w₄ 1) :=
          ((hAc2w.add (Can.deliver.2 D'.f₁.two)).more fun v => by simp only [addBoard]; omega).less fun v => by
            by_cases e : v = D'.h₁ <;> simp [addBoard, single, e] <;> omega
        by_cases hj2t : Join G Kr D'.h₂ u_t
        · obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair D'.f₂
          have c_w4 : Can G (onSet Kr ⊞ D'.P₂) (single D.w₄ 1) :=
            LeafFiveProof.FFFH.comp_send_rim D'.P₂ px₂ (((Join.refl (sP2_Kr x₂ (by omega))).tail x₂h₂ h2Kr).trans hj2t) u_t_w4 nw4_Kr
          have wall : Can G ((A_in ⊞ D'.P₁) ⊞ (onSet Kr ⊞ D'.P₂)) (single r 2) :=
            ((h4_ext.add c_w4).trans (((Can.deliver.2 (hub_four_delivers D'.f₁.hw D'.f₁.door.1)).add ht_one).more fun v => by
              simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
          exact Can.deliver.1 (wall.more fun v => by have := hcov' v; dsimp only [Kr]; simp only [addBoard]; omega)
        · let C₂ : V → Prop := Join G Kr D'.h₂
          let C_t : V → Prop := Join G Kr u_t
          have disj2t : ∀ v, C₂ v → ¬ C_t v := fun v a b => hj2t (a.trans b.symm)
          obtain ⟨z₂, h1z₂, jz₂⟩ := (hKout'_conn D'.h₁ D'.h₂ ⟨g'.cK, g'.nc⟩ ⟨D'.K_h₂, h2nR'⟩).leave_last D'.dh₁₂
          obtain ⟨z_t, h1zt, jzt⟩ := (hKout'_conn D'.h₁ u_t ⟨g'.cK, g'.nc⟩ ⟨hut'.1, hut'.2.1⟩).leave_last hut'.2.2.symm
          have z2C2 : C₂ z₂ := (jz₂.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩).symm
          have ztCt : C_t z_t := (jzt.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩).symm
          have hsplit : Can G (single D'.h₁ 4 ⊞ single D.w₄ 1) (single D'.h₁ 2 ⊞ (single D'.h₁ 2 ⊞ single D.w₄ 1)) :=
            Can.of_le fun v => by by_cases e : v = D'.h₁ <;> simp [addBoard, single, e] <;> omega
          have w1_c2 : Can G (onSet C₂ ⊞ D'.P₂ ⊞ single D'.h₁ 2) (single r 1) :=
            (((Can.move h1z₂).left (onSet C₂ ⊞ D'.P₂)).more fun v => by simp only [addBoard]; omega).trans
              ((LeafFiveProof.full_win_with_extra D'.f₂ (Join.in_comp z2C2.symm z2C2)).more fun v => by
                simp only [addBoard, C₂]; omega)
          have w2_ct : Can G (onSet C_t ⊞ single D'.h₁ 2 ⊞ single D.w₄ 1) (single r 1) :=
            (((((Can.move h1zt).left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
              ((go (Join.in_comp ztCt.symm ztCt) u_t_w4 (fun h => nw4_Kr h.last)).more fun v => by
                simp only [addBoard, C_t]; omega)).left (single D.w₄ 1)).trans ht_one
          have wall : Can G ((A_in ⊞ D'.P₁) ⊞ (onSet C₂ ⊞ D'.P₂) ⊞ onSet C_t) (single r 2) :=
            (((h4_ext.trans hsplit).left ((onSet C₂ ⊞ D'.P₂) ⊞ onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
              (((w1_c2.add w2_ct).more fun v => by simp only [addBoard]; omega).less fun v => by
                by_cases e : v = r <;> simp [addBoard, single, e])
          refine Can.deliver.1 (wall.more fun v => ?_)
          have hon : onSet C₂ v + onSet C_t v ≤ onSet Kr v := by
            by_cases a : C₂ v
            · simp [onSet, a, disj2t v a, a.last]
            · by_cases b : C_t v
              · simp [onSet, a, b, b.last]
              · simp [onSet, a, b]
          have := hcov' v; dsimp only [Kr] at hon; simp only [addBoard]; omega
      by_cases ch1 : c = D.h₁
      · exact close_c_eq_h D R g ch1 hcov_A_Krest ut_rest
      by_cases ch2 : c = D.h₂
      · have hKeq : ∀ v, D.swap12.K v ↔ D.K v := fun v => ⟨fun j => D.j12.trans j, fun j => D.j12.symm.trans j⟩
        have g_sw : D.swap12.GoodCut7B2 R c :=
          ⟨fun v hv => (g.sub v hv).imp (hKeq v).2 id, g.hz, g.x4, (hKeq c).2 g.cK, g.nc,
           fun u v hu uv kv nv => g.exitK u v hu uv ((hKeq v).1 kv) nv, g.noR, g.no2, g.no1⟩
        exact close_c_eq_h D.swap12 R g_sw ch2 (fun v => by
          have := hcov_A_Krest v
          have hon : onSet (fun v => D.swap12.K v ∧ ¬ R v ∧ v ≠ c) v = onSet K_rest v := by
            by_cases kv : D.K v <;> simp [onSet, K_rest, hKeq v, kv]
          change A_in v + onSet (fun v => D.swap12.K v ∧ ¬ R v ∧ v ≠ c) v + D.P₂ v + D.P₁ v ≤ C v
          rw [hon]; omega) ⟨(hKeq u_t).2 ut_rest.1, ut_rest.2.1, ut_rest.2.2⟩
      -- Helper for `1 ≤ P₁ c` (and `1 ≤ P₂ c` via `swap12`)!
      have close_c_in_P : ∀ (D' : FFFHs G r C) (R' : V → Prop) (g' : D'.GoodCut7B2 R' c)
          (cnh1 : c ≠ D'.h₁) (cnh2 : c ≠ D'.h₂) (p1c : 1 ≤ D'.P₁ c) (nh1w : ¬ G.adj D'.h₁ D.w₄)
          (hcov' : ∀ v, A_in v + onSet (fun v => D'.K v ∧ ¬ R' v ∧ v ≠ c) v + D'.P₁ v + D'.P₂ v ≤ C v)
          (hut' : D'.K u_t ∧ ¬ R' u_t ∧ u_t ≠ c), Delivers G C r 2 := by
        intro D' R' g' cnh1 cnh2 p1c nh1w hcov' hut'
        let Kout' : V → Prop := fun v => D'.K v ∧ ¬ R' v
        let Kr : V → Prop := fun v => D'.K v ∧ ¬ R' v ∧ v ≠ c
        let Kr' : V → Prop := fun v => Kr v ∧ v ≠ D'.h₁
        have h1nR' : ¬ R' D'.h₁ := fun h => g'.no1 D'.h₁ h D'.f₁.hw
        have h2nR' : ¬ R' D'.h₂ := fun h => g'.no2 D'.h₂ h D'.f₂.hw
        have hKout'_conn : ∀ a b, Kout' a → Kout' b → Join G Kout' a b := fun a b ha hb =>
          comp_compl_of_shell_one D'.K_conn g'.exitK ha.1 ha.2 hb.1 hb.2
        have h1Kr : Kr D'.h₁ := ⟨D'.K_h₁, h1nR', cnh1.symm⟩
        have h2Kr' : Kr' D'.h₂ := ⟨⟨D'.K_h₂, h2nR', cnh2.symm⟩, D'.dh₁₂.symm⟩
        have utKr' : Kr' u_t := ⟨hut', fun e => nh1w (e ▸ u_t_w4)⟩
        have ch1_adj : G.adj c D'.h₁ := D'.f₁.near c p1c
        have p1c2 : 2 ≤ D'.P₁ c := by have := D'.f₁.even c; omega
        have nw4_Kr' : ¬ Kr' D.w₄ := fun h => by have := h.1.1.last; have := D.door₄.2; unfold O at this; omega
        by_cases p2c : 1 ≤ D'.P₂ c
        · have ch2_adj : G.adj c D'.h₂ := D'.f₂.near c p2c
          have p2c2 : 2 ≤ D'.P₂ c := by have := D'.f₂.even c; omega
          let C_t : V → Prop := Join G Kr' u_t
          have nw4_Ct : ¬ C_t D.w₄ := fun h => nw4_Kr' h.last
          by_cases hCt_c : ∃ z, C_t z ∧ G.adj c z
          · obtain ⟨z_t, hz_t, czt⟩ := hCt_c
            have step_t : Can G (single c 2 ⊞ onSet C_t) (single D.w₄ 1) :=
              (((Can.move czt).left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
                ((go (Join.in_comp hz_t.symm hz_t) u_t_w4 nw4_Ct).more fun v => by simp only [addBoard, C_t]; omega)
            have w1 : Can G (A_in ⊞ onSet C_t) (single r 1) :=
              ((hAc2w.left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
                (((step_t.left (single D.w₄ 1)).more fun v => by simp only [addBoard]; omega).trans ht_one)
            have w2 : Can G (D'.P₁ ⊞ D'.P₂ ⊞ single D'.h₁ 1) (single r 1) :=
              ((((Can.deliver.2 D'.f₁.two).add (Can.move ch1_adj)).add (Can.refl (G := G) (single D'.h₁ 1))).more fun v => by
                by_cases e : v = c
                · subst v; simp [addBoard, single]; omega
                · simp [addBoard, single, e]).less (fun v => by
                  by_cases e : v = D'.h₁ <;> simp [addBoard, single, e]) |>.trans
                (Can.deliver.2 (hub_four_delivers D'.f₁.hw D'.f₁.door.1))
            refine D'.deliver_of_can w1 w2 fun v => ?_
            have hon : onSet C_t v + single D'.h₁ 1 v ≤ onSet Kr v := by
              by_cases a : C_t v
              · simp [onSet, single, a, a.last.2, a.last.1]
              · by_cases eh : v = D'.h₁
                · subst v; simp [onSet, single, a, h1Kr]
                · simp [onSet, single, a, eh]
            have := hcov' v; dsimp only [Kr] at hon; simp only [addBoard]; omega
          · have nh2_Ct : ¬ C_t D'.h₂ := fun h => hCt_c ⟨D'.h₂, h, ch2_adj⟩
            have hCt_h1 : ∃ z, C_t z ∧ G.adj D'.h₁ z := by
              rcases (hKout'_conn c u_t ⟨g'.cK, g'.nc⟩ ⟨hut'.1, hut'.2.1⟩).suffix_out (P := fun v => v = c ∨ v = D'.h₁)
                  (fun h => h.elim hut'.2.2 utKr'.2) with ⟨nc, _⟩ | ⟨p, z, _, hp, pz, jz⟩
              · exact absurd (.inl rfl) nc
              · have jz' : C_t z := (jz.mono fun _ h => ⟨⟨h.1.1, h.1.2, fun e => h.2 (.inl e)⟩, fun e => h.2 (.inr e)⟩).symm
                rcases hp with rfl | rfl
                · exact absurd ⟨z, jz', pz⟩ hCt_c
                · exact ⟨z, jz', pz⟩
            obtain ⟨z_t, hz_t, h1zt⟩ := hCt_h1
            have w1_ext : Can G (A_in ⊞ D'.P₂ ⊞ single D'.h₂ 1) (single r 1 ⊞ single D.w₄ 1) :=
              ((hAc2w.add ((Can.deliver.2 D'.f₂.two).add (Can.refl (G := G) (single D'.h₂ 1)))).more fun v => by
                simp only [addBoard]; omega).trans
                (((((Can.move ch2_adj).add (Can.refl (G := G) (single D'.h₂ 3))).less fun v => by
                  by_cases e : v = D'.h₂ <;> simp [addBoard, single, e]).trans
                  (Can.deliver.2 (hub_four_delivers D'.f₂.hw D'.f₂.door.1))).left (single D.w₄ 1) |>.more fun v => by
                    by_cases e : v = D'.h₂ <;> simp [addBoard, single, e] <;> omega)
            have w2_t : Can G (onSet C_t ⊞ D'.P₁) (single D.w₄ 1) :=
              (((Can.deliver.2 D'.f₁.two).trans (Can.move h1zt)).left (onSet C_t)).trans
                ((go (Join.in_comp hz_t.symm hz_t) u_t_w4 nw4_Ct).more fun v => by simp only [addBoard, C_t]; omega) |>.more fun v => by
                  simp only [addBoard]; omega
            have wall : Can G ((A_in ⊞ D'.P₂ ⊞ single D'.h₂ 1) ⊞ (onSet C_t ⊞ D'.P₁)) (single r 2) :=
              ((w1_ext.add w2_t).trans (((Can.refl (G := G) (single r 1)).add ht_one).more fun v => by
                simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
            refine Can.deliver.1 (wall.more fun v => ?_)
            have hon : single D'.h₂ 1 v + onSet C_t v ≤ onSet Kr v := by
              by_cases eh : v = D'.h₂
              · subst v; simp [onSet, single, nh2_Ct, h2Kr'.1]
              · by_cases a : C_t v
                · simp [onSet, single, eh, a, a.last.1]
                · simp [onSet, single, eh, a]
            have := hcov' v; dsimp only [Kr] at hon; simp only [addBoard]; omega
        have sP2Kr' : ∀ v, 1 ≤ D'.P₂ v → Kr' v := fun v hv =>
          ⟨⟨D'.sP₂_K v hv, fun rv => cnh2 (g'.exitK v D'.h₂ rv (D'.f₂.near v hv) D'.K_h₂ h2nR').symm,
            fun e => p2c (e ▸ hv)⟩,
           fun e => by have := D'.f₂.le D'.h₁; have := D'.f₂.even D'.h₁; have := D'.f₁.hub; rw [e] at hv; omega⟩
        have h1_4_ext : Can G (A_in ⊞ D'.P₁ ⊞ single D'.h₁ 1) (single D'.h₁ 4 ⊞ single D.w₄ 1) :=
          ((hAc2w.add ((Can.deliver.2 D'.f₁.two).add (Can.refl (G := G) (single D'.h₁ 1)))).more fun v => by
            simp only [addBoard]; omega).trans
            ((((Can.move ch1_adj).add (Can.refl (G := G) (single D'.h₁ 3))).less fun v => by
              by_cases e : v = D'.h₁ <;> simp [addBoard, single, e]).left (single D.w₄ 1) |>.more fun v => by
                by_cases e : v = D'.h₁ <;> simp [addBoard, single, e] <;> omega)
        by_cases hj2t : Join G Kr' D'.h₂ u_t
        · obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair D'.f₂
          have c_t : Can G (onSet Kr' ⊞ D'.P₂) (single D.w₄ 1) :=
            LeafFiveProof.FFFH.comp_send_rim D'.P₂ px₂ (((Join.refl (sP2Kr' x₂ (by omega))).tail x₂h₂ h2Kr').trans hj2t) u_t_w4 nw4_Kr'
          have wall : Can G ((A_in ⊞ D'.P₁ ⊞ single D'.h₁ 1) ⊞ (onSet Kr' ⊞ D'.P₂)) (single r 2) :=
            ((h1_4_ext.add c_t).trans (((Can.deliver.2 (hub_four_delivers D'.f₁.hw D'.f₁.door.1)).add ht_one).more fun v => by
              simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
          refine Can.deliver.1 (wall.more fun v => ?_)
          have hon : single D'.h₁ 1 v + onSet Kr' v ≤ onSet Kr v := by
            by_cases e : v = D'.h₁
            · subst v; simp [onSet, single, Kr', h1Kr]
            · by_cases kv : Kr v <;> simp [onSet, single, Kr', e, kv]
          have := hcov' v; dsimp only [Kr] at hon; simp only [addBoard]; omega
        · let C₂ : V → Prop := Join G Kr' D'.h₂
          let C_t : V → Prop := Join G Kr' u_t
          have disj2t : ∀ v, C₂ v → ¬ C_t v := fun v a b => hj2t (a.trans b.symm)
          have touch_c_or_h1 : ∀ {x : V}, Kr' x → (∃ z, Join G Kr' x z ∧ G.adj c z) ∨ (∃ z, Join G Kr' x z ∧ G.adj D'.h₁ z) := by
            intro x hx
            rcases (hKout'_conn c x ⟨g'.cK, g'.nc⟩ ⟨hx.1.1, hx.1.2.1⟩).suffix_out (P := fun v => v = c ∨ v = D'.h₁)
                (fun h => h.elim hx.1.2.2 hx.2) with ⟨nc, _⟩ | ⟨p, z, _, hp, pz, jz⟩
            · exact absurd (.inl rfl) nc
            · have jz' : Join G Kr' x z := (jz.mono fun _ h => ⟨⟨h.1.1, h.1.2, fun e => h.2 (.inl e)⟩, fun e => h.2 (.inr e)⟩).symm
              rcases hp with rfl | rfl
              · exact .inl ⟨z, jz', pz⟩
              · exact .inr ⟨z, jz', pz⟩
          have hhon : ∀ v, single D'.h₁ 1 v + onSet C₂ v + onSet C_t v ≤ onSet Kr v := fun v => by
            by_cases e : v = D'.h₁
            · subst v; have n2 : ¬ C₂ D'.h₁ := fun h => h.last.2 rfl
              have nt' : ¬ C_t D'.h₁ := fun h => h.last.2 rfl
              simp [onSet, single, n2, nt', h1Kr]
            · by_cases a : C₂ v
              · simp [onSet, single, e, a, disj2t v a, a.last.1]
              · by_cases b : C_t v
                · simp [onSet, single, e, a, b, b.last.1]
                · simp [onSet, single, e, a, b]
          rcases touch_c_or_h1 utKr' with ⟨z_t, hz_t, czt⟩ | ⟨z_t, hz_t, h1zt⟩
          · have step_t : Can G (single c 2 ⊞ onSet C_t) (single D.w₄ 1) :=
              (((Can.move czt).left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
                ((go (Join.in_comp hz_t.symm hz_t) u_t_w4 (fun h => nw4_Kr' h.last)).more fun v => by
                  simp only [addBoard, C_t]; omega)
            have w1 : Can G (A_in ⊞ onSet C_t) (single r 1) :=
              ((hAc2w.left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
                (((step_t.left (single D.w₄ 1)).more fun v => by simp only [addBoard]; omega).trans ht_one)
            have w2 : Can G (onSet C₂ ⊞ D'.P₁ ⊞ D'.P₂) (single r 1) := by
              rcases touch_c_or_h1 h2Kr' with ⟨z₂, hz₂, cz₂⟩ | ⟨z₂, hz₂, h1z₂⟩
              · exact (((Can.move cz₂).left (onSet C₂ ⊞ D'.P₂)).more fun v => by
                  by_cases e : v = c
                  · subst v; simp [addBoard, single]; omega
                  · simp [addBoard, single, e]).trans
                  ((LeafFiveProof.full_win_with_extra D'.f₂ (Join.in_comp hz₂.symm hz₂)).more fun v => by
                    simp only [addBoard, C₂]; omega)
              · exact (((Can.deliver.2 D'.f₁.two).trans (Can.move h1z₂)).left (onSet C₂ ⊞ D'.P₂)).trans
                  ((LeafFiveProof.full_win_with_extra D'.f₂ (Join.in_comp hz₂.symm hz₂)).more fun v => by
                    simp only [addBoard, C₂]; omega) |>.more fun v => by simp only [addBoard]; omega
            exact D'.deliver_of_can w1 w2 fun v => by
              have := hcov' v; have hh := hhon v; dsimp only [Kr] at hh; simp only [addBoard]; omega
          · rcases touch_c_or_h1 h2Kr' with ⟨z₂, hz₂, cz₂⟩ | ⟨z₂, hz₂, h1z₂⟩
            · have step_2 : Can G (single c 2 ⊞ onSet C₂ ⊞ D'.P₂) (single r 1) :=
                (((Can.move cz₂).left (onSet C₂ ⊞ D'.P₂)).more fun v => by simp only [addBoard]; omega).trans
                  ((LeafFiveProof.full_win_with_extra D'.f₂ (Join.in_comp hz₂.symm hz₂)).more fun v => by
                    simp only [addBoard, C₂]; omega)
              have w1_ext : Can G (A_in ⊞ onSet C₂ ⊞ D'.P₂) (single r 1 ⊞ single D.w₄ 1) :=
                ((hAc2w.left (onSet C₂ ⊞ D'.P₂)).more fun v => by simp only [addBoard]; omega).trans
                  ((step_2.left (single D.w₄ 1)).more fun v => by simp only [addBoard]; omega)
              have w2_t : Can G (onSet C_t ⊞ D'.P₁) (single D.w₄ 1) :=
                (((Can.deliver.2 D'.f₁.two).trans (Can.move h1zt)).left (onSet C_t)).trans
                  ((go (Join.in_comp hz_t.symm hz_t) u_t_w4 (fun h => nw4_Kr' h.last)).more fun v => by
                    simp only [addBoard, C_t]; omega) |>.more fun v => by simp only [addBoard]; omega
              have wall : Can G ((A_in ⊞ onSet C₂ ⊞ D'.P₂) ⊞ (onSet C_t ⊞ D'.P₁)) (single r 2) :=
                ((w1_ext.add w2_t).trans (((Can.refl (G := G) (single r 1)).add ht_one).more fun v => by
                  simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
              exact Can.deliver.1 (wall.more fun v => by
                have := hcov' v; have hh := hhon v; dsimp only [Kr] at hh; simp only [addBoard]; omega)
            · have hsplit4 : Can G (single D'.h₁ 4 ⊞ single D.w₄ 1) (single D'.h₁ 2 ⊞ (single D'.h₁ 2 ⊞ single D.w₄ 1)) :=
                Can.of_le fun v => by by_cases e : v = D'.h₁ <;> simp [addBoard, single, e] <;> omega
              have w1_c2 : Can G (onSet C₂ ⊞ D'.P₂ ⊞ single D'.h₁ 2) (single r 1) :=
                (((Can.move h1z₂).left (onSet C₂ ⊞ D'.P₂)).more fun v => by simp only [addBoard]; omega).trans
                  ((LeafFiveProof.full_win_with_extra D'.f₂ (Join.in_comp hz₂.symm hz₂)).more fun v => by
                    simp only [addBoard, C₂]; omega)
              have w2_ct : Can G (onSet C_t ⊞ single D'.h₁ 2 ⊞ single D.w₄ 1) (single r 1) :=
                (((((Can.move h1zt).left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
                  ((go (Join.in_comp hz_t.symm hz_t) u_t_w4 (fun h => nw4_Kr' h.last)).more fun v => by
                    simp only [addBoard, C_t]; omega)).left (single D.w₄ 1)).trans ht_one
              have wall : Can G ((A_in ⊞ D'.P₁ ⊞ single D'.h₁ 1) ⊞ (onSet C₂ ⊞ D'.P₂) ⊞ onSet C_t) (single r 2) :=
                (((h1_4_ext.trans hsplit4).left ((onSet C₂ ⊞ D'.P₂) ⊞ onSet C_t)).more fun v => by
                  simp only [addBoard]; omega).trans
                  (((w1_c2.add w2_ct).more fun v => by simp only [addBoard]; omega).less fun v => by
                    by_cases e : v = r <;> simp [addBoard, single, e])
              exact Can.deliver.1 (wall.more fun v => by
                have := hcov' v; have hh := hhon v; dsimp only [Kr] at hh; simp only [addBoard]; omega)
      by_cases p1c : 1 ≤ D.P₁ c
      · exact close_c_in_P D R g ch1 ch2 p1c nh1w4 hcov_A_Krest ut_rest
      by_cases p2c : 1 ≤ D.P₂ c
      · have hKeq : ∀ v, D.swap12.K v ↔ D.K v := fun v => ⟨fun j => D.j12.trans j, fun j => D.j12.symm.trans j⟩
        have g_sw : D.swap12.GoodCut7B2 R c :=
          ⟨fun v hv => (g.sub v hv).imp (hKeq v).2 id, g.hz, g.x4, (hKeq c).2 g.cK, g.nc,
           fun u v hu uv kv nv => g.exitK u v hu uv ((hKeq v).1 kv) nv, g.noR, g.no2, g.no1⟩
        exact close_c_in_P D.swap12 R g_sw ch2 ch1 p2c nh2w4 (fun v => by
          have := hcov_A_Krest v
          have hon : onSet (fun v => D.swap12.K v ∧ ¬ R v ∧ v ≠ c) v = onSet K_rest v := by
            by_cases kv : D.K v <;> simp [onSet, K_rest, hKeq v, kv]
          change A_in v + onSet (fun v => D.swap12.K v ∧ ¬ R v ∧ v ≠ c) v + D.P₂ v + D.P₁ v ≤ C v
          rw [hon]; omega) ⟨(hKeq u_t).2 ut_rest.1, ut_rest.2.1, ut_rest.2.2⟩
      -- Now `c ≠ h₁`, `c ≠ h₂`, `P₁ c = 0`, `P₂ c = 0` → `h₁, h₂, supp P₁, supp P₂ ⊆ K_rest`!
      have h1Kr : K_rest D.h₁ := ⟨D.K_h₁, h1_nR, Ne.symm ch1⟩
      have h2Kr : K_rest D.h₂ := ⟨D.K_h₂, h2_nR, Ne.symm ch2⟩
      have sP1_r : ∀ v, 1 ≤ D.P₁ v → K_rest v := fun v hv =>
        ⟨D.sP₁_K v hv, fun rv => ch1 (g.exitK v D.h₁ rv (D.f₁.near v hv) D.K_h₁ h1_nR).symm, fun e => p1c (e ▸ hv)⟩
      have sP2_r : ∀ v, 1 ≤ D.P₂ v → K_rest v := fun v hv =>
        ⟨D.sP₂_K v hv, fun rv => ch2 (g.exitK v D.h₂ rv (D.f₂.near v hv) D.K_h₂ h2_nR).symm, fun e => p2c (e ▸ hv)⟩
      have nw4_Kr : ¬ K_rest D.w₄ := fun h => nw4_Kout ⟨h.1, h.2.1⟩
      by_cases hj12_r : Join G K_rest D.h₁ D.h₂
      · -- **`L4` (`menger_hub_exit_four`) on `K_out` with `u = c, t = w₄, cap_t = 1` + maximality `hmax`!**
        have h12_nc : Join G (fun v => K_out v ∧ v ≠ c) D.h₁ D.h₂ := hj12_r.mono fun _ ⟨a, b, d⟩ => ⟨⟨a, b⟩, d⟩
        have hfeed : ∀ {T_out : Board V}, Can G (onSet K_out ⊞ D.P₁ ⊞ D.P₂ ⊞ single c 1) T_out →
            Can G (A_in ⊞ onSet K_rest ⊞ D.P₁ ⊞ D.P₂) (T_out ⊞ single D.w₄ 1) := fun hcan =>
          ((hAc2w.left (onSet K_rest ⊞ D.P₁ ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
            ((hcan.left (single D.w₄ 1)).more fun v => by
              have hon : onSet K_out v + single c 1 v ≤ single c 2 v + onSet K_rest v := by
                by_cases vc : v = c
                · subst v; simp [onSet, single, K_out, K_rest, g.cK, g.nc]
                · by_cases ko : K_out v
                  · simp [onSet, single, vc, ko, K_rest, ko.1, ko.2]
                  · simp [onSet, single, vc, ko, K_rest]
              simp only [addBoard]; omega)
        rcases menger_hub_exit_four hKout_conn D.f₁ D.f₂ D.dh₁₂ ⟨D.K_h₁, h1_nR⟩ ⟨D.K_h₂, h2_nR⟩
            (fun v hv => ⟨(sP1_r v hv).1, (sP1_r v hv).2.1⟩) (fun v hv => ⟨(sP2_r v hv).1, (sP2_r v hv).2.1⟩)
            ⟨g.cK, g.nc⟩ ch1 ch2 h12_nc nw4_Kout ⟨u_t, hu_t, u_t_w4⟩ nh1w4 nh2w4 1 (.inl rfl) with
          w_rt | ⟨hc2, _⟩ | ⟨M, M', y, y', hM_sub, hM_nh1, _, hM_nP1, hM_h2, hM_P2, hM_c, hM_nt,
              hKy, hMy, _, _, hshM, hM_nc2,
              hM'_sub, hM'_nh2, _, hM'_nP2, hM'_h1, hM'_P1, hM'_c, hM'_nt,
              hKy', hM'y', _, _, hshM', hM'_nc1, hnest⟩
        · have wall : Can G (A_in ⊞ onSet K_rest ⊞ D.P₁ ⊞ D.P₂) (single r 2) :=
            ((hfeed w_rt).trans (((Can.refl (G := G) (single r 1)).add ht_one).more fun v => by
              simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
          exact Can.deliver.1 (wall.more fun v => by have := hcov_A_Krest v; simp only [addBoard]; omega)
        · omega
        · have close_Mc_hit : ∀ (D' : FFFHs G r C) (M0 : V → Prop) (y0 : V)
              (sub0 : ∀ v, M0 v → K_out v) (nP10 : ∀ v, 1 ≤ D'.P₁ v → ¬ M0 v)
              (h20 : M0 D'.h₂) (c0 : M0 c) (nt0 : ∀ a, M0 a → ¬ G.adj a D.w₄)
              (sh0 : ∀ a b, M0 a → G.adj a b → K_out b → ¬ M0 b → b = y0)
              (nc20 : ¬ Join G M0 c D'.h₂)
              (sP10 : ∀ v, 1 ≤ D'.P₁ v → K_out v)
              (hcov0 : ∀ v, A_in v + onSet K_rest v + D'.P₁ v + D'.P₂ v ≤ C v),
              ((∃ a, Join G M0 c a ∧ G.adj a r) ∨ (∃ a, Join G M0 c a ∧ G.adj a D'.w₂)) → Delivers G C r 2 := by
            intro D' M0 y0 sub0 nP10 h20 c0 nt0 sh0 nc20 sP10 hcov0 hhit
            let Mc : V → Prop := Join G M0 c
            let M2 : V → Prop := Join G M0 D'.h₂
            let K_compl : V → Prop := fun v => K_out v ∧ ¬ M0 v
            have disj_c2 : ∀ v, Mc v → ¬ M2 v := fun v a b => nc20 (a.trans b.symm)
            have hKc_conn : ∀ a b, K_compl a → K_compl b → Join G K_compl a b := fun a b ha hb =>
              comp_compl_of_shell_one hKout_conn sh0 ha.1 ha.2 hb.1 hb.2
            obtain ⟨x₁, px₁, _⟩ := LeafFiveProof.full_some_pair D'.f₁
            have x1Kc : K_compl x₁ := ⟨sP10 x₁ (by omega), nP10 x₁ (by omega)⟩
            have utKc : K_compl u_t := ⟨hu_t, fun m => nt0 u_t m u_t_w4⟩
            have c_t : Can G (onSet K_compl ⊞ D'.P₁) (single D.w₄ 1) :=
              LeafFiveProof.FFFH.comp_send_rim D'.P₁ px₁ (hKc_conn x₁ u_t x1Kc utKc) u_t_w4 (fun h => nw4_Kout h.1)
            have w1_ext : Can G (A_in ⊞ onSet (fun v => Mc v ∧ v ≠ c) ⊞ onSet M2 ⊞ D'.P₂) (single r 1 ⊞ single D.w₄ 1) := by
              rcases hhit with ⟨a, ja, ar⟩ | ⟨a, ja, aw2⟩
              · have nrMc : ¬ Mc r := fun h => by have := (sub0 r h.last).1.last; simp [O, D.root] at this
                have c_r : Can G (onSet Mc ⊞ single c 1) (single r 1) := go (Join.in_comp ja (.refl c0)) ar nrMc
                exact ((hAc2w.left (onSet (fun v => Mc v ∧ v ≠ c) ⊞ onSet M2 ⊞ D'.P₂)).more fun v => by
                  simp only [addBoard]; omega).trans ((c_r.left (single D.w₄ 1)).more fun v => by
                    have hon : onSet Mc v + single c 1 v ≤ single c 2 v + onSet (fun v => Mc v ∧ v ≠ c) v := by
                      by_cases vc : v = c
                      · subst v; simp [onSet, single, Mc, Join.refl c0]
                      · by_cases mc : Mc v <;> simp [onSet, single, vc, mc]
                    simp only [addBoard]; omega)
              · have nw2Mc : ¬ Mc D'.w₂ := fun h => by have := (sub0 D'.w₂ h.last).1.last; have := D'.f₂.door.2; unfold O at this; omega
                have c_w2 : Can G (onSet Mc ⊞ single c 1) (single D'.w₂ 1) := go (Join.in_comp ja (.refl c0)) aw2 nw2Mc
                obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair D'.f₂
                have c2_w2 : Can G (onSet M2 ⊞ D'.P₂) (single D'.w₂ 1) :=
                  (LeafFiveProof.can_half_door x₂h₂ D'.f₂.hw).more fun v => by
                    have xh_ne : x₂ ≠ D'.h₂ := fun e => G.irrefl _ (e ▸ x₂h₂)
                    by_cases vx : v = x₂
                    · subst v; simp [addBoard, single, xh_ne]; omega
                    · by_cases vh : v = D'.h₂
                      · subst v; simp [addBoard, onSet, single, M2, Join.refl h20, xh_ne.symm]
                      · simp [addBoard, single, vx, vh]
                have c_r := LeafFiveProof.can_join_door D'.f₂.door.1 c_w2 c2_w2
                exact ((hAc2w.left (onSet (fun v => Mc v ∧ v ≠ c) ⊞ onSet M2 ⊞ D'.P₂)).more fun v => by
                  simp only [addBoard]; omega).trans ((c_r.left (single D.w₄ 1)).more fun v => by
                    have hon : onSet Mc v + single c 1 v ≤ single c 2 v + onSet (fun v => Mc v ∧ v ≠ c) v := by
                      by_cases vc : v = c
                      · subst v; simp [onSet, single, Mc, Join.refl c0]
                      · by_cases mc : Mc v <;> simp [onSet, single, vc, mc]
                    simp only [addBoard]; omega)
            have wall : Can G ((A_in ⊞ onSet (fun v => Mc v ∧ v ≠ c) ⊞ onSet M2 ⊞ D'.P₂) ⊞ (onSet K_compl ⊞ D'.P₁)) (single r 2) :=
              ((w1_ext.add c_t).trans (((Can.refl (G := G) (single r 1)).add ht_one).more fun v => by
                simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
            refine Can.deliver.1 (wall.more fun v => ?_)
            have hon : onSet (fun v => Mc v ∧ v ≠ c) v + onSet M2 v + onSet K_compl v ≤ onSet K_rest v := by
              by_cases a : Mc v ∧ v ≠ c
              · have n2 : ¬ M2 v := disj_c2 v a.1
                have nk : ¬ K_compl v := fun k => k.2 a.1.last
                have ko := sub0 v a.1.last
                simp [onSet, a, n2, nk, K_rest, ko.1, ko.2]
              · by_cases b : M2 v
                · have nk : ¬ K_compl v := fun k => k.2 b.last
                  have nmc : ¬ Mc v := fun h => disj_c2 v h b
                  have vc : v ≠ c := fun e => disj_c2 c (.refl c0) (e ▸ b)
                  have ko := sub0 v b.last
                  simp [onSet, a, b, nk, nmc, K_rest, ko.1, ko.2, vc]
                · by_cases k : K_compl v
                  · have nmc : ¬ Mc v := fun h => k.2 h.last
                    have vc : v ≠ c := fun e => k.2 (e ▸ c0)
                    simp [onSet, a, b, k, nmc, K_rest, k.1.1, k.1.2, vc]
                  · simp [onSet, a, b, k]
            have := hcov0 v; simp only [addBoard]; omega
          let Mc : V → Prop := Join G M c
          let Mc' : V → Prop := Join G M' c
          by_cases hMc_r : ∃ a, Mc a ∧ G.adj a r
          · exact close_Mc_hit D M y hM_sub hM_nP1 hM_h2 hM_c hM_nt hshM hM_nc2
              (fun v hv => ⟨(sP1_r v hv).1, (sP1_r v hv).2.1⟩) hcov_A_Krest (.inl hMc_r)
          by_cases hMc_w2 : ∃ a, Mc a ∧ G.adj a D.w₂
          · exact close_Mc_hit D M y hM_sub hM_nP1 hM_h2 hM_c hM_nt hshM hM_nc2
              (fun v hv => ⟨(sP1_r v hv).1, (sP1_r v hv).2.1⟩) hcov_A_Krest (.inr hMc_w2)
          by_cases hMc'_r : ∃ a, Mc' a ∧ G.adj a r
          · exact close_Mc_hit D.swap12 M' y' hM'_sub hM'_nP2 hM'_h1 hM'_c hM'_nt hshM' hM'_nc1
              (fun v hv => ⟨(sP2_r v hv).1, (sP2_r v hv).2.1⟩) (fun v => by have := hcov_A_Krest v; change A_in v + onSet K_rest v + D.P₂ v + D.P₁ v ≤ C v; omega) (.inl hMc'_r)
          by_cases hMc'_w1 : ∃ a, Mc' a ∧ G.adj a D.w₁
          · exact close_Mc_hit D.swap12 M' y' hM'_sub hM'_nP2 hM'_h1 hM'_c hM'_nt hshM' hM'_nc1
              (fun v hv => ⟨(sP2_r v hv).1, (sP2_r v hv).2.1⟩) (fun v => by have := hcov_A_Krest v; change A_in v + onSet K_rest v + D.P₂ v + D.P₁ v ≤ C v; omega) (.inr hMc'_w1)
          exfalso
          have bigger : ∀ (M_s : V → Prop) (ys : V),
              (∀ v, M_s v → K_out v) → M_s c → K_out ys → ¬ M_s ys →
              (∀ a b, M_s a → G.adj a b → K_out b → ¬ M_s b → b = ys) →
              (∀ a, M_s a → ¬ G.adj a r) → (∀ a, M_s a → ¬ G.adj a D.w₁) → (∀ a, M_s a → ¬ G.adj a D.w₂) → False := by
            intro M_s ys sub_s c_s kys nys sh_s noR_s no1_s no2_s
            let R' : V → Prop := fun v => R v ∨ M_s v
            have g' : D.GoodCut7B2 R' ys := by
              refine ⟨fun v hv => hv.elim (g.sub v) (fun h => .inl (sub_s v h).1), .inl g.hz, .inl g.x4,
                kys.1, fun h => h.elim kys.2 nys, fun u v hu uv kv nv => ?_,
                fun u hu ur => hu.elim (fun h => g.noR u h ur) (fun h => noR_s u h ur),
                fun u hu uw => hu.elim (fun h => g.no1 u h uw) (fun h => no1_s u h uw),
                fun u hu uw => hu.elim (fun h => g.no2 u h uw) (fun h => no2_s u h uw)⟩
              have nrv : ¬ R v := fun h => nv (.inl h)
              have nmsv : ¬ M_s v := fun h => nv (.inr h)
              rcases hu with hru | hmu
              · exact absurd ((g.exitK u v hru uv kv nrv) ▸ c_s) nmsv
              · exact sh_s u v hmu uv ⟨kv, nrv⟩ nmsv
            have strict : sites G R < sites G R' := by
              have d := sites_drop (G := G) (p := R') (a := c) (.inr c_s)
              have le : sites G R ≤ sites G (fun v => R' v ∧ v ≠ c) :=
                sites_mono fun v hv => ⟨.inl hv, fun e => g.nc (e ▸ hv)⟩
              omega
            have := hmax R' ys g'; omega
          rcases hnest with sub12 | sub21
          · exact bigger Mc y (fun v j => hM_sub v j.last) (.refl hM_c) hKy (fun j => hMy j.last)
              (fun a b ha ab kb nb => hshM a b ha.last ab kb fun mb => nb (ha.tail ab mb))
              (fun a ha ar => hMc_r ⟨a, ha, ar⟩)
              (fun a ha aw1 => hMc'_w1 ⟨a, sub12 a ha, aw1⟩)
              (fun a ha aw2 => hMc_w2 ⟨a, ha, aw2⟩)
          · exact bigger Mc' y' (fun v j => hM'_sub v j.last) (.refl hM'_c) hKy' (fun j => hM'y' j.last)
              (fun a b ha ab kb nb => hshM' a b ha.last ab kb fun mb => nb (ha.tail ab mb))
              (fun a ha ar => hMc'_r ⟨a, ha, ar⟩)
              (fun a ha aw1 => hMc'_w1 ⟨a, ha, aw1⟩)
              (fun a ha aw2 => hMc_w2 ⟨a, sub21 a ha, aw2⟩)
      · -- `¬ Join G K_rest h₁ h₂`: split `K₁, K₂` and `C_t` via `two_full_win_rest_4`!
        let K₁ : V → Prop := Join G K_rest D.h₁
        let K₂ : V → Prop := Join G K_rest D.h₂
        have disj12 : ∀ v, K₁ v → ¬ K₂ v := fun v a b => hj12_r (a.trans b.symm)
        obtain ⟨z₁, jz₁, z₁c⟩ := (hKout_conn D.h₁ c ⟨D.K_h₁, h1_nR⟩ ⟨g.cK, g.nc⟩).hit_first (Ne.symm ch1)
        obtain ⟨z₂, cz₂, jz₂⟩ := (hKout_conn c D.h₂ ⟨g.cK, g.nc⟩ ⟨D.K_h₂, h2_nR⟩).leave_last ch2
        have z1K1 : K₁ z₁ := jz₁.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩
        have z2K2 : K₂ z₂ := (jz₂.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩).symm
        by_cases ut1 : K₁ u_t
        · obtain ⟨x₁, px₁, x₁h₁⟩ := LeafFiveProof.full_some_pair D.f₁
          have x1K1 : K₁ x₁ := (Join.refl h1Kr).tail (G.symm x₁h₁) (sP1_r x₁ (by omega))
          have c_t : Can G (onSet K₁ ⊞ D.P₁) (single D.w₄ 1) :=
            LeafFiveProof.FFFH.comp_send_rim D.P₁ px₁ (Join.in_comp (x1K1.symm.trans ut1) x1K1) u_t_w4 (fun h => nw4_Kr h.last)
          have step_2 : Can G (single c 2 ⊞ onSet K₂ ⊞ D.P₂) (single r 1) :=
            (((Can.move cz₂).left (onSet K₂ ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
              ((LeafFiveProof.full_win_with_extra D.f₂ (Join.in_comp z2K2.symm z2K2)).more fun v => by
                simp only [addBoard, K₂]; omega)
          have w2_ext : Can G (A_in ⊞ onSet K₂ ⊞ D.P₂) (single r 1 ⊞ single D.w₄ 1) :=
            ((hAc2w.left (onSet K₂ ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
              ((step_2.left (single D.w₄ 1)).more fun v => by simp only [addBoard]; omega)
          have wall : Can G ((A_in ⊞ onSet K₂ ⊞ D.P₂) ⊞ (onSet K₁ ⊞ D.P₁)) (single r 2) :=
            ((w2_ext.add c_t).trans (((Can.refl (G := G) (single r 1)).add ht_one).more fun v => by
              simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
          refine Can.deliver.1 (wall.more fun v => ?_)
          have hon : onSet K₂ v + onSet K₁ v ≤ onSet K_rest v := by
            by_cases a : K₁ v
            · simp [onSet, a, disj12 v a, a.last]
            · by_cases b : K₂ v
              · simp [onSet, a, b, b.last]
              · simp [onSet, a, b]
          have := hcov_A_Krest v; simp only [addBoard]; omega
        by_cases ut2 : K₂ u_t
        · obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair D.f₂
          have x2K2 : K₂ x₂ := (Join.refl h2Kr).tail (G.symm x₂h₂) (sP2_r x₂ (by omega))
          have c_t : Can G (onSet K₂ ⊞ D.P₂) (single D.w₄ 1) :=
            LeafFiveProof.FFFH.comp_send_rim D.P₂ px₂ (Join.in_comp (x2K2.symm.trans ut2) x2K2) u_t_w4 (fun h => nw4_Kr h.last)
          have step_1 : Can G (single c 2 ⊞ onSet K₁ ⊞ D.P₁) (single r 1) :=
            (((Can.move (G.symm z₁c)).left (onSet K₁ ⊞ D.P₁)).more fun v => by simp only [addBoard]; omega).trans
              ((LeafFiveProof.full_win_with_extra D.f₁ (Join.in_comp z1K1.symm z1K1)).more fun v => by
                simp only [addBoard, K₁]; omega)
          have w1_ext : Can G (A_in ⊞ onSet K₁ ⊞ D.P₁) (single r 1 ⊞ single D.w₄ 1) :=
            ((hAc2w.left (onSet K₁ ⊞ D.P₁)).more fun v => by simp only [addBoard]; omega).trans
              ((step_1.left (single D.w₄ 1)).more fun v => by simp only [addBoard]; omega)
          have wall : Can G ((A_in ⊞ onSet K₁ ⊞ D.P₁) ⊞ (onSet K₂ ⊞ D.P₂)) (single r 2) :=
            ((w1_ext.add c_t).trans (((Can.refl (G := G) (single r 1)).add ht_one).more fun v => by
              simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
          refine Can.deliver.1 (wall.more fun v => ?_)
          have hon : onSet K₁ v + onSet K₂ v ≤ onSet K_rest v := by
            by_cases a : K₁ v
            · simp [onSet, a, disj12 v a, a.last]
            · by_cases b : K₂ v
              · simp [onSet, a, b, b.last]
              · simp [onSet, a, b]
          have := hcov_A_Krest v; simp only [addBoard]; omega
        let C_t : V → Prop := Join G K_rest u_t
        let Kr_sub : V → Prop := fun v => K_rest v ∧ ¬ C_t v
        obtain ⟨z_t, czt, jzt⟩ := (hKout_conn c u_t ⟨g.cK, g.nc⟩ hu_t).leave_last (Ne.symm ut_c)
        have ztCt : C_t z_t := (jzt.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩).symm
        have step_t : Can G (single c 2 ⊞ onSet C_t) (single D.w₄ 1) :=
          (((Can.move czt).left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
            ((go (Join.in_comp ztCt.symm ztCt) u_t_w4 (fun h => nw4_Kr h.last)).more fun v => by
              simp only [addBoard, C_t]; omega)
        have w1 : Can G (A_in ⊞ onSet C_t) (single r 1) :=
          ((hAc2w.left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
            (((step_t.left (single D.w₄ 1)).more fun v => by simp only [addBoard]; omega).trans ht_one)
        have hK1_sub : ∀ v, K₁ v → Kr_sub v := fun v j => ⟨j.last, fun ct => ut1 (j.trans ct.symm)⟩
        have hK2_sub : ∀ v, K₂ v → Kr_sub v := fun v j => ⟨j.last, fun ct => ut2 (j.trans ct.symm)⟩
        have w2 : Can G (onSet Kr_sub ⊞ D.P₁ ⊞ D.P₂) (single r 1) := by
          refine D.two_full_win_rest_4 (c := c) (fun _ h => h.1.1) (fun h => h.1.2.2 rfl) cr
            (hK1_sub D.h₁ (.refl h1Kr)) (hK2_sub D.h₂ (.refl h2Kr))
            (fun v hv => hK1_sub v ((Join.refl h1Kr).tail (G.symm (D.f₁.near v hv)) (sP1_r v hv)))
            (fun v hv => hK2_sub v ((Join.refl h2Kr).tail (G.symm (D.f₂.near v hv)) (sP2_r v hv)))
            (fun u v hu uv => ?_)
            ⟨z₁, (Join.in_comp z1K1 (.refl h1Kr)).mono hK1_sub, z₁c⟩
            ⟨z₂, (Join.in_comp z2K2 (.refl h2Kr)).mono hK2_sub, cz₂⟩
          by_cases ov : D.O v
          · have kv : D.K v := hu.1.1.tail uv ov
            by_cases vc : v = c; · exact .inr (.inl vc)
            by_cases rv : R v
            · exact absurd (g.exitK v u rv (G.symm uv) hu.1.1 hu.1.2.1) hu.1.2.2
            · by_cases ct : C_t v
              · exact absurd (ct.tail (G.symm uv) hu.1) hu.2
              · exact .inl ⟨⟨kv, rv, vc⟩, ct⟩
          · have cz0 : C v = 0 := (D.not_O_iff_zero v).1 ov
            rcases D.only_zero v cz0 with rfl | rfl | rfl | rfl | rfl | rfl
            · exact .inr (.inr (.inl rfl))
            · exact .inr (.inr (.inr (.inl rfl)))
            · exact .inr (.inr (.inr (.inr (.inl rfl))))
            · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
            · exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))
            · exact absurd uv (noz_Krest u hu.1)
        refine D.deliver_of_can w1 w2 fun v => ?_
        have hon : onSet C_t v + onSet Kr_sub v ≤ onSet K_rest v := by
          by_cases ct : C_t v
          · simp [onSet, ct, Kr_sub, ct.last]
          · by_cases kr : K_rest v <;> simp [onSet, ct, Kr_sub, kr]
        have := hcov_A_Krest v; simp only [addBoard]; omega
  -- **Otherwise (`Yz'` misses `w₄`): `L3` (`GuardCode.run`) with 3 codings on `Z = {w₁, w₂, w₃, w₄, h₃}`!**
  exfalso
  let Z : V → Prop := fun v => v = D.w₁ ∨ v = D.w₂ ∨ v = D.w₃ ∨ v = D.w₄ ∨ v = D.h₃
  let W : V → Prop := fun v => K₃ v ∨ v = D.z ∨ D.K v ∨ K_ext v
  have h3r : D.h₃ ≠ r := fun e => by have := D.f₃.hub; rw [e, D.root] at this; omega
  have zr : ¬ Z r := fun h => by
    rcases h with e | e | e | e | e
    · exact D.w_ne_r.1 e.symm
    · exact D.w_ne_r.2.1 e.symm
    · exact D.w_ne_r.2.2.1 e.symm
    · exact D.w_ne_r.2.2.2 e.symm
    · exact h3r e.symm
  have fewZ : sites G Z ≤ 5 := by
    have a1 := sites_or (G := G) (fun v => v = D.w₁) (fun v => v = D.w₂ ∨ v = D.w₃ ∨ v = D.w₄ ∨ v = D.h₃)
    have a2 := sites_or (G := G) (fun v => v = D.w₂) (fun v => v = D.w₃ ∨ v = D.w₄ ∨ v = D.h₃)
    have a3 := sites_or (G := G) (fun v => v = D.w₃) (fun v => v = D.w₄ ∨ v = D.h₃)
    have a4 := sites_or (G := G) (fun v => v = D.w₄) (fun v => v = D.h₃)
    have := sites_eq_one_7b (G := G) D.w₁; have := sites_eq_one_7b (G := G) D.w₂
    have := sites_eq_one_7b (G := G) D.w₃; have := sites_eq_one_7b (G := G) D.w₄
    have := sites_eq_one_7b (G := G) D.h₃
    dsimp only [Z]; omega
  have wr : ¬ W r := fun h => by
    rcases h with h | h | h | h
    · exact nr3 h
    · exact D.zr h.symm
    · have := h.last; simp [O, D.root] at this
    · have := h.1; simp [O, D.root] at this
  have hW_O : ∀ {v}, W v → v ≠ D.z → D.O v := fun {v} hv vz => by
    rcases hv with h | h | h | h
    · exact h.last
    · exact absurd h vz
    · exact h.last
    · exact h.1
  have nW_door : ∀ {w}, D.AllD4 w → ¬ W w := fun {w} hw h => by
    have wz : w ≠ D.z := by
      rcases hw with rfl | rfl | rfl | rfl
      · exact D.dz₁.symm
      · exact D.dz₂.symm
      · exact D.dz₃.symm
      · exact D.dz₄.symm
    have ov := hW_O h wz
    have cz0 := D.allD4_zero hw
    unfold O at ov; omega
  have z_ex : ∀ v, G.adj D.z v → W v := fun v uv => by
    by_cases ov : D.O v
    · by_cases kv : D.K v; · exact .inr (.inr (.inl kv))
      by_cases k3v : K₃ v; · exact .inl k3v
      exact .inr (.inr (.inr ⟨ov, kv, k3v, v, .refl ov, uv⟩))
    · have cv0 : C v = 0 := (D.not_O_iff_zero v).1 ov
      rcases D.only_zero v cv0 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd uv noz_r
      · exact absurd uv hzw1
      · exact absurd uv hzw2
      · exact absurd uv hzw3
      · exact absurd uv hzw4
      · exact absurd uv (G.irrefl _)
  have Kext_ex : ∀ u v, K_ext u → G.adj u v → K_ext v ∨ v = D.z := fun u v hu uv => by
    obtain ⟨ou, nku, nk3u, u0, ju0, zu0⟩ := hu
    by_cases ov : D.O v
    · have juv : Join G D.O u0 v := ju0.tail uv ov
      have nkv : ¬ D.K v := fun kv => nku (kv.trans ((Join.refl ou).tail uv ov).symm)
      have nk3v : ¬ K₃ v := fun k3v => nk3u (k3v.trans ((Join.refl ou).tail uv ov).symm)
      exact .inl ⟨ov, nkv, nk3v, u0, juv, zu0⟩
    · have cv0 : C v = 0 := (D.not_O_iff_zero v).1 ov
      have nku0 : ¬ D.K u0 := fun k => nku (k.trans ju0)
      have nk3u0 : ¬ K₃ u0 := fun k => nk3u (k.trans ju0)
      rcases D.only_zero v cv0 with er | ew1 | ew2 | ew3 | ew4 | ez
      · subst v; exact absurd ⟨u0, u, r, ju0.first, nku0, nk3u0, zu0, ju0, uv, .inl rfl⟩ hex_hit
      · subst v; exact absurd ⟨u0, u, D.w₁, ju0.first, nku0, nk3u0, zu0, ju0, uv, .inr (.inl rfl)⟩ hex_hit
      · subst v; exact absurd ⟨u0, u, D.w₂, ju0.first, nku0, nk3u0, zu0, ju0, uv, .inr (.inr (.inl rfl))⟩ hex_hit
      · subst v; exact absurd ⟨u0, u, ju0.first, nku0, nk3u0, zu0, ju0, uv⟩ hex_w3
      · subst v; exact absurd ⟨u0, u, D.w₄, ju0.first, nku0, nk3u0, zu0, ju0, uv, .inr (.inr (.inr rfl))⟩ hex_hit
      · exact .inr ez
  have K_ex : ∀ u v, D.K u → G.adj u v → D.K v ∨ v = D.z ∨ v = D.w₁ ∨ v = D.w₂ ∨ v = D.w₄ := fun u v hu uv => by
    by_cases ov : D.O v
    · exact .inl (hu.tail uv ov)
    · have cv0 : C v = 0 := (D.not_O_iff_zero v).1 ov
      rcases D.only_zero v cv0 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd ⟨u, hu, uv⟩ hKr
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact absurd ⟨u, hu, uv⟩ hKw3
      · exact .inr (.inr (.inr (.inr rfl)))
      · exact .inr (.inl rfl)
  have a3z_ne : a₃ ≠ D.z := fun e => by have := a3K3.last; rw [e] at this; have := D.cz; unfold O at this; omega
  have h3_ne_w : D.h₃ ≠ D.w₁ ∧ D.h₃ ≠ D.w₂ ∧ D.h₃ ≠ D.w₃ ∧ D.h₃ ≠ D.w₄ := by
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
    · have := D.f₃.hub; have := D.f₁.door.2; rw [e] at *; omega
    · have := D.f₃.hub; have := D.f₂.door.2; rw [e] at *; omega
    · have := D.f₃.hub; have := D.f₃.door.2; rw [e] at *; omega
    · have := D.f₃.hub; have := D.door₄.2; rw [e] at *; omega
  -- **Coding 1 (`w₃`, Type A, `N = 3`):**
  let X1 : V → Prop := fun v => R₃ v ∨ D.K v ∨ K_ext v
  let HA : V → Prop := fun v => v = D.h₃ ∨ v = D.w₁ ∨ v = D.w₂ ∨ v = D.w₄
  let M1 : V → Prop := fun v => K₃ v ∧ ¬ R₃ v ∧ v ≠ D.h₃
  let DA : V → Prop := fun v => v = D.w₃
  have c1_cover : ∀ u, W u → X1 u ∨ HA u ∨ M1 u := fun u hu => by
    rcases hu with k3 | rfl | ku | ke
    · by_cases r3 : R₃ u; · exact .inl (.inl r3)
      by_cases e3 : u = D.h₃; · exact .inr (.inl (.inl e3))
      exact .inr (.inr ⟨k3, r3, e3⟩)
    · exact .inl (.inl R3_z)
    · exact .inl (.inr (.inl ku))
    · exact .inl (.inr (.inr ke))
  have c1_ex1 : ∀ u v, W u → X1 u → G.adj u v → X1 v ∨ HA v := fun u v _ xu uv => by
    rcases xu with r3 | ku | ke
    · rcases r3.2 with k3u | rfl
      · rcases exK3 u v k3u uv with k3v | rfl | rfl
        · rcases R3_ex u v r3 uv (.inl k3v) with r3v | rfl
          · exact .inl (.inl r3v)
          · exact .inr (.inl rfl)
        · exact absurd uv (R3_nw3 u r3)
        · exact .inl (.inl R3_z)
      · rcases z_ex v uv with k3v | rfl | kv | kev
        · rcases R3_ex D.z v R3_z uv (.inl k3v) with r3v | rfl
          · exact .inl (.inl r3v)
          · exact .inr (.inl rfl)
        · exact absurd uv (G.irrefl _)
        · exact .inl (.inr (.inl kv))
        · exact .inl (.inr (.inr kev))
    · rcases K_ex u v ku uv with kv | rfl | rfl | rfl | rfl
      · exact .inl (.inr (.inl kv))
      · exact .inl (.inl R3_z)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inr (.inr rfl)))
    · rcases Kext_ex u v ke uv with kev | rfl
      · exact .inl (.inr (.inr kev))
      · exact .inl (.inl R3_z)
  have c1_ex23 : ∀ u v, W u → (HA u ∨ M1 u) → G.adj u v → X1 v ∨ HA v ∨ M1 v ∨ DA v := fun u v hu hm uv => by
    have k3u : K₃ u := by
      rcases hm with ha | m1
      · rcases ha with rfl | rfl | rfl | rfl
        · exact .refl D.O_h₃
        · exact absurd hu (nW_door (.inl rfl))
        · exact absurd hu (nW_door (.inr (.inl rfl)))
        · exact absurd hu (nW_door (.inr (.inr (.inr rfl))))
      · exact m1.1
    rcases exK3 u v k3u uv with k3v | rfl | rfl
    · rcases c1_cover v (.inl k3v) with a | b | c
      · exact .inl a
      · exact .inr (.inl b)
      · exact .inr (.inr (.inl c))
    · exact .inr (.inr (.inr rfl))
    · exact .inl (.inl R3_z)
  let code1 : GuardCode G r Z W a₃ := GuardCode.typeA X1 HA M1 DA (.inl R3_a3)
    (fun _ h => by rcases h with rfl | rfl | rfl | rfl <;> simp [Z])
    (fun _ h => by subst h; simp [Z]) c1_cover c1_ex1 c1_ex23
  -- **Coding 2 (`w₁, w₂`, Type B, `N = 6`):**
  let X2 : V → Prop := fun v => R₃ v ∧ v ≠ D.z
  let H02 : V → Prop := fun v => v = D.h₃
  let M2 : V → Prop := fun v => (R v ∧ v ≠ D.z) ∨ K_ext v ∨ (K₃ v ∧ ¬ R₃ v ∧ v ≠ D.h₃)
  let H42 : V → Prop := fun v => v = D.w₃ ∨ v = D.w₄
  let DB2 : V → Prop := fun v => v = D.w₁ ∨ v = D.w₂
  have c2_cover : ∀ u, W u → X2 u ∨ u = D.z ∨ H02 u ∨ M2 u ∨ u = c ∨ H42 u ∨ K_rest u := fun u hu => by
    rcases hu with k3 | rfl | ku | ke
    · have uz : u ≠ D.z := fun e => by have := k3.last; rw [e] at this; have := D.cz; unfold O at this; omega
      by_cases r3 : R₃ u; · exact .inl ⟨r3, uz⟩
      by_cases e3 : u = D.h₃; · exact .inr (.inr (.inl e3))
      exact .inr (.inr (.inr (.inl (.inr (.inr ⟨k3, r3, e3⟩)))))
    · exact .inr (.inl rfl)
    · have uz : u ≠ D.z := fun e => by have := ku.last; rw [e] at this; have := D.cz; unfold O at this; omega
      by_cases ru : R u; · exact .inr (.inr (.inr (.inl (.inl ⟨ru, uz⟩))))
      by_cases uc : u = c; · exact .inr (.inr (.inr (.inr (.inl uc))))
      exact .inr (.inr (.inr (.inr (.inr (.inr ⟨ku, ru, uc⟩)))))
    · exact .inr (.inr (.inr (.inl (.inr (.inl ke)))))
  have c2_ex1 : ∀ u v, W u → X2 u → G.adj u v → X2 v ∨ v = D.z ∨ H02 v := fun u v _ xu uv => by
    have k3u : K₃ u := xu.1.2.resolve_right xu.2
    rcases exK3 u v k3u uv with k3v | rfl | rfl
    · have vz : v ≠ D.z := fun e => by have := k3v.last; rw [e] at this; have := D.cz; unfold O at this; omega
      rcases R3_ex u v xu.1 uv (.inl k3v) with r3v | rfl
      · exact .inl ⟨r3v, vz⟩
      · exact .inr (.inr rfl)
    · exact absurd uv (R3_nw3 u xu.1)
    · exact .inr (.inl rfl)
  have c2_ex23 : ∀ u v, W u → (u = D.z ∨ H02 u ∨ M2 u) → G.adj u v →
      X2 v ∨ v = D.z ∨ H02 v ∨ M2 v ∨ v = c ∨ H42 v := fun u v _ hm uv => by
    rcases hm with rfl | rfl | m2
    · rcases z_ex v uv with k3v | rfl | kv | kev
      · have vz : v ≠ D.z := fun e => by have := k3v.last; rw [e] at this; have := D.cz; unfold O at this; omega
        by_cases r3 : R₃ v; · exact .inl ⟨r3, vz⟩
        by_cases e3 : v = D.h₃; · exact .inr (.inr (.inl e3))
        exact .inr (.inr (.inr (.inl (.inr (.inr ⟨k3v, r3, e3⟩)))))
      · exact absurd uv (G.irrefl _)
      · have vz : v ≠ D.z := fun e => by have := kv.last; rw [e] at this; have := D.cz; unfold O at this; omega
        by_cases rv : R v; · exact .inr (.inr (.inr (.inl (.inl ⟨rv, vz⟩))))
        exact .inr (.inr (.inr (.inr (.inl (g.exitK D.z v g.hz uv kv rv)))))
      · exact .inr (.inr (.inr (.inl (.inr (.inl kev)))))
    · rcases exK3 D.h₃ v (.refl D.O_h₃) uv with k3v | rfl | rfl
      · have vz : v ≠ D.z := fun e => by have := k3v.last; rw [e] at this; have := D.cz; unfold O at this; omega
        by_cases r3 : R₃ v; · exact .inl ⟨r3, vz⟩
        by_cases e3 : v = D.h₃; · exact .inr (.inr (.inl e3))
        exact .inr (.inr (.inr (.inl (.inr (.inr ⟨k3v, r3, e3⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
      · exact .inr (.inl rfl)
    · rcases m2 with ⟨ru, uz⟩ | ke | ⟨k3u, _, _⟩
      · have ku : D.K u := (g.sub u ru).resolve_right uz
        rcases K_ex u v ku uv with kv | rfl | rfl | rfl | rfl
        · have vz : v ≠ D.z := fun e => by have := kv.last; rw [e] at this; have := D.cz; unfold O at this; omega
          by_cases rv : R v; · exact .inr (.inr (.inr (.inl (.inl ⟨rv, vz⟩))))
          exact .inr (.inr (.inr (.inr (.inl (g.exitK u v ru uv kv rv)))))
        · exact .inr (.inl rfl)
        · exact absurd uv (g.no1 u ru)
        · exact absurd uv (g.no2 u ru)
        · exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))
      · rcases Kext_ex u v ke uv with kev | rfl
        · exact .inr (.inr (.inr (.inl (.inr (.inl kev)))))
        · exact .inr (.inl rfl)
      · rcases exK3 u v k3u uv with k3v | rfl | rfl
        · have vz : v ≠ D.z := fun e => by have := k3v.last; rw [e] at this; have := D.cz; unfold O at this; omega
          by_cases r3 : R₃ v; · exact .inl ⟨r3, vz⟩
          by_cases e3 : v = D.h₃; · exact .inr (.inr (.inl e3))
          exact .inr (.inr (.inr (.inl (.inr (.inr ⟨k3v, r3, e3⟩)))))
        · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
        · exact .inr (.inl rfl)
  have c2_ex45 : ∀ u v, W u → (u = c ∨ H42 u ∨ K_rest u) → G.adj u v →
      X2 v ∨ v = D.z ∨ H02 v ∨ M2 v ∨ v = c ∨ H42 v ∨ K_rest v ∨ DB2 v := fun u v hu h45 uv => by
    have ku : D.K u := by
      rcases h45 with rfl | h42 | kr
      · exact g.cK
      · rcases h42 with rfl | rfl
        · exact absurd hu (nW_door (.inr (.inr (.inl rfl))))
        · exact absurd hu (nW_door (.inr (.inr (.inr rfl))))
      · exact kr.1
    rcases K_ex u v ku uv with kv | rfl | rfl | rfl | rfl
    · rcases c2_cover v (.inr (.inr (.inl kv))) with a | b | c' | d | e | f | g'
      · exact .inl a
      · exact .inr (.inl b)
      · exact .inr (.inr (.inl c'))
      · exact .inr (.inr (.inr (.inl d)))
      · exact .inr (.inr (.inr (.inr (.inl e))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl f)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl g'))))))
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl (.inr rfl))))))
  let code2 : GuardCode G r Z W a₃ := GuardCode.typeB X2 D.z H02 M2 c H42 K_rest DB2 ⟨R3_a3, a3z_ne⟩
    (fun _ h => by subst h; simp [Z])
    (fun _ h => by rcases h with rfl | rfl <;> simp [Z])
    (fun _ h => by rcases h with rfl | rfl <;> simp [Z])
    c2_cover c2_ex1 c2_ex23 c2_ex45
  -- **Coding 3 (`w₄`, Type B, `N = 6`):**
  let M3 : V → Prop := fun v => (Yz' v ∧ v ≠ D.z) ∨ K_ext v ∨ (K₃ v ∧ ¬ R₃ v ∧ v ≠ D.h₃)
  let H43 : V → Prop := fun v => v = D.w₁ ∨ v = D.w₂ ∨ v = D.w₃
  let Uf3 : V → Prop := fun v => D.K v ∧ ¬ Yz' v ∧ v ≠ D.h₄
  let DB3 : V → Prop := fun v => v = D.w₄
  have c3_cover : ∀ u, W u → X2 u ∨ u = D.z ∨ H02 u ∨ M3 u ∨ u = D.h₄ ∨ H43 u ∨ Uf3 u := fun u hu => by
    rcases hu with k3 | rfl | ku | ke
    · have uz : u ≠ D.z := fun e => by have := k3.last; rw [e] at this; have := D.cz; unfold O at this; omega
      by_cases r3 : R₃ u; · exact .inl ⟨r3, uz⟩
      by_cases e3 : u = D.h₃; · exact .inr (.inr (.inl e3))
      exact .inr (.inr (.inr (.inl (.inr (.inr ⟨k3, r3, e3⟩)))))
    · exact .inr (.inl rfl)
    · have uz : u ≠ D.z := fun e => by have := ku.last; rw [e] at this; have := D.cz; unfold O at this; omega
      by_cases yu : Yz' u; · exact .inr (.inr (.inr (.inl (.inl ⟨yu, uz⟩))))
      by_cases uh : u = D.h₄; · exact .inr (.inr (.inr (.inr (.inl uh))))
      exact .inr (.inr (.inr (.inr (.inr (.inr ⟨ku, yu, uh⟩)))))
    · exact .inr (.inr (.inr (.inl (.inr (.inl ke)))))
  have c3_ex23 : ∀ u v, W u → (u = D.z ∨ H02 u ∨ M3 u) → G.adj u v →
      X2 v ∨ v = D.z ∨ H02 v ∨ M3 v ∨ v = D.h₄ ∨ H43 v := fun u v _ hm uv => by
    rcases hm with rfl | rfl | m3
    · rcases z_ex v uv with k3v | rfl | kv | kev
      · have vz : v ≠ D.z := fun e => by have := k3v.last; rw [e] at this; have := D.cz; unfold O at this; omega
        by_cases r3 : R₃ v; · exact .inl ⟨r3, vz⟩
        by_cases e3 : v = D.h₃; · exact .inr (.inr (.inl e3))
        exact .inr (.inr (.inr (.inl (.inr (.inr ⟨k3v, r3, e3⟩)))))
      · exact absurd uv (G.irrefl _)
      · have vz : v ≠ D.z := fun e => by have := kv.last; rw [e] at this; have := D.cz; unfold O at this; omega
        by_cases vh : v = D.h₄; · exact .inr (.inr (.inr (.inr (.inl vh))))
        exact .inr (.inr (.inr (.inl (.inl ⟨zYz'.tail uv ⟨.inl kv, vh⟩, vz⟩))))
      · exact .inr (.inr (.inr (.inl (.inr (.inl kev)))))
    · rcases exK3 D.h₃ v (.refl D.O_h₃) uv with k3v | rfl | rfl
      · have vz : v ≠ D.z := fun e => by have := k3v.last; rw [e] at this; have := D.cz; unfold O at this; omega
        by_cases r3 : R₃ v; · exact .inl ⟨r3, vz⟩
        by_cases e3 : v = D.h₃; · exact .inr (.inr (.inl e3))
        exact .inr (.inr (.inr (.inl (.inr (.inr ⟨k3v, r3, e3⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
      · exact .inr (.inl rfl)
    · rcases m3 with ⟨yu, uz⟩ | ke | ⟨k3u, _, _⟩
      · have ku : D.K u := yu.last.1.resolve_right uz
        rcases K_ex u v ku uv with kv | rfl | rfl | rfl | rfl
        · have vz : v ≠ D.z := fun e => by have := kv.last; rw [e] at this; have := D.cz; unfold O at this; omega
          by_cases vh : v = D.h₄; · exact .inr (.inr (.inr (.inr (.inl vh))))
          exact .inr (.inr (.inr (.inl (.inl ⟨yu.tail uv ⟨.inl kv, vh⟩, vz⟩))))
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
        · exact absurd ⟨u, yu, uv⟩ hYz'_w4
      · rcases Kext_ex u v ke uv with kev | rfl
        · exact .inr (.inr (.inr (.inl (.inr (.inl kev)))))
        · exact .inr (.inl rfl)
      · rcases exK3 u v k3u uv with k3v | rfl | rfl
        · have vz : v ≠ D.z := fun e => by have := k3v.last; rw [e] at this; have := D.cz; unfold O at this; omega
          by_cases r3 : R₃ v; · exact .inl ⟨r3, vz⟩
          by_cases e3 : v = D.h₃; · exact .inr (.inr (.inl e3))
          exact .inr (.inr (.inr (.inl (.inr (.inr ⟨k3v, r3, e3⟩)))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
        · exact .inr (.inl rfl)
  have c3_ex45 : ∀ u v, W u → (u = D.h₄ ∨ H43 u ∨ Uf3 u) → G.adj u v →
      X2 v ∨ v = D.z ∨ H02 v ∨ M3 v ∨ v = D.h₄ ∨ H43 v ∨ Uf3 v ∨ DB3 v := fun u v hu h45 uv => by
    have ku : D.K u := by
      rcases h45 with rfl | h43 | uf
      · exact jh₄
      · rcases h43 with rfl | rfl | rfl
        · exact absurd hu (nW_door (.inl rfl))
        · exact absurd hu (nW_door (.inr (.inl rfl)))
        · exact absurd hu (nW_door (.inr (.inr (.inl rfl))))
      · exact uf.1
    rcases K_ex u v ku uv with kv | rfl | rfl | rfl | rfl
    · rcases c3_cover v (.inr (.inr (.inl kv))) with a | b | c' | d | e | f | g'
      · exact .inl a
      · exact .inr (.inl b)
      · exact .inr (.inr (.inl c'))
      · exact .inr (.inr (.inr (.inl d)))
      · exact .inr (.inr (.inr (.inr (.inl e))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl f)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl g'))))))
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inr (.inr (.inr (.inl (.inl rfl))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl (.inr (.inl rfl)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
  let code3 : GuardCode G r Z W a₃ := GuardCode.typeB X2 D.z H02 M3 D.h₄ H43 Uf3 DB3 ⟨R3_a3, a3z_ne⟩
    (fun _ h => by subst h; simp [Z])
    (fun _ h => by rcases h with rfl | rfl | rfl <;> simp [Z])
    (fun _ h => by subst h; simp [Z])
    c3_cover c2_ex1 c3_ex23 c3_ex45
  let codes : Fin 3 → GuardCode G r Z W a₃ := fun i =>
    match i.val with
    | 0 => code1
    | 1 => code2
    | _ => code3
  refine GuardCode.run (ι := Fin 3) D.up zr fewZ (.inl a3K3) wr codes fun u v hu uv nwv => ?_
  have hd : D.AllD4 v := by
    rcases hu with k3u | rfl | ku | ke
    · rcases exK3 u v k3u uv with k3v | rfl | rfl
      · exact absurd (.inl k3v) nwv
      · exact .inr (.inr (.inl rfl))
      · exact absurd (.inr (.inl rfl)) nwv
    · exact absurd (z_ex v uv) nwv
    · rcases K_ex u v ku uv with kv | rfl | rfl | rfl | rfl
      · exact absurd (.inr (.inr (.inl kv))) nwv
      · exact absurd (.inr (.inl rfl)) nwv
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inr rfl))
    · rcases Kext_ex u v ke uv with kev | rfl
      · exact absurd (.inr (.inr (.inr kev))) nwv
      · exact absurd (.inr (.inl rfl)) nwv
  refine ⟨fun e => D.allD4_nr (e ▸ hd), ?_⟩
  have nW_X1 : ∀ w, ¬ W w → ¬ X1 w := fun w nw h => nw (h.elim (fun r3 => r3.2.elim .inl (fun e => .inr (.inl e)))
    (fun h => h.elim (fun k => .inr (.inr (.inl k))) (fun ke => .inr (.inr (.inr ke)))))
  have nW_X2 : ∀ w, ¬ W w → ¬ X2 w := fun w nw h => nw (.inl (h.1.2.resolve_right h.2))
  have nW_M1 : ∀ w, ¬ W w → ¬ M1 w := fun w nw h => nw (.inl h.1)
  have nW_M2 : ∀ w, ¬ W w → ¬ M2 w := fun w nw h => nw (by
    rcases h with ⟨rv, vz⟩ | ke | ⟨k3v, _, _⟩
    · exact .inr (.inr (.inl ((g.sub w rv).resolve_right vz)))
    · exact .inr (.inr (.inr ke))
    · exact .inl k3v)
  have nW_M3 : ∀ w, ¬ W w → ¬ M3 w := fun w nw h => nw (by
    rcases h with ⟨yv, vz⟩ | ke | ⟨k3v, _, _⟩
    · exact .inr (.inr (.inl (yv.last.1.resolve_right vz)))
    · exact .inr (.inr (.inr ke))
    · exact .inl k3v)
  rcases hd with rfl | rfl | rfl | rfl
  · refine ⟨⟨1, by decide⟩, ?_⟩
    change code2.N < wo (code2.k D.w₁) 2
    exact GuardCode.typeB_blocks (D_B := DB2) (.inl rfl)
      (nW_X2 _ nwv) D.dz₁.symm h3_ne_w.1.symm (nW_M2 _ nwv) (fun e => nwv (.inr (.inr (.inl (e ▸ g.cK)))))
      (fun h => h.elim D.dw₁₃ D.dw₁₄) (fun h => nwv (.inr (.inr (.inl h.1))))
  · refine ⟨⟨1, by decide⟩, ?_⟩
    change code2.N < wo (code2.k D.w₂) 2
    exact GuardCode.typeB_blocks (D_B := DB2) (.inr rfl)
      (nW_X2 _ nwv) D.dz₂.symm h3_ne_w.2.1.symm (nW_M2 _ nwv) (fun e => nwv (.inr (.inr (.inl (e ▸ g.cK)))))
      (fun h => h.elim D.dw₂₃ D.dw₂₄) (fun h => nwv (.inr (.inr (.inl h.1))))
  · refine ⟨⟨0, by decide⟩, ?_⟩
    change code1.N < wo (code1.k D.w₃) 2
    exact GuardCode.typeA_blocks (D_A := DA) rfl
      (nW_X1 _ nwv) (fun h => h.elim h3_ne_w.2.2.1.symm (fun h => h.elim D.dw₁₃.symm (fun h => h.elim D.dw₂₃.symm D.dw₃₄)))
      (nW_M1 _ nwv)
  · refine ⟨⟨2, by decide⟩, ?_⟩
    change code3.N < wo (code3.k D.w₄) 2
    exact GuardCode.typeB_blocks (D_B := DB3) rfl
      (nW_X2 _ nwv) D.dz₄.symm h3_ne_w.2.2.2.symm (nW_M3 _ nwv) (fun e => nwv (.inr (.inr (.inl (e ▸ jh₄)))))
      (fun h => h.elim D.dw₁₄.symm (fun h => h.elim D.dw₂₄.symm D.dw₃₄.symm))
      (fun h => nwv (.inr (.inr (.inl h.1))))

end FFFHs
end Seven
#print axioms Seven.FFFHs.case_7B1
#print axioms Seven.FFFHs.case_7B2

