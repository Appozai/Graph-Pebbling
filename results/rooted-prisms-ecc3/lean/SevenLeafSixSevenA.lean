import SevenLeafSixBridge

/-! # Closure of Shape `7A` (`FFHHH`: 7 pairs, 6 even sites, FillFree, 2 full + 3 half groups)

    Proves `FFHHH.delivers_two : Delivers G C r 2` using `seven_joined`, `L1` (`upN_region_deliver_two`),
    `L2` (`split_cut_vertex_reach`), `L4` (`menger_hub_exit_four_r` / `menger_hub_exit_four_door`),
    and `SevenLeafFive.flow2_wins` + maximal `GoodCut7A` (ZERO `codeB` needed!). -/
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

structure FFHHH (G : Graph V) (r : V) (C : Board V) where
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
  w₅ : V
  h₁ : V
  h₂ : V
  h₃ : V
  h₄ : V
  h₅ : V
  P₁ : Board V
  P₂ : Board V
  x₃ : V
  x₄ : V
  x₅ : V
  f₁ : FullAt G r C P₁ h₁ w₁
  f₂ : FullAt G r C P₂ h₂ w₂
  x₃h₃ : G.adj x₃ h₃
  h₃w₃ : G.adj h₃ w₃
  ch₃ : C h₃ = 1
  door₃ : Exit G r C w₃
  x₄h₄ : G.adj x₄ h₄
  h₄w₄ : G.adj h₄ w₄
  ch₄ : C h₄ = 1
  door₄ : Exit G r C w₄
  x₅h₅ : G.adj x₅ h₅
  h₅w₅ : G.adj h₅ w₅
  ch₅ : C h₅ = 1
  door₅ : Exit G r C w₅
  dw₁₂ : w₁ ≠ w₂
  dw₁₃ : w₁ ≠ w₃
  dw₁₄ : w₁ ≠ w₄
  dw₁₅ : w₁ ≠ w₅
  dw₂₃ : w₂ ≠ w₃
  dw₂₄ : w₂ ≠ w₄
  dw₂₅ : w₂ ≠ w₅
  dw₃₄ : w₃ ≠ w₄
  dw₃₅ : w₃ ≠ w₅
  dw₄₅ : w₄ ≠ w₅
  dh₁₂ : h₁ ≠ h₂
  dh₁₃ : h₁ ≠ h₃
  dh₁₄ : h₁ ≠ h₄
  dh₁₅ : h₁ ≠ h₅
  dh₂₃ : h₂ ≠ h₃
  dh₂₄ : h₂ ≠ h₄
  dh₂₅ : h₂ ≠ h₅
  dh₃₄ : h₃ ≠ h₄
  dh₃₅ : h₃ ≠ h₅
  dh₄₅ : h₄ ≠ h₅
  dx₃₄ : x₃ ≠ x₄
  dx₃₅ : x₃ ≠ x₅
  dx₄₅ : x₄ ≠ x₅
  h₁_nr : ¬ G.adj h₁ r
  h₂_nr : ¬ G.adj h₂ r
  h₁_nw : ∀ w, (w = w₂ ∨ w = w₃ ∨ w = w₄ ∨ w = w₅) → ¬ G.adj h₁ w
  h₂_nw : ∀ w, (w = w₁ ∨ w = w₃ ∨ w = w₄ ∨ w = w₅) → ¬ G.adj h₂ w
  only_zero : ∀ v, C v = 0 → v = r ∨ v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄ ∨ v = w₅
  cover : ∀ v, onSet (fun x => C x % 2 = 1) v + P₁ v + P₂ v +
    single x₃ 2 v + single x₄ 2 v + single x₅ 2 v ≤ C v
  j12 : Join G (fun x => C x % 2 = 1) h₁ h₂

namespace FFHHH
variable {C : Board V} (D : FFHHH G r C)

abbrev O (_ : FFHHH G r C) (v : V) : Prop := C v % 2 = 1
abbrev K (D : FFHHH G r C) (v : V) : Prop := Join G D.O D.h₁ v
abbrev AllD (D : FFHHH G r C) (v : V) : Prop := v = D.w₁ ∨ v = D.w₂ ∨ v = D.w₃ ∨ v = D.w₄ ∨ v = D.w₅

theorem not_O_iff_zero (D : FFHHH G r C) (v : V) : ¬ D.O v ↔ C v = 0 := by
  have := D.ff.1 v; simp only [O]; omega

theorem O_h₁ (D : FFHHH G r C) : D.O D.h₁ := by simp [O, D.f₁.hub]
theorem O_h₂ (D : FFHHH G r C) : D.O D.h₂ := by simp [O, D.f₂.hub]
theorem O_h₃ (D : FFHHH G r C) : D.O D.h₃ := by simp [O, D.ch₃]
theorem O_h₄ (D : FFHHH G r C) : D.O D.h₄ := by simp [O, D.ch₄]
theorem O_h₅ (D : FFHHH G r C) : D.O D.h₅ := by simp [O, D.ch₅]

theorem O_x₃ (D : FFHHH G r C) : D.O D.x₃ := by
  have hc := D.cover D.x₃; have ho := D.ff.1 D.x₃; simp only [single, if_true] at hc; simp only [O]; omega
theorem O_x₄ (D : FFHHH G r C) : D.O D.x₄ := by
  have hc := D.cover D.x₄; have ho := D.ff.1 D.x₄; simp only [single, if_true] at hc; simp only [O]; omega
theorem O_x₅ (D : FFHHH G r C) : D.O D.x₅ := by
  have hc := D.cover D.x₅; have ho := D.ff.1 D.x₅; simp only [single, if_true] at hc; simp only [O]; omega

theorem sites_eq_one_7a (x : V) : sites G (fun v => v = x) = 1 := by
  classical
  unfold sites
  exact (total_congr fun v _ => by by_cases e : v = x <;> simp [e]).trans (total_ite_eq G.nodup (G.complete x) 1)

theorem w_ne_r : D.w₁ ≠ r ∧ D.w₂ ≠ r ∧ D.w₃ ≠ r ∧ D.w₄ ≠ r ∧ D.w₅ ≠ r :=
  ⟨fun e => G.irrefl _ (e ▸ D.f₁.door.1), fun e => G.irrefl _ (e ▸ D.f₂.door.1),
   fun e => G.irrefl _ (e ▸ D.door₃.1), fun e => G.irrefl _ (e ▸ D.door₄.1),
   fun e => G.irrefl _ (e ▸ D.door₅.1)⟩

theorem allD_adj_r {d : V} (hd : D.AllD d) : G.adj d r := by
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact D.f₁.door.1
  · exact D.f₂.door.1
  · exact D.door₃.1
  · exact D.door₄.1
  · exact D.door₅.1

theorem allD_zero {d : V} (hd : D.AllD d) : C d = 0 := by
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact D.f₁.door.2
  · exact D.f₂.door.2
  · exact D.door₃.2
  · exact D.door₄.2
  · exact D.door₅.2

theorem allD_nr : ¬ D.AllD r := fun h => G.irrefl _ (D.allD_adj_r h)

theorem two_mul_single (a b : V) : 2 * single a 1 b = single a 2 b := by
  by_cases e : b = a <;> simp [single, e]

theorem sites_allD : sites G D.AllD ≤ 5 := by
  classical
  have h1 := sites_or (G := G) (fun v => v = D.w₁) (fun v => v = D.w₂ ∨ v = D.w₃ ∨ v = D.w₄ ∨ v = D.w₅)
  have h2 := sites_or (G := G) (fun v => v = D.w₂) (fun v => v = D.w₃ ∨ v = D.w₄ ∨ v = D.w₅)
  have h3 := sites_or (G := G) (fun v => v = D.w₃) (fun v => v = D.w₄ ∨ v = D.w₅)
  have h4 := sites_or (G := G) (fun v => v = D.w₄) (fun v => v = D.w₅)
  have := sites_eq_one_7a (G := G) D.w₁; have := sites_eq_one_7a (G := G) D.w₂
  have := sites_eq_one_7a (G := G) D.w₃; have := sites_eq_one_7a (G := G) D.w₄; have := sites_eq_one_7a (G := G) D.w₅
  unfold AllD; omega

theorem K_h₁ : D.K D.h₁ := .refl D.O_h₁
theorem K_h₂ : D.K D.h₂ := D.j12
theorem K_conn : ∀ a b, D.K a → D.K b → Join G D.K a b := fun a b ha hb =>
  Join.in_comp (ha.symm.trans hb) ha

theorem sP₁_K : ∀ v, 1 ≤ D.P₁ v → D.K v := fun v hv =>
  D.K_h₁.tail (G.symm (D.f₁.near v hv)) (by have := D.f₁.le v; have := D.ff.1 v; simp [O]; omega)
theorem sP₂_K : ∀ v, 1 ≤ D.P₂ v → D.K v := fun v hv =>
  D.K_h₂.tail (G.symm (D.f₂.near v hv)) (by have := D.f₂.le v; have := D.ff.1 v; simp [O]; omega)

theorem deliver_of_can (D : FFHHH G r C) {A B : Board V} (hA : Can G A (single r 1)) (hB : Can G B (single r 1))
    (hle : ∀ v, A v + B v ≤ C v) : Delivers G C r 2 :=
  delivers_mono (G := G) hle (LeafFiveProof.can_two_wins hA hB)

theorem K_joined_win : Can G (onSet D.K ⊞ D.P₁ ⊞ D.P₂) (single r 1) := by
  obtain ⟨x₁, px₁, x₁h₁⟩ := LeafFiveProof.full_some_pair D.f₁
  have jx12 : Join G D.K x₁ D.h₂ := D.K_conn x₁ D.h₂ (D.sP₁_K x₁ (by omega)) D.K_h₂
  exact (LeafFiveProof.full_win_with_extra D.f₂ jx12).more fun v => by
    by_cases e : v = x₁
    · subst v; simp [addBoard, single]; omega
    · simp [addBoard, single, e]

def swap12 : FFHHH G r C where
  up := D.up; conn := D.conn; root := D.root; all := D.all; co := D.co; seven := D.seven; ev := D.ev; ff := D.ff
  w₁ := D.w₂; w₂ := D.w₁; w₃ := D.w₃; w₄ := D.w₄; w₅ := D.w₅
  h₁ := D.h₂; h₂ := D.h₁; h₃ := D.h₃; h₄ := D.h₄; h₅ := D.h₅
  P₁ := D.P₂; P₂ := D.P₁; x₃ := D.x₃; x₄ := D.x₄; x₅ := D.x₅
  f₁ := D.f₂; f₂ := D.f₁
  x₃h₃ := D.x₃h₃; h₃w₃ := D.h₃w₃; ch₃ := D.ch₃; door₃ := D.door₃
  x₄h₄ := D.x₄h₄; h₄w₄ := D.h₄w₄; ch₄ := D.ch₄; door₄ := D.door₄
  x₅h₅ := D.x₅h₅; h₅w₅ := D.h₅w₅; ch₅ := D.ch₅; door₅ := D.door₅
  dw₁₂ := D.dw₁₂.symm; dw₁₃ := D.dw₂₃; dw₁₄ := D.dw₂₄; dw₁₅ := D.dw₂₅
  dw₂₃ := D.dw₁₃; dw₂₄ := D.dw₁₄; dw₂₅ := D.dw₁₅; dw₃₄ := D.dw₃₄; dw₃₅ := D.dw₃₅; dw₄₅ := D.dw₄₅
  dh₁₂ := D.dh₁₂.symm; dh₁₃ := D.dh₂₃; dh₁₄ := D.dh₂₄; dh₁₅ := D.dh₂₅
  dh₂₃ := D.dh₁₃; dh₂₄ := D.dh₁₄; dh₂₅ := D.dh₁₅; dh₃₄ := D.dh₃₄; dh₃₅ := D.dh₃₅; dh₄₅ := D.dh₄₅
  dx₃₄ := D.dx₃₄; dx₃₅ := D.dx₃₅; dx₄₅ := D.dx₄₅
  h₁_nr := D.h₂_nr; h₂_nr := D.h₁_nr; h₁_nw := D.h₂_nw; h₂_nw := D.h₁_nw
  only_zero := fun v hv => by rcases D.only_zero v hv with h | h | h | h | h | h <;> simp [h]
  cover := fun v => by have := D.cover v; omega
  j12 := D.j12.symm

def swap34 : FFHHH G r C where
  up := D.up; conn := D.conn; root := D.root; all := D.all; co := D.co; seven := D.seven; ev := D.ev; ff := D.ff
  w₁ := D.w₁; w₂ := D.w₂; w₃ := D.w₄; w₄ := D.w₃; w₅ := D.w₅
  h₁ := D.h₁; h₂ := D.h₂; h₃ := D.h₄; h₄ := D.h₃; h₅ := D.h₅
  P₁ := D.P₁; P₂ := D.P₂; x₃ := D.x₄; x₄ := D.x₃; x₅ := D.x₅
  f₁ := D.f₁; f₂ := D.f₂
  x₃h₃ := D.x₄h₄; h₃w₃ := D.h₄w₄; ch₃ := D.ch₄; door₃ := D.door₄
  x₄h₄ := D.x₃h₃; h₄w₄ := D.h₃w₃; ch₄ := D.ch₃; door₄ := D.door₃
  x₅h₅ := D.x₅h₅; h₅w₅ := D.h₅w₅; ch₅ := D.ch₅; door₅ := D.door₅
  dw₁₂ := D.dw₁₂; dw₁₃ := D.dw₁₄; dw₁₄ := D.dw₁₃; dw₁₅ := D.dw₁₅
  dw₂₃ := D.dw₂₄; dw₂₄ := D.dw₂₃; dw₂₅ := D.dw₂₅; dw₃₄ := D.dw₃₄.symm; dw₃₅ := D.dw₄₅; dw₄₅ := D.dw₃₅
  dh₁₂ := D.dh₁₂; dh₁₃ := D.dh₁₄; dh₁₄ := D.dh₁₃; dh₁₅ := D.dh₁₅
  dh₂₃ := D.dh₂₄; dh₂₄ := D.dh₂₃; dh₂₅ := D.dh₂₅; dh₃₄ := D.dh₃₄.symm; dh₃₅ := D.dh₄₅; dh₄₅ := D.dh₃₅
  dx₃₄ := D.dx₃₄.symm; dx₃₅ := D.dx₄₅; dx₄₅ := D.dx₃₅
  h₁_nr := D.h₁_nr; h₂_nr := D.h₂_nr
  h₁_nw := fun w hw => D.h₁_nw w (by rcases hw with h | h | h | h <;> simp [h])
  h₂_nw := fun w hw => D.h₂_nw w (by rcases hw with h | h | h | h <;> simp [h])
  only_zero := fun v hv => by rcases D.only_zero v hv with h | h | h | h | h | h <;> simp [h]
  cover := fun v => by have := D.cover v; omega
  j12 := D.j12

def swap35 : FFHHH G r C where
  up := D.up; conn := D.conn; root := D.root; all := D.all; co := D.co; seven := D.seven; ev := D.ev; ff := D.ff
  w₁ := D.w₁; w₂ := D.w₂; w₃ := D.w₅; w₄ := D.w₄; w₅ := D.w₃
  h₁ := D.h₁; h₂ := D.h₂; h₃ := D.h₅; h₄ := D.h₄; h₅ := D.h₃
  P₁ := D.P₁; P₂ := D.P₂; x₃ := D.x₅; x₄ := D.x₄; x₅ := D.x₃
  f₁ := D.f₁; f₂ := D.f₂
  x₃h₃ := D.x₅h₅; h₃w₃ := D.h₅w₅; ch₃ := D.ch₅; door₃ := D.door₅
  x₄h₄ := D.x₄h₄; h₄w₄ := D.h₄w₄; ch₄ := D.ch₄; door₄ := D.door₄
  x₅h₅ := D.x₃h₃; h₅w₅ := D.h₃w₃; ch₅ := D.ch₃; door₅ := D.door₃
  dw₁₂ := D.dw₁₂; dw₁₃ := D.dw₁₅; dw₁₄ := D.dw₁₄; dw₁₅ := D.dw₁₃
  dw₂₃ := D.dw₂₅; dw₂₄ := D.dw₂₄; dw₂₅ := D.dw₂₃; dw₃₄ := D.dw₄₅.symm; dw₃₅ := D.dw₃₅.symm; dw₄₅ := D.dw₃₄.symm
  dh₁₂ := D.dh₁₂; dh₁₃ := D.dh₁₅; dh₁₄ := D.dh₁₄; dh₁₅ := D.dh₁₃
  dh₂₃ := D.dh₂₅; dh₂₄ := D.dh₂₄; dh₂₅ := D.dh₂₃; dh₃₄ := D.dh₄₅.symm; dh₃₅ := D.dh₃₅.symm; dh₄₅ := D.dh₃₄.symm
  dx₃₄ := D.dx₄₅.symm; dx₃₅ := D.dx₃₅.symm; dx₄₅ := D.dx₃₄.symm
  h₁_nr := D.h₁_nr; h₂_nr := D.h₂_nr
  h₁_nw := fun w hw => D.h₁_nw w (by rcases hw with h | h | h | h <;> simp [h])
  h₂_nw := fun w hw => D.h₂_nw w (by rcases hw with h | h | h | h <;> simp [h])
  only_zero := fun v hv => by rcases D.only_zero v hv with h | h | h | h | h | h <;> simp [h]
  cover := fun v => by have := D.cover v; omega
  j12 := D.j12

def swap45 : FFHHH G r C where
  up := D.up; conn := D.conn; root := D.root; all := D.all; co := D.co; seven := D.seven; ev := D.ev; ff := D.ff
  w₁ := D.w₁; w₂ := D.w₂; w₃ := D.w₃; w₄ := D.w₅; w₅ := D.w₄
  h₁ := D.h₁; h₂ := D.h₂; h₃ := D.h₃; h₄ := D.h₅; h₅ := D.h₄
  P₁ := D.P₁; P₂ := D.P₂; x₃ := D.x₃; x₄ := D.x₅; x₅ := D.x₄
  f₁ := D.f₁; f₂ := D.f₂
  x₃h₃ := D.x₃h₃; h₃w₃ := D.h₃w₃; ch₃ := D.ch₃; door₃ := D.door₃
  x₄h₄ := D.x₅h₅; h₄w₄ := D.h₅w₅; ch₄ := D.ch₅; door₄ := D.door₅
  x₅h₅ := D.x₄h₄; h₅w₅ := D.h₄w₄; ch₅ := D.ch₄; door₅ := D.door₄
  dw₁₂ := D.dw₁₂; dw₁₃ := D.dw₁₃; dw₁₄ := D.dw₁₅; dw₁₅ := D.dw₁₄
  dw₂₃ := D.dw₂₃; dw₂₄ := D.dw₂₅; dw₂₅ := D.dw₂₄; dw₃₄ := D.dw₃₅; dw₃₅ := D.dw₃₄; dw₄₅ := D.dw₄₅.symm
  dh₁₂ := D.dh₁₂; dh₁₃ := D.dh₁₃; dh₁₄ := D.dh₁₅; dh₁₅ := D.dh₁₄
  dh₂₃ := D.dh₂₃; dh₂₄ := D.dh₂₅; dh₂₅ := D.dh₂₄; dh₃₄ := D.dh₃₅; dh₃₅ := D.dh₃₄; dh₄₅ := D.dh₄₅.symm
  dx₃₄ := D.dx₃₅; dx₃₅ := D.dx₃₄; dx₄₅ := D.dx₄₅.symm
  h₁_nr := D.h₁_nr; h₂_nr := D.h₂_nr
  h₁_nw := fun w hw => D.h₁_nw w (by rcases hw with h | h | h | h <;> simp [h])
  h₂_nw := fun w hw => D.h₂_nw w (by rcases hw with h | h | h | h <;> simp [h])
  only_zero := fun v hv => by rcases D.only_zero v hv with h | h | h | h | h | h <;> simp [h]
  cover := fun v => by have := D.cover v; omega
  j12 := D.j12

/-- **Reusable pigeonhole win (`two_full_win_rest`):**
    Any `K_rest ⊆ K \ {c}` holding `h₁, h₂, P₁, P₂`, whose ONLY exits are `{c, r} ∪ AllD`,
    with BOTH `K₁ := Join G K_rest h₁` and `K₂ := Join G K_rest h₂` touching `c` (when disconnected),
    UNCONDITIONALLY delivers `1` pebble to `r` via `onSet K_rest ⊞ P₁ ⊞ P₂`! -/
theorem two_full_win_rest {K_rest : V → Prop} {c : V}
    (sub : ∀ v, K_rest v → D.K v) (nc : ¬ K_rest c) (cr : c ≠ r)
    (h₁R : K_rest D.h₁) (h₂R : K_rest D.h₂)
    (sP₁ : ∀ v, 1 ≤ D.P₁ v → K_rest v) (sP₂ : ∀ v, 1 ≤ D.P₂ v → K_rest v)
    (ex : ∀ u v, K_rest u → G.adj u v → K_rest v ∨ v = c ∨ v = r ∨ D.AllD v)
    (c_hit1 : ∃ z, Join G K_rest D.h₁ z ∧ G.adj z c)
    (c_hit2 : ∃ z, Join G K_rest D.h₂ z ∧ G.adj c z) :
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
  by_cases sh : ∃ d, D.AllD d ∧ (∃ u, K₁ u ∧ G.adj u d) ∧ (∃ u, K₂ u ∧ G.adj u d)
  · obtain ⟨d, hd, ⟨u₁, hu₁, u₁d⟩, ⟨u₂, hu₂, u₂d⟩⟩ := sh
    have nd1 : ¬ K₁ d := fun h => by have := (sub d h.last).last; have := D.allD_zero hd; unfold O at this; omega
    have nd2 : ¬ K₂ d := fun h => by have := (sub d h.last).last; have := D.allD_zero hd; unfold O at this; omega
    have s1 := LeafFiveProof.FFFH.comp_send_rim D.P₁ px₁ (Join.in_comp (x1K1.symm.trans hu₁) x1K1) u₁d nd1
    have s2 := LeafFiveProof.FFFH.comp_send_rim D.P₂ px₂ (Join.in_comp (x2K2.symm.trans hu₂) x2K2) u₂d nd2
    refine (LeafFiveProof.can_join_door (D.allD_adj_r hd) s1 s2).more fun v => ?_
    have hon : onSet K₁ v + onSet K₂ v ≤ onSet K_rest v := by
      by_cases k1 : K₁ v
      · simp [onSet, k1, disj12 v k1, k1.last]
      · by_cases k2 : K₂ v
        · simp [onSet, k1, k2, k2.last]
        · simp [onSet, k1, k2]
    dsimp only [K₁, K₂] at hon; simp only [addBoard]; omega
  -- `D₁` and `D₂` are disjoint subsets of `AllD` (`|AllD| ≤ 5`), so `|D₁| ≤ 2` or `|D₂| ≤ 2`!
  let D₁ : V → Prop := fun d => D.AllD d ∧ ∃ u, K₁ u ∧ G.adj u d
  let D₂ : V → Prop := fun d => D.AllD d ∧ ∃ u, K₂ u ∧ G.adj u d
  have hsumD : sites G D₁ + sites G D₂ ≤ 5 := by
    have h12 : sites G D₁ + sites G D₂ = sites G (fun d => D₁ d ∨ D₂ d) := by
      unfold sites; rw [← total_add]
      refine total_congr fun v _ => ?_
      by_cases a : D₁ v
      · have nb : ¬ D₂ v := fun b => sh ⟨v, a.1, a.2, b.2⟩
        simp [a, nb]
      · by_cases b : D₂ v <;> simp [a, b]
    have hle : sites G (fun d => D₁ d ∨ D₂ d) ≤ sites G D.AllD :=
      sites_mono fun v hv => hv.elim (fun a => a.1) (fun b => b.1)
    have := D.sites_allD; omega
  have win_via_L1 : ∀ (Kₐ K_b : V → Prop) (Pₐ P_b : Board V) (hₐ wₐ h_b w_b : V)
      (fa : FullAt G r C Pₐ hₐ wₐ) (fb : FullAt G r C P_b h_b w_b)
      (subA : ∀ v, Kₐ v → K_rest v) (subB : ∀ v, K_b v → K_rest v)
      (disjAB : ∀ v, Kₐ v → ¬ K_b v)
      (suppA : ∀ v, 1 ≤ Pₐ v → Kₐ v)
      (nrA : ¬ Kₐ r) (noRA : ∀ u, Kₐ u → ¬ G.adj u r)
      (exA : ∀ u v, Kₐ u → G.adj u v → Kₐ v ∨ v = c ∨ (D.AllD v ∧ ∃ u', Kₐ u' ∧ G.adj u' v))
      (fewA : sites G (fun d => D.AllD d ∧ ∃ u', Kₐ u' ∧ G.adj u' d) ≤ 2)
      (h_bB : K_b h_b) (connB : ∀ v, K_b v → Join G K_b v h_b)
      (cB : ∃ z, K_b z ∧ G.adj c z),
      Can G (onSet K_rest ⊞ Pₐ ⊞ P_b) (single r 1) := by
    intro Kₐ K_b Pₐ P_b hₐ wₐ h_b w_b fa fb subA subB disjAB suppA nrA noRA exA fewA h_bB connB ⟨z_b, hz_b, cz_b⟩
    let D' : V → Prop := fun v => v = c ∨ (D.AllD v ∧ ∃ u', Kₐ u' ∧ G.adj u' v)
    have dr' : ¬ D' r := fun h => h.elim cr.symm (fun a => D.allD_nr a.1)
    have disjA : ∀ v, Kₐ v → ¬ D' v := fun v kv hd => hd.elim
      (fun e => nc (e ▸ subA v kv))
      (fun a => by have := (sub v (subA v kv)).last; have := D.allD_zero a.1; unfold O at this; omega)
    have fewD' : sites G D' ≤ 3 := by
      have h := sites_or (G := G) (fun v => v = c) (fun v => D.AllD v ∧ ∃ u', Kₐ u' ∧ G.adj u' v)
      have sc : sites G (fun v => v = c) = 1 := sites_eq_one_7a (G := G) c
      dsimp only [D']; omega
    obtain ⟨d, hd, hdel⟩ := upN_region_two_pairs D.up nrA dr' disjA exA
      (fun v hv => suppA v (by omega)) (Nat.le_of_eq (half_four fa.four fa.even).symm) fewD'
    have hcan : Can G (onSet Kₐ ⊞ Pₐ) (single d 2) := (Can.deliver.2 hdel).more fun v => by
      have ev := fa.even v; simp only [addBoard]; omega
    rcases hd with rfl | ⟨hd_all, _⟩
    · -- `Kₐ ⊞ Pₐ → single c 2 → z_b ∈ K_b` (`full_win_with_extra fb`)!
      have step : Can G (onSet K_b ⊞ P_b ⊞ single d 2) (single r 1) :=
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
    · -- `Kₐ ⊞ Pₐ → single d 2 → r (1)`!
      exact (hcan.trans (Can.move (D.allD_adj_r hd_all))).more fun v => by
        by_cases a : Kₐ v
        · simp [addBoard, onSet, a, subA v a]
        · simp [addBoard, onSet, a]; omega
  by_cases h1 : sites G D₁ ≤ 2
  · obtain ⟨z₂, jz₂, cz₂⟩ := c_hit2
    refine win_via_L1 K₁ K₂ D.P₁ D.P₂ D.h₁ D.w₁ D.h₂ D.w₂ D.f₁ D.f₂
      (fun _ j => j.last) (fun _ j => j.last) disj12
      (fun v hv => (Join.refl h₁R).tail (G.symm (D.f₁.near v hv)) (sP₁ v hv))
      nr1 (fun u hu ur => r1 ⟨u, hu, ur⟩) (fun u v hu uv => ?_) h1 (.refl h₂R)
      (fun v j => Join.in_comp j.symm j) ⟨z₂, jz₂, cz₂⟩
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
      nr2 (fun u hu ur => r2 ⟨u, hu, ur⟩) (fun u v hu uv => ?_) h2 (.refl h₁R)
      (fun v j => Join.in_comp j.symm j) ⟨z₁, jz₁, G.symm z₁c⟩).more fun v => by simp only [addBoard]; omega
    rcases ex u v hu.last uv with kr | rfl | rfl | hd
    · exact .inl (hu.tail uv kr)
    · exact .inr (.inl rfl)
    · exact absurd ⟨u, hu, uv⟩ r2
    · exact .inr (.inr ⟨hd, u, hu, uv⟩)

/-! ## Case 7A-0, 7A-1, 7A-2: At least one half-group hub outside `K` -/

/-- **Case 7A-0 (`h₃, h₄, h₅ ∉ K`):** `L1` with 3 pairs on `S_p` wins #2 disjoint from `K`! -/
theorem case_zero_in_K (nh₃ : ¬ D.K D.h₃) (nh₄ : ¬ D.K D.h₄) (nh₅ : ¬ D.K D.h₅) : Delivers G C r 2 := by
  classical
  let K₃ : V → Prop := Join G D.O D.h₃
  let K₄ : V → Prop := Join G D.O D.h₄
  let K₅ : V → Prop := Join G D.O D.h₅
  let S_p : V → Prop := fun v => K₃ v ∨ K₄ v ∨ K₅ v
  have disjK : ∀ v, D.K v → ¬ S_p v := fun v kv sp => by
    rcases sp with j | j | j
    · exact nh₃ (kv.trans j.symm)
    · exact nh₄ (kv.trans j.symm)
    · exact nh₅ (kv.trans j.symm)
  have x3S : K₃ D.x₃ := (Join.refl D.O_h₃).tail (G.symm D.x₃h₃) D.O_x₃
  have x4S : K₄ D.x₄ := (Join.refl D.O_h₄).tail (G.symm D.x₄h₄) D.O_x₄
  have x5S : K₅ D.x₅ := (Join.refl D.O_h₅).tail (G.symm D.x₅h₅) D.O_x₅
  have nrS : ¬ S_p r := fun h => by
    have : D.O r := h.elim (fun j => j.last) (fun h' => h'.elim (fun j => j.last) (fun j => j.last))
    simp [O, D.root] at this
  have hcov : ∀ v, onSet D.K v + onSet S_p v ≤ onSet D.O v := fun v => by
    by_cases kv : D.K v
    · simp [onSet, O, kv, disjK v kv, kv.last]
    · by_cases sp : S_p v
      · have ov : D.O v := sp.elim (fun j => j.last) (fun h' => h'.elim (fun j => j.last) (fun j => j.last))
        simp [onSet, O, kv, sp, ov]
      · simp [onSet, kv, sp]
  by_cases hitR : ∃ u, S_p u ∧ G.adj u r
  · obtain ⟨u, hu, ur⟩ := hitR
    have w2 : Can G (onSet S_p ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single D.x₅ 2) (single r 1) := by
      rcases hu with j | j | j
      · exact (LeafFiveProof.FFFH.comp_send_rim (single D.x₃ 2) (by simp [single])
          ((Join.in_comp (x3S.symm.trans j) x3S).mono fun _ h => .inl h) ur nrS).more fun v => by simp only [addBoard]; omega
      · exact (LeafFiveProof.FFFH.comp_send_rim (single D.x₄ 2) (by simp [single])
          ((Join.in_comp (x4S.symm.trans j) x4S).mono fun _ h => .inr (.inl h)) ur nrS).more fun v => by simp only [addBoard]; omega
      · exact (LeafFiveProof.FFFH.comp_send_rim (single D.x₅ 2) (by simp [single])
          ((Join.in_comp (x5S.symm.trans j) x5S).mono fun _ h => .inr (.inr h)) ur nrS).more fun v => by simp only [addBoard]; omega
    exact D.deliver_of_can D.K_joined_win w2 fun v => by
      have hc := D.cover v; have hcv := hcov v; unfold FFHHH.O at hcv; simp only [addBoard]; omega
  -- No edge from `S_p` to `r` → `N(S_p) ⊆ AllD` (`|AllD| ≤ 5`) → `L1` with `3` pairs!
  have exS : ∀ u v, S_p u → G.adj u v → S_p v ∨ D.AllD v := fun u v hu uv => by
    by_cases ov : D.O v
    · exact .inl (hu.elim (fun j => .inl (j.tail uv ov)) (fun h => h.elim (fun j => .inr (.inl (j.tail uv ov))) (fun j => .inr (.inr (j.tail uv ov)))))
    · have cz : C v = 0 := (D.not_O_iff_zero v).1 ov
      rcases D.only_zero v cz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd ⟨u, hu, uv⟩ hitR
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inr (.inr (.inl rfl))))
      · exact .inr (.inr (.inr (.inr (.inr rfl))))
  let U : Board V := single D.x₃ 1 ⊞ single D.x₄ 1 ⊞ single D.x₅ 1
  have mU : mass G U = 3 := by simp only [U, mass_add, mass_single]
  have suppU : ∀ v, 1 ≤ U v → S_p v := fun v hv => by
    by_cases e3 : v = D.x₃; · exact e3 ▸ .inl x3S
    by_cases e4 : v = D.x₄; · exact e4 ▸ .inr (.inl x4S)
    by_cases e5 : v = D.x₅; · exact e5 ▸ .inr (.inr x5S)
    simp [U, addBoard, single, e3, e4, e5] at hv
  have disjD : ∀ v, S_p v → ¬ D.AllD v := fun v sp hd => by
    have ov : D.O v := sp.elim (fun j => j.last) (fun h' => h'.elim (fun j => j.last) (fun j => j.last))
    have := D.allD_zero hd; unfold O at ov; omega
  obtain ⟨d, hd, hdel⟩ := upN_region_three_pairs D.up nrS D.allD_nr disjD exS suppU (by omega) D.sites_allD
  have w2 : Can G (onSet S_p ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single D.x₅ 2) (single r 1) :=
    ((Can.deliver.2 hdel).more fun v => by
      simp only [U, addBoard, Nat.mul_add, two_mul_single]; omega).trans
      (Can.move (D.allD_adj_r hd))
  exact D.deliver_of_can D.K_joined_win w2 fun v => by
    have hc := D.cover v; have hcv := hcov v; unfold FFHHH.O at hcv; simp only [addBoard]; omega

/-- **Case 7A-1 (`h₃ ∈ K, h₄ ∉ K, h₅ ∉ K`):** `w₁`/`w₂` touch uses `P₁` neutral + `K`; else `L1` on `{w₃, w₄, w₅}`! -/
theorem case_one_in_K (jh₃ : D.K D.h₃) (nh₄ : ¬ D.K D.h₄) (nh₅ : ¬ D.K D.h₅) : Delivers G C r 2 := by
  classical
  let K₄ : V → Prop := Join G D.O D.h₄
  let K₅ : V → Prop := Join G D.O D.h₅
  let S_p : V → Prop := fun v => K₄ v ∨ K₅ v
  have disjK : ∀ v, D.K v → ¬ S_p v := fun v kv sp => sp.elim (fun j => nh₄ (kv.trans j.symm)) (fun j => nh₅ (kv.trans j.symm))
  have x3K : D.K D.x₃ := jh₃.tail (G.symm D.x₃h₃) D.O_x₃
  have x4S : K₄ D.x₄ := (Join.refl D.O_h₄).tail (G.symm D.x₄h₄) D.O_x₄
  have x5S : K₅ D.x₅ := (Join.refl D.O_h₅).tail (G.symm D.x₅h₅) D.O_x₅
  have nrS : ¬ S_p r := fun h => by
    have : D.O r := h.elim (fun j => j.last) (fun j => j.last)
    simp [O, D.root] at this
  have hcov : ∀ v, onSet D.K v + onSet S_p v ≤ onSet D.O v := fun v => by
    by_cases kv : D.K v
    · simp [onSet, O, kv, disjK v kv, kv.last]
    · by_cases sp : S_p v
      · have ov : D.O v := sp.elim (fun j => j.last) (fun j => j.last)
        simp [onSet, O, kv, sp, ov]
      · simp [onSet, kv, sp]
  have send_Sp : ∀ {z : V}, ¬ S_p z → (∃ u, S_p u ∧ G.adj u z) →
      Can G (onSet S_p ⊞ single D.x₄ 2 ⊞ single D.x₅ 2) (single z 1) := fun {z} nz ⟨u, hu, uz⟩ => by
    rcases hu with j | j
    · exact (LeafFiveProof.FFFH.comp_send_rim (single D.x₄ 2) (by simp [single])
        ((Join.in_comp (x4S.symm.trans j) x4S).mono fun _ h => .inl h) uz nz).more fun v => by simp only [addBoard]; omega
    · exact (LeafFiveProof.FFFH.comp_send_rim (single D.x₅ 2) (by simp [single])
        ((Join.in_comp (x5S.symm.trans j) x5S).mono fun _ h => .inr h) uz nz).more fun v => by simp only [addBoard]; omega
  by_cases hitR : ∃ u, S_p u ∧ G.adj u r
  · exact D.deliver_of_can D.K_joined_win (send_Sp nrS hitR) fun v => by
      have hc := D.cover v; have hcv := hcov v; unfold FFHHH.O at hcv; simp only [addBoard]; omega
  -- Helper: if `S_p` touches `w₁` (or `w₂`), `P₁` neutral keeps `h₁` odd so `K ⊞ P₂ ⊞ P₃` STILL wins #2!
  have win_touch_w1 : ∀ (D' : FFHHH G r C) (jh3' : D'.K D'.h₃) (Sp : V → Prop),
      (∀ v, D'.K v → ¬ Sp v) → (∀ v, onSet D'.K v + onSet Sp v ≤ onSet D'.O v) →
      Can G (onSet Sp ⊞ single D'.x₄ 2 ⊞ single D'.x₅ 2) (single D'.w₁ 1) → Delivers G C r 2 := by
    intro D' jh3' Sp _ hcov' s1
    have x3K' : D'.K D'.x₃ := jh3'.tail (G.symm D'.x₃h₃) D'.O_x₃
    have w2 : Can G (onSet D'.K ⊞ D'.P₂ ⊞ single D'.x₃ 2) (single r 1) :=
      (LeafFiveProof.full_win_with_extra D'.f₂ (D'.K_conn D'.x₃ D'.h₂ x3K' D'.K_h₂)).more fun v => by
        by_cases e : v = D'.x₃ <;> simp [addBoard, single, e] <;> omega
    have w1 : Can G (onSet Sp ⊞ single D'.x₄ 2 ⊞ single D'.x₅ 2 ⊞ single D'.w₁ 1) (single r 1) :=
      LeafFiveProof.can_join_door D'.f₁.door.1 s1 (Can.refl _)
    have step1 := (LeafFiveProof.full_neutral D'.f₁).left
      (onSet (fun v => D'.K v ∧ v ≠ D'.h₁) ⊞ D'.P₂ ⊞ single D'.x₃ 2 ⊞ (onSet Sp ⊞ single D'.x₄ 2 ⊞ single D'.x₅ 2))
    have step2 : Can G ((single D'.h₁ 1 ⊞ single D'.w₁ 1) ⊞
        (onSet (fun v => D'.K v ∧ v ≠ D'.h₁) ⊞ D'.P₂ ⊞ single D'.x₃ 2 ⊞ (onSet Sp ⊞ single D'.x₄ 2 ⊞ single D'.x₅ 2)))
        (single r 2) :=
      ((w2.add w1).more fun v => by
        have hon : onSet D'.K v ≤ single D'.h₁ 1 v + onSet (fun v => D'.K v ∧ v ≠ D'.h₁) v := by
          by_cases e : v = D'.h₁
          · subst v; simp [onSet, single, D'.K_h₁]
          · by_cases kv : D'.K v <;> simp [onSet, single, e, kv]
        simp only [addBoard]; omega).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
    refine Can.deliver.1 ((step1.trans step2).more fun v => ?_)
    have hc := D'.cover v; have hcv := hcov' v; unfold FFHHH.O at hcv
    have hon : single D'.h₁ 1 v + onSet (fun v => D'.K v ∧ v ≠ D'.h₁) v ≤ onSet D'.K v := by
      by_cases e : v = D'.h₁
      · subst v; simp [onSet, single, D'.K_h₁]
      · by_cases kv : D'.K v <;> simp [onSet, single, e, kv]
    simp only [addBoard]; omega
  by_cases hit1 : ∃ u, S_p u ∧ G.adj u D.w₁
  · have nw1 : ¬ S_p D.w₁ := fun h => by
      have ov : D.O D.w₁ := h.elim (fun j => j.last) (fun j => j.last)
      have := D.f₁.door.2; unfold O at ov; omega
    exact win_touch_w1 D jh₃ S_p disjK hcov (send_Sp nw1 hit1)
  by_cases hit2 : ∃ u, S_p u ∧ G.adj u D.w₂
  · have nw2 : ¬ S_p D.w₂ := fun h => by
      have ov : D.O D.w₂ := h.elim (fun j => j.last) (fun j => j.last)
      have := D.f₂.door.2; unfold O at ov; omega
    have hKeq : ∀ v, D.swap12.K v ↔ D.K v := fun v => ⟨fun j => D.j12.trans j, fun j => D.j12.symm.trans j⟩
    exact win_touch_w1 D.swap12 ((hKeq D.h₃).2 jh₃) S_p (fun v kv => disjK v ((hKeq v).1 kv))
      (fun v => by have := hcov v; by_cases kv : D.K v <;> simp [onSet, O, hKeq v, kv] at this ⊢ <;> omega)
      (send_Sp nw2 hit2)
  -- `S_p` misses `r, w₁, w₂` → `N(S_p) ⊆ {w₃, w₄, w₅}` (`|D'| ≤ 3`) → `L1` with `2` pairs!
  let D3 : V → Prop := fun v => v = D.w₃ ∨ v = D.w₄ ∨ v = D.w₅
  have exS : ∀ u v, S_p u → G.adj u v → S_p v ∨ D3 v := fun u v hu uv => by
    by_cases ov : D.O v
    · exact .inl (hu.elim (fun j => .inl (j.tail uv ov)) (fun j => .inr (j.tail uv ov)))
    · have cz : C v = 0 := (D.not_O_iff_zero v).1 ov
      rcases D.only_zero v cz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd ⟨u, hu, uv⟩ hitR
      · exact absurd ⟨u, hu, uv⟩ hit1
      · exact absurd ⟨u, hu, uv⟩ hit2
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr rfl))
  have dr3 : ¬ D3 r := fun h => D.allD_nr (.inr (.inr h))
  have disjD3 : ∀ v, S_p v → ¬ D3 v := fun v sp hd => by
    have ov : D.O v := sp.elim (fun j => j.last) (fun j => j.last)
    have := D.allD_zero (.inr (.inr hd)); unfold O at ov; omega
  have few3 : sites G D3 ≤ 3 := by
    have h1 := sites_or (G := G) (fun v => v = D.w₃) (fun v => v = D.w₄ ∨ v = D.w₅)
    have h2 := sites_or (G := G) (fun v => v = D.w₄) (fun v => v = D.w₅)
    have := sites_eq_one_7a (G := G) D.w₃; have := sites_eq_one_7a (G := G) D.w₄; have := sites_eq_one_7a (G := G) D.w₅
    dsimp only [D3]; omega
  let U : Board V := single D.x₄ 1 ⊞ single D.x₅ 1
  have mU : mass G U = 2 := by simp only [U, mass_add, mass_single]
  have suppU : ∀ v, 1 ≤ U v → S_p v := fun v hv => by
    by_cases e4 : v = D.x₄; · exact e4 ▸ .inl x4S
    by_cases e5 : v = D.x₅; · exact e5 ▸ .inr x5S
    simp [U, addBoard, single, e4, e5] at hv
  obtain ⟨d, hd, hdel⟩ := upN_region_two_pairs D.up nrS dr3 disjD3 exS suppU (by omega) few3
  have w2 : Can G (onSet S_p ⊞ single D.x₄ 2 ⊞ single D.x₅ 2) (single r 1) :=
    ((Can.deliver.2 hdel).more fun v => by
      simp only [U, addBoard, Nat.mul_add, two_mul_single]; omega).trans
      (Can.move (D.allD_adj_r (.inr (.inr hd))))
  exact D.deliver_of_can D.K_joined_win w2 fun v => by
    have hc := D.cover v; have hcv := hcov v; unfold FFHHH.O at hcv; simp only [addBoard]; omega

/-- **Case 7A-2 (`h₃, h₄ ∈ K, h₅ ∉ K`):** `K₅` touches `r, w₁..w₄` by 2-connectedness;
    `w₃`/`w₄` splits `K \ {h₃}` directly! -/
theorem case_two_in_K (jh₃ : D.K D.h₃) (jh₄ : D.K D.h₄) (nh₅ : ¬ D.K D.h₅) : Delivers G C r 2 := by
  classical
  let K₅ : V → Prop := Join G D.O D.h₅
  have disjK : ∀ v, D.K v → ¬ K₅ v := fun v kv k5 => nh₅ (kv.trans k5.symm)
  have x5K5 : K₅ D.x₅ := (Join.refl D.O_h₅).tail (G.symm D.x₅h₅) D.O_x₅
  have nr5 : ¬ K₅ r := fun h => by have := h.last; simp [O, D.root] at this
  have hcov5 : ∀ v, onSet D.K v + onSet K₅ v ≤ onSet D.O v := fun v => by
    by_cases kv : D.K v
    · simp [onSet, O, kv, disjK v kv, kv.last]
    · by_cases k5 : K₅ v
      · simp [onSet, O, kv, k5, k5.last]
      · simp [onSet, kv, k5]
  -- By 2-connectedness (`cutless_of_two conn` at `w₅`), `K₅` touches some `z ∈ {r, w₁, w₂, w₃, w₄}`!
  obtain ⟨u₅, z, hu₅, nz, u₅z, zw5, _⟩ := cutless_of_two D.conn K₅ D.w₅ D.w_ne_r.2.2.2.2
    ⟨D.h₅, .refl D.O_h₅⟩ nr5 (fun _ _ => id)
  have cz : C z = 0 := (D.not_O_iff_zero z).1 fun oz => nz (hu₅.tail u₅z oz)
  have send5 : Can G (onSet K₅ ⊞ single D.x₅ 2) (single z 1) :=
    LeafFiveProof.FFFH.comp_send_rim (single D.x₅ 2) (by simp [single])
      (Join.in_comp (x5K5.symm.trans hu₅) x5K5) u₅z nz
  have win_touch_w1 : ∀ (D' : FFHHH G r C) (jh3' : D'.K D'.h₃) (K5' : V → Prop),
      (∀ v, onSet D'.K v + onSet K5' v ≤ onSet D'.O v) →
      Can G (onSet K5' ⊞ single D'.x₅ 2) (single D'.w₁ 1) → Delivers G C r 2 := by
    intro D' jh3' K5' hcov' s1
    have x3K' : D'.K D'.x₃ := jh3'.tail (G.symm D'.x₃h₃) D'.O_x₃
    have w2 : Can G (onSet D'.K ⊞ D'.P₂ ⊞ single D'.x₃ 2) (single r 1) :=
      (LeafFiveProof.full_win_with_extra D'.f₂ (D'.K_conn D'.x₃ D'.h₂ x3K' D'.K_h₂)).more fun v => by
        by_cases e : v = D'.x₃ <;> simp [addBoard, single, e] <;> omega
    have w1 : Can G (onSet K5' ⊞ single D'.x₅ 2 ⊞ single D'.w₁ 1) (single r 1) :=
      LeafFiveProof.can_join_door D'.f₁.door.1 s1 (Can.refl _)
    have step1 := (LeafFiveProof.full_neutral D'.f₁).left
      (onSet (fun v => D'.K v ∧ v ≠ D'.h₁) ⊞ D'.P₂ ⊞ single D'.x₃ 2 ⊞ (onSet K5' ⊞ single D'.x₅ 2))
    have step2 : Can G ((single D'.h₁ 1 ⊞ single D'.w₁ 1) ⊞
        (onSet (fun v => D'.K v ∧ v ≠ D'.h₁) ⊞ D'.P₂ ⊞ single D'.x₃ 2 ⊞ (onSet K5' ⊞ single D'.x₅ 2)))
        (single r 2) :=
      ((w2.add w1).more fun v => by
        have hon : onSet D'.K v ≤ single D'.h₁ 1 v + onSet (fun v => D'.K v ∧ v ≠ D'.h₁) v := by
          by_cases e : v = D'.h₁; · subst v; simp [onSet, single, D'.K_h₁]
          · by_cases kv : D'.K v <;> simp [onSet, single, e, kv]
        simp only [addBoard]; omega).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
    refine Can.deliver.1 ((step1.trans step2).more fun v => ?_)
    have hc := D'.cover v; have hcv := hcov' v; unfold FFHHH.O at hcv
    have hon : single D'.h₁ 1 v + onSet (fun v => D'.K v ∧ v ≠ D'.h₁) v ≤ onSet D'.K v := by
      by_cases e : v = D'.h₁
      · subst v; simp [onSet, single, D'.K_h₁]
      · by_cases kv : D'.K v <;> simp [onSet, single, e, kv]
    simp only [addBoard]; omega
  -- Helper: if `K₅` touches `w₃`, split `K \ {h₃}`!
  have win_touch_w3 : ∀ (D' : FFHHH G r C) (jh3' : D'.K D'.h₃) (jh4' : D'.K D'.h₄) (K5' : V → Prop),
      (∀ v, onSet D'.K v + onSet K5' v ≤ onSet D'.O v) →
      Can G (onSet K5' ⊞ single D'.x₅ 2) (single D'.w₃ 1) → Delivers G C r 2 := by
    intro D' jh3' jh4' K5' hcov' s3
    let K' : V → Prop := fun v => D'.K v ∧ v ≠ D'.h₃
    have h1' : K' D'.h₁ := ⟨D'.K_h₁, D'.dh₁₃⟩
    have h2' : K' D'.h₂ := ⟨D'.K_h₂, D'.dh₂₃⟩
    have x3_nh3 : D'.x₃ ≠ D'.h₃ := fun e => G.irrefl _ (e ▸ D'.x₃h₃)
    have x4_nh3 : D'.x₄ ≠ D'.h₃ := fun e => by
      have hc := D'.cover D'.h₃; rw [D'.ch₃] at hc; rw [e] at hc; simp [onSet, single, D'.O_h₃] at hc; omega
    have x3' : K' D'.x₃ := ⟨jh3'.tail (G.symm D'.x₃h₃) D'.O_x₃, x3_nh3⟩
    have x4' : K' D'.x₄ := ⟨jh4'.tail (G.symm D'.x₄h₄) D'.O_x₄, x4_nh3⟩
    have sP1' : ∀ v, 1 ≤ D'.P₁ v → K' v := fun v hv =>
      ⟨D'.sP₁_K v hv, fun e => by have hle := D'.f₁.le D'.h₃; have hev := D'.f₁.even D'.h₃; rw [D'.ch₃] at hle; rw [e] at hv; omega⟩
    have sP2' : ∀ v, 1 ≤ D'.P₂ v → K' v := fun v hv =>
      ⟨D'.sP₂_K v hv, fun e => by have hle := D'.f₂.le D'.h₃; have hev := D'.f₂.even D'.h₃; rw [D'.ch₃] at hle; rw [e] at hv; omega⟩
    have w1_x3 : Can G (onSet K5' ⊞ single D'.x₅ 2 ⊞ (single D'.x₃ 2 ⊞ single D'.h₃ 1)) (single r 1) :=
      LeafFiveProof.can_join_door D'.door₃.1 s3 (LeafFiveProof.can_half_door D'.x₃h₃ D'.h₃w₃)
    have hcov_split : ∀ v, onSet K' v + single D'.h₃ 1 v + onSet K5' v ≤ onSet D'.O v := fun v => by
      have hc := hcov' v
      by_cases e : v = D'.h₃
      · subst v; simp [onSet, single, K', jh3'] at hc ⊢; omega
      · by_cases kv : D'.K v <;> simp [onSet, single, K', e, kv] at hc ⊢ <;> omega
    by_cases j12' : Join G K' D'.h₁ D'.h₂
    · obtain ⟨x₁, px₁, x₁h₁⟩ := LeafFiveProof.full_some_pair D'.f₁
      have w2 : Can G (onSet K' ⊞ D'.P₁ ⊞ D'.P₂) (single r 1) :=
        (LeafFiveProof.full_win_with_extra D'.f₂ (((Join.refl (sP1' x₁ (by omega))).tail x₁h₁ h1').trans j12')).more fun v => by
          by_cases e : v = x₁
          · subst v; simp [addBoard, single]; omega
          · simp [addBoard, single, e]
      exact D'.deliver_of_can w1_x3 w2 fun v => by
        have hc := D'.cover v; have hs := hcov_split v; unfold FFHHH.O at hs; simp only [addBoard]; omega
    let K₁ : V → Prop := Join G K' D'.h₁
    let K₂ : V → Prop := Join G K' D'.h₂
    have disj12 : ∀ v, K₁ v → ¬ K₂ v := fun v a b => j12' (a.trans b.symm)
    by_cases h41 : K₁ D'.x₄
    · have w2 : Can G (onSet K' ⊞ D'.P₁ ⊞ single D'.x₄ 2) (single r 1) :=
        (LeafFiveProof.full_win_with_extra D'.f₁ h41.symm).more fun v => by
          by_cases e : v = D'.x₄ <;> simp [addBoard, single, e] <;> omega
      exact D'.deliver_of_can w1_x3 w2 fun v => by
        have hc := D'.cover v; have hs := hcov_split v; unfold FFHHH.O at hs; simp only [addBoard]; omega
    by_cases h42 : K₂ D'.x₄
    · have w2 : Can G (onSet K' ⊞ D'.P₂ ⊞ single D'.x₄ 2) (single r 1) :=
        (LeafFiveProof.full_win_with_extra D'.f₂ h42.symm).more fun v => by
          by_cases e : v = D'.x₄ <;> simp [addBoard, single, e] <;> omega
      exact D'.deliver_of_can w1_x3 w2 fun v => by
        have hc := D'.cover v; have hs := hcov_split v; unfold FFHHH.O at hs; simp only [addBoard]; omega
    have reach_h3 : ∀ {x : V}, K' x → ∃ z, Join G K' x z ∧ G.adj z D'.h₃ := fun {x} hx => by
      obtain ⟨z, jz, zh3⟩ := (D'.K_conn x D'.h₃ hx.1 jh3').hit_first hx.2
      exact ⟨z, jz.mono fun _ h => h, zh3⟩
    by_cases h31 : K₁ D'.x₃
    · obtain ⟨z₄, jz₄, z₄h3⟩ := reach_h3 x4'
      have disj41 : ∀ v, Join G K' D'.x₄ v → ¬ K₁ v := fun v j4 j1 => h41 (j1.trans j4.symm)
      have c4_w3 : Can G (onSet (Join G K' D'.x₄) ⊞ single D'.x₄ 2 ⊞ single D'.h₃ 1) (single D'.w₃ 1) :=
        (((go (Join.in_comp jz₄ (.refl x4')) z₄h3 (fun h => h.last.2 rfl)).more fun v => by
            by_cases e : v = D'.x₄ <;> simp [addBoard, single, e] <;> omega).add
          (Can.refl (G := G) (single D'.h₃ 1))).less (fun v => by
            by_cases e : v = D'.h₃ <;> simp [addBoard, single, e]) |>.trans (Can.move D'.h₃w₃)
      have w1 := LeafFiveProof.can_join_door D'.door₃.1 s3 c4_w3
      have w2 : Can G (onSet K₁ ⊞ D'.P₁ ⊞ single D'.x₃ 2) (single r 1) :=
        (LeafFiveProof.full_win_with_extra D'.f₁ (Join.in_comp h31.symm h31)).more fun v => by
          by_cases e : v = D'.x₃ <;> simp [addBoard, single, K₁, e] <;> omega
      exact D'.deliver_of_can w1 w2 fun v => by
        have hc := D'.cover v; have hs := hcov_split v; unfold FFHHH.O at hs
        have hon : onSet (Join G K' D'.x₄) v + onSet K₁ v ≤ onSet K' v := by
          by_cases a : Join G K' D'.x₄ v
          · simp [onSet, a, disj41 v a, a.last]
          · by_cases b : K₁ v
            · simp [onSet, a, b, b.last]
            · simp [onSet, a, b]
        simp only [addBoard]; omega
    by_cases h32 : K₂ D'.x₃
    · obtain ⟨z₄, jz₄, z₄h3⟩ := reach_h3 x4'
      have disj42 : ∀ v, Join G K' D'.x₄ v → ¬ K₂ v := fun v j4 j2 => h42 (j2.trans j4.symm)
      have c4_w3 : Can G (onSet (Join G K' D'.x₄) ⊞ single D'.x₄ 2 ⊞ single D'.h₃ 1) (single D'.w₃ 1) :=
        (((go (Join.in_comp jz₄ (.refl x4')) z₄h3 (fun h => h.last.2 rfl)).more fun v => by
            by_cases e : v = D'.x₄ <;> simp [addBoard, single, e] <;> omega).add
          (Can.refl (G := G) (single D'.h₃ 1))).less (fun v => by
            by_cases e : v = D'.h₃ <;> simp [addBoard, single, e]) |>.trans (Can.move D'.h₃w₃)
      have w1 := LeafFiveProof.can_join_door D'.door₃.1 s3 c4_w3
      have w2 : Can G (onSet K₂ ⊞ D'.P₂ ⊞ single D'.x₃ 2) (single r 1) :=
        (LeafFiveProof.full_win_with_extra D'.f₂ (Join.in_comp h32.symm h32)).more fun v => by
          by_cases e : v = D'.x₃ <;> simp [addBoard, single, K₂, e] <;> omega
      exact D'.deliver_of_can w1 w2 fun v => by
        have hc := D'.cover v; have hs := hcov_split v; unfold FFHHH.O at hs
        have hon : onSet (Join G K' D'.x₄) v + onSet K₂ v ≤ onSet K' v := by
          by_cases a : Join G K' D'.x₄ v
          · simp [onSet, a, disj42 v a, a.last]
          · by_cases b : K₂ v
            · simp [onSet, a, b, b.last]
            · simp [onSet, a, b]
        simp only [addBoard]; omega
    -- `x₃, x₄ ∉ K₁ ∪ K₂`: `K₁ (P₁) → h₃ (1)` + `x₃ → h₃ (1)` + `K₄' (P₄) → h₃ (1)` + `E h₃ = 1` = `4` on `h₃`!
    let K₄' : V → Prop := Join G K' D'.x₄
    have disj41 : ∀ v, K₄' v → ¬ K₁ v := fun v j4 j1 => h41 (j1.trans j4.symm)
    have disj42 : ∀ v, K₄' v → ¬ K₂ v := fun v j4 j2 => h42 (j2.trans j4.symm)
    obtain ⟨z₁, jz₁, z₁h3⟩ := reach_h3 h1'
    obtain ⟨z₂, jz₂, z₂h3⟩ := reach_h3 h2'
    obtain ⟨z₄, jz₄, z₄h3⟩ := reach_h3 x4'
    obtain ⟨x₁, px₁, x₁h₁⟩ := LeafFiveProof.full_some_pair D'.f₁
    have x1K1 : K₁ x₁ := (Join.refl h1').tail (G.symm x₁h₁) (sP1' x₁ (by omega))
    have c1 : Can G (onSet K₁ ⊞ D'.P₁) (single D'.h₃ 1) :=
      LeafFiveProof.FFFH.comp_send_rim D'.P₁ px₁ (Join.in_comp (x1K1.symm.trans jz₁) x1K1) z₁h3 (fun h => h.last.2 rfl)
    have c4 : Can G (onSet K₄' ⊞ single D'.x₄ 2) (single D'.h₃ 1) :=
      (go (Join.in_comp jz₄ (.refl x4')) z₄h3 (fun h => h.last.2 rfl)).more fun v => by
        by_cases e : v = D'.x₄ <;> simp [addBoard, single, K₄', e] <;> omega
    have h3_4 : Can G (onSet K₁ ⊞ D'.P₁ ⊞ (onSet K₄' ⊞ single D'.x₄ 2) ⊞ single D'.x₃ 2 ⊞ single D'.h₃ 1)
        (single D'.h₃ 2 ⊞ single D'.h₃ 2) :=
      ((((c1.add c4).add (Can.move D'.x₃h₃)).add (Can.refl (G := G) (single D'.h₃ 1))).more fun v => by
        simp only [addBoard]; omega).less fun v => by by_cases e : v = D'.h₃ <;> simp [addBoard, single, e]
    have w1_h3 : Can G (onSet K5' ⊞ single D'.x₅ 2 ⊞ single D'.h₃ 2) (single r 1) :=
      LeafFiveProof.can_join_door D'.door₃.1 s3 (Can.move D'.h₃w₃)
    have w2_h3 : Can G (onSet K₂ ⊞ D'.P₂ ⊞ single D'.h₃ 2) (single r 1) :=
      (((Can.move (G.symm z₂h3)).left (onSet K₂ ⊞ D'.P₂)).more fun v => by simp only [addBoard]; omega).trans
        ((LeafFiveProof.full_win_with_extra D'.f₂ (Join.in_comp jz₂.symm jz₂)).more fun v => by simp only [addBoard, K₂]; omega)
    have wall : Can G ((onSet K₁ ⊞ D'.P₁ ⊞ (onSet K₄' ⊞ single D'.x₄ 2) ⊞ single D'.x₃ 2 ⊞ single D'.h₃ 1) ⊞
        (onSet K5' ⊞ single D'.x₅ 2) ⊞ (onSet K₂ ⊞ D'.P₂)) (single r 2) :=
      ((h3_4.left ((onSet K5' ⊞ single D'.x₅ 2) ⊞ (onSet K₂ ⊞ D'.P₂))).more fun v => by simp only [addBoard]; omega).trans
        (((w1_h3.add w2_h3).more fun v => by simp only [addBoard]; omega).less fun v => by
          by_cases e : v = r <;> simp [addBoard, single, e])
    refine Can.deliver.1 (wall.more fun v => ?_)
    have hc := D'.cover v; have hs := hcov_split v; unfold FFHHH.O at hs
    have hon : onSet K₁ v + onSet K₄' v + onSet K₂ v ≤ onSet K' v := by
      by_cases a : K₁ v
      · have n4 : ¬ K₄' v := fun k => disj41 v k a
        simp [onSet, a, n4, disj12 v a, a.last]
      · by_cases b : K₄' v
        · simp [onSet, a, b, disj42 v b, b.last]
        · by_cases c : K₂ v
          · simp [onSet, a, b, c, c.last]
          · simp [onSet, a, b, c]
    simp only [addBoard]; omega
  rcases D.only_zero z cz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact D.deliver_of_can D.K_joined_win send5 fun v => by
      have hc := D.cover v; have h5 := hcov5 v; unfold FFHHH.O at h5; simp only [addBoard]; omega
  · exact win_touch_w1 D jh₃ K₅ hcov5 send5
  · have hKeq : ∀ v, D.swap12.K v ↔ D.K v := fun v => ⟨fun j => D.j12.trans j, fun j => D.j12.symm.trans j⟩
    exact win_touch_w1 D.swap12 ((hKeq D.h₃).2 jh₃) K₅
      (fun v => by have := hcov5 v; by_cases kv : D.K v <;> simp [onSet, O, hKeq v, kv] at this ⊢ <;> omega) send5
  · exact win_touch_w3 D jh₃ jh₄ K₅ hcov5 send5
  · exact win_touch_w3 D.swap34 jh₄ jh₃ K₅ hcov5 send5
  · exact absurd rfl zw5

/-! ## Case 7A-3: All 5 hubs in `K` (`GoodCut7A` + `L2` + `L4`) -/

/-- A `GoodCut7A` is a subset `R ⊆ K` holding `x₃, x₄, x₅` with a single `K`-exit `c ∈ K \ R`,
    missing `r, w₁, w₂`. -/
structure GoodCut7A (R : V → Prop) (c : V) : Prop where
  sub : ∀ v, R v → D.K v
  x3 : R D.x₃
  x4 : R D.x₄
  x5 : R D.x₅
  cK : D.K c
  nc : ¬ R c
  exitK : ∀ u v, R u → G.adj u v → D.K v → ¬ R v → v = c
  noR : ∀ u, R u → ¬ G.adj u r
  no1 : ∀ u, R u → ¬ G.adj u D.w₁
  no2 : ∀ u, R u → ¬ G.adj u D.w₂

theorem goodCut7A_or_win (jh₃ : D.K D.h₃) (jh₄ : D.K D.h₄) (jh₅ : D.K D.h₅) :
    Delivers G C r 2 ∨ ∃ R c, D.GoodCut7A R c := by
  classical
  let Pass : V → Prop := D.K
  let Sink : V → Prop := fun v => v = r ∨ v = D.w₁ ∨ v = D.w₂
  let cs : V → Nat := fun v => if v = r then 2 else 1
  let sup : V → Nat := single D.x₃ 1 ⊞ single D.x₄ 1 ⊞ single D.x₅ 1
  have x3K : D.K D.x₃ := jh₃.tail (G.symm D.x₃h₃) D.O_x₃
  have x4K : D.K D.x₄ := jh₄.tail (G.symm D.x₄h₄) D.O_x₄
  have x5K : D.K D.x₅ := jh₅.tail (G.symm D.x₅h₅) D.O_x₅
  have nSink_K : ∀ v, D.K v → ¬ Sink v := fun v kv hs => by
    have ov := kv.last
    rcases hs with rfl | rfl | rfl
    · simp [O, D.root] at ov
    · have := D.f₁.door.2; unfold O at ov; omega
    · have := D.f₂.door.2; unfold O at ov; omega
  have sup0 : ∀ v, Sink v → sup v = 0 := fun v hs => by
    have n3 : v ≠ D.x₃ := fun e => nSink_K D.x₃ x3K (e ▸ hs)
    have n4 : v ≠ D.x₄ := fun e => nSink_K D.x₄ x4K (e ▸ hs)
    have n5 : v ≠ D.x₅ := fun e => nSink_K D.x₅ x5K (e ▸ hs)
    simp [sup, addBoard, single, n3, n4, n5]
  rcases menger_cap (G := G) sup cs Pass Sink 2 sup0 with ⟨m, madj, mstop, mhit, mcap, mbal⟩ | ⟨R, hR0, hcut⟩
  · left
    have mhit' : total G.verts (fun v => if v = r ∨ v = D.w₁ ∨ v = D.w₂ then into G m v else 0) = 2 :=
      (total_congr fun v _ => by by_cases h : v = r ∨ v = D.w₁ ∨ v = D.w₂ <;> simp [Sink, h]).trans mhit
    refine LeafFiveProof.flow2_wins D.f₁ D.f₂ D.dw₁₂ D.dh₁₂ D.root sup Pass (fun v => ?_) m madj mstop mhit' mcap mbal
    have hc := D.cover v
    have h2 : 2 * sup v = single D.x₃ 2 v + single D.x₄ 2 v + single D.x₅ 2 v := by
      simp only [sup, addBoard, Nat.mul_add, two_mul_single]
    by_cases kv : D.K v
    · simp only [Pass, if_pos kv, h2]; have ov := kv.last; simp only [onSet, if_pos ov] at hc; omega
    · simp only [Pass, if_neg kv, h2]; omega
  · right
    let U : V → Prop := fun v => R v ∧ D.K v
    have cutU : total G.verts (fun v => if ¬ U v then sup v else 0) +
        sites G (fun w => ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w) +
        (if ∃ u, U u ∧ G.adj u r then 2 else 0) +
        (if ∃ u, U u ∧ G.adj u D.w₁ then 1 else 0) +
        (if ∃ u, U u ∧ G.adj u D.w₂ then 1 else 0) ≤ 1 := by
      have hsup : total G.verts (fun v => if ¬ U v then sup v else 0) =
          total G.verts (fun v => if ¬ R v then sup v else 0) :=
        total_congr fun v _ => by
          by_cases kv : D.K v
          · by_cases rv : R v <;> simp [U, rv, kv]
          · have n3 : v ≠ D.x₃ := fun e => kv (e ▸ x3K)
            have n4 : v ≠ D.x₄ := fun e => kv (e ▸ x4K)
            have n5 : v ≠ D.x₅ := fun e => kv (e ▸ x5K)
            simp [sup, addBoard, single, n3, n4, n5]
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
          total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then
            (@ite _ (Sink w) (Classical.propDecidable _) (cs w) (@ite _ (Pass w) (Classical.propDecidable _) 1 0)) else 0) := by
        refine total_le_total fun w _ => ?_
        have nrK : ¬ D.K r := fun k => nSink_K r k (.inl rfl)
        have nw1K : ¬ D.K D.w₁ := fun k => nSink_K D.w₁ k (.inr (.inl rfl))
        have nw2K : ¬ D.K D.w₂ := fun k => nSink_K D.w₂ k (.inr (.inr rfl))
        by_cases wr : w = r
        · subst w; have hnr : ¬ R r := fun hr => hR0 r hr (.inl rfl)
          simp only [nrK, D.w_ne_r.1.symm, D.w_ne_r.2.1.symm, false_and, and_false, if_false, ite_true]
          by_cases ex : ∃ u, U u ∧ G.adj u r
          · obtain ⟨u, hu, ur⟩ := ex
            have h1 : ∃ u, U u ∧ G.adj u r := ⟨u, hu, ur⟩
            have h2 : ¬ R r ∧ ∃ u, R u ∧ G.adj u r := ⟨hnr, u, hu.1, ur⟩
            have hs : Sink r := .inl rfl
            simp only [if_pos h1, if_pos h2, if_pos hs, cs, if_pos rfl]; omega
          · simp only [if_neg ex]; omega
        · by_cases ww1 : w = D.w₁
          · subst w; have hnw : ¬ R D.w₁ := fun hr => hR0 D.w₁ hr (.inr (.inl rfl))
            simp only [nw1K, D.w_ne_r.1, D.dw₁₂, false_and, and_false, if_false, ite_true]
            by_cases ex : ∃ u, U u ∧ G.adj u D.w₁
            · obtain ⟨u, hu, uw⟩ := ex
              have h1 : ∃ u, U u ∧ G.adj u D.w₁ := ⟨u, hu, uw⟩
              have h2 : ¬ R D.w₁ ∧ ∃ u, R u ∧ G.adj u D.w₁ := ⟨hnw, u, hu.1, uw⟩
              have hs : Sink D.w₁ := .inr (.inl rfl)
              simp only [if_pos h1, if_pos h2, if_pos hs, cs, if_neg D.w_ne_r.1]; omega
            · simp only [if_neg ex]; omega
          · by_cases ww2 : w = D.w₂
            · subst w; have hnw : ¬ R D.w₂ := fun hr => hR0 D.w₂ hr (.inr (.inr rfl))
              simp only [nw2K, D.w_ne_r.2.1, D.dw₁₂.symm, false_and, and_false, if_false, ite_true]
              by_cases ex : ∃ u, U u ∧ G.adj u D.w₂
              · obtain ⟨u, hu, uw⟩ := ex
                have h1 : ∃ u, U u ∧ G.adj u D.w₂ := ⟨u, hu, uw⟩
                have h2 : ¬ R D.w₂ ∧ ∃ u, R u ∧ G.adj u D.w₂ := ⟨hnw, u, hu.1, uw⟩
                have hs : Sink D.w₂ := .inr (.inr rfl)
                simp only [if_pos h1, if_pos h2, if_pos hs, cs, if_neg D.w_ne_r.2.1]; omega
              · simp only [if_neg ex]; omega
            · simp only [wr, ww1, ww2, if_false]
              by_cases hw : ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w
              · obtain ⟨nuw, kw, u, hu, uw⟩ := hw
                have h1 : ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w := ⟨nuw, kw, u, hu, uw⟩
                have nrw : ¬ R w := fun hr => nuw ⟨hr, kw⟩
                have h2 : ¬ R w ∧ ∃ u, R u ∧ G.adj u w := ⟨nrw, u, hu.1, uw⟩
                have ns : ¬ Sink w := fun hs => hs.elim wr (fun hs => hs.elim ww1 ww2)
                have hp : Pass w := kw
                simp only [if_pos h1, if_pos h2, if_neg ns, if_pos hp]; omega
              · simp only [if_neg hw]; omega
      omega
    -- `U` must contain at least one of `{x₃, x₄, x₅}` (since total `sup = 3` and `sup_out ≤ 1`).
    have u_some : ∃ x, U x := by
      apply Classical.byContradiction; intro no
      have h3 : total G.verts sup ≤ total G.verts (fun v => if ¬ U v then sup v else 0) :=
        total_le_total fun v _ => by rw [if_pos (fun h => no ⟨v, h⟩)]; exact Nat.le_refl _
      have ms : total G.verts sup = 3 := by
        show mass G (single D.x₃ 1 ⊞ single D.x₄ 1 ⊞ single D.x₅ 1) = 3
        simp only [mass_add, mass_single]
      omega
    have not_both : ¬ (U D.h₁ ∧ U D.h₂) := fun ⟨a, b⟩ => by
      have t1 : ∃ u, U u ∧ G.adj u D.w₁ := ⟨D.h₁, a, D.f₁.hw⟩
      have t2 : ∃ u, U u ∧ G.adj u D.w₂ := ⟨D.h₂, b, D.f₂.hw⟩
      rw [if_pos t1, if_pos t2] at cutU; omega
    obtain ⟨y, hyK, nyU⟩ : ∃ y, D.K y ∧ ¬ U y := by
      by_cases h1 : U D.h₁
      · exact ⟨D.h₂, D.K_h₂, fun h2 => not_both ⟨h1, h2⟩⟩
      · exact ⟨D.h₁, D.K_h₁, h1⟩
    obtain ⟨x₀, hx₀⟩ := u_some
    obtain ⟨u₀, c, _, u0U, cK, ncU, u0c⟩ := (D.K_conn x₀ y hx₀.2 hyK).cross hx₀ nyU
    have c_bd : ¬ U c ∧ D.K c ∧ ∃ u, U u ∧ G.adj u c := ⟨ncU, cK, u₀, u0U, u0c⟩
    have bd1 : 1 ≤ sites G (fun w => ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w) := by
      have := sites_drop (G := G) (p := fun w => ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w) c_bd; omega
    have sup0_out : ∀ v, ¬ U v → sup v = 0 := fun v nv => by
      have := le_total_of_mem (f := fun v => if ¬ U v then sup v else 0) (G.complete v)
      rw [if_pos nv] at this; omega
    refine ⟨U, c, fun _ h => h.2, ?_, ?_, ?_, cK, ncU, ?_, ?_, ?_, ?_⟩
    · apply Classical.byContradiction; intro n; have := sup0_out D.x₃ n; simp [sup, addBoard, single] at this
    · apply Classical.byContradiction; intro n; have := sup0_out D.x₄ n; simp [sup, addBoard, single] at this
    · apply Classical.byContradiction; intro n; have := sup0_out D.x₅ n; simp [sup, addBoard, single] at this
    · intro u v hu uv kv nv
      apply Classical.byContradiction; intro vc
      have h1 := sites_drop (G := G) (p := fun w => ¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w) c_bd
      have h2 := sites_drop (G := G)
        (p := fun w => (¬ U w ∧ D.K w ∧ ∃ u, U u ∧ G.adj u w) ∧ w ≠ c) (a := v) ⟨⟨nv, kv, u, hu, uv⟩, vc⟩
      omega
    · intro u hu ur; have h : ∃ u, U u ∧ G.adj u r := ⟨u, hu, ur⟩; rw [if_pos h] at cutU; omega
    · intro u hu uw; have h : ∃ u, U u ∧ G.adj u D.w₁ := ⟨u, hu, uw⟩; rw [if_pos h] at cutU; omega
    · intro u hu uw; have h : ∃ u, U u ∧ G.adj u D.w₂ := ⟨u, hu, uw⟩; rw [if_pos h] at cutU; omega

theorem exists_max_goodCut7A (ex : ∃ R c, D.GoodCut7A R c) :
    ∃ R c, D.GoodCut7A R c ∧ ∀ R' c', D.GoodCut7A R' c' → sites G R' ≤ sites G R := by
  classical
  have aux : ∀ k, ∀ R c, D.GoodCut7A R c → G.order - sites G R ≤ k →
      ∃ R' c', D.GoodCut7A R' c' ∧ ∀ R'' c'', D.GoodCut7A R'' c'' → sites G R'' ≤ sites G R' := by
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
      by_cases best : ∀ R' c', D.GoodCut7A R' c' → sites G R' ≤ sites G R
      · exact ⟨R, c, g, best⟩
      · have ex' : ∃ R' c', D.GoodCut7A R' c' ∧ sites G R < sites G R' := by
          apply Classical.byContradiction; intro no
          exact best fun R' c' g' => Nat.le_of_not_lt fun lt => no ⟨R', c', g', lt⟩
        obtain ⟨R', c', g', lt⟩ := ex'
        exact ih R' c' g' (by omega)
  obtain ⟨R, c, g⟩ := ex
  exact aux (G.order - sites G R) R c g (Nat.le_refl _)

theorem max_cut7A_delivers {R : V → Prop} {c : V} (g : D.GoodCut7A R c)
    (hmax : ∀ R' c', D.GoodCut7A R' c' → sites G R' ≤ sites G R) :
    Delivers G (single c 4 ⊞ onSet (fun v => D.K v ∧ ¬ R v ∧ v ≠ c) ⊞ D.P₁ ⊞ D.P₂) r 2 := by
  classical
  let K_out : V → Prop := fun v => D.K v ∧ ¬ R v
  let Pass : V → Prop := fun v => K_out v ∧ v ≠ c
  let Sink : V → Prop := fun v => v = r ∨ v = D.w₁ ∨ v = D.w₂
  let cs : V → Nat := fun v => if v = r then 2 else 1
  let sup : V → Nat := single c 2
  have nc_sink : ¬ Sink c := fun hs => by
    have oc := g.cK.last
    rcases hs with rfl | rfl | rfl
    · simp [O, D.root] at oc
    · have := D.f₁.door.2; unfold O at oc; omega
    · have := D.f₂.door.2; unfold O at oc; omega
  have sup0 : ∀ v, Sink v → sup v = 0 := fun v hs => by
    have vc : v ≠ c := fun e => nc_sink (e ▸ hs)
    simp [sup, single, vc]
  rcases menger_cap (G := G) sup cs Pass Sink 2 sup0 with ⟨m, madj, mstop, mhit, mcap, mbal⟩ | ⟨M, hM0, hcut⟩
  · have mhit' : total G.verts (fun v => if v = r ∨ v = D.w₁ ∨ v = D.w₂ then into G m v else 0) = 2 :=
      (total_congr fun v _ => by by_cases h : v = r ∨ v = D.w₁ ∨ v = D.w₂ <;> simp [Sink, h]).trans mhit
    refine LeafFiveProof.flow2_wins D.f₁ D.f₂ D.dw₁₂ D.dh₁₂ D.root sup Pass (fun v => ?_) m madj mstop mhit' mcap mbal
    by_cases vc : v = c
    · subst vc; simp [addBoard, onSet, sup, single, Pass, K_out]
    · by_cases hp : Pass v
      · simp only [addBoard, onSet, sup, single, if_neg vc, if_pos hp]
        have hp' : D.K v ∧ ¬ R v ∧ v ≠ c := ⟨hp.1.1, hp.1.2, hp.2⟩
        rw [if_pos hp']; omega
      · simp only [addBoard, onSet, sup, single, if_neg vc, if_neg hp]; omega
  · exfalso
    have cM : M c := by
      apply Classical.byContradiction; intro nc
      have h1 := le_total_of_mem (f := fun v => if ¬ M v then sup v else 0) (G.complete c)
      have h2 : (if ¬ M c then sup c else 0) = 2 := by simp [nc, sup, single]
      omega
    let M' : V → Prop := fun v => M v ∧ K_out v
    have cM' : M' c := ⟨cM, g.cK, g.nc⟩
    let R' : V → Prop := fun v => R v ∨ M' v
    have cutM' : sites G (fun w => ¬ M' w ∧ K_out w ∧ ∃ u, M' u ∧ G.adj u w) +
        (if ∃ u, M' u ∧ G.adj u r then 2 else 0) +
        (if ∃ u, M' u ∧ G.adj u D.w₁ then 1 else 0) +
        (if ∃ u, M' u ∧ G.adj u D.w₂ then 1 else 0) ≤ 1 := by
      have eq_lhs : sites G (fun w => ¬ M' w ∧ K_out w ∧ ∃ u, M' u ∧ G.adj u w) +
          (if ∃ u, M' u ∧ G.adj u r then 2 else 0) +
          (if ∃ u, M' u ∧ G.adj u D.w₁ then 1 else 0) +
          (if ∃ u, M' u ∧ G.adj u D.w₂ then 1 else 0) =
          total G.verts (fun w =>
            (if ¬ M' w ∧ K_out w ∧ ∃ u, M' u ∧ G.adj u w then 1 else 0) +
            (if w = r then (if ∃ u, M' u ∧ G.adj u r then 2 else 0) else 0) +
            (if w = D.w₁ then (if ∃ u, M' u ∧ G.adj u D.w₁ then 1 else 0) else 0) +
            (if w = D.w₂ then (if ∃ u, M' u ∧ G.adj u D.w₂ then 1 else 0) else 0)) := by
        rw [total_add, total_add, total_add,
          total_ite_eq G.nodup (G.complete r), total_ite_eq G.nodup (G.complete D.w₁),
          total_ite_eq G.nodup (G.complete D.w₂)]
        unfold sites; congr 3
        exact total_congr fun w _ => by by_cases h : ¬ M' w ∧ K_out w ∧ ∃ u, M' u ∧ G.adj u w <;> simp [h]
      have le_cut : total G.verts (fun w =>
            (if ¬ M' w ∧ K_out w ∧ ∃ u, M' u ∧ G.adj u w then 1 else 0) +
            (if w = r then (if ∃ u, M' u ∧ G.adj u r then 2 else 0) else 0) +
            (if w = D.w₁ then (if ∃ u, M' u ∧ G.adj u D.w₁ then 1 else 0) else 0) +
            (if w = D.w₂ then (if ∃ u, M' u ∧ G.adj u D.w₂ then 1 else 0) else 0)) ≤
          total G.verts (fun w => if ¬ M w ∧ ∃ u, M u ∧ G.adj u w then
            (@ite _ (Sink w) (Classical.propDecidable _) (cs w) (@ite _ (Pass w) (Classical.propDecidable _) 1 0)) else 0) := by
        refine total_le_total fun w _ => ?_
        have nrK : ¬ K_out r := fun k => by have := k.1.last; simp [O, D.root] at this
        have nw1K : ¬ K_out D.w₁ := fun k => by have := k.1.last; have := D.f₁.door.2; unfold O at this; omega
        have nw2K : ¬ K_out D.w₂ := fun k => by have := k.1.last; have := D.f₂.door.2; unfold O at this; omega
        by_cases wr : w = r
        · subst w; have hnr : ¬ M r := fun hr => hM0 r hr (.inl rfl)
          simp only [nrK, D.w_ne_r.1.symm, D.w_ne_r.2.1.symm, false_and, and_false, if_false, ite_true]
          by_cases ex : ∃ u, M' u ∧ G.adj u r
          · obtain ⟨u, hu, ur⟩ := ex
            have h1 : ∃ u, M' u ∧ G.adj u r := ⟨u, hu, ur⟩
            have h2 : ¬ M r ∧ ∃ u, M u ∧ G.adj u r := ⟨hnr, u, hu.1, ur⟩
            have hs : Sink r := .inl rfl
            simp only [if_pos h1, if_pos h2, if_pos hs, cs, if_pos rfl]; omega
          · simp only [if_neg ex]; omega
        · by_cases ww1 : w = D.w₁
          · subst w; have hnw : ¬ M D.w₁ := fun hr => hM0 D.w₁ hr (.inr (.inl rfl))
            simp only [nw1K, D.w_ne_r.1, D.dw₁₂, false_and, and_false, if_false, ite_true]
            by_cases ex : ∃ u, M' u ∧ G.adj u D.w₁
            · obtain ⟨u, hu, uw⟩ := ex
              have h1 : ∃ u, M' u ∧ G.adj u D.w₁ := ⟨u, hu, uw⟩
              have h2 : ¬ M D.w₁ ∧ ∃ u, M u ∧ G.adj u D.w₁ := ⟨hnw, u, hu.1, uw⟩
              have hs : Sink D.w₁ := .inr (.inl rfl)
              simp only [if_pos h1, if_pos h2, if_pos hs, cs, if_neg D.w_ne_r.1]; omega
            · simp only [if_neg ex]; omega
          · by_cases ww2 : w = D.w₂
            · subst w; have hnw : ¬ M D.w₂ := fun hr => hM0 D.w₂ hr (.inr (.inr rfl))
              simp only [nw2K, D.w_ne_r.2.1, D.dw₁₂.symm, false_and, and_false, if_false, ite_true]
              by_cases ex : ∃ u, M' u ∧ G.adj u D.w₂
              · obtain ⟨u, hu, uw⟩ := ex
                have h1 : ∃ u, M' u ∧ G.adj u D.w₂ := ⟨u, hu, uw⟩
                have h2 : ¬ M D.w₂ ∧ ∃ u, M u ∧ G.adj u D.w₂ := ⟨hnw, u, hu.1, uw⟩
                have hs : Sink D.w₂ := .inr (.inr rfl)
                simp only [if_pos h1, if_pos h2, if_pos hs, cs, if_neg D.w_ne_r.2.1]; omega
              · simp only [if_neg ex]; omega
            · simp only [wr, ww1, ww2, if_false]
              by_cases hw : ¬ M' w ∧ K_out w ∧ ∃ u, M' u ∧ G.adj u w
              · obtain ⟨nm'w, kw, u, hu, uw⟩ := hw
                have h1 : ¬ M' w ∧ K_out w ∧ ∃ u, M' u ∧ G.adj u w := ⟨nm'w, kw, u, hu, uw⟩
                have nmw : ¬ M w := fun hr => nm'w ⟨hr, kw⟩
                have h2 : ¬ M w ∧ ∃ u, M u ∧ G.adj u w := ⟨nmw, u, hu.1, uw⟩
                have wne : w ≠ c := fun e => nmw (e ▸ cM)
                have ns : ¬ Sink w := fun hs => hs.elim wr (fun hs => hs.elim ww1 ww2)
                have hp : Pass w := ⟨kw, wne⟩
                simp only [if_pos h1, if_pos h2, if_neg ns, if_pos hp]; omega
              · simp only [if_neg hw]; omega
      omega
    have h1_nR : ¬ R D.h₁ := fun h => g.no1 D.h₁ h D.f₁.hw
    have h2_nR : ¬ R D.h₂ := fun h => g.no2 D.h₂ h D.f₂.hw
    have not_both : ¬ (M' D.h₁ ∧ M' D.h₂) := fun ⟨a, b⟩ => by
      have t1 : ∃ u, M' u ∧ G.adj u D.w₁ := ⟨D.h₁, a, D.f₁.hw⟩
      have t2 : ∃ u, M' u ∧ G.adj u D.w₂ := ⟨D.h₂, b, D.f₂.hw⟩
      rw [if_pos t1, if_pos t2] at cutM'; omega
    obtain ⟨y, hyK, nyR'⟩ : ∃ y, D.K y ∧ ¬ R' y := by
      by_cases h1 : M' D.h₁
      · exact ⟨D.h₂, D.K_h₂, fun h => h.elim h2_nR (fun h2 => not_both ⟨h1, h2⟩)⟩
      · exact ⟨D.h₁, D.K_h₁, fun h => h.elim h1_nR h1⟩
    obtain ⟨u₀, c', _, u0R', c'K, nc'R', u0c'⟩ := (D.K_conn c y g.cK hyK).cross (.inr cM') nyR'
    have from_M' : ∀ u v, R' u → G.adj u v → D.K v → ¬ R' v → M' u ∧ ¬ M' v ∧ K_out v := fun u v hu uv kv nv => by
      have nv1 : ¬ R v := fun h => nv (.inl h)
      have nvm : ¬ M' v := fun h => nv (.inr h)
      rcases hu with hu1 | hum
      · exact absurd ((g.exitK u v hu1 uv kv nv1) ▸ cM') nvm
      · exact ⟨hum, nvm, kv, nv1⟩
    obtain ⟨u0M', nc'M', c'out⟩ := from_M' u₀ c' u0R' u0c' c'K nc'R'
    have c'_bd : ¬ M' c' ∧ K_out c' ∧ ∃ u, M' u ∧ G.adj u c' := ⟨nc'M', c'out, u₀, u0M', u0c'⟩
    have bd1 : 1 ≤ sites G (fun w => ¬ M' w ∧ K_out w ∧ ∃ u, M' u ∧ G.adj u w) := by
      have := sites_drop (G := G) (p := fun w => ¬ M' w ∧ K_out w ∧ ∃ u, M' u ∧ G.adj u w) c'_bd; omega
    have g' : D.GoodCut7A R' c' := by
      refine ⟨fun v hv => hv.elim (g.sub v) (fun h => h.2.1), .inl g.x3, .inl g.x4, .inl g.x5, c'K, nc'R',
        ?_, ?_, ?_, ?_⟩
      · intro u v hu uv kv nv
        obtain ⟨um, nvm, vout⟩ := from_M' u v hu uv kv nv
        apply Classical.byContradiction; intro vc
        have h1 := sites_drop (G := G) (p := fun w => ¬ M' w ∧ K_out w ∧ ∃ u, M' u ∧ G.adj u w) c'_bd
        have h2 := sites_drop (G := G)
          (p := fun w => (¬ M' w ∧ K_out w ∧ ∃ u, M' u ∧ G.adj u w) ∧ w ≠ c') (a := v) ⟨⟨nvm, vout, u, um, uv⟩, vc⟩
        omega
      · intro u hu ur
        rcases hu with hu1 | hum
        · exact g.noR u hu1 ur
        · have h : ∃ u, M' u ∧ G.adj u r := ⟨u, hum, ur⟩; rw [if_pos h] at cutM'; omega
      · intro u hu uw
        rcases hu with hu1 | hum
        · exact g.no1 u hu1 uw
        · have h : ∃ u, M' u ∧ G.adj u D.w₁ := ⟨u, hum, uw⟩; rw [if_pos h] at cutM'; omega
      · intro u hu uw
        rcases hu with hu1 | hum
        · exact g.no2 u hu1 uw
        · have h : ∃ u, M' u ∧ G.adj u D.w₂ := ⟨u, hum, uw⟩; rw [if_pos h] at cutM'; omega
    have strict : sites G R < sites G R' := by
      have d := sites_drop (G := G) (p := R') (a := c) (.inr cM')
      have le : sites G R ≤ sites G (fun v => R' v ∧ v ≠ c) :=
        sites_mono fun v hv => ⟨.inl hv, fun e => g.nc (e ▸ hv)⟩
      omega
    have := hmax R' c' g'; omega

/-- **Case 7A-3 (all 5 hubs in `K`):** `GoodCut7A` + maximality + `L2` + `L4` + `two_full_win_rest`! -/
theorem case_all_in_K (jh₃ : D.K D.h₃) (jh₄ : D.K D.h₄) (jh₅ : D.K D.h₅) : Delivers G C r 2 := by
  classical
  rcases D.goodCut7A_or_win jh₃ jh₄ jh₅ with win | ex
  · exact win
  obtain ⟨R, c, g, hmax⟩ := D.exists_max_goodCut7A ex
  let K_out : V → Prop := fun v => D.K v ∧ ¬ R v
  let K_rest : V → Prop := fun v => D.K v ∧ ¬ R v ∧ v ≠ c
  let S_out : V → Prop := fun v => v ≠ r ∧ ¬ R v ∧ v ≠ c ∧ ¬ D.AllD v
  let A_in : Board V := onSet R ⊞ single D.x₃ 2 ⊞ single D.x₄ 2 ⊞ single D.x₅ 2 ⊞ single c 1
  have h1_nR : ¬ R D.h₁ := fun h => g.no1 D.h₁ h D.f₁.hw
  have h2_nR : ¬ R D.h₂ := fun h => g.no2 D.h₂ h D.f₂.hw
  have hKout_conn : ∀ a b, K_out a → K_out b → Join G K_out a b := fun a b ha hb =>
    comp_compl_of_shell_one D.K_conn g.exitK ha.1 ha.2 hb.1 hb.2
  have cr : c ≠ r := fun e => by have := g.cK.last; rw [e] at this; simp [O, D.root] at this
  have dc : ¬ D.AllD c := fun h => by have := g.cK.last; have := D.allD_zero h; unfold O at this; omega
  have nrR : ¬ R r := fun h => by have := (g.sub r h).last; simp [O, D.root] at this
  have disjR : ∀ v, R v → ¬ D.AllD v := fun v rv hd => by
    have := (g.sub v rv).last; have := D.allD_zero hd; unfold O at this; omega
  have hcov_A_Krest : ∀ v, A_in v + onSet K_rest v + D.P₁ v + D.P₂ v ≤ C v := fun v => by
    have hc := D.cover v
    have hon : onSet R v + single c 1 v + onSet K_rest v ≤ onSet D.O v := by
      by_cases rv : R v
      · have nc : v ≠ c := fun e => g.nc (e ▸ rv)
        have nk : ¬ K_rest v := fun k => k.2.1 rv
        simp [onSet, O, single, rv, nc, nk, (g.sub v rv).last]
      · by_cases vc : v = c
        · subst v; have nk : ¬ K_rest c := fun k => k.2.2 rfl
          simp [onSet, O, single, rv, nk, g.cK.last]
        · by_cases kr : K_rest v
          · simp [onSet, O, single, rv, vc, kr, kr.1.last]
          · simp [onSet, single, rv, vc, kr]
    unfold FFHHH.O at hon; simp only [A_in, addBoard]; omega
  -- Helper: win #2 on `K_rest ⊞ P₁ ⊞ P₂` (works ALSO when `c = h₁` or `c = h₂`.).
  have rest_wins_one : Can G (onSet K_rest ⊞ D.P₁ ⊞ D.P₂) (single r 1) := by
    by_cases ch1 : c = D.h₁
    · -- `P₁` sends `2` to `h₁ = c`, then `1` into `K_rest` (`h₂ ∈ K_rest`) → `full_win_with_extra f₂`!
      have j12_out : Join G K_out D.h₁ D.h₂ := hKout_conn D.h₁ D.h₂ ⟨D.K_h₁, h1_nR⟩ ⟨D.K_h₂, h2_nR⟩
      obtain ⟨z₂, h1z₂, jz₂⟩ := j12_out.leave_last D.dh₁₂
      have jz₂' : Join G K_rest z₂ D.h₂ := jz₂.mono fun v hv => ⟨hv.1.1, hv.1.2, ch1.symm ▸ hv.2⟩
      exact (((Can.deliver.2 D.f₁.two).trans (Can.move h1z₂)).left (onSet K_rest ⊞ D.P₂)).trans
        ((LeafFiveProof.full_win_with_extra D.f₂ jz₂').more fun v => by simp only [addBoard]; omega) |>.more fun v => by
          simp only [addBoard]; omega
    · by_cases ch2 : c = D.h₂
      · have j21_out : Join G K_out D.h₂ D.h₁ := hKout_conn D.h₂ D.h₁ ⟨D.K_h₂, h2_nR⟩ ⟨D.K_h₁, h1_nR⟩
        obtain ⟨z₁, h2z₁, jz₁⟩ := j21_out.leave_last D.dh₁₂.symm
        have jz₁' : Join G K_rest z₁ D.h₁ := jz₁.mono fun v hv => ⟨hv.1.1, hv.1.2, ch2.symm ▸ hv.2⟩
        exact (((Can.deliver.2 D.f₂.two).trans (Can.move h2z₁)).left (onSet K_rest ⊞ D.P₁)).trans
          ((LeafFiveProof.full_win_with_extra D.f₁ jz₁').more fun v => by simp only [addBoard]; omega) |>.more fun v => by
            simp only [addBoard]; omega
      · -- `c ≠ h₁` and `c ≠ h₂`! Check if `c ∈ supp P₁` or `c ∈ supp P₂` first!
        by_cases p1c : 1 ≤ D.P₁ c
        · have p1c2 : 2 ≤ D.P₁ c := by have := D.f₁.even c; omega
          have jch2 : Join G K_out c D.h₂ := hKout_conn c D.h₂ ⟨g.cK, g.nc⟩ ⟨D.K_h₂, h2_nR⟩
          obtain ⟨z₂, cz₂, jz₂⟩ := jch2.leave_last ch2
          have jz₂' : Join G K_rest z₂ D.h₂ := jz₂.mono fun v hv => ⟨hv.1.1, hv.1.2, hv.2⟩
          exact (((Can.move cz₂).left (onSet K_rest ⊞ D.P₂)).more fun v => by
            by_cases e : v = c
            · subst v; simp [addBoard, single]; omega
            · simp [addBoard, single, e]).trans
            ((LeafFiveProof.full_win_with_extra D.f₂ jz₂').more fun v => by simp only [addBoard]; omega)
        · by_cases p2c : 1 ≤ D.P₂ c
          · have p2c2 : 2 ≤ D.P₂ c := by have := D.f₂.even c; omega
            have jch1 : Join G K_out c D.h₁ := hKout_conn c D.h₁ ⟨g.cK, g.nc⟩ ⟨D.K_h₁, h1_nR⟩
            obtain ⟨z₁, cz₁, jz₁⟩ := jch1.leave_last ch1
            have jz₁' : Join G K_rest z₁ D.h₁ := jz₁.mono fun v hv => ⟨hv.1.1, hv.1.2, hv.2⟩
            exact (((Can.move cz₁).left (onSet K_rest ⊞ D.P₁)).more fun v => by
              by_cases e : v = c
              · subst v; simp [addBoard, single]; omega
              · simp [addBoard, single, e]).trans
              ((LeafFiveProof.full_win_with_extra D.f₁ jz₁').more fun v => by simp only [addBoard]; omega)
          · -- `h₁, h₂, supp P₁, supp P₂ ⊆ K_rest` → `two_full_win_rest`!
            have sP1_r : ∀ v, 1 ≤ D.P₁ v → K_rest v := fun v hv =>
              ⟨D.sP₁_K v hv, fun rv => ch1 (g.exitK v D.h₁ rv (D.f₁.near v hv) D.K_h₁ h1_nR).symm,
               fun e => p1c (e ▸ hv)⟩
            have sP2_r : ∀ v, 1 ≤ D.P₂ v → K_rest v := fun v hv =>
              ⟨D.sP₂_K v hv, fun rv => ch2 (g.exitK v D.h₂ rv (D.f₂.near v hv) D.K_h₂ h2_nR).symm,
               fun e => p2c (e ▸ hv)⟩
            have exR : ∀ u v, K_rest u → G.adj u v → K_rest v ∨ v = c ∨ v = r ∨ D.AllD v := fun u v hu uv => by
              by_cases ov : D.O v
              · have kv : D.K v := hu.1.tail uv ov
                by_cases vc : v = c; · exact .inr (.inl vc)
                by_cases rv : R v
                · exact absurd (g.exitK v u rv (G.symm uv) hu.1 hu.2.1) hu.2.2
                · exact .inl ⟨kv, rv, vc⟩
              · have cz : C v = 0 := (D.not_O_iff_zero v).1 ov
                rcases D.only_zero v cz with rfl | rfl | rfl | rfl | rfl | rfl
                · exact .inr (.inr (.inl rfl))
                · exact .inr (.inr (.inr (.inl rfl)))
                · exact .inr (.inr (.inr (.inr (.inl rfl))))
                · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
                · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
                · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
            obtain ⟨z₁, jz₁, z₁c⟩ := (hKout_conn D.h₁ c ⟨D.K_h₁, h1_nR⟩ ⟨g.cK, g.nc⟩).hit_first (Ne.symm ch1)
            obtain ⟨z₂, cz₂, jz₂⟩ := (hKout_conn c D.h₂ ⟨g.cK, g.nc⟩ ⟨D.K_h₂, h2_nR⟩).leave_last ch2
            exact D.two_full_win_rest (fun _ h => h.1) (fun h => h.2.2 rfl) cr
              ⟨D.K_h₁, h1_nR, Ne.symm ch1⟩ ⟨D.K_h₂, h2_nR, Ne.symm ch2⟩ sP1_r sP2_r exR
              ⟨z₁, jz₁.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩, z₁c⟩
              ⟨z₂, (jz₂.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩).symm, cz₂⟩
  -- Helper: given an arbitrary target `t ∉ K_out` with `Can G A_in (single c 2 ⊞ T_ext)` and a target-delivery
  -- `ht_win : Can G (single t 1 ⊞ T_ext) (single r 1)` (with `T_ext = 0` when `t = r`, `T_ext = single w 1` when `t = w`),
  -- closes Outcomes (3) and (4) uniformly!
  -- Apply `L2` (`split_cut_vertex_reach`) to `A_in ⊞ onSet S_out`.
  have hsol : Solves G (A_in ⊞ onSet S_out) r := by
    let U : Board V := single D.x₃ 1 ⊞ single D.x₄ 1 ⊞ single D.x₅ 1
    have hbar := upN_barrier D.up U D.AllD D.allD_nr (by
      have mU : mass G U = 3 := by simp only [U, mass_add, mass_single]
      have := D.sites_allD; omega)
    refine delivers_mono (G := G) (fun v => ?_) hbar
    have h2U : 2 * U v = single D.x₃ 2 v + single D.x₄ 2 v + single D.x₅ 2 v := by
      simp only [U, addBoard, Nat.mul_add, two_mul_single]
    rw [h2U]
    by_cases rv : R v
    · have nrd : ¬ (v = r ∨ D.AllD v) := fun h => h.elim (fun e => nrR (e ▸ rv)) (disjR v rv)
      simp only [A_in, addBoard, onSet, if_neg nrd, if_pos rv]; omega
    · by_cases vc : v = c
      · subst v; have nrd : ¬ (c = r ∨ D.AllD c) := fun h => h.elim cr dc
        have hsc : single c 1 c = 1 := by simp [single]
        simp only [A_in, addBoard, onSet, if_neg nrd, hsc]; omega
      · by_cases rd : v = r ∨ D.AllD v
        · simp only [A_in, addBoard, if_pos rd]; omega
        · have so : S_out v := ⟨fun e => rd (.inl e), rv, vc, fun d => rd (.inr d)⟩
          simp only [A_in, addBoard, onSet, if_neg rd, if_pos so]; omega
  have hexR_L2 : ∀ u v, R u → G.adj u v → R v ∨ v = c ∨ D.AllD v := fun u v hu uv => by
    by_cases ov : D.O v
    · by_cases rv : R v; · exact .inl rv
      exact .inr (.inl (g.exitK u v hu uv ((g.sub u hu).tail uv ov) rv))
    · have cz : C v = 0 := (D.not_O_iff_zero v).1 ov
      rcases D.only_zero v cz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd uv (g.noR u hu)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inr (.inr (.inl rfl))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))
  have hsuppA : ∀ v, 1 ≤ A_in v → R v ∨ v = c ∨ D.AllD v := fun v hv => by
    by_cases rv : R v; · exact .inl rv
    by_cases vc : v = c; · exact .inr (.inl vc)
    exfalso
    have n3 : v ≠ D.x₃ := fun e => rv (e ▸ g.x3)
    have n4 : v ≠ D.x₄ := fun e => rv (e ▸ g.x4)
    have n5 : v ≠ D.x₅ := fun e => rv (e ▸ g.x5)
    simp [A_in, addBoard, onSet, single, rv, vc, n3, n4, n5] at hv
  -- Helper: any walk in `{c} ∪ S_out` starting at `c` stays inside `K_out`!
  have walk_in_Kout : ∀ {u}, Join G (fun v => v = c ∨ S_out v) c u → K_out u := fun {u} j => by
    induction j with
    | refl _ => exact ⟨g.cK, g.nc⟩
    | @tail a b _ ab hb ih =>
      rcases hb with rfl | sb
      · exact ⟨g.cK, g.nc⟩
      · have ob : D.O b := by
          apply Classical.byContradiction; intro no
          have cz : C b = 0 := (D.not_O_iff_zero b).1 no
          rcases D.only_zero b cz with e | e | e | e | e | e
          · exact sb.1 e
          · exact sb.2.2.2 (.inl e)
          · exact sb.2.2.2 (.inr (.inl e))
          · exact sb.2.2.2 (.inr (.inr (.inl e)))
          · exact sb.2.2.2 (.inr (.inr (.inr (.inl e))))
          · exact sb.2.2.2 (.inr (.inr (.inr (.inr e))))
        exact ⟨ih.1.tail ab ob, sb.2.1⟩
  -- Unified helper for Outcomes (3) and (4) with target `t` (`t = r` or `t = w ∈ {w₃, w₄, w₅}`)!
  have close_c2_target : ∀ {t : V} {T_ext : Board V},
      (t = r ∨ (D.AllD t ∧ t ≠ D.w₁ ∧ t ≠ D.w₂)) →
      Can G A_in (single c 2 ⊞ T_ext) →
      (Can G (single t 1 ⊞ T_ext) (single r 1)) →
      (t = r → Can G (single t 2 ⊞ T_ext) (single r 2)) →
      (∃ u, K_out u ∧ G.adj u t) → Delivers G C r 2 := by
    intro t T_ext ht_kind hAc2 ht_one ht_two ⟨u_t, hu_t, u_t_t⟩
    have nt_Kout : ¬ K_out t := fun k => by
      have ov := k.1.last
      rcases ht_kind with rfl | ⟨hd, _, _⟩
      · simp [O, D.root] at ov
      · have := D.allD_zero hd; unfold O at ov; omega
    have nh1t : ¬ G.adj D.h₁ t := by
      rcases ht_kind with rfl | ⟨hd, n1, n2⟩
      · exact D.h₁_nr
      · exact D.h₁_nw t (hd.resolve_left n1)
    have nh2t : ¬ G.adj D.h₂ t := by
      rcases ht_kind with rfl | ⟨hd, n1, n2⟩
      · exact D.h₂_nr
      · exact D.h₂_nw t (by rcases hd with e | e | e | e | e; exact absurd e n1; exact absurd e n2; exact .inr (.inl e); exact .inr (.inr (.inl e)); exact .inr (.inr (.inr e)))
    -- Case A: `G.adj c t`!
    by_cases hct : G.adj c t
    · have w1 : Can G A_in (single r 1) :=
        hAc2.trans (((Can.move hct).left T_ext).trans ht_one)
      exact D.deliver_of_can w1 rest_wins_one fun v => by have := hcov_A_Krest v; simp only [addBoard]; omega
    have ut_ne_c : u_t ≠ c := fun e => hct (e ▸ u_t_t)
    have ut_rest : K_rest u_t := ⟨hu_t.1, hu_t.2, ut_ne_c⟩
    -- Helper when `c = h₁` (and symmetrically `c = h₂` via `D.swap12`):
    have close_c_eq_h : ∀ (D' : FFHHH G r C) (R' : V → Prop) (g' : D'.GoodCut7A R' D'.h₁)
        (hAc' : Can G A_in (single D'.h₁ 2 ⊞ T_ext))
        (hcov' : ∀ v, A_in v + onSet (fun v => D'.K v ∧ ¬ R' v ∧ v ≠ D'.h₁) v + D'.P₁ v + D'.P₂ v ≤ C v)
        (hut' : D'.K u_t ∧ ¬ R' u_t ∧ u_t ≠ D'.h₁), Delivers G C r 2 := by
      intro D' R' g' hAc' hcov' hut'
      let Kout' : V → Prop := fun v => D'.K v ∧ ¬ R' v
      let Kr : V → Prop := fun v => D'.K v ∧ ¬ R' v ∧ v ≠ D'.h₁
      have h2nR' : ¬ R' D'.h₂ := fun h => g'.no2 D'.h₂ h D'.f₂.hw
      have h2Kr : Kr D'.h₂ := ⟨D'.K_h₂, h2nR', D'.dh₁₂.symm⟩
      have hKout'_conn : ∀ a b, Kout' a → Kout' b → Join G Kout' a b := fun a b ha hb =>
        comp_compl_of_shell_one D'.K_conn g'.exitK ha.1 ha.2 hb.1 hb.2
      have sP2Kr : ∀ v, 1 ≤ D'.P₂ v → Kr v := fun v hv =>
        ⟨D'.sP₂_K v hv, fun rv => D'.dh₁₂.symm (g'.exitK v D'.h₂ rv (D'.f₂.near v hv) D'.K_h₂ h2nR'),
         fun e => by have := D'.f₂.le D'.h₁; have := D'.f₂.even D'.h₁; have := D'.f₁.hub; rw [e] at hv; omega⟩
      have h1_4_ext : Can G (A_in ⊞ D'.P₁) (single D'.h₁ 4 ⊞ T_ext) :=
        ((hAc'.add (Can.deliver.2 D'.f₁.two)).more fun v => by simp only [addBoard]; omega).less fun v => by
          by_cases e : v = D'.h₁ <;> simp [addBoard, single, e] <;> omega
      by_cases hj2t : Join G Kr D'.h₂ u_t
      · obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair D'.f₂
        have jx2t : Join G Kr x₂ u_t := ((Join.refl (sP2Kr x₂ (by omega))).tail x₂h₂ h2Kr).trans hj2t
        have c_t : Can G (onSet Kr ⊞ D'.P₂) (single t 1) :=
          LeafFiveProof.FFFH.comp_send_rim D'.P₂ px₂ jx2t u_t_t (fun h => by
            have ov := h.1.last
            rcases ht_kind with rfl | ⟨hd, _, _⟩
            · simp [O, D'.root] at ov
            · have := D.allD_zero hd; unfold O at ov; omega)
        have c_all : Can G ((A_in ⊞ D'.P₁) ⊞ (onSet Kr ⊞ D'.P₂)) (single r 2) :=
          ((h1_4_ext.add c_t).trans (((Can.deliver.2 (hub_four_delivers D'.f₁.hw D'.f₁.door.1)).add ht_one).more fun v => by
            simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
        exact Can.deliver.1 (c_all.more fun v => by have := hcov' v; dsimp only [Kr]; simp only [addBoard]; omega)
      · let C₂ : V → Prop := Join G Kr D'.h₂
        let C_t : V → Prop := Join G Kr u_t
        have disj2t : ∀ v, C₂ v → ¬ C_t v := fun v a b => hj2t (a.trans b.symm)
        obtain ⟨z₂, h1z₂, jz₂⟩ := (hKout'_conn D'.h₁ D'.h₂ ⟨D'.K_h₁, g'.nc⟩ ⟨D'.K_h₂, h2nR'⟩).leave_last D'.dh₁₂
        obtain ⟨z_t, h1zt, jzt⟩ := (hKout'_conn D'.h₁ u_t ⟨D'.K_h₁, g'.nc⟩ ⟨hut'.1, hut'.2.1⟩).leave_last hut'.2.2.symm
        have z2C2 : C₂ z₂ := (jz₂.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩).symm
        have ztCt : C_t z_t := (jzt.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩).symm
        have w1_c2 : Can G (onSet C₂ ⊞ D'.P₂ ⊞ single D'.h₁ 2) (single r 1) :=
          (((Can.move h1z₂).left (onSet C₂ ⊞ D'.P₂)).more fun v => by simp only [addBoard]; omega).trans
            ((LeafFiveProof.full_win_with_extra D'.f₂ (Join.in_comp z2C2.symm z2C2)).more fun v => by
              simp only [addBoard, C₂]; omega)
        have w2_ct : Can G (onSet C_t ⊞ single D'.h₁ 2 ⊞ T_ext) (single r 1) :=
          (((((Can.move h1zt).left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
            ((go (Join.in_comp ztCt.symm ztCt) u_t_t (fun h => by
              have ov := h.last.1.last
              rcases ht_kind with rfl | ⟨hd, _, _⟩
              · simp [O, D'.root] at ov
              · have := D.allD_zero hd; unfold O at ov; omega)).more fun v => by simp only [addBoard, C_t]; omega)).left T_ext).trans ht_one
        have hsplit4 : Can G (single D'.h₁ 4 ⊞ T_ext) (single D'.h₁ 2 ⊞ (single D'.h₁ 2 ⊞ T_ext)) :=
          Can.of_le fun v => by by_cases e : v = D'.h₁ <;> simp [addBoard, single, e] <;> omega
        have wall : Can G ((A_in ⊞ D'.P₁) ⊞ (onSet C₂ ⊞ D'.P₂) ⊞ onSet C_t) (single r 2) :=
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
        have := hcov' v; dsimp only [Kr] at hon; simp only [addBoard]; omega
    by_cases ch1 : c = D.h₁
    · subst ch1
      exact close_c_eq_h D R g hAc2 hcov_A_Krest ut_rest
    by_cases ch2 : c = D.h₂
    · subst ch2
      have hKeq : ∀ v, D.swap12.K v ↔ D.K v := fun v => ⟨fun j => D.j12.trans j, fun j => D.j12.symm.trans j⟩
      have g_sw : D.swap12.GoodCut7A R D.h₂ :=
        ⟨fun v hv => (hKeq v).2 (g.sub v hv), g.x3, g.x4, g.x5, (hKeq D.h₂).2 g.cK, g.nc,
         fun u v hu uv kv nv => g.exitK u v hu uv ((hKeq v).1 kv) nv, g.noR, g.no2, g.no1⟩
      exact close_c_eq_h D.swap12 R g_sw hAc2 (fun v => by
        have := hcov_A_Krest v
        have hon : onSet (fun v => D.swap12.K v ∧ ¬ R v ∧ v ≠ D.h₂) v = onSet K_rest v := by
          by_cases kv : D.K v <;> simp [onSet, K_rest, hKeq v, kv]
        change A_in v + onSet (fun v => D.swap12.K v ∧ ¬ R v ∧ v ≠ D.h₂) v + D.P₂ v + D.P₁ v ≤ C v
        rw [hon]; omega) ⟨(hKeq u_t).2 ut_rest.1, ut_rest.2.1, ut_rest.2.2⟩
    -- Helper when `c ≠ h₁, c ≠ h₂` and `1 ≤ P₁ c` (and symmetrically `1 ≤ P₂ c`!):
    have close_c_in_P : ∀ (D' : FFHHH G r C) (R' : V → Prop) (g' : D'.GoodCut7A R' c)
        (cnh1 : c ≠ D'.h₁) (cnh2 : c ≠ D'.h₂) (p1c : 1 ≤ D'.P₁ c) (nh1t' : ¬ G.adj D'.h₁ t)
        (hcov' : ∀ v, A_in v + onSet (fun v => D'.K v ∧ ¬ R' v ∧ v ≠ c) v + D'.P₁ v + D'.P₂ v ≤ C v)
        (hut' : D'.K u_t ∧ ¬ R' u_t ∧ u_t ≠ c), Delivers G C r 2 := by
      intro D' R' g' cnh1 cnh2 p1c nh1t' hcov' hut'
      let Kout' : V → Prop := fun v => D'.K v ∧ ¬ R' v
      let Kr : V → Prop := fun v => D'.K v ∧ ¬ R' v ∧ v ≠ c
      let Kr' : V → Prop := fun v => Kr v ∧ v ≠ D'.h₁
      have h1nR' : ¬ R' D'.h₁ := fun h => g'.no1 D'.h₁ h D'.f₁.hw
      have h2nR' : ¬ R' D'.h₂ := fun h => g'.no2 D'.h₂ h D'.f₂.hw
      have hKout'_conn : ∀ a b, Kout' a → Kout' b → Join G Kout' a b := fun a b ha hb =>
        comp_compl_of_shell_one D'.K_conn g'.exitK ha.1 ha.2 hb.1 hb.2
      have h1Kr : Kr D'.h₁ := ⟨D'.K_h₁, h1nR', cnh1.symm⟩
      have h2Kr' : Kr' D'.h₂ := ⟨⟨D'.K_h₂, h2nR', cnh2.symm⟩, D'.dh₁₂.symm⟩
      have utKr' : Kr' u_t := ⟨hut', fun e => nh1t' (e ▸ u_t_t)⟩
      have ch1_adj : G.adj c D'.h₁ := D'.f₁.near c p1c
      have p1c2 : 2 ≤ D'.P₁ c := by have := D'.f₁.even c; omega
      have nt_Kr' : ¬ Kr' t := fun h => by
        have ov := h.1.1.last
        rcases ht_kind with rfl | ⟨hd, _, _⟩
        · simp [O, D'.root] at ov
        · have := D.allD_zero hd; unfold O at ov; omega
      -- First handle `1 ≤ D'.P₂ c` (both `c ~ h₁` and `c ~ h₂`, 10 lines!):
      by_cases p2c : 1 ≤ D'.P₂ c
      · have ch2_adj : G.adj c D'.h₂ := D'.f₂.near c p2c
        have p2c2 : 2 ≤ D'.P₂ c := by have := D'.f₂.even c; omega
        let C_t : V → Prop := Join G Kr' u_t
        have nt_Ct : ¬ C_t t := fun h => nt_Kr' h.last
        by_cases hCt_c : ∃ z, C_t z ∧ G.adj c z
        · obtain ⟨z_t, hz_t, czt⟩ := hCt_c
          have step_t : Can G (single c 2 ⊞ onSet C_t) (single t 1) :=
            (((Can.move czt).left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
              ((go (Join.in_comp hz_t.symm hz_t) u_t_t nt_Ct).more fun v => by simp only [addBoard, C_t]; omega)
          have w1 : Can G (A_in ⊞ onSet C_t) (single r 1) :=
            ((hAc2.left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
              (((step_t.left T_ext).more fun v => by simp only [addBoard]; omega).trans ht_one)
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
        · -- `C_t` misses `c`, hence `C_t` misses `h₂` (since `c ~ h₂`) and touches `h₁`!
          have nh2_Ct : ¬ C_t D'.h₂ := fun h => hCt_c ⟨D'.h₂, h, ch2_adj⟩
          have hCt_h1 : ∃ z, C_t z ∧ G.adj D'.h₁ z := by
            rcases (hKout'_conn c u_t ⟨g'.cK, g'.nc⟩ ⟨hut'.1, hut'.2.1⟩).suffix_out (P := fun v => v = c ∨ v = D'.h₁)
                (fun h => h.elim hut'.2.2 utKr'.2) with ⟨nc, _⟩ | ⟨p, z, _, hp, pz, jz⟩
            · exact absurd (.inl rfl) nc
            · have jz' : C_t z := (jz.mono fun _ h => ⟨⟨h.1.1, h.1.2, fun e => h.2 (.inl e)⟩, fun e => h.2 (.inr e)⟩).symm
              rcases hp with rfl | rfl
              · exact absurd ⟨z, jz', pz⟩ hCt_c
              · exact ⟨z, jz', pz⟩
          obtain ⟨z_t, hz_t, h1zt⟩ := hCt_h1
          have w1_ext : Can G (A_in ⊞ D'.P₂ ⊞ single D'.h₂ 1) (single r 1 ⊞ T_ext) :=
            ((hAc2.add ((Can.deliver.2 D'.f₂.two).add (Can.refl (G := G) (single D'.h₂ 1)))).more fun v => by
              simp only [addBoard]; omega).trans
              (((((Can.move ch2_adj).add (Can.refl (G := G) (single D'.h₂ 3))).less fun v => by
                by_cases e : v = D'.h₂ <;> simp [addBoard, single, e]).trans
                (Can.deliver.2 (hub_four_delivers D'.f₂.hw D'.f₂.door.1))).left T_ext |>.more fun v => by
                  by_cases e : v = D'.h₂ <;> simp [addBoard, single, e] <;> omega)
          have w2_t : Can G (onSet C_t ⊞ D'.P₁) (single t 1) :=
            (((Can.deliver.2 D'.f₁.two).trans (Can.move h1zt)).left (onSet C_t)).trans
              ((go (Join.in_comp hz_t.symm hz_t) u_t_t nt_Ct).more fun v => by simp only [addBoard, C_t]; omega) |>.more fun v => by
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
      -- Now `D'.P₂ c = 0`, so `supp P₂ ⊆ Kr'`!
      have sP2Kr' : ∀ v, 1 ≤ D'.P₂ v → Kr' v := fun v hv =>
        ⟨⟨D'.sP₂_K v hv, fun rv => cnh2 (g'.exitK v D'.h₂ rv (D'.f₂.near v hv) D'.K_h₂ h2nR').symm,
          fun e => p2c (e ▸ hv)⟩,
         fun e => by have := D'.f₂.le D'.h₁; have := D'.f₂.even D'.h₁; have := D'.f₁.hub; rw [e] at hv; omega⟩
      have h1_4_ext : Can G (A_in ⊞ D'.P₁ ⊞ single D'.h₁ 1) (single D'.h₁ 4 ⊞ T_ext) :=
        ((hAc2.add ((Can.deliver.2 D'.f₁.two).add (Can.refl (G := G) (single D'.h₁ 1)))).more fun v => by
          simp only [addBoard]; omega).trans
          ((((Can.move ch1_adj).add (Can.refl (G := G) (single D'.h₁ 3))).less fun v => by
            by_cases e : v = D'.h₁ <;> simp [addBoard, single, e]).left T_ext |>.more fun v => by
              by_cases e : v = D'.h₁ <;> simp [addBoard, single, e] <;> omega)
      by_cases hj2t : Join G Kr' D'.h₂ u_t
      · obtain ⟨x₂, px₂, x₂h₂⟩ := LeafFiveProof.full_some_pair D'.f₂
        have c_t : Can G (onSet Kr' ⊞ D'.P₂) (single t 1) :=
          LeafFiveProof.FFFH.comp_send_rim D'.P₂ px₂ (((Join.refl (sP2Kr' x₂ (by omega))).tail x₂h₂ h2Kr').trans hj2t) u_t_t nt_Kr'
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
        · have step_t : Can G (single c 2 ⊞ onSet C_t) (single t 1) :=
            (((Can.move czt).left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
              ((go (Join.in_comp hz_t.symm hz_t) u_t_t (fun h => nt_Kr' h.last)).more fun v => by
                simp only [addBoard, C_t]; omega)
          have w1 : Can G (A_in ⊞ onSet C_t) (single r 1) :=
            ((hAc2.left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
              (((step_t.left T_ext).more fun v => by simp only [addBoard]; omega).trans ht_one)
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
            have w1_ext : Can G (A_in ⊞ onSet C₂ ⊞ D'.P₂) (single r 1 ⊞ T_ext) :=
              ((hAc2.left (onSet C₂ ⊞ D'.P₂)).more fun v => by simp only [addBoard]; omega).trans
                ((step_2.left T_ext).more fun v => by simp only [addBoard]; omega)
            have w2_t : Can G (onSet C_t ⊞ D'.P₁) (single t 1) :=
              (((Can.deliver.2 D'.f₁.two).trans (Can.move h1zt)).left (onSet C_t)).trans
                ((go (Join.in_comp hz_t.symm hz_t) u_t_t (fun h => nt_Kr' h.last)).more fun v => by
                  simp only [addBoard, C_t]; omega) |>.more fun v => by simp only [addBoard]; omega
            have wall : Can G ((A_in ⊞ onSet C₂ ⊞ D'.P₂) ⊞ (onSet C_t ⊞ D'.P₁)) (single r 2) :=
              ((w1_ext.add w2_t).trans (((Can.refl (G := G) (single r 1)).add ht_one).more fun v => by
                simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
            exact Can.deliver.1 (wall.more fun v => by
              have := hcov' v; have hh := hhon v; dsimp only [Kr] at hh; simp only [addBoard]; omega)
          · have hsplit4 : Can G (single D'.h₁ 4 ⊞ T_ext) (single D'.h₁ 2 ⊞ (single D'.h₁ 2 ⊞ T_ext)) :=
              Can.of_le fun v => by by_cases e : v = D'.h₁ <;> simp [addBoard, single, e] <;> omega
            have w1_c2 : Can G (onSet C₂ ⊞ D'.P₂ ⊞ single D'.h₁ 2) (single r 1) :=
              (((Can.move h1z₂).left (onSet C₂ ⊞ D'.P₂)).more fun v => by simp only [addBoard]; omega).trans
                ((LeafFiveProof.full_win_with_extra D'.f₂ (Join.in_comp hz₂.symm hz₂)).more fun v => by
                  simp only [addBoard, C₂]; omega)
            have w2_ct : Can G (onSet C_t ⊞ single D'.h₁ 2 ⊞ T_ext) (single r 1) :=
              (((((Can.move h1zt).left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
                ((go (Join.in_comp hz_t.symm hz_t) u_t_t (fun h => nt_Kr' h.last)).more fun v => by
                  simp only [addBoard, C_t]; omega)).left T_ext).trans ht_one
            have wall : Can G ((A_in ⊞ D'.P₁ ⊞ single D'.h₁ 1) ⊞ (onSet C₂ ⊞ D'.P₂) ⊞ onSet C_t) (single r 2) :=
              (((h1_4_ext.trans hsplit4).left ((onSet C₂ ⊞ D'.P₂) ⊞ onSet C_t)).more fun v => by
                simp only [addBoard]; omega).trans
                (((w1_c2.add w2_ct).more fun v => by simp only [addBoard]; omega).less fun v => by
                  by_cases e : v = r <;> simp [addBoard, single, e])
            exact Can.deliver.1 (wall.more fun v => by
              have := hcov' v; have hh := hhon v; dsimp only [Kr] at hh; simp only [addBoard]; omega)
    by_cases p1c : 1 ≤ D.P₁ c
    · exact close_c_in_P D R g ch1 ch2 p1c nh1t hcov_A_Krest ut_rest
    by_cases p2c : 1 ≤ D.P₂ c
    · have hKeq : ∀ v, D.swap12.K v ↔ D.K v := fun v => ⟨fun j => D.j12.trans j, fun j => D.j12.symm.trans j⟩
      have g_sw : D.swap12.GoodCut7A R c :=
        ⟨fun v hv => (hKeq v).2 (g.sub v hv), g.x3, g.x4, g.x5, (hKeq c).2 g.cK, g.nc,
         fun u v hu uv kv nv => g.exitK u v hu uv ((hKeq v).1 kv) nv, g.noR, g.no2, g.no1⟩
      exact close_c_in_P D.swap12 R g_sw ch2 ch1 p2c nh2t (fun v => by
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
    have nt_Kr : ¬ K_rest t := fun h => nt_Kout ⟨h.1, h.2.1⟩
    -- Subcase 3a: `c` separates `h₁, h₂` in `K_out` (`¬ Join G K_rest h₁ h₂`)!
    by_cases hj12_r : Join G K_rest D.h₁ D.h₂
    · -- Subcase 3b: `Join G K_rest h₁ h₂` → **APPLY `L4` (`menger_hub_exit_four`)** on `K_out` with `u = c`, `t = t`!
      have hK_eq : ∀ v, K_rest v ↔ K_out v ∧ v ≠ c := fun _ => ⟨fun ⟨a, b, d⟩ => ⟨⟨a, b⟩, d⟩, fun ⟨⟨a, b⟩, d⟩ => ⟨a, b, d⟩⟩
      have h12_nc : Join G (fun v => K_out v ∧ v ≠ c) D.h₁ D.h₂ := hj12_r.mono fun v h => (hK_eq v).1 h
      let cap_t : Nat := if t = r then 2 else 1
      have hcap : cap_t = 1 ∨ cap_t = 2 := by dsimp only [cap_t]; split <;> simp
      have hfeed : ∀ {T_out : Board V}, Can G (onSet K_out ⊞ D.P₁ ⊞ D.P₂ ⊞ single c 1) T_out →
          Can G (A_in ⊞ onSet K_rest ⊞ D.P₁ ⊞ D.P₂) (T_out ⊞ T_ext) := fun hcan =>
        ((hAc2.left (onSet K_rest ⊞ D.P₁ ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
          ((hcan.left T_ext).more fun v => by
            have hon : onSet K_out v + single c 1 v ≤ single c 2 v + onSet K_rest v := by
              by_cases vc : v = c
              · subst v; simp [onSet, single, K_out, K_rest, g.cK, g.nc]
              · by_cases ko : K_out v
                · simp [onSet, single, vc, ko, K_rest, ko.1, ko.2]
                · simp [onSet, single, vc, ko, K_rest]
            simp only [addBoard]; omega)
      rcases menger_hub_exit_four hKout_conn D.f₁ D.f₂ D.dh₁₂ ⟨D.K_h₁, h1_nR⟩ ⟨D.K_h₂, h2_nR⟩
          (fun v hv => ⟨(sP1_r v hv).1, (sP1_r v hv).2.1⟩) (fun v hv => ⟨(sP2_r v hv).1, (sP2_r v hv).2.1⟩)
          ⟨g.cK, g.nc⟩ ch1 ch2 h12_nc nt_Kout ⟨u_t, hu_t, u_t_t⟩ nh1t nh2t cap_t hcap with
        w_rt | ⟨hc2, w_t2⟩ | ⟨M, M', y, y', hM_sub, hM_nh1, hM_nah1, hM_nP1, hM_h2, hM_P2, hM_c, hM_nt,
            hKy, hMy, hyh1, hyh2, hshM, hM_nc2,
            hM'_sub, hM'_nh2, hM'_nah2, hM'_nP2, hM'_h1, hM'_P1, hM'_c, hM'_nt,
            hKy', hM'y', hy'h2, hy'h1, hshM', hM'_nc1, hnest⟩
      · have wall : Can G (A_in ⊞ onSet K_rest ⊞ D.P₁ ⊞ D.P₂) (single r 2) :=
          ((hfeed w_rt).trans (((Can.refl (G := G) (single r 1)).add ht_one).more fun v => by
            simp only [addBoard]; omega)).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e]
        exact Can.deliver.1 (wall.more fun v => by have := hcov_A_Krest v; simp only [addBoard]; omega)
      · have htr : t = r := by by_cases h : t = r <;> simp [cap_t, h] at hc2; exact h
        exact Can.deliver.1 (((hfeed w_t2).trans (ht_two htr)).more fun v => by have := hcov_A_Krest v; simp only [addBoard]; omega)
      · -- Nested single-shell cuts `(M, y)` and `(M', y')`!
        -- Helper: if `M_c := Join G M c` touches `r` or `w₂`, win 2 directly!
        have close_Mc_hit : ∀ (D' : FFHHH G r C) (M0 : V → Prop) (y0 : V)
            (sub0 : ∀ v, M0 v → K_out v) (nP10 : ∀ v, 1 ≤ D'.P₁ v → ¬ M0 v)
            (h10 : K_out D'.h₁) (nh10 : ¬ M0 D'.h₁) (h20 : M0 D'.h₂) (P20 : ∀ v, 1 ≤ D'.P₂ v → M0 v)
            (c0 : M0 c) (nt0 : ∀ a, M0 a → ¬ G.adj a t)
            (sh0 : ∀ a b, M0 a → G.adj a b → K_out b → ¬ M0 b → b = y0)
            (nc20 : ¬ Join G M0 c D'.h₂)
            (sP10 : ∀ v, 1 ≤ D'.P₁ v → K_out v)
            (hcov0 : ∀ v, A_in v + onSet K_rest v + D'.P₁ v + D'.P₂ v ≤ C v),
            ((∃ a, Join G M0 c a ∧ G.adj a r) ∨ (∃ a, Join G M0 c a ∧ G.adj a D'.w₂)) → Delivers G C r 2 := by
          intro D' M0 y0 sub0 nP10 h10 nh10 h20 P20 c0 nt0 sh0 nc20 sP10 hcov0 hhit
          let Mc : V → Prop := Join G M0 c
          let M2 : V → Prop := Join G M0 D'.h₂
          let K_compl : V → Prop := fun v => K_out v ∧ ¬ M0 v
          have disj_c2 : ∀ v, Mc v → ¬ M2 v := fun v a b => nc20 (a.trans b.symm)
          have hKc_conn : ∀ a b, K_compl a → K_compl b → Join G K_compl a b := fun a b ha hb =>
            comp_compl_of_shell_one hKout_conn sh0 ha.1 ha.2 hb.1 hb.2
          obtain ⟨x₁, px₁, x₁h₁⟩ := LeafFiveProof.full_some_pair D'.f₁
          have x1Kc : K_compl x₁ := ⟨sP10 x₁ (by omega), nP10 x₁ (by omega)⟩
          have utKc : K_compl u_t := ⟨hu_t, fun m => nt0 u_t m u_t_t⟩
          have c_t : Can G (onSet K_compl ⊞ D'.P₁) (single t 1) :=
            LeafFiveProof.FFFH.comp_send_rim D'.P₁ px₁ (hKc_conn x₁ u_t x1Kc utKc) u_t_t (fun h => nt_Kout h.1)
          have w1_ext : Can G (A_in ⊞ onSet (fun v => Mc v ∧ v ≠ c) ⊞ onSet M2 ⊞ D'.P₂) (single r 1 ⊞ T_ext) := by
            rcases hhit with ⟨a, ja, ar⟩ | ⟨a, ja, aw2⟩
            · have nrMc : ¬ Mc r := fun h => by have := (sub0 r h.last).1.last; simp [O, D.root] at this
              have c_r : Can G (onSet Mc ⊞ single c 1) (single r 1) :=
                go (Join.in_comp ja (.refl c0)) ar nrMc
              exact ((hAc2.left (onSet (fun v => Mc v ∧ v ≠ c) ⊞ onSet M2 ⊞ D'.P₂)).more fun v => by
                simp only [addBoard]; omega).trans ((c_r.left T_ext).more fun v => by
                  have hon : onSet Mc v + single c 1 v ≤ single c 2 v + onSet (fun v => Mc v ∧ v ≠ c) v := by
                    by_cases vc : v = c
                    · subst v; simp [onSet, single, Mc, Join.refl c0]
                    · by_cases mc : Mc v <;> simp [onSet, single, vc, mc]
                  simp only [addBoard]; omega)
            · have nw2Mc : ¬ Mc D'.w₂ := fun h => by have := (sub0 D'.w₂ h.last).1.last; have := D'.f₂.door.2; unfold O at this; omega
              have c_w2 : Can G (onSet Mc ⊞ single c 1) (single D'.w₂ 1) :=
                go (Join.in_comp ja (.refl c0)) aw2 nw2Mc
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
              exact ((hAc2.left (onSet (fun v => Mc v ∧ v ≠ c) ⊞ onSet M2 ⊞ D'.P₂)).more fun v => by
                simp only [addBoard]; omega).trans ((c_r.left T_ext).more fun v => by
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
        -- Check `M_c` (or `M'_c` if `M'_c ⊆ M_c`) touching `r, w₁, w₂` vs contradicting `hmax`!
        let Mc : V → Prop := Join G M c
        let Mc' : V → Prop := Join G M' c
        by_cases hMc_r : ∃ a, Mc a ∧ G.adj a r
        · exact close_Mc_hit D M y hM_sub hM_nP1 ⟨D.K_h₁, h1_nR⟩ hM_nh1 hM_h2 hM_P2 hM_c hM_nt hshM hM_nc2
            (fun v hv => ⟨(sP1_r v hv).1, (sP1_r v hv).2.1⟩) hcov_A_Krest (.inl hMc_r)
        by_cases hMc_w2 : ∃ a, Mc a ∧ G.adj a D.w₂
        · exact close_Mc_hit D M y hM_sub hM_nP1 ⟨D.K_h₁, h1_nR⟩ hM_nh1 hM_h2 hM_P2 hM_c hM_nt hshM hM_nc2
            (fun v hv => ⟨(sP1_r v hv).1, (sP1_r v hv).2.1⟩) hcov_A_Krest (.inr hMc_w2)
        by_cases hMc'_r : ∃ a, Mc' a ∧ G.adj a r
        · exact close_Mc_hit D.swap12 M' y' hM'_sub hM'_nP2 ⟨D.K_h₂, h2_nR⟩ hM'_nh2 hM'_h1 hM'_P1 hM'_c hM'_nt hshM' hM'_nc1
            (fun v hv => ⟨(sP2_r v hv).1, (sP2_r v hv).2.1⟩) (fun v => by have := hcov_A_Krest v; simp only [FFHHH.swap12]; omega) (.inl hMc'_r)
        by_cases hMc'_w1 : ∃ a, Mc' a ∧ G.adj a D.w₁
        · exact close_Mc_hit D.swap12 M' y' hM'_sub hM'_nP2 ⟨D.K_h₂, h2_nR⟩ hM'_nh2 hM'_h1 hM'_P1 hM'_c hM'_nt hshM' hM'_nc1
            (fun v hv => ⟨(sP2_r v hv).1, (sP2_r v hv).2.1⟩) (fun v => by have := hcov_A_Krest v; simp only [FFHHH.swap12]; omega) (.inr hMc'_w1)
        -- Now whichever of `Mc, Mc'` is the smaller subset misses ALL of `r, w₁, w₂` → strictly larger `GoodCut7A`!
        exfalso
        have bigger : ∀ (M_s : V → Prop) (ys : V),
            (∀ v, M_s v → K_out v) → M_s c → K_out ys → ¬ M_s ys →
            (∀ a b, M_s a → G.adj a b → K_out b → ¬ M_s b → b = ys) →
            (∀ a, M_s a → ¬ G.adj a r) → (∀ a, M_s a → ¬ G.adj a D.w₁) → (∀ a, M_s a → ¬ G.adj a D.w₂) → False := by
          intro M_s ys sub_s c_s kys nys sh_s noR_s no1_s no2_s
          let R' : V → Prop := fun v => R v ∨ M_s v
          have g' : D.GoodCut7A R' ys := by
            refine ⟨fun v hv => hv.elim (g.sub v) (fun h => (sub_s v h).1), .inl g.x3, .inl g.x4, .inl g.x5,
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
    · -- Subcase 3a: `¬ Join G K_rest D.h₁ D.h₂`!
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
        have c_t : Can G (onSet K₁ ⊞ D.P₁) (single t 1) :=
          LeafFiveProof.FFFH.comp_send_rim D.P₁ px₁ (Join.in_comp (x1K1.symm.trans ut1) x1K1) u_t_t (fun h => nt_Kr h.last)
        have step_2 : Can G (single c 2 ⊞ onSet K₂ ⊞ D.P₂) (single r 1) :=
          (((Can.move cz₂).left (onSet K₂ ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
            ((LeafFiveProof.full_win_with_extra D.f₂ (Join.in_comp z2K2.symm z2K2)).more fun v => by
              simp only [addBoard, K₂]; omega)
        have w2_ext : Can G (A_in ⊞ onSet K₂ ⊞ D.P₂) (single r 1 ⊞ T_ext) :=
          ((hAc2.left (onSet K₂ ⊞ D.P₂)).more fun v => by simp only [addBoard]; omega).trans
            ((step_2.left T_ext).more fun v => by simp only [addBoard]; omega)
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
        have c_t : Can G (onSet K₂ ⊞ D.P₂) (single t 1) :=
          LeafFiveProof.FFFH.comp_send_rim D.P₂ px₂ (Join.in_comp (x2K2.symm.trans ut2) x2K2) u_t_t (fun h => nt_Kr h.last)
        have step_1 : Can G (single c 2 ⊞ onSet K₁ ⊞ D.P₁) (single r 1) :=
          (((Can.move (G.symm z₁c)).left (onSet K₁ ⊞ D.P₁)).more fun v => by simp only [addBoard]; omega).trans
            ((LeafFiveProof.full_win_with_extra D.f₁ (Join.in_comp z1K1.symm z1K1)).more fun v => by
              simp only [addBoard, K₁]; omega)
        have w1_ext : Can G (A_in ⊞ onSet K₁ ⊞ D.P₁) (single r 1 ⊞ T_ext) :=
          ((hAc2.left (onSet K₁ ⊞ D.P₁)).more fun v => by simp only [addBoard]; omega).trans
            ((step_1.left T_ext).more fun v => by simp only [addBoard]; omega)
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
      -- `u_t ∉ K₁ ∪ K₂`: `C_t := Join G K_rest u_t` wins #1 with `A_in`, `K_rest \ C_t` wins #2 via `two_full_win_rest`!
      let C_t : V → Prop := Join G K_rest u_t
      let Kr_sub : V → Prop := fun v => K_rest v ∧ ¬ C_t v
      obtain ⟨z_t, czt, jzt⟩ := (hKout_conn c u_t ⟨g.cK, g.nc⟩ hu_t).leave_last ut_ne_c.symm
      have ztCt : C_t z_t := (jzt.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩).symm
      have step_t : Can G (single c 2 ⊞ onSet C_t) (single t 1) :=
        (((Can.move czt).left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
          ((go (Join.in_comp ztCt.symm ztCt) u_t_t (fun h => nt_Kr h.last)).more fun v => by
            simp only [addBoard, C_t]; omega)
      have w1 : Can G (A_in ⊞ onSet C_t) (single r 1) :=
        ((hAc2.left (onSet C_t)).more fun v => by simp only [addBoard]; omega).trans
          (((step_t.left T_ext).more fun v => by simp only [addBoard]; omega).trans ht_one)
      have hK1_sub : ∀ v, K₁ v → Kr_sub v := fun v j => ⟨j.last, fun ct => ut1 (j.trans ct.symm)⟩
      have hK2_sub : ∀ v, K₂ v → Kr_sub v := fun v j => ⟨j.last, fun ct => ut2 (j.trans ct.symm)⟩
      have w2 : Can G (onSet Kr_sub ⊞ D.P₁ ⊞ D.P₂) (single r 1) := by
        refine D.two_full_win_rest (c := c) (fun _ h => h.1.1) (fun h => h.1.2.2 rfl) cr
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
        · have cz : C v = 0 := (D.not_O_iff_zero v).1 ov
          rcases D.only_zero v cz with rfl | rfl | rfl | rfl | rfl | rfl
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inr (.inl rfl)))
          · exact .inr (.inr (.inr (.inr (.inl rfl))))
          · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
      refine D.deliver_of_can w1 w2 fun v => ?_
      have hon : onSet C_t v + onSet Kr_sub v ≤ onSet K_rest v := by
        by_cases ct : C_t v
        · simp [onSet, ct, Kr_sub, ct.last]
        · by_cases kr : K_rest v <;> simp [onSet, ct, Kr_sub, kr]
      have := hcov_A_Krest v; simp only [addBoard]; omega
  -- Apply `L2` (`split_cut_vertex_reach`) to `A_in ⊞ onSet S_out`!
  rcases split_cut_vertex_reach nrR D.allD_nr cr g.nc dc disjR hexR_L2 hsuppA hsol with
    ⟨w, hw, hAw⟩ | hAc4 | ⟨hAc2, hrc⟩ | ⟨w, hw, hAc2w, u, ju, uw⟩
  · -- Outcome (1): `A_in → single w 2 → r (1)` + `rest_wins_one`!
    exact D.deliver_of_can (hAw.trans (Can.move (D.allD_adj_r hw))) rest_wins_one fun v => by
      have := hcov_A_Krest v; simp only [addBoard]; omega
  · -- Outcome (2): `A_in → single c 4` → `max_cut7A_delivers`!
    have h4 := D.max_cut7A_delivers g hmax
    have tot := (hAc4.left (onSet K_rest ⊞ D.P₁ ⊞ D.P₂)).trans ((Can.deliver.2 h4).more fun v => by
      dsimp only [K_rest]; simp only [addBoard]; omega)
    exact Can.deliver.1 (tot.more fun v => by have := hcov_A_Krest v; simp only [addBoard]; omega)
  · -- Outcome (3): `A_in → single c 2` and `c` reaches `r` via `{c} ∪ S_out` (`⊆ K_out`)!
    obtain ⟨u, ju, ur⟩ := hrc
    exact close_c2_target (t := r) (T_ext := fun _ => 0) (.inl rfl)
      (hAc2.less fun v => by simp [addBoard])
      (Can.of_le fun v => by simp [addBoard])
      (fun _ => Can.of_le fun v => by simp [addBoard])
      ⟨u, walk_in_Kout ju, ur⟩
  · -- Outcome (4): `A_in → single c 2 ⊞ single w 1` and `u ∈ K_out` touches `w`!
    have close_w1_or_w2 : ∀ (D' : FFHHH G r C) (R' : V → Prop) (g' : D'.GoodCut7A R' c)
        (hAcw : Can G A_in (single c 2 ⊞ single D'.w₁ 1))
        (hcov' : ∀ v, A_in v + onSet (fun v => D'.K v ∧ ¬ R' v ∧ v ≠ c) v + D'.P₁ v + D'.P₂ v ≤ C v),
        Delivers G C r 2 := by
      intro D' R' g' hAcw hcov'
      let Kout' : V → Prop := fun v => D'.K v ∧ ¬ R' v
      let Kr : V → Prop := fun v => D'.K v ∧ ¬ R' v ∧ v ≠ c
      have h1nR' : ¬ R' D'.h₁ := fun h => g'.no1 D'.h₁ h D'.f₁.hw
      have h2nR' : ¬ R' D'.h₂ := fun h => g'.no2 D'.h₂ h D'.f₂.hw
      have hKout'_conn : ∀ a b, Kout' a → Kout' b → Join G Kout' a b := fun a b ha hb =>
        comp_compl_of_shell_one D'.K_conn g'.exitK ha.1 ha.2 hb.1 hb.2
      by_cases ch1' : c = D'.h₁
      · subst ch1'
        obtain ⟨z₂, h1z₂, jz₂⟩ := (hKout'_conn D'.h₁ D'.h₂ ⟨D'.K_h₁, h1nR'⟩ ⟨D'.K_h₂, h2nR'⟩).leave_last D'.dh₁₂
        have jz₂' : Join G Kr z₂ D'.h₂ := jz₂.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩
        have h41 : Can G (A_in ⊞ D'.P₁) (single D'.h₁ 2 ⊞ (single D'.h₁ 2 ⊞ single D'.w₁ 1)) :=
          ((hAcw.add (Can.deliver.2 D'.f₁.two)).more fun v => by simp only [addBoard]; omega).less fun v => by
            by_cases e : v = D'.h₁ <;> simp [addBoard, single, e] <;> omega
        have w1 : Can G (single D'.h₁ 2 ⊞ single D'.w₁ 1) (single r 1) :=
          LeafFiveProof.can_join_door D'.f₁.door.1 (Can.move D'.f₁.hw) (Can.refl _)
        have w2 : Can G (onSet Kr ⊞ D'.P₂ ⊞ single D'.h₁ 2) (single r 1) :=
          (((Can.move h1z₂).left (onSet Kr ⊞ D'.P₂)).more fun v => by simp only [addBoard]; omega).trans
            ((LeafFiveProof.full_win_with_extra D'.f₂ jz₂').more fun v => by simp only [addBoard]; omega)
        have wall : Can G ((A_in ⊞ D'.P₁) ⊞ (onSet Kr ⊞ D'.P₂)) (single r 2) :=
          ((h41.left (onSet Kr ⊞ D'.P₂)).more fun v => by simp only [addBoard]; omega).trans
            (((w1.add w2).more fun v => by simp only [addBoard]; omega).less fun v => by
              by_cases e : v = r <;> simp [addBoard, single, e])
        exact Can.deliver.1 (wall.more fun v => by have := hcov' v; dsimp only [Kr]; simp only [addBoard]; omega)
      · -- `c ≠ h₁` → `h₁ ∈ Kr`! `P₁` neutral puts `single w₁ 1` (keeping `h₁` odd!) + `single w₁ 1` = first delivery,
        -- and `single c 2` + `onSet Kr ⊞ P₂` = second delivery!
        have h1Kr : Kr D'.h₁ := ⟨D'.K_h₁, h1nR', Ne.symm ch1'⟩
        have w1 : Can G (single D'.w₁ 1 ⊞ single D'.w₁ 1) (single r 1) :=
          LeafFiveProof.can_join_door D'.f₁.door.1 (Can.refl _) (Can.refl _)
        have w2 : Can G (onSet Kr ⊞ D'.P₂ ⊞ single c 2) (single r 1) := by
          by_cases ch2' : c = D'.h₂
          · subst ch2'
            exact (((Can.refl (G := G) (single D'.h₂ 2)).add (Can.deliver.2 D'.f₂.two)).less fun v => by
              by_cases e : v = D'.h₂ <;> simp [addBoard, single, e]).trans
              (Can.deliver.2 (hub_four_delivers D'.f₂.hw D'.f₂.door.1)) |>.more fun v => by
                simp only [addBoard]; omega
          · obtain ⟨z₂, cz₂, jz₂⟩ := (hKout'_conn c D'.h₂ ⟨g'.cK, g'.nc⟩ ⟨D'.K_h₂, h2nR'⟩).leave_last ch2'
            have jz₂' : Join G Kr z₂ D'.h₂ := jz₂.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩
            exact (((Can.move cz₂).left (onSet Kr ⊞ D'.P₂)).more fun v => by simp only [addBoard]; omega).trans
              ((LeafFiveProof.full_win_with_extra D'.f₂ jz₂').more fun v => by
                simp only [addBoard]; omega)
        have step1 := (LeafFiveProof.full_neutral D'.f₁).add hAcw
        have step2 : Can G ((D'.P₁ ⊞ single D'.h₁ 1) ⊞ A_in ⊞ (onSet (fun v => Kr v ∧ v ≠ D'.h₁) ⊞ D'.P₂)) (single r 2) :=
          ((step1.left (onSet (fun v => Kr v ∧ v ≠ D'.h₁) ⊞ D'.P₂)).more fun v => by simp only [addBoard]; omega).trans
            (((w1.add w2).more fun v => by
              have hon : onSet Kr v ≤ single D'.h₁ 1 v + onSet (fun v => Kr v ∧ v ≠ D'.h₁) v := by
                by_cases e : v = D'.h₁
                · subst v; simp [onSet, single, h1Kr]
                · by_cases kv : Kr v <;> simp [onSet, single, e, kv]
              simp only [addBoard]; omega).less fun v => by by_cases e : v = r <;> simp [addBoard, single, e])
        refine Can.deliver.1 (step2.more fun v => ?_)
        have hc := hcov' v
        have hon : single D'.h₁ 1 v + onSet (fun v => Kr v ∧ v ≠ D'.h₁) v ≤ onSet Kr v := by
          by_cases e : v = D'.h₁
          · subst v; simp [onSet, single, h1Kr]
          · by_cases kv : Kr v <;> simp [onSet, single, e, kv]
        dsimp only [Kr] at hon ⊢; simp only [addBoard]; omega
    by_cases hw1 : w = D.w₁
    · subst hw1; exact close_w1_or_w2 D R g hAc2w hcov_A_Krest
    by_cases hw2 : w = D.w₂
    · subst hw2
      have hKeq : ∀ v, D.swap12.K v ↔ D.K v := fun v => ⟨fun j => D.j12.trans j, fun j => D.j12.symm.trans j⟩
      have g_sw : D.swap12.GoodCut7A R c :=
        ⟨fun v hv => (hKeq v).2 (g.sub v hv), g.x3, g.x4, g.x5, (hKeq c).2 g.cK, g.nc,
         fun u v hu uv kv nv => g.exitK u v hu uv ((hKeq v).1 kv) nv, g.noR, g.no2, g.no1⟩
      exact close_w1_or_w2 D.swap12 R g_sw hAc2w fun v => by
        have := hcov_A_Krest v
        have hon : onSet (fun v => D.swap12.K v ∧ ¬ R v ∧ v ≠ c) v = onSet K_rest v := by
          by_cases kv : D.K v <;> simp [onSet, K_rest, hKeq v, kv]
        change A_in v + onSet (fun v => D.swap12.K v ∧ ¬ R v ∧ v ≠ c) v + D.P₂ v + D.P₁ v ≤ C v
        rw [hon]; omega
    exact close_c2_target (t := w) (T_ext := single w 1) (.inr ⟨hw, hw1, hw2⟩) hAc2w
      (LeafFiveProof.can_join_door (D.allD_adj_r hw) (Can.refl _) (Can.refl _))
      (fun e => absurd e (fun h => D.allD_nr (h ▸ hw)))
      ⟨u, walk_in_Kout ju, uw⟩

theorem delivers_two (D : FFHHH G r C) : Delivers G C r 2 := by
  by_cases h3 : D.K D.h₃
  · by_cases h4 : D.K D.h₄
    · by_cases h5 : D.K D.h₅
      · exact D.case_all_in_K h3 h4 h5
      · exact D.case_two_in_K h3 h4 h5
    · by_cases h5 : D.K D.h₅
      · exact D.swap45.case_two_in_K h3 h5 h4
      · exact D.case_one_in_K h3 h4 h5
  · by_cases h4 : D.K D.h₄
    · by_cases h5 : D.K D.h₅
      · exact D.swap35.case_two_in_K h5 h4 h3
      · exact D.swap34.case_one_in_K h4 h3 h5
    · by_cases h5 : D.K D.h₅
      · exact D.swap35.case_one_in_K h5 h4 h3
      · exact D.case_zero_in_K h3 h4 h5

end FFHHH
end Seven
#print axioms Seven.FFHHH.delivers_two
