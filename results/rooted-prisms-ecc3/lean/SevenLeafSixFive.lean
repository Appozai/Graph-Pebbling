import SevenLeafSixEmptyHub
import SevenLeafSixEvenPile

/-! # Closure of Case 5-B (`HopFiveCtx` + unified `leafSix_fiveB` dispatcher)

    Covers EVERY 5-pair board `E` one fill-step above a 4-pair `FillFree` board `D₀`:
    - Case 5-B1 (`EvenPileFiveCtx`, `SevenLeafSixEvenPile.lean`): even pile `2 ≤ E s`
    - Case 5-B3 (`EmptyHubCtx`, `SevenLeafSixEmptyHub.lean`): hop `p → h₁` or `p → h₂` (empty hub)
    - Case 5-B2 (`HopFiveCtx`, proved here): hop `p → s` with `s ∉ {r, d₁, d₂, h₁, h₂}` empty (`s ~ r` allowed!).

    High-abstraction key for `HopFiveCtx`: run `menger_doors` with `D = {d₁, d₂}` (`k = 4`) directly
    on `D₀ := hop E p s` (4 pairs, 2 empty doors, ALL other sites odd including `s`!).
    Almost every cut closes on `D₀` alone; only the tight `d₁, h₂` and split-`q` cuts pull in `p, s` on `E`. -/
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

private theorem sites_eq_total_hf (p : V → Prop) [DecidablePred p] :
    sites G p = total G.verts (fun v => if p v then 1 else 0) :=
  total_congr fun v _ => by by_cases h : p v <;> simp [h]

private theorem add_lt_of_eq_hf {a b c d k : Nat} (h1 : a = c) (h2 : b = d) (h : a + b < k) :
    c + d ≤ k - 1 := by omega

structure HopFiveCtx (G : Graph V) (r : V) (E : Board V) where
  up : UpN G r
  conn : IsKConnected G 2
  d₁ : V
  d₂ : V
  h₁ : V
  h₂ : V
  p : V
  s : V
  a₁ : V
  b₁ : V
  a₂ : V
  b₂ : V
  d₁r : G.adj d₁ r
  d₂r : G.adj d₂ r
  d₁₂ : d₁ ≠ d₂
  hd₁ : G.adj h₁ d₁
  hd₂ : G.adj h₂ d₂
  h₁d₂ : h₁ ≠ d₂
  h₂d₁ : h₂ ≠ d₁
  h₁₂ : h₁ ≠ h₂
  h₁r : h₁ ≠ r
  h₂r : h₂ ≠ r
  h₁_nr : ¬ G.adj h₁ r
  h₂_nr : ¬ G.adj h₂ r
  sr : s ≠ r
  sd₁ : s ≠ d₁
  sd₂ : s ≠ d₂
  sh₁ : s ≠ h₁
  sh₂ : s ≠ h₂
  ps : G.adj p s
  Er : E r = 0
  Ed₁ : E d₁ = 0
  Ed₂ : E d₂ = 0
  Es : E s = 0
  Eh₁ : E h₁ = 1
  Eh₂ : E h₂ = 1
  odd : ∀ v, v ≠ r → v ≠ d₁ → v ≠ d₂ → v ≠ s → E v % 2 = 1
  a₁h₁ : G.adj a₁ h₁
  b₁h₁ : G.adj b₁ h₁
  a₂h₂ : G.adj a₂ h₂
  b₂h₂ : G.adj b₂ h₂
  pairs_le : ∀ v, single a₁ 2 v + single b₁ 2 v + single a₂ 2 v + single b₂ 2 v + single p 2 v ≤ 2 * (E v / 2)
  a₁_nr : ¬ G.adj a₁ r
  b₁_nr : ¬ G.adj b₁ r
  a₂_nr : ¬ G.adj a₂ r
  b₂_nr : ¬ G.adj b₂ r
  p_nr : ¬ G.adj p r

namespace HopFiveCtx
variable {E : Board V} (ctx : HopFiveCtx G r E)

def swap : HopFiveCtx G r E where
  up := ctx.up; conn := ctx.conn
  d₁ := ctx.d₂; d₂ := ctx.d₁; h₁ := ctx.h₂; h₂ := ctx.h₁; p := ctx.p; s := ctx.s
  a₁ := ctx.a₂; b₁ := ctx.b₂; a₂ := ctx.a₁; b₂ := ctx.b₁
  d₁r := ctx.d₂r; d₂r := ctx.d₁r; d₁₂ := ctx.d₁₂.symm
  hd₁ := ctx.hd₂; hd₂ := ctx.hd₁; h₁d₂ := ctx.h₂d₁; h₂d₁ := ctx.h₁d₂; h₁₂ := ctx.h₁₂.symm
  h₁r := ctx.h₂r; h₂r := ctx.h₁r; h₁_nr := ctx.h₂_nr; h₂_nr := ctx.h₁_nr
  sr := ctx.sr; sd₁ := ctx.sd₂; sd₂ := ctx.sd₁; sh₁ := ctx.sh₂; sh₂ := ctx.sh₁; ps := ctx.ps
  Er := ctx.Er; Ed₁ := ctx.Ed₂; Ed₂ := ctx.Ed₁; Es := ctx.Es; Eh₁ := ctx.Eh₂; Eh₂ := ctx.Eh₁
  odd := fun v vr vd2 vd1 vs => ctx.odd v vr vd1 vd2 vs
  a₁h₁ := ctx.a₂h₂; b₁h₁ := ctx.b₂h₂; a₂h₂ := ctx.a₁h₁; b₂h₂ := ctx.b₁h₁
  pairs_le := fun v => by have := ctx.pairs_le v; omega
  a₁_nr := ctx.a₂_nr; b₁_nr := ctx.b₂_nr; a₂_nr := ctx.a₁_nr; b₂_nr := ctx.b₁_nr; p_nr := ctx.p_nr

/-- The 4-pair board obtained by hopping `p → s` (`D₀ s = 1`, all non-root non-door sites odd!). -/
def D₀ : Board V := hop E ctx.p ctx.s

def sup₀ (v : V) : Nat :=
  (if v = ctx.a₁ then 1 else 0) + (if v = ctx.b₁ then 1 else 0) +
  (if v = ctx.a₂ then 1 else 0) + (if v = ctx.b₂ then 1 else 0)

def OdE (v : V) : Prop := v ≠ r ∧ v ≠ ctx.d₁ ∧ v ≠ ctx.d₂ ∧ v ≠ ctx.s
def Od₀ (v : V) : Prop := v ≠ r ∧ v ≠ ctx.d₁ ∧ v ≠ ctx.d₂

theorem d₁_ne_r : ctx.d₁ ≠ r := fun e => G.irrefl _ (e ▸ ctx.d₁r)
theorem d₂_ne_r : ctx.d₂ ≠ r := fun e => G.irrefl _ (e ▸ ctx.d₂r)
theorem h₁_ne_d₁ : ctx.h₁ ≠ ctx.d₁ := fun e => G.irrefl _ (e ▸ ctx.hd₁)
theorem h₂_ne_d₂ : ctx.h₂ ≠ ctx.d₂ := fun e => G.irrefl _ (e ▸ ctx.hd₂)
theorem ps_ne : ctx.p ≠ ctx.s := fun e => G.irrefl _ (e ▸ ctx.ps)
theorem h₁_odE : ctx.OdE ctx.h₁ := ⟨ctx.h₁r, ctx.h₁_ne_d₁, ctx.h₁d₂, ctx.sh₁.symm⟩
theorem h₂_odE : ctx.OdE ctx.h₂ := ⟨ctx.h₂r, ctx.h₂d₁, ctx.h₂_ne_d₂, ctx.sh₂.symm⟩
theorem h₁_od₀ : ctx.Od₀ ctx.h₁ := ⟨ctx.h₁r, ctx.h₁_ne_d₁, ctx.h₁d₂⟩
theorem h₂_od₀ : ctx.Od₀ ctx.h₂ := ⟨ctx.h₂r, ctx.h₂d₁, ctx.h₂_ne_d₂⟩
theorem s_od₀ : ctx.Od₀ ctx.s := ⟨ctx.sr, ctx.sd₁, ctx.sd₂⟩

theorem Ep_ge2 : 2 ≤ E ctx.p := by
  have := ctx.pairs_le ctx.p; simp only [single, if_true] at this; omega

theorem pair_ne_zeros {v : V} (hv : 2 ≤ E v) :
    v ≠ r ∧ v ≠ ctx.d₁ ∧ v ≠ ctx.d₂ ∧ v ≠ ctx.s ∧ v ≠ ctx.h₁ ∧ v ≠ ctx.h₂ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst v
  · rw [ctx.Er] at hv; omega
  · rw [ctx.Ed₁] at hv; omega
  · rw [ctx.Ed₂] at hv; omega
  · rw [ctx.Es] at hv; omega
  · rw [ctx.Eh₁] at hv; omega
  · rw [ctx.Eh₂] at hv; omega

theorem a₁_ne : ctx.a₁ ≠ r ∧ ctx.a₁ ≠ ctx.d₁ ∧ ctx.a₁ ≠ ctx.d₂ ∧ ctx.a₁ ≠ ctx.s ∧ ctx.a₁ ≠ ctx.h₁ ∧ ctx.a₁ ≠ ctx.h₂ :=
  ctx.pair_ne_zeros (by have := ctx.pairs_le ctx.a₁; simp only [single, if_true] at this; omega)
theorem b₁_ne : ctx.b₁ ≠ r ∧ ctx.b₁ ≠ ctx.d₁ ∧ ctx.b₁ ≠ ctx.d₂ ∧ ctx.b₁ ≠ ctx.s ∧ ctx.b₁ ≠ ctx.h₁ ∧ ctx.b₁ ≠ ctx.h₂ :=
  ctx.pair_ne_zeros (by have := ctx.pairs_le ctx.b₁; simp only [single, if_true] at this; omega)
theorem a₂_ne : ctx.a₂ ≠ r ∧ ctx.a₂ ≠ ctx.d₁ ∧ ctx.a₂ ≠ ctx.d₂ ∧ ctx.a₂ ≠ ctx.s ∧ ctx.a₂ ≠ ctx.h₁ ∧ ctx.a₂ ≠ ctx.h₂ :=
  ctx.pair_ne_zeros (by have := ctx.pairs_le ctx.a₂; simp only [single, if_true] at this; omega)
theorem b₂_ne : ctx.b₂ ≠ r ∧ ctx.b₂ ≠ ctx.d₁ ∧ ctx.b₂ ≠ ctx.d₂ ∧ ctx.b₂ ≠ ctx.s ∧ ctx.b₂ ≠ ctx.h₁ ∧ ctx.b₂ ≠ ctx.h₂ :=
  ctx.pair_ne_zeros (by have := ctx.pairs_le ctx.b₂; simp only [single, if_true] at this; omega)
theorem p_ne : ctx.p ≠ r ∧ ctx.p ≠ ctx.d₁ ∧ ctx.p ≠ ctx.d₂ ∧ ctx.p ≠ ctx.s ∧ ctx.p ≠ ctx.h₁ ∧ ctx.p ≠ ctx.h₂ :=
  ctx.pair_ne_zeros ctx.Ep_ge2

theorem oddE_pos {v : V} (hv : ctx.OdE v) : 1 ≤ E v := by
  have := ctx.odd v hv.1 hv.2.1 hv.2.2.1 hv.2.2.2; omega

theorem D₀_r : ctx.D₀ r = 0 := by
  unfold D₀ hop; rw [if_neg ctx.p_ne.1.symm, if_neg ctx.sr.symm]; exact ctx.Er
theorem D₀_d₁ : ctx.D₀ ctx.d₁ = 0 := by
  unfold D₀ hop; rw [if_neg ctx.p_ne.2.1.symm, if_neg ctx.sd₁.symm]; exact ctx.Ed₁
theorem D₀_d₂ : ctx.D₀ ctx.d₂ = 0 := by
  unfold D₀ hop; rw [if_neg ctx.p_ne.2.2.1.symm, if_neg ctx.sd₂.symm]; exact ctx.Ed₂
theorem D₀_s : ctx.D₀ ctx.s = 1 := by
  unfold D₀ hop; rw [if_neg ctx.ps_ne.symm, if_pos rfl, ctx.Es]
theorem D₀_h₁ : ctx.D₀ ctx.h₁ = 1 := by
  unfold D₀ hop; rw [if_neg ctx.p_ne.2.2.2.2.1.symm, if_neg ctx.sh₁.symm]; exact ctx.Eh₁
theorem D₀_h₂ : ctx.D₀ ctx.h₂ = 1 := by
  unfold D₀ hop; rw [if_neg ctx.p_ne.2.2.2.2.2.symm, if_neg ctx.sh₂.symm]; exact ctx.Eh₂

theorem D₀_odd {v : V} (hv : ctx.Od₀ v) : ctx.D₀ v % 2 = 1 := by
  unfold D₀ hop
  by_cases vp : v = ctx.p
  · subst vp
    have h1 := ctx.odd ctx.p hv.1 hv.2.1 hv.2.2 ctx.ps_ne
    have h2 := ctx.Ep_ge2
    rw [if_pos rfl]; omega
  · by_cases vs : v = ctx.s
    · subst vs; rw [if_neg vp, if_pos rfl, ctx.Es]
    · rw [if_neg vp, if_neg vs]; exact ctx.odd v hv.1 hv.2.1 hv.2.2 vs

theorem D₀_pos {v : V} (hv : ctx.Od₀ v) : 1 ≤ ctx.D₀ v := by
  have := ctx.D₀_odd hv; omega

theorem two_sup₀ (v : V) : 2 * ctx.sup₀ v =
    single ctx.a₁ 2 v + single ctx.b₁ 2 v + single ctx.a₂ 2 v + single ctx.b₂ 2 v := by
  unfold sup₀ single
  have f : ∀ (p : Prop) [Decidable p], 2 * (if p then 1 else 0) = if p then 2 else 0 := fun p _ => by split <;> rfl
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, f, f, f, f]

theorem pairs_le_D₀ (v : V) :
    single ctx.a₁ 2 v + single ctx.b₁ 2 v + single ctx.a₂ 2 v + single ctx.b₂ 2 v ≤ 2 * (ctx.D₀ v / 2) := by
  have h := ctx.pairs_le v
  unfold D₀ hop
  by_cases vp : v = ctx.p
  · subst vp
    have hp2 := ctx.Ep_ge2
    simp only [if_true, single] at h ⊢; omega
  · by_cases vs : v = ctx.s
    · subst vs
      simp only [single, if_neg ctx.a₁_ne.2.2.2.1.symm, if_neg ctx.b₁_ne.2.2.2.1.symm,
        if_neg ctx.a₂_ne.2.2.2.1.symm, if_neg ctx.b₂_ne.2.2.2.1.symm]; omega
    · rw [if_neg vp, if_neg vs]; omega

theorem le_D₀_of_od {v : V} (hv : ctx.Od₀ v) : 1 + 2 * ctx.sup₀ v ≤ ctx.D₀ v := by
  have h1 := ctx.D₀_odd hv
  have h2 := ctx.pairs_le_D₀ v
  rw [ctx.two_sup₀]; omega

theorem delivers_of_D₀ (h : Delivers G ctx.D₀ r 2) : Delivers G E r 2 := by
  obtain ⟨B, reach, hr⟩ := h
  exact ⟨B, reach_trans (reach_step (hop_step ctx.ps ctx.Ep_ge2)) reach, hr⟩

theorem le_D₀_parts {P₁ P₂ : V → Prop} (h₁ : ∀ v, P₁ v → ctx.Od₀ v) (h₂ : ∀ v, P₂ v → ctx.Od₀ v)
    (disj : ∀ v, P₁ v → ¬ P₂ v) (v : V) :
    onSet P₁ v + onSet P₂ v + single ctx.a₁ 2 v + single ctx.b₁ 2 v +
      single ctx.a₂ 2 v + single ctx.b₂ 2 v ≤ ctx.D₀ v := by
  have hp := ctx.pairs_le_D₀ v
  by_cases p1 : P₁ v
  · have np2 := disj v p1; have o := ctx.D₀_odd (h₁ v p1); simp only [onSet, if_pos p1, if_neg np2]; omega
  · by_cases p2 : P₂ v
    · have o := ctx.D₀_odd (h₂ v p2); simp only [onSet, if_neg p1, if_pos p2]; omega
    · simp only [onSet, if_neg p1, if_neg p2]; omega

theorem le_E_parts {P₁ P₂ : V → Prop} (h₁ : ∀ v, P₁ v → ctx.OdE v) (h₂ : ∀ v, P₂ v → ctx.OdE v)
    (disj : ∀ v, P₁ v → ¬ P₂ v) (v : V) :
    onSet P₁ v + onSet P₂ v + single ctx.a₁ 2 v + single ctx.b₁ 2 v +
      single ctx.a₂ 2 v + single ctx.b₂ 2 v + single ctx.p 2 v ≤ E v := by
  have hp := ctx.pairs_le v
  by_cases p1 : P₁ v
  · have np2 := disj v p1; have ho := h₁ v p1; have o := ctx.odd v ho.1 ho.2.1 ho.2.2.1 ho.2.2.2
    simp only [onSet, if_pos p1, if_neg np2]; omega
  · by_cases p2 : P₂ v
    · have ho := h₂ v p2; have o := ctx.odd v ho.1 ho.2.1 ho.2.2.1 ho.2.2.2
      simp only [onSet, if_neg p1, if_pos p2]; omega
    · simp only [onSet, if_neg p1, if_neg p2]; omega

theorem sup₀_out_eq (R : V → Prop) [DecidablePred R] :
    total G.verts (fun v => if ¬ R v then ctx.sup₀ v else 0) =
      (if ¬ R ctx.a₁ then 1 else 0) + (if ¬ R ctx.b₁ then 1 else 0) +
      (if ¬ R ctx.a₂ then 1 else 0) + (if ¬ R ctx.b₂ then 1 else 0) := by
  have eq1 : total G.verts (fun v => if ¬ R v then ctx.sup₀ v else 0) =
      total G.verts (fun v =>
        (if v = ctx.a₁ then (if ¬ R ctx.a₁ then 1 else 0) else 0) +
        (if v = ctx.b₁ then (if ¬ R ctx.b₁ then 1 else 0) else 0) +
        (if v = ctx.a₂ then (if ¬ R ctx.a₂ then 1 else 0) else 0) +
        (if v = ctx.b₂ then (if ¬ R ctx.b₂ then 1 else 0) else 0)) := by
    refine total_congr fun v _ => ?_
    unfold sup₀
    by_cases rv : R v
    · rw [if_neg (fun h => h rv)]
      have h : ∀ y, (if v = y then if ¬ R y then 1 else 0 else 0) = 0 := fun y => by
        by_cases e : v = y
        · subst e; simp [rv]
        · simp [e]
      rw [h, h, h, h]
    · rw [if_pos rv]
      have h : ∀ y, (if v = y then if ¬ R y then 1 else 0 else 0) = if v = y then 1 else 0 := fun y => by
        by_cases e : v = y
        · subst e; simp [rv]
        · simp [e]
      rw [h, h, h, h]
  rw [eq1, total_add, total_add, total_add,
    total_ite_eq G.nodup (G.complete ctx.a₁), total_ite_eq G.nodup (G.complete ctx.b₁),
    total_ite_eq G.nodup (G.complete ctx.a₂), total_ite_eq G.nodup (G.complete ctx.b₂)]

theorem no_one_exit (ctx : HopFiveCtx G r E) {W : V → Prop} {x₀ u : V} (hx₀ : W x₀) (nr : ¬ W r) (ur : u ≠ r)
    (ex : ∀ a b, W a → G.adj a b → ¬ W b → b = u) : False := by
  obtain ⟨a, b, ha, nb, ab, bu, _⟩ :=
    cutless_of_two (r := r) ctx.conn W u ur ⟨x₀, hx₀⟩ nr (fun _ _ => id)
  exact bu (ex a b ha ab nb)

theorem wins_of_split_D₀ (ctx : HopFiveCtx G r E) {B₁ B₂ : Board V} (hle : ∀ v, B₁ v + B₂ v ≤ ctx.D₀ v)
    (w1 : Can G B₁ (single r 1)) (w2 : Can G B₂ (single r 1)) : Delivers G E r 2 :=
  ctx.delivers_of_D₀ (Can.deliver.1 (((w1.add w2).more hle).less fun v => by
    by_cases vr : v = r <;> simp [addBoard, single, vr]))

theorem wins_of_split_E (ctx : HopFiveCtx G r E) {B₁ B₂ : Board V} (hle : ∀ v, B₁ v + B₂ v ≤ E v)
    (w1 : Can G B₁ (single r 1)) (w2 : Can G B₂ (single r 1)) : Delivers G E r 2 :=
  Can.deliver.1 (((w1.add w2).more hle).less fun v => by
    by_cases vr : v = r <;> simp [addBoard, single, vr])

theorem win_h₁_path (ctx : HopFiveCtx G r E) {P : V → Prop} {x v : V} (xh : G.adj x ctx.h₁) (hv : G.adj ctx.h₁ v)
    (hreach : ReachR G r P v) (nr : ¬ P r) :
    Can G (onSet P ⊞ single ctx.h₁ 1 ⊞ single x 2) (single r 1) := by
  have c2 : Can G (single ctx.h₁ 1 ⊞ single x 2) (single ctx.h₁ 2) :=
    ((Can.refl (G := G) (single ctx.h₁ 1)).add (Can.move xh)).less fun w => by
      by_cases e : w = ctx.h₁ <;> simp [addBoard, single, e]
  exact (((c2.trans (Can.move hv)).left (onSet P)).more fun w => by simp only [addBoard]; omega).trans
    ((hreach.can nr).more fun w => by simp only [addBoard]; omega)

theorem win_h₂_path (ctx : HopFiveCtx G r E) {P : V → Prop} {x v : V} (xh : G.adj x ctx.h₂) (hv : G.adj ctx.h₂ v)
    (hreach : ReachR G r P v) (nr : ¬ P r) :
    Can G (onSet P ⊞ single ctx.h₂ 1 ⊞ single x 2) (single r 1) :=
  ctx.swap.win_h₁_path xh hv hreach nr

theorem win_hub_of_reach (ctx : HopFiveCtx G r E) {P : V → Prop} {x h d a b : V} (ah : G.adj a h) (bh : G.adj b h)
    (hd : G.adj h d) (dr : G.adj d r) (nh : ¬ P h) (hreach : ∃ t, Join G P x t ∧ G.adj t h) :
    Can G (onSet P ⊞ single h 1 ⊞ single a 2 ⊞ single b 2 ⊞ single x 2) (single r 1) := by
  obtain ⟨t, jt, th⟩ := hreach
  have cx : Can G (onSet P ⊞ single x 2) (single h 1) :=
    (go jt th nh).more fun v => by have := Tri.single_two x v; simp only [addBoard]; omega
  have c4 : Can G (onSet P ⊞ single h 1 ⊞ single a 2 ⊞ single b 2 ⊞ single x 2) (single h 4) :=
    ((((cx.add (Can.refl (G := G) (single h 1))).add (Can.move ah)).add (Can.move bh)).more fun v => by
      simp only [addBoard]; omega).less fun v => by by_cases e : v = h <;> simp [addBoard, single, e]
  exact c4.trans (Can.deliver.2 (hub_four_delivers hd dr))

/-- **Helper 1 (`case_two_hubs_3pairs` — Cut 3a on `D₀`):**
    `N(R) ⊆ {h₁, h₂}` with `b₁, a₂, b₂ ∈ R` and `a₁ ∉ R` closes directly on `D₀`! -/
theorem case_two_hubs_3pairs {R : V → Prop} {p₁ q₁ : V}
    (hperm : ∀ v, single p₁ 2 v + single q₁ 2 v = single ctx.a₁ 2 v + single ctx.b₁ 2 v)
    (p₁h₁ : G.adj p₁ ctx.h₁) (q₁h₁ : G.adj q₁ ctx.h₁) (p₁_od : ctx.Od₀ p₁)
    (sub : ∀ v, R v → ctx.Od₀ v ∧ v ≠ ctx.h₁ ∧ v ≠ ctx.h₂)
    (ex : ∀ a b, R a → G.adj a b → ¬ R b → b = ctx.h₁ ∨ b = ctx.h₂)
    (np₁R : ¬ R p₁) (hq₁ : R q₁) (ha₂ : R ctx.a₂) (hb₂ : R ctx.b₂) :
    Delivers G E r 2 := by
  classical
  have nRr : ¬ R r := fun h => (sub r h).1.1 rfl
  have hR_no_r : ∀ v, R v → ¬ G.adj v r := fun v hv vr => by
    rcases ex v r hv vr nRr with e | e
    · exact ctx.h₁r e.symm
    · exact ctx.h₂r e.symm
  let O_out : V → Prop := fun v => ctx.Od₀ v ∧ ¬ R v ∧ v ≠ ctx.h₂
  have hp₁_out : O_out p₁ := ⟨p₁_od, np₁R, fun e => by
    have hp2 : 2 ≤ ctx.D₀ p₁ := by
      have h1 := ctx.pairs_le_D₀ p₁; have hpm := hperm p₁
      simp only [single, if_true] at h1 hpm; omega
    rw [e, ctx.D₀_h₂] at hp2; omega⟩
  have hh₁_out : O_out ctx.h₁ := ⟨ctx.h₁_od₀, fun h => (sub _ h).2.1 rfl, ctx.h₁₂⟩
  -- Branch 1: `p₁` reaches `r` in `O_out` → `p₁` wins in `O_out`, and `R ∪ {h₂}` (`q₁, a₂, b₂, h₂`) wins `d₂`!
  by_cases hp1_esc : ReachR G r O_out p₁
  · have w1 : Can G (onSet O_out ⊞ single p₁ 2) (single r 1) :=
      (hp1_esc.can (fun h => h.1.1 rfl)).more fun v => by have := Tri.single_two p₁ v; simp only [addBoard]; omega
    have hq_h2 := cut_two_reach ctx.conn hq₁ nRr ctx.h₁r (fun a b ha ab nb => (ex a b ha ab nb).symm)
    have w2 := ctx.win_hub_of_reach ctx.a₂h₂ ctx.b₂h₂ ctx.hd₂ ctx.d₂r (fun h => (sub _ h).2.2 rfl) hq_h2
    refine ctx.wins_of_split_D₀ (fun v => ?_) w1 w2
    have hle := ctx.le_D₀_parts (P₁ := O_out) (P₂ := fun t => R t ∨ t = ctx.h₂)
      (fun _ h => h.1) (fun t ht => ht.elim (fun h => (sub t h).1) (fun e => e ▸ ctx.h₂_od₀))
      (fun t ht h2 => h2.elim ht.2.1 ht.2.2) v
    have hon : onSet R v + single ctx.h₂ 1 v ≤ onSet (fun t => R t ∨ t = ctx.h₂) v := by
      by_cases rv : R v
      · simp [onSet, single, rv, (sub v rv).2.2]
      · by_cases eh : v = ctx.h₂
        · subst v; simp [onSet, single, rv]
        · simp [onSet, single, rv, eh]
    have hpm := hperm v; simp only [addBoard] at *; omega
  -- Branch 2: `p₁` (hence `h₁`!) does NOT reach `r` in `O_out`.
  -- By `escape_of_three_pairs` (`Z = {d₁, d₂, h₁, h₂}`, `|Z| ≤ 4`), `h₂` reaches `r` in `O_out \ {h₁}`!
  have nh1_esc : ¬ ReachR G r O_out ctx.h₁ := fun hr => hp1_esc (hr.step hp₁_out p₁h₁)
  let Z : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂
  have hZr : ¬ Z r := by
    rintro (e | e | e | e)
    · exact ctx.d₁_ne_r e.symm
    · exact ctx.d₂_ne_r e.symm
    · exact ctx.h₁r e.symm
    · exact ctx.h₂r e.symm
  have hZ5 : sites G Z ≤ 5 := by
    change sites G (fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂) ≤ 5
    have s1 := sites_or (G := G) (fun v => v = ctx.d₁) (fun v => v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂)
    have s2 := sites_or (G := G) (fun v => v = ctx.d₂) (fun v => v = ctx.h₁ ∨ v = ctx.h₂)
    have s3 := sites_or (G := G) (fun v => v = ctx.h₁) (fun v => v = ctx.h₂)
    simp only [sites_eq] at s1 s2 s3; omega
  obtain ⟨z, hz, ⟨u, hu, uz⟩, hzr | ⟨v0, ov0, zv0, ⟨w0, jw0, w0r⟩⟩⟩ :=
    escape_of_three_pairs ctx.up hZr hZ5
      (fun v hv => ⟨(sub v hv).1.1, by
        rintro (rfl | rfl | rfl | rfl)
        · exact (sub _ hv).1.2.1 rfl
        · exact (sub _ hv).1.2.2 rfl
        · exact (sub _ hv).2.1 rfl
        · exact (sub _ hv).2.2 rfl⟩)
      hq₁ (fun a b ha ab nb => (ex a b ha ab nb).elim (fun e => .inr (.inr (.inl e))) (fun e => .inr (.inr (.inr e))))
  · have nRz : ¬ R z := fun rz => by
      rcases hz with rfl | rfl | rfl | rfl
      · exact (sub _ rz).1.2.1 rfl
      · exact (sub _ rz).1.2.2 rfl
      · exact (sub _ rz).2.1 rfl
      · exact (sub _ rz).2.2 rfl
    rcases ex u z hu uz nRz with ez | ez
    · exact absurd (ez ▸ hzr) ctx.h₁_nr
    · exact absurd (ez ▸ hzr) ctx.h₂_nr
  · have nRz : ¬ R z := fun rz => by
      rcases hz with rfl | rfl | rfl | rfl
      · exact (sub _ rz).1.2.1 rfl
      · exact (sub _ rz).1.2.2 rfl
      · exact (sub _ rz).2.1 rfl
      · exact (sub _ rz).2.2 rfl
    have nRv0 : ¬ R v0 := fun rv0 => by
      have rw0 : R w0 := jw0.stay rv0 fun a b ha ab ob => Classical.byContradiction fun nb => by
        rcases ex a b ha ab nb with eb | eb
        · exact ob.2 (.inr (.inr (.inl eb)))
        · exact ob.2 (.inr (.inr (.inr eb)))
      exact hR_no_r w0 rw0 w0r
    let O_clean : V → Prop := fun t => O_out t ∧ t ≠ ctx.h₁
    have oz_clean : ∀ t, (t ≠ r ∧ ¬ Z t) → ¬ R t → O_clean t := fun t ⟨tr, nzt⟩ nrt =>
      ⟨⟨⟨tr, fun e => nzt (.inl e), fun e => nzt (.inr (.inl e))⟩, nrt, fun e => nzt (.inr (.inr (.inr e)))⟩,
        fun e => nzt (.inr (.inr (.inl e)))⟩
    have stay_nR : ∀ t, Join G (fun a => a ≠ r ∧ ¬ Z a) v0 t → ¬ R t := fun t jt rt => by
      have rw0 : R w0 := (jt.symm.trans jw0).stay rt fun a b ha ab ob => Classical.byContradiction fun nb => by
        rcases ex a b ha ab nb with eb | eb
        · exact ob.2 (.inr (.inr (.inl eb)))
        · exact ob.2 (.inr (.inr (.inr eb)))
      exact hR_no_r w0 rw0 w0r
    have lift : ∀ {t}, (jt : Join G (fun a => a ≠ r ∧ ¬ Z a) v0 t) → Join G O_clean v0 t := by
      intro t jt
      induction jt with
      | refl _ => exact .refl (oz_clean v0 ov0 nRv0)
      | @tail a b j' ab ob ih => exact ih.tail ab (oz_clean b ob (stay_nR b (j'.tail ab ob)))
    have hr_clean : ReachR G r O_clean v0 := ⟨w0, lift jw0, w0r⟩
    have zh2 : z = ctx.h₂ := (ex u z hu uz nRz).resolve_left fun ez =>
      nh1_esc (ReachR.step hh₁_out (ez ▸ zv0) ⟨w0, (lift jw0).mono fun _ h => h.1, w0r⟩)
    rw [zh2] at zv0
    -- `a₂(2) + h₂(1) → O_clean → r(1)` AND `b₂ → R → h₁ + p₁, q₁, h₁ → h₁(4) → d₁(2) → r(1)`!
    have w1 := ctx.win_h₂_path ctx.a₂h₂ zv0 hr_clean (fun h => h.1.1.1 rfl)
    have hb2_h1 := cut_two_reach ctx.conn hb₂ nRr ctx.h₂r ex
    have w2 := ctx.win_hub_of_reach p₁h₁ q₁h₁ ctx.hd₁ ctx.d₁r (fun h => (sub _ h).2.1 rfl) hb2_h1
    refine ctx.wins_of_split_D₀ (fun v => ?_) w1 w2
    have hle := ctx.le_D₀_parts (P₁ := fun t => O_clean t ∨ t = ctx.h₂) (P₂ := fun t => R t ∨ t = ctx.h₁)
      (fun t ht => ht.elim (fun h => h.1.1) (fun e => e ▸ ctx.h₂_od₀))
      (fun t ht => ht.elim (fun h => (sub t h).1) (fun e => e ▸ ctx.h₁_od₀))
      (fun t ht h2 => ht.elim (fun ho => h2.elim ho.1.2.1 ho.2)
        (fun e => h2.elim (fun rt => (sub t rt).2.2 e) (fun e' => ctx.h₁₂ (e'.symm.trans e)))) v
    have hon1 : onSet O_clean v + single ctx.h₂ 1 v ≤ onSet (fun t => O_clean t ∨ t = ctx.h₂) v := by
      by_cases ov : O_clean v
      · simp [onSet, single, ov, ov.1.2.2]
      · by_cases eh : v = ctx.h₂
        · subst v; simp [onSet, single, ov]
        · simp [onSet, single, ov, eh]
    have hon2 : onSet R v + single ctx.h₁ 1 v ≤ onSet (fun t => R t ∨ t = ctx.h₁) v := by
      by_cases rv : R v
      · simp [onSet, single, rv, (sub v rv).2.1]
      · by_cases eh : v = ctx.h₁
        · subst v; simp [onSet, single, rv]
        · simp [onSet, single, rv, eh]
    have hpm := hperm v; simp only [addBoard] at *; omega

/-- **Helper 2 (`case_two_hubs_4pairs` — Cut 3b on `D₀`):**
    `N(R) ⊆ {h₁, h₂}` with `a₁, b₁, a₂, b₂ ∈ R` closes directly on `D₀`! -/
theorem case_two_hubs_4pairs {R : V → Prop}
    (sub : ∀ v, R v → ctx.Od₀ v ∧ v ≠ ctx.h₁ ∧ v ≠ ctx.h₂)
    (ex : ∀ a b, R a → G.adj a b → ¬ R b → b = ctx.h₁ ∨ b = ctx.h₂)
    (ha₁ : R ctx.a₁) (hb₁ : R ctx.b₁) (ha₂ : R ctx.a₂) (hb₂ : R ctx.b₂) :
    Delivers G E r 2 := by
  classical
  have nRr : ¬ R r := fun h => (sub r h).1.1 rfl
  have hR_no_r : ∀ v, R v → ¬ G.adj v r := fun v hv vr => by
    rcases ex v r hv vr nRr with e | e
    · exact ctx.h₁r e.symm
    · exact ctx.h₂r e.symm
  let Z : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂
  have hZr : ¬ Z r := by
    rintro (e | e | e | e)
    · exact ctx.d₁_ne_r e.symm
    · exact ctx.d₂_ne_r e.symm
    · exact ctx.h₁r e.symm
    · exact ctx.h₂r e.symm
  have hZ5 : sites G Z ≤ 5 := by
    change sites G (fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂) ≤ 5
    have s1 := sites_or (G := G) (fun v => v = ctx.d₁) (fun v => v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂)
    have s2 := sites_or (G := G) (fun v => v = ctx.d₂) (fun v => v = ctx.h₁ ∨ v = ctx.h₂)
    have s3 := sites_or (G := G) (fun v => v = ctx.h₁) (fun v => v = ctx.h₂)
    simp only [sites_eq] at s1 s2 s3; omega
  obtain ⟨z, hz, ⟨u, hu, uz⟩, hzr | ⟨v0, ov0, zv0, ⟨w0, jw0, w0r⟩⟩⟩ :=
    escape_of_three_pairs ctx.up hZr hZ5
      (fun v hv => ⟨(sub v hv).1.1, by
        rintro (rfl | rfl | rfl | rfl)
        · exact (sub _ hv).1.2.1 rfl
        · exact (sub _ hv).1.2.2 rfl
        · exact (sub _ hv).2.1 rfl
        · exact (sub _ hv).2.2 rfl⟩)
      ha₁ (fun a b ha ab nb => (ex a b ha ab nb).elim (fun e => .inr (.inr (.inl e))) (fun e => .inr (.inr (.inr e))))
  · have nRz : ¬ R z := fun rz => by
      rcases hz with rfl | rfl | rfl | rfl
      · exact (sub _ rz).1.2.1 rfl
      · exact (sub _ rz).1.2.2 rfl
      · exact (sub _ rz).2.1 rfl
      · exact (sub _ rz).2.2 rfl
    rcases ex u z hu uz nRz with ez | ez
    · exact absurd (ez ▸ hzr) ctx.h₁_nr
    · exact absurd (ez ▸ hzr) ctx.h₂_nr
  · have nRz : ¬ R z := fun rz => by
      rcases hz with rfl | rfl | rfl | rfl
      · exact (sub _ rz).1.2.1 rfl
      · exact (sub _ rz).1.2.2 rfl
      · exact (sub _ rz).2.1 rfl
      · exact (sub _ rz).2.2 rfl
    have nRv0 : ¬ R v0 := fun rv0 => by
      have rw0 : R w0 := jw0.stay rv0 fun a b ha ab ob => Classical.byContradiction fun nb => by
        rcases ex a b ha ab nb with eb | eb
        · exact ob.2 (.inr (.inr (.inl eb)))
        · exact ob.2 (.inr (.inr (.inr eb)))
      exact hR_no_r w0 rw0 w0r
    let O_clean : V → Prop := fun t => ctx.Od₀ t ∧ ¬ R t ∧ t ≠ ctx.h₁ ∧ t ≠ ctx.h₂
    have oz_clean : ∀ t, (t ≠ r ∧ ¬ Z t) → ¬ R t → O_clean t := fun t ⟨tr, nzt⟩ nrt =>
      ⟨⟨tr, fun e => nzt (.inl e), fun e => nzt (.inr (.inl e))⟩, nrt,
        fun e => nzt (.inr (.inr (.inl e))), fun e => nzt (.inr (.inr (.inr e)))⟩
    have stay_nR : ∀ t, Join G (fun a => a ≠ r ∧ ¬ Z a) v0 t → ¬ R t := fun t jt rt => by
      have rw0 : R w0 := (jt.symm.trans jw0).stay rt fun a b ha ab ob => Classical.byContradiction fun nb => by
        rcases ex a b ha ab nb with eb | eb
        · exact ob.2 (.inr (.inr (.inl eb)))
        · exact ob.2 (.inr (.inr (.inr eb)))
      exact hR_no_r w0 rw0 w0r
    have lift : ∀ {t}, (jt : Join G (fun a => a ≠ r ∧ ¬ Z a) v0 t) → Join G O_clean v0 t := by
      intro t jt
      induction jt with
      | refl _ => exact .refl (oz_clean v0 ov0 nRv0)
      | @tail a b j' ab ob ih => exact ih.tail ab (oz_clean b ob (stay_nR b (j'.tail ab ob)))
    have hr_clean : ReachR G r O_clean v0 := ⟨w0, lift jw0, w0r⟩
    rcases ex u z hu uz nRz with ez | ez
    · rw [ez] at zv0
      have w1 := ctx.win_h₁_path ctx.a₁h₁ zv0 hr_clean (fun h => h.1.1 rfl)
      have hb1_h2 := cut_two_reach ctx.conn hb₁ nRr ctx.h₁r (fun a b ha ab nb => (ex a b ha ab nb).symm)
      have w2 := ctx.win_hub_of_reach ctx.a₂h₂ ctx.b₂h₂ ctx.hd₂ ctx.d₂r (fun h => (sub _ h).2.2 rfl) hb1_h2
      refine ctx.wins_of_split_D₀ (fun v => ?_) w1 w2
      have hle := ctx.le_D₀_parts (P₁ := fun t => O_clean t ∨ t = ctx.h₁) (P₂ := fun t => R t ∨ t = ctx.h₂)
        (fun t ht => ht.elim (fun h => h.1) (fun e => e ▸ ctx.h₁_od₀))
        (fun t ht => ht.elim (fun h => (sub t h).1) (fun e => e ▸ ctx.h₂_od₀))
        (fun t ht h2 => ht.elim (fun ho => h2.elim ho.2.1 ho.2.2.2)
          (fun e => h2.elim (fun rt => (sub t rt).2.1 e) (fun e' => ctx.h₁₂ (e.symm.trans e')))) v
      have hon1 : onSet O_clean v + single ctx.h₁ 1 v ≤ onSet (fun t => O_clean t ∨ t = ctx.h₁) v := by
        by_cases ov : O_clean v
        · simp [onSet, single, ov, ov.2.2.1]
        · by_cases eh : v = ctx.h₁
          · subst v; simp [onSet, single, ov]
          · simp [onSet, single, ov, eh]
      have hon2 : onSet R v + single ctx.h₂ 1 v ≤ onSet (fun t => R t ∨ t = ctx.h₂) v := by
        by_cases rv : R v
        · simp [onSet, single, rv, (sub v rv).2.2]
        · by_cases eh : v = ctx.h₂
          · subst v; simp [onSet, single, rv]
          · simp [onSet, single, rv, eh]
      simp only [addBoard] at *; omega
    · rw [ez] at zv0
      have w1 := ctx.win_h₂_path ctx.a₂h₂ zv0 hr_clean (fun h => h.1.1 rfl)
      have hb2_h1 := cut_two_reach ctx.conn hb₂ nRr ctx.h₂r ex
      have w2 := ctx.win_hub_of_reach ctx.a₁h₁ ctx.b₁h₁ ctx.hd₁ ctx.d₁r (fun h => (sub _ h).2.1 rfl) hb2_h1
      refine ctx.wins_of_split_D₀ (fun v => ?_) w1 w2
      have hle := ctx.le_D₀_parts (P₁ := fun t => O_clean t ∨ t = ctx.h₂) (P₂ := fun t => R t ∨ t = ctx.h₁)
        (fun t ht => ht.elim (fun h => h.1) (fun e => e ▸ ctx.h₂_od₀))
        (fun t ht => ht.elim (fun h => (sub t h).1) (fun e => e ▸ ctx.h₁_od₀))
        (fun t ht h2 => ht.elim (fun ho => h2.elim ho.2.1 ho.2.2.1)
          (fun e => h2.elim (fun rt => (sub t rt).2.2 e) (fun e' => ctx.h₁₂ (e'.symm.trans e)))) v
      have hon1 : onSet O_clean v + single ctx.h₂ 1 v ≤ onSet (fun t => O_clean t ∨ t = ctx.h₂) v := by
        by_cases ov : O_clean v
        · simp [onSet, single, ov, ov.2.2.2]
        · by_cases eh : v = ctx.h₂
          · subst v; simp [onSet, single, ov]
          · simp [onSet, single, ov, eh]
      have hon2 : onSet R v + single ctx.h₁ 1 v ≤ onSet (fun t => R t ∨ t = ctx.h₁) v := by
        by_cases rv : R v
        · simp [onSet, single, rv, (sub v rv).2.1]
        · by_cases eh : v = ctx.h₁
          · subst v; simp [onSet, single, rv]
          · simp [onSet, single, rv, eh]
      simp only [addBoard] at *; omega

/-- **Helper 3 (`case_d₁_h₂` — Cut C on `D₀`):**
    `N(R) ⊆ {d₁, h₂}` with `a₁, b₁, a₂, b₂, h₁ ∈ R`, `R ∩ {r, d₁, d₂, h₂} = ∅`. -/
theorem case_d₁_h₂ {R : V → Prop}
    (sub : ∀ v, R v → ctx.Od₀ v ∧ v ≠ ctx.h₂)
    (ex : ∀ a b, R a → G.adj a b → ¬ R b → b = ctx.d₁ ∨ b = ctx.h₂)
    (ha₁ : R ctx.a₁) (hb₁ : R ctx.b₁) (ha₂ : R ctx.a₂) (hb₂ : R ctx.b₂) (hh₁ : R ctx.h₁) :
    Delivers G E r 2 := by
  classical
  have nRr : ¬ R r := fun h => (sub r h).1.1 rfl
  have hR_no_r : ∀ v, R v → ¬ G.adj v r := fun v hv vr => by
    rcases ex v r hv vr nRr with e | e
    · exact ctx.d₁_ne_r e.symm
    · exact ctx.h₂r e.symm
  let R' : V → Prop := fun v => R v ∧ v ≠ ctx.h₁
  -- First, any pair `x ∈ R'` together with `a₁, b₁, h₁` wins `d₁(2) → r(1)` inside `R`!
  have win_R_d1 : ∀ {x : V}, R' x →
      Can G (onSet R ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2 ⊞ single x 2) (single r 1) := by
    intro x hx
    by_cases xh1 : ∃ t, Join G R' x t ∧ G.adj t ctx.h₁
    · exact (ctx.win_hub_of_reach ctx.a₁h₁ ctx.b₁h₁ ctx.hd₁ ctx.d₁r (fun h => h.2 rfl) xh1).more fun v => by
        have hon : onSet R' v + single ctx.h₁ 1 v ≤ onSet R v := by
          by_cases rv : R v
          · by_cases eh : v = ctx.h₁
            · subst v; simp [onSet, single, R', rv]
            · simp [onSet, single, R', rv, eh]
          · have nh : v ≠ ctx.h₁ := fun e => rv (e ▸ hh₁)
            simp [onSet, single, R', rv, nh]
        simp only [addBoard]; omega
    · by_cases xd1 : ∃ t, Join G R' x t ∧ G.adj t ctx.d₁
      · obtain ⟨t, jt, td1⟩ := xd1
        have cx : Can G (onSet R' ⊞ single x 2) (single ctx.d₁ 1) :=
          (go jt td1 (fun h => (sub _ h.1).1.2.1 rfl)).more fun v => by have := Tri.single_two x v; simp only [addBoard]; omega
        have ca : Can G (single ctx.h₁ 1 ⊞ single ctx.a₁ 2) (single ctx.d₁ 1) :=
          (((Can.refl (single ctx.h₁ 1)).add (Can.move ctx.a₁h₁)).less fun v => by
            by_cases e : v = ctx.h₁ <;> simp [addBoard, single, e]).trans (Can.move ctx.hd₁)
        refine (LeafFiveProof.can_join_door ctx.d₁r cx ca).more fun v => ?_
        have hon : onSet R' v + single ctx.h₁ 1 v ≤ onSet R v := by
          by_cases rv : R v
          · by_cases eh : v = ctx.h₁
            · subst v; simp [onSet, single, R', rv]
            · simp [onSet, single, R', rv, eh]
          · have nh : v ≠ ctx.h₁ := fun e => rv (e ▸ hh₁)
            simp [onSet, single, R', rv, nh]
        simp only [addBoard]; omega
      · exfalso
        let Cx : V → Prop := Join G R' x
        refine ctx.no_one_exit (W := Cx) (x₀ := x) (u := ctx.h₂) (.refl hx) (fun h => nRr h.last.1) ctx.h₂r fun a b ha ab nb => ?_
        by_cases rb : R b
        · by_cases bh1 : b = ctx.h₁
          · exact absurd ⟨a, ha, bh1 ▸ ab⟩ xh1
          · exact absurd (ha.tail ab ⟨rb, bh1⟩) nb
        · exact (ex a b ha.last.1 ab rb).resolve_left fun e => xd1 ⟨a, ha, e ▸ ab⟩
  let O_out : V → Prop := fun v => ctx.Od₀ v ∧ ¬ R v ∧ v ≠ ctx.h₂
  -- Branch 1: `h₂` reaches `r` in `O_out` → `a₂(2) + h₂(1) → O_out → r(1)` + `win_R_d1(b₂)` on `D₀`!
  by_cases h2_esc : ∃ v, O_out v ∧ G.adj ctx.h₂ v ∧ ReachR G r O_out v
  · obtain ⟨v, ov, hv, hr⟩ := h2_esc
    have w1 := ctx.win_h₂_path ctx.a₂h₂ hv hr (fun h => h.1.1 rfl)
    have w2 := win_R_d1 ⟨hb₂, ctx.b₂_ne.2.2.2.2.1⟩
    refine ctx.wins_of_split_D₀ (fun w => ?_) w1 w2
    have hle := ctx.le_D₀_parts (P₁ := fun t => O_out t ∨ t = ctx.h₂) (P₂ := R)
      (fun t ht => ht.elim (fun h => h.1) (fun e => e ▸ ctx.h₂_od₀)) (fun t ht => (sub t ht).1)
      (fun t ht rt => ht.elim (fun h => h.2.1 rt) (fun e => (sub t rt).2 e)) w
    have hon : onSet O_out w + single ctx.h₂ 1 w ≤ onSet (fun t => O_out t ∨ t = ctx.h₂) w := by
      by_cases ow : O_out w
      · simp [onSet, single, ow, ow.2.2]
      · by_cases eh : w = ctx.h₂
        · subst w; simp [onSet, single, ow]
        · simp [onSet, single, ow, eh]
    simp only [addBoard] at *; omega
  -- Branch 2: `h₂` does NOT reach `r` in `O_out`. Let `K := {t ∈ O_out | ¬ ReachR G r O_out t}`!
  let K : V → Prop := fun t => O_out t ∧ ¬ ReachR G r O_out t
  have h2_to_K : ∀ b, G.adj ctx.h₂ b → ¬ R b → b ≠ ctx.d₁ → b ≠ ctx.d₂ → K b := fun b hb nRb bd1 bd2 => by
    have br : b ≠ r := fun e => ctx.h₂_nr (e ▸ hb)
    have bh2 : b ≠ ctx.h₂ := fun e => G.irrefl _ (e ▸ hb)
    have ob : O_out b := ⟨⟨br, bd1, bd2⟩, nRb, bh2⟩
    exact ⟨ob, fun hr => h2_esc ⟨b, ob, hb, hr⟩⟩
  have K_ex : ∀ a b, K a → G.adj a b → ¬ K b → b = ctx.d₁ ∨ b = ctx.d₂ ∨ b = ctx.h₂ := fun a b ka ab nkb => by
    have br : b ≠ r := fun e => ka.2 ⟨a, .refl ka.1, e ▸ ab⟩
    by_cases bd1 : b = ctx.d₁; · exact .inl bd1
    by_cases bd2 : b = ctx.d₂; · exact .inr (.inl bd2)
    by_cases bh2 : b = ctx.h₂; · exact .inr (.inr bh2)
    exfalso
    by_cases rb : R b
    · rcases ex b a rb (G.symm ab) ka.1.2.1 with e | e
      · exact ka.1.1.2.1 e
      · exact ka.1.2.2 e
    · have ob : O_out b := ⟨⟨br, bd1, bd2⟩, rb, bh2⟩
      exact ka.2 ((Classical.byContradiction fun n => nkb ⟨ob, n⟩).step ka.1 ab)
  -- Since `p ~ s`, `p, s ∉ {d₁, h₂}`, and `N(R) ⊆ {d₁, h₂}`, we have `p ∈ R ↔ s ∈ R`!
  have hp_iff_s : R ctx.p ↔ R ctx.s := by
    constructor
    · intro rp; exact Classical.byContradiction fun ns => by
        rcases ex ctx.p ctx.s rp ctx.ps ns with e | e
        · exact ctx.sd₁ e
        · exact ctx.sh₂ e
    · intro rs; exact Classical.byContradiction fun np => by
        rcases ex ctx.s ctx.p rs (G.symm ctx.ps) np with e | e
        · exact ctx.p_ne.2.1 e
        · exact ctx.p_ne.2.2.2.2.2 e
  by_cases hsR : R ctx.s
  · -- **Subcase C2 (`p, s ∈ R`):** Run `menger_cap` (`k = 3`) in `R \ {s}` from `{a₁, b₁, p}` to `{d₁ (2), h₂ (1)}`!
    have hpR : R ctx.p := hp_iff_s.2 hsR
    let Pass : V → Prop := fun v => R v ∧ v ≠ ctx.s
    let Sink : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.h₂
    let sup1 : V → Nat := fun v => (if v = ctx.a₁ then 1 else 0) + (if v = ctx.b₁ then 1 else 0) + (if v = ctx.p then 1 else 0)
    have hsup10 : ∀ v, Sink v → sup1 v = 0 := by
      rintro v (rfl | rfl)
      · simp [sup1, ctx.a₁_ne.2.1.symm, ctx.b₁_ne.2.1.symm, ctx.p_ne.2.1.symm]
      · simp [sup1, ctx.a₁_ne.2.2.2.2.2.symm, ctx.b₁_ne.2.2.2.2.2.symm, ctx.p_ne.2.2.2.2.2.symm]
    rcases menger_cap (G := G) sup1 (fun w => if w = ctx.d₁ then 2 else 1) Pass Sink 3 hsup10 with
        ⟨m, madj, mstop, mhit, mcap, mbal⟩ | ⟨X, nX, sm⟩
    · have h2s : ∀ v, 2 * sup1 v = single ctx.a₁ 2 v + single ctx.b₁ 2 v + single ctx.p 2 v := fun v => by
        unfold sup1 single
        have f : ∀ (p : Prop) [Decidable p], 2 * (if p then 1 else 0) = if p then 2 else 0 := fun p _ => by split <;> rfl
        rw [Nat.mul_add, Nat.mul_add, f, f, f]
      have hcan := can_of_menger_cap (B := onSet Pass ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2 ⊞ single ctx.p 2)
        madj mstop mbal fun v hv => by
          rw [h2s v]
          by_cases pv : Pass v
          · simp only [if_pos pv, addBoard, onSet]; omega
          · simp only [if_neg pv, addBoard, onSet]; omega
      have hsum : into G m ctx.d₁ + into G m ctx.h₂ = 3 := by
        have eq1 : total G.verts (fun v => if Sink v then into G m v else 0) =
            total G.verts (fun v => (if v = ctx.d₁ then into G m ctx.d₁ else 0) + (if v = ctx.h₂ then into G m ctx.h₂ else 0)) := by
          refine total_congr fun v _ => ?_
          by_cases e1 : v = ctx.d₁
          · subst v; simp [Sink, ctx.h₂d₁.symm]
          · by_cases e2 : v = ctx.h₂
            · subst v; simp [Sink, ctx.h₂d₁]
            · simp [Sink, e1, e2]
        rw [total_add, total_ite_eq G.nodup (G.complete ctx.d₁), total_ite_eq G.nodup (G.complete ctx.h₂)] at eq1
        rw [← eq1]; exact (total_congr fun v _ => by by_cases e : Sink v <;> simp [e]).trans mhit
      have cd1 : into G m ctx.d₁ ≤ 2 := by have := mcap ctx.d₁ (.inl rfl); simp at this; exact this
      have ch2 : into G m ctx.h₂ ≤ 1 := by have := mcap ctx.h₂ (.inr rfl); simp [ctx.h₂d₁] at this; exact this
      have hd1_2 : into G m ctx.d₁ = 2 := by omega
      have hh2_1 : into G m ctx.h₂ = 1 := by omega
      have c_end : Can G (single ctx.h₂ 1 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2 ⊞
          (fun v => if Sink v then (onSet Pass ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2 ⊞ single ctx.p 2) v + into G m v else 0))
          (single r 2) := by
        have w1 : Can G (single ctx.d₁ 2) (single r 1) := Can.move ctx.d₁r
        have w2 : Can G (single ctx.h₂ 2 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2) (single r 1) :=
          (((((Can.refl (G := G) (single ctx.h₂ 2)).add (Can.move ctx.a₂h₂)).add (Can.move ctx.b₂h₂)).more fun v => by
            simp only [addBoard]; omega).less fun v => by
            by_cases e : v = ctx.h₂ <;> simp [addBoard, single, e]).trans (Can.deliver.2 (hub_four_delivers ctx.hd₂ ctx.d₂r))
        refine ((w1.add w2).more fun v => ?_).less fun v => by by_cases vr : v = r <;> simp [addBoard, single, vr]
        by_cases e1 : v = ctx.d₁
        · subst v; simp [Sink, addBoard, single, ctx.h₂d₁.symm, hd1_2]; omega
        · by_cases e2 : v = ctx.h₂
          · subst v; simp [Sink, addBoard, single, ctx.h₂d₁, hh2_1]; omega
          · simp [Sink, addBoard, single, e1, e2]
      refine Can.deliver.1 (((hcan.left (single ctx.h₂ 1 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2)).trans
        (c_end.more fun v => by by_cases sv : Sink v <;> simp only [addBoard, sv, if_pos, if_neg] <;> omega)).more fun v => ?_)
      have hle := ctx.le_E_parts (P₁ := Pass) (P₂ := fun t => t = ctx.h₂)
        (fun t ht => ⟨(sub t ht.1).1.1, (sub t ht.1).1.2.1, (sub t ht.1).1.2.2, ht.2⟩)
        (fun t ht => ht ▸ ctx.h₂_odE) (fun t ht e => (sub t ht.1).2 e) v
      have hon : single ctx.h₂ 1 v = onSet (fun t => t = ctx.h₂) v := by by_cases e : v = ctx.h₂ <;> simp [single, onSet, e]
      simp only [addBoard] at *; omega
    · -- Cut `X` from failed `k = 3` flow: `sup_out(X) + CostX ≤ 2`!
      have nXd1 : ¬ X ctx.d₁ := fun h => nX ctx.d₁ h (.inl rfl)
      have nXh2 : ¬ X ctx.h₂ := fun h => nX ctx.h₂ h (.inr rfl)
      have hsup_eq : total G.verts (fun v => if ¬ X v then sup1 v else 0) =
          (if ¬ X ctx.a₁ then 1 else 0) + (if ¬ X ctx.b₁ then 1 else 0) + (if ¬ X ctx.p then 1 else 0) := by
        have eq1 : total G.verts (fun v => if ¬ X v then sup1 v else 0) =
            total G.verts (fun v =>
              (if v = ctx.a₁ then (if ¬ X ctx.a₁ then 1 else 0) else 0) +
              (if v = ctx.b₁ then (if ¬ X ctx.b₁ then 1 else 0) else 0) +
              (if v = ctx.p then (if ¬ X ctx.p then 1 else 0) else 0)) := by
          refine total_congr fun v _ => ?_
          unfold sup1
          by_cases xv : X v
          · rw [if_neg (fun h => h xv)]
            have f : ∀ y, (if v = y then if ¬ X y then 1 else 0 else 0) = 0 := fun y => by
              by_cases e : v = y
              · subst e; simp [xv]
              · simp [e]
            rw [f, f, f]
          · rw [if_pos xv]
            have f : ∀ y, (if v = y then if ¬ X y then 1 else 0 else 0) = if v = y then 1 else 0 := fun y => by
              by_cases e : v = y
              · subst e; simp [xv]
              · simp [e]
            rw [f, f, f]
        rw [eq1, total_add, total_add, total_ite_eq G.nodup (G.complete ctx.a₁),
          total_ite_eq G.nodup (G.complete ctx.b₁), total_ite_eq G.nodup (G.complete ctx.p)]
      let CostX : V → Nat := fun w => if ¬ X w ∧ ∃ u, X u ∧ G.adj u w then
        (if Sink w then (if w = ctx.d₁ then 2 else 1) else if Pass w then 1 else 0) else 0
      have hsm : total G.verts (fun v => if ¬ X v then sup1 v else 0) + total G.verts CostX ≤ 2 :=
        add_lt_of_eq_hf
          (total_congr fun v _ => by by_cases c : ¬ X v <;> simp [c])
          (total_congr fun w _ => by
            dsimp only [CostX]
            by_cases c1 : ¬ X w ∧ ∃ u, X u ∧ G.adj u w
            · rw [if_pos c1, if_pos c1]
              by_cases c2 : Sink w
              · rw [if_pos c2, if_pos c2]
              · rw [if_neg c2, if_neg c2]
                by_cases c3 : Pass w <;> simp [c3]
            · rw [if_neg c1, if_neg c1]) sm
      let Sx : V → Prop := fun w => ¬ X w ∧ Pass w ∧ ∃ u, X u ∧ G.adj u w
      have hSx_le : sites G Sx + (if ∃ u, X u ∧ G.adj u ctx.d₁ then 2 else 0) +
          (if ∃ u, X u ∧ G.adj u ctx.h₂ then 1 else 0) ≤ total G.verts CostX := by
        have := total_le_total (xs := G.verts)
          (f := fun w => (if Sx w then 1 else 0) +
            (if w = ctx.d₁ then (if ∃ u, X u ∧ G.adj u ctx.d₁ then 2 else 0) else 0) +
            (if w = ctx.h₂ then (if ∃ u, X u ∧ G.adj u ctx.h₂ then 1 else 0) else 0))
          (g := CostX) fun w _ => by
            by_cases e1 : w = ctx.d₁
            · subst w
              have ns : ¬ Sx ctx.d₁ := fun h => (sub _ h.2.1.1).1.2.1 rfl
              rw [if_neg ns, if_pos rfl, if_neg ctx.h₂d₁.symm]
              by_cases hex : ∃ u, X u ∧ G.adj u ctx.d₁
              · rw [if_pos hex]; dsimp only [CostX]
                rw [if_pos ⟨nXd1, hex⟩, if_pos (Or.inl rfl : Sink ctx.d₁), if_pos rfl]; omega
              · rw [if_neg hex]; omega
            · by_cases e2 : w = ctx.h₂
              · subst w
                have ns : ¬ Sx ctx.h₂ := fun h => (sub _ h.2.1.1).2 rfl
                rw [if_neg ns, if_neg e1, if_pos rfl]
                by_cases hex : ∃ u, X u ∧ G.adj u ctx.h₂
                · rw [if_pos hex]; dsimp only [CostX]
                  rw [if_pos ⟨nXh2, hex⟩, if_pos (Or.inr rfl : Sink ctx.h₂), if_neg ctx.h₂d₁]; omega
                · rw [if_neg hex]; omega
              · simp only [if_neg e1, if_neg e2, Nat.add_zero]
                by_cases hsx : Sx w
                · rw [if_pos hsx]; dsimp only [CostX]
                  have nSw : ¬ Sink w := by rintro (rfl | rfl); exact e1 rfl; exact e2 rfl
                  rw [if_pos ⟨hsx.1, hsx.2.2⟩, if_neg nSw, if_pos hsx.2.1]; omega
                · rw [if_neg hsx]; omega
        rw [total_add, total_add, ← sites_eq_total_hf, total_ite_eq G.nodup (G.complete ctx.d₁),
          total_ite_eq G.nodup (G.complete ctx.h₂)] at this
        exact this
      let X' : V → Prop := fun v => Pass v ∧ X v
      have hhas : X' ctx.a₁ ∨ X' ctx.b₁ ∨ X' ctx.p := by
        by_cases h1 : X ctx.a₁; · exact .inl ⟨⟨ha₁, ctx.a₁_ne.2.2.2.1⟩, h1⟩
        by_cases h2 : X ctx.b₁; · exact .inr (.inl ⟨⟨hb₁, ctx.b₁_ne.2.2.2.1⟩, h2⟩)
        by_cases h3 : X ctx.p; · exact .inr (.inr ⟨⟨hpR, ctx.ps_ne⟩, h3⟩)
        rw [if_pos h1, if_pos h2, if_pos h3] at hsup_eq; omega
      obtain ⟨x₀, hx₀⟩ : ∃ x₀, X' x₀ := by rcases hhas with h | h | h <;> exact ⟨_, h⟩
      -- Helper: any nonempty `U ⊆ Pass` with `N(U) ⊆ L₁` (`|L₁| ≤ 3`, `L₁ ⊆ R ∪ {h₂}`) violates `upN_two_layers` with `L₂ = {d₁, d₂}` (`3 + 2 = 5 < 6`)!
      have kill_U : ∀ (U L₁ : V → Prop) (u₀ : V), (∀ v, U v → R v) → U u₀ →
          (∀ v, L₁ v → R v ∨ v = ctx.h₂) → sites G L₁ ≤ 3 →
          (∀ a b, U a → G.adj a b → ¬ U b → L₁ b) → False := by
        intro U L₁ u₀ hUR hu0 hL1sub hL1_3 hUex
        let M₃ : V → Prop := fun v => (R v ∨ v = ctx.h₂ ∨ K v) ∧ ¬ U v ∧ ¬ L₁ v
        let L₂ : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂
        let kl : V → Nat := fun v => if U v then 1 else if L₁ v then 2 else if M₃ v then 3 else if L₂ v then 4 else 0
        have hkr : kl r = 0 := by
          have h1 : ¬ U r := fun h => nRr (hUR r h)
          have h2 : ¬ L₁ r := fun h => (hL1sub r h).elim nRr ctx.h₂r.symm
          have h3 : ¬ M₃ r := fun h => h.1.elim nRr (fun h' => h'.elim ctx.h₂r.symm (fun k => k.1.1.1 rfl))
          have h4 : ¬ L₂ r := fun h => h.elim ctx.d₁_ne_r.symm ctx.d₂_ne_r.symm
          simp [kl, h1, h2, h3, h4]
        have hku0 : kl u₀ = 1 := by simp [kl, hu0]
        have hstep : ∀ a b, (L₁ a ∨ M₃ a) → G.adj a b → U b ∨ L₁ b ∨ M₃ b ∨ L₂ b := fun a b ha ab => by
          by_cases bU : U b; · exact .inl bU
          by_cases bL1 : L₁ b; · exact .inr (.inl bL1)
          by_cases bM : M₃ b; · exact .inr (.inr (.inl bM))
          right; right; right
          by_cases bd1 : b = ctx.d₁; · exact .inl bd1
          by_cases bd2 : b = ctx.d₂; · exact .inr bd2
          exfalso
          have ha' : R a ∨ a = ctx.h₂ ∨ K a := ha.elim (fun h => (hL1sub a h).elim Or.inl (fun e => .inr (.inl e))) (fun h => h.1)
          rcases ha' with ra | rfl | ka
          · by_cases rb : R b
            · exact bM ⟨.inl rb, bU, bL1⟩
            · rcases ex a b ra ab rb with eb | eb
              · exact bd1 eb
              · exact bM ⟨.inr (.inl eb), bU, bL1⟩
          · by_cases rb : R b
            · exact bM ⟨.inl rb, bU, bL1⟩
            · exact bM ⟨.inr (.inr (h2_to_K b ab rb bd1 bd2)), bU, bL1⟩
          · by_cases kb : K b
            · exact bM ⟨.inr (.inr kb), bU, bL1⟩
            · rcases K_ex a b ka ab kb with eb | eb | eb
              · exact bd1 eb
              · exact bd2 eb
              · exact bM ⟨.inr (.inl eb), bU, bL1⟩
        have hbig := upN_two_layers ctx.up kl hkr hku0
          (fun a b ab ha => by
            have au : U a := by
              by_cases h : U a; · exact h
              simp only [kl, if_neg h] at ha
              split at ha; · omega
              split at ha; · omega
              split at ha <;> omega
            by_cases bu : U b
            · left; simp [kl, bu]
            · right; have bl1 : L₁ b := hUex a b au ab bu; simp [kl, bu, bl1])
          (fun a b ab ha => by
            have aLM : L₁ a ∨ M₃ a := by
              by_cases h1 : U a; · simp [kl, h1] at ha
              by_cases h2 : L₁ a; · exact .inl h2
              by_cases h3 : M₃ a; · exact .inr h3
              simp only [kl, if_neg h1, if_neg h2, if_neg h3] at ha; split at ha <;> omega
            rcases hstep a b aLM ab with h | h | h | h
            · simp [kl, h]
            · by_cases hu : U b
              · simp [kl, hu]
              · simp [kl, hu, h]
            · by_cases hu : U b; · simp [kl, hu]
              by_cases hl : L₁ b; · simp [kl, hu, hl]
              simp [kl, hu, hl, h]
            · by_cases hu : U b; · simp [kl, hu]
              by_cases hl : L₁ b; · simp [kl, hu, hl]
              by_cases hm : M₃ b; · simp [kl, hu, hl, hm]
              simp [kl, hu, hl, hm, h])
          (fun v => by simp only [kl]; split; omega; split; omega; split; omega; split <;> omega)
        have hsmall : sites G (fun v => kl v = 2 ∨ kl v = 4) ≤ sites G (fun v => L₁ v ∨ L₂ v) :=
          sites_mono fun v hv => by
            by_cases h1 : U v; · simp [kl, h1] at hv
            by_cases h2 : L₁ v; · exact .inl h2
            by_cases h3 : M₃ v; · simp [kl, h1, h2, h3] at hv
            by_cases h4 : L₂ v; · exact .inr h4
            simp [kl, h1, h2, h3, h4] at hv
        have s0 := sites_or (G := G) L₁ L₂
        have s2 : sites G L₂ ≤ 2 := by
          change sites G (fun v => v = ctx.d₁ ∨ v = ctx.d₂) ≤ 2
          have := sites_or (G := G) (fun v => v = ctx.d₁) (fun v => v = ctx.d₂)
          simp only [sites_eq] at this; omega
        omega
      by_cases hd1X : ∃ u, X u ∧ G.adj u ctx.d₁
      · -- `d₁ ∈ N(X)` (cost 2) → `a₁, b₁, p ∈ X'`, `h₂ ∉ N(X)`, `Sx = ∅`, `N(X') ⊆ {d₁, s}`!
        -- Run `reach_two_or_cut` on `U := Pass \ X` from `{a₂, b₂}` to `d₁`:
        -- Either `U` sends `2` to `d₁` (`→ r`) AND `X'` (`a₁, b₁, p, h₁`) sends `2` to `d₁` (`→ r`),
        -- OR `Y₂ ⊆ U` has `N(Y₂) ⊆ Shell ∪ {h₂, s}` (`|L₁| ≤ 3`), killed by `kill_U` (`3 + 2 = 5 < 6`)!
        rw [if_pos hd1X] at hSx_le
        have ha1X : X ctx.a₁ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
        have hb1X : X ctx.b₁ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
        have hpX : X ctx.p := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
        have nh2X : ¬ ∃ u, X u ∧ G.adj u ctx.h₂ := fun h => by rw [if_pos h] at hSx_le; omega
        have hS0 : sites G Sx = 0 := by omega
        have hh1X : X ctx.h₁ := Classical.byContradiction fun nh1 => by
          have := sites_drop (G := G) (p := Sx) (a := ctx.h₁) ⟨nh1, ⟨hh₁, ctx.sh₁.symm⟩, ctx.a₁, ha1X, ctx.a₁h₁⟩; omega
        have na2X : ¬ X ctx.a₂ := fun h => nh2X ⟨ctx.a₂, h, ctx.a₂h₂⟩
        have nb2X : ¬ X ctx.b₂ := fun h => nh2X ⟨ctx.b₂, h, ctx.b₂h₂⟩
        let U : V → Prop := fun v => Pass v ∧ ¬ X v
        rcases reach_two_or_cut (R := U) (a := ctx.a₂) (b := ctx.b₂) (t := ctx.d₁)
            ⟨⟨ha₂, ctx.a₂_ne.2.2.2.1⟩, na2X⟩ ⟨⟨hb₂, ctx.b₂_ne.2.2.2.1⟩, nb2X⟩
            (fun h => (sub _ h.1.1).1.2.1 rfl) with sendU | ⟨Y₂, hY2U, hY2nd1, hY2cases⟩
        · have wU : Can G (onSet U ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2) (single r 1) :=
            sendU.trans (Can.move ctx.d₁r)
          let X'1 : V → Prop := fun v => X' v ∧ v ≠ ctx.h₁
          have wX : Can G (onSet X' ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2 ⊞ single ctx.p 2) (single r 1) := by
            by_cases ph1 : ∃ t, Join G X'1 ctx.p t ∧ G.adj t ctx.h₁
            · exact (ctx.win_hub_of_reach ctx.a₁h₁ ctx.b₁h₁ ctx.hd₁ ctx.d₁r (fun h => h.2 rfl) ph1).more fun v => by
                have hon : onSet X'1 v + single ctx.h₁ 1 v ≤ onSet X' v := by
                  by_cases xv : X' v
                  · by_cases eh : v = ctx.h₁
                    · subst v; simp [onSet, single, X'1, xv]
                    · simp [onSet, single, X'1, xv, eh]
                  · have nh : v ≠ ctx.h₁ := fun e => xv (e ▸ ⟨⟨hh₁, ctx.sh₁.symm⟩, hh1X⟩)
                    simp [onSet, single, X'1, xv, nh]
                simp only [addBoard]; omega
            · by_cases pd1 : ∃ t, Join G X'1 ctx.p t ∧ G.adj t ctx.d₁
              · obtain ⟨t, jt, td1⟩ := pd1
                have cp : Can G (onSet X'1 ⊞ single ctx.p 2) (single ctx.d₁ 1) :=
                  (go jt td1 (fun h => (sub _ h.1.1.1).1.2.1 rfl)).more fun v => by have := Tri.single_two ctx.p v; simp only [addBoard]; omega
                have ca : Can G (single ctx.h₁ 1 ⊞ single ctx.a₁ 2) (single ctx.d₁ 1) :=
                  (((Can.refl (G := G) (single ctx.h₁ 1)).add (Can.move ctx.a₁h₁)).less fun v => by
                    by_cases e : v = ctx.h₁ <;> simp [addBoard, single, e]).trans (Can.move ctx.hd₁)
                refine (LeafFiveProof.can_join_door ctx.d₁r cp ca).more fun v => ?_
                have hon : onSet X'1 v + single ctx.h₁ 1 v ≤ onSet X' v := by
                  by_cases xv : X' v
                  · by_cases eh : v = ctx.h₁
                    · subst v; simp [onSet, single, X'1, xv]
                    · simp [onSet, single, X'1, xv, eh]
                  · have nh : v ≠ ctx.h₁ := fun e => xv (e ▸ ⟨⟨hh₁, ctx.sh₁.symm⟩, hh1X⟩)
                    simp [onSet, single, X'1, xv, nh]
                simp only [addBoard]; omega
              · exfalso
                let Cp : V → Prop := Join G X'1 ctx.p
                refine ctx.no_one_exit (W := Cp) (x₀ := ctx.p) (u := ctx.s)
                  (.refl ⟨⟨⟨hpR, ctx.ps_ne⟩, hpX⟩, ctx.p_ne.2.2.2.2.1⟩) (fun h => nRr h.last.1.1.1) ctx.sr fun a b ha ab nb => ?_
                by_cases bs : b = ctx.s; · exact bs
                exfalso
                by_cases rb : R b
                · by_cases bh1 : b = ctx.h₁
                  · exact ph1 ⟨a, ha, bh1 ▸ ab⟩
                  · by_cases xb : X b
                    · exact nb (ha.tail ab ⟨⟨⟨rb, bs⟩, xb⟩, bh1⟩)
                    · have := sites_drop (G := G) (p := Sx) (a := b) ⟨xb, ⟨rb, bs⟩, a, ha.last.1.2, ab⟩; omega
                · rcases ex a b ha.last.1.1.1 ab rb with rfl | rfl
                  · exact pd1 ⟨a, ha, ab⟩
                  · exact nh2X ⟨a, ha.last.1.2, ab⟩
          refine ctx.wins_of_split_E (fun v => ?_) wU wX
          have hle := ctx.le_E_parts (P₁ := U) (P₂ := X')
            (fun t ht => ⟨(sub t ht.1.1).1.1, (sub t ht.1.1).1.2.1, (sub t ht.1.1).1.2.2, ht.1.2⟩)
            (fun t ht => ⟨(sub t ht.1.1).1.1, (sub t ht.1.1).1.2.1, (sub t ht.1.1).1.2.2, ht.1.2⟩)
            (fun t hu hx => hu.2 hx.2) v
          simp only [addBoard] at *; omega
        · exfalso
          have hS1 : sites G (Shell G U Y₂) ≤ 1 := by rcases hY2cases with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
          obtain ⟨y₀, hy₀⟩ : ∃ y₀, Y₂ y₀ := by rcases hY2cases with ⟨ha, _, _⟩ | ⟨ha | hb, _⟩ <;> exact ⟨_, by assumption⟩
          let L₁ : V → Prop := fun v => Shell G U Y₂ v ∨ v = ctx.h₂ ∨ v = ctx.s
          have hL1_3 : sites G L₁ ≤ 3 := by
            change sites G (fun v => Shell G U Y₂ v ∨ v = ctx.h₂ ∨ v = ctx.s) ≤ 3
            have s1 := sites_or (G := G) (Shell G U Y₂) (fun v => v = ctx.h₂ ∨ v = ctx.s)
            have s2 := sites_or (G := G) (fun v => v = ctx.h₂) (fun v => v = ctx.s)
            simp only [sites_eq] at s2; omega
          refine kill_U Y₂ L₁ y₀ (fun v hv => (hY2U v hv).1.1) hy₀
            (fun v hv => hv.elim (fun hs' => .inl hs'.2.1.1.1) (fun h => h.elim Or.inr (fun e => .inl (e ▸ hsR))))
            hL1_3 fun a b ha ab nb => ?_
          by_cases ub : U b
          · exact .inl ⟨nb, ub, a, ha, ab⟩
          · by_cases rb : R b
            · by_cases bs : b = ctx.s; · exact .inr (.inr bs)
              exfalso
              have xb : X b := Classical.byContradiction fun nxb => ub ⟨⟨rb, bs⟩, nxb⟩
              have := sites_drop (G := G) (p := Sx) (a := a) ⟨(hY2U a ha).2, (hY2U a ha).1, b, xb, G.symm ab⟩; omega
            · rcases ex a b (hY2U a ha).1.1 ab rb with rfl | rfl
              · exact absurd ab (fun h => hY2nd1 a ctx.d₁ ha h rfl)
              · exact .inr (.inl rfl)
      · -- `d₁ ∉ N(X)` → `|Sx| + (h₂ ∈ N(X)) ≤ 2`, so `L₁ := Sx ∪ {h₂ (if in N)} ∪ {s}` has `|L₁| ≤ 3`!
        exfalso
        rw [if_neg hd1X] at hSx_le
        let L₁ : V → Prop := fun w => Sx w ∨ (w = ctx.h₂ ∧ ∃ u, X u ∧ G.adj u ctx.h₂) ∨ w = ctx.s
        have hL1_3 : sites G L₁ ≤ 3 := by
          change sites G (fun w => Sx w ∨ (w = ctx.h₂ ∧ ∃ u, X u ∧ G.adj u ctx.h₂) ∨ w = ctx.s) ≤ 3
          have s1 := sites_or (G := G) Sx (fun w => (w = ctx.h₂ ∧ ∃ u, X u ∧ G.adj u ctx.h₂) ∨ w = ctx.s)
          have s2 := sites_or (G := G) (fun w => w = ctx.h₂ ∧ ∃ u, X u ∧ G.adj u ctx.h₂) (fun w => w = ctx.s)
          have s3 : sites G (fun w => w = ctx.h₂ ∧ ∃ u, X u ∧ G.adj u ctx.h₂) ≤
              if ∃ u, X u ∧ G.adj u ctx.h₂ then 1 else 0 := by
            by_cases hex : ∃ u, X u ∧ G.adj u ctx.h₂
            · rw [if_pos hex]
              have := sites_mono (G := G) (p := fun w => w = ctx.h₂ ∧ ∃ u, X u ∧ G.adj u ctx.h₂)
                (q := fun w => w = ctx.h₂) (fun _ h => h.1)
              rw [sites_eq] at this; exact this
            · rw [if_neg hex]; exact Nat.le_of_eq (total_zero_of_all_zero fun w _ => by simp [hex])
          simp only [sites_eq] at s2; omega
        refine kill_U X' L₁ x₀ (fun _ h => h.1.1) hx₀
          (fun v hv => hv.elim (fun h => .inl h.2.1.1) (fun h => h.elim (fun h' => .inr h'.1) (fun e => .inl (e ▸ hsR))))
          hL1_3 fun a b ha ab nb => ?_
        by_cases rb : R b
        · by_cases bs : b = ctx.s; · exact .inr (.inr bs)
          exact .inl ⟨fun xb => nb ⟨⟨rb, bs⟩, xb⟩, ⟨rb, bs⟩, a, ha.2, ab⟩
        · rcases ex a b ha.1.1 ab rb with rfl | rfl
          · exact absurd ⟨a, ha.2, ab⟩ hd1X
          · exact .inr (.inl ⟨rfl, a, ha.2, ab⟩)
  · -- **Subcase C1 (`p, s ∉ R`):** `R` is entirely odd in `E` (`s ∉ R`), `p ∈ O_out \ {s}`!
    have npR : ¬ R ctx.p := fun hp => hsR (hp_iff_s.1 hp)
    have hp_out : O_out ctx.p := ⟨⟨ctx.p_ne.1, ctx.p_ne.2.1, ctx.p_ne.2.2.1⟩, npR, ctx.p_ne.2.2.2.2.2⟩
    let O_ns : V → Prop := fun t => O_out t ∧ t ≠ ctx.s
    have hp_ns : O_ns ctx.p := ⟨hp_out, ctx.ps_ne⟩
    -- Helper: if `p` reaches `d₁` in `O_ns`, `p → d₁(1)` + `R` wins twice!
    have win_p_d1 : (∃ t, Join G O_ns ctx.p t ∧ G.adj t ctx.d₁) → Delivers G E r 2 := by
      rintro ⟨tp, jtp, tpd1⟩
      have cp_d1 : Can G (onSet O_ns ⊞ single ctx.p 2) (single ctx.d₁ 1) :=
        (go jtp tpd1 (fun h => h.1.1.2.1 rfl)).more fun v => by have := Tri.single_two ctx.p v; simp only [addBoard]; omega
      let X_no : V → Prop := fun v => R' v ∧ ¬ ∃ t, Join G R' v t ∧ G.adj t ctx.h₂
      by_cases ha1_go : ∃ t, Join G R' ctx.a₁ t ∧ G.adj t ctx.h₂
      · have w1 := ctx.win_hub_of_reach ctx.a₂h₂ ctx.b₂h₂ ctx.hd₂ ctx.d₂r (fun h => (sub _ h.1).2 rfl) ha1_go
        have cb1 : Can G (single ctx.h₁ 1 ⊞ single ctx.b₁ 2) (single ctx.d₁ 1) :=
          (((Can.refl (G := G) (single ctx.h₁ 1)).add (Can.move ctx.b₁h₁)).less fun v => by
            by_cases e : v = ctx.h₁ <;> simp [addBoard, single, e]).trans (Can.move ctx.hd₁)
        have w2 : Can G (onSet O_ns ⊞ single ctx.h₁ 1 ⊞ single ctx.b₁ 2 ⊞ single ctx.p 2) (single r 1) :=
          (LeafFiveProof.can_join_door ctx.d₁r cp_d1 cb1).more fun v => by simp only [addBoard]; omega
        refine ctx.wins_of_split_E (fun v => ?_) w1 w2
        have hle := ctx.le_E_parts (P₁ := fun t => R' t ∨ t = ctx.h₂) (P₂ := fun t => O_ns t ∨ t = ctx.h₁)
          (fun t ht => ht.elim (fun h => ⟨(sub t h.1).1.1, (sub t h.1).1.2.1, (sub t h.1).1.2.2, fun e => hsR (e ▸ h.1)⟩)
            (fun e => e ▸ ctx.h₂_odE))
          (fun t ht => ht.elim (fun h => ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2, h.2⟩) (fun e => e ▸ ctx.h₁_odE))
          (fun t ht h2 => ht.elim (fun r' => h2.elim (fun o => o.1.2.1 r'.1) r'.2)
            (fun e => h2.elim (fun o => o.1.2.2 e) (fun e' => ctx.h₁₂ (e'.symm.trans e)))) v
        have hon1 : onSet R' v + single ctx.h₂ 1 v ≤ onSet (fun t => R' t ∨ t = ctx.h₂) v := by
          by_cases rv : R' v
          · simp [onSet, single, rv, (sub v rv.1).2]
          · by_cases eh : v = ctx.h₂
            · subst v; simp [onSet, single, rv]
            · simp [onSet, single, rv, eh]
        have hon2 : onSet O_ns v + single ctx.h₁ 1 v ≤ onSet (fun t => O_ns t ∨ t = ctx.h₁) v := by
          by_cases ov : O_ns v
          · have nh1 : v ≠ ctx.h₁ := fun e => ov.1.2.1 (e ▸ hh₁)
            simp [onSet, single, ov, nh1]
          · by_cases eh : v = ctx.h₁
            · subst v; simp [onSet, single, ov]
            · simp [onSet, single, ov, eh]
        simp only [addBoard] at *; omega
      · by_cases hb1_go : ∃ t, Join G R' ctx.b₁ t ∧ G.adj t ctx.h₂
        · have w1 := ctx.win_hub_of_reach ctx.a₂h₂ ctx.b₂h₂ ctx.hd₂ ctx.d₂r (fun h => (sub _ h.1).2 rfl) hb1_go
          have ca1 : Can G (single ctx.h₁ 1 ⊞ single ctx.a₁ 2) (single ctx.d₁ 1) :=
            (((Can.refl (G := G) (single ctx.h₁ 1)).add (Can.move ctx.a₁h₁)).less fun v => by
              by_cases e : v = ctx.h₁ <;> simp [addBoard, single, e]).trans (Can.move ctx.hd₁)
          have w2 : Can G (onSet O_ns ⊞ single ctx.h₁ 1 ⊞ single ctx.a₁ 2 ⊞ single ctx.p 2) (single r 1) :=
            (LeafFiveProof.can_join_door ctx.d₁r cp_d1 ca1).more fun v => by simp only [addBoard]; omega
          refine ctx.wins_of_split_E (fun v => ?_) w1 w2
          have hle := ctx.le_E_parts (P₁ := fun t => R' t ∨ t = ctx.h₂) (P₂ := fun t => O_ns t ∨ t = ctx.h₁)
            (fun t ht => ht.elim (fun h => ⟨(sub t h.1).1.1, (sub t h.1).1.2.1, (sub t h.1).1.2.2, fun e => hsR (e ▸ h.1)⟩)
              (fun e => e ▸ ctx.h₂_odE))
            (fun t ht => ht.elim (fun h => ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2, h.2⟩) (fun e => e ▸ ctx.h₁_odE))
            (fun t ht h2 => ht.elim (fun r' => h2.elim (fun o => o.1.2.1 r'.1) r'.2)
              (fun e => h2.elim (fun o => o.1.2.2 e) (fun e' => ctx.h₁₂ (e'.symm.trans e)))) v
          have hon1 : onSet R' v + single ctx.h₂ 1 v ≤ onSet (fun t => R' t ∨ t = ctx.h₂) v := by
            by_cases rv : R' v
            · simp [onSet, single, rv, (sub v rv.1).2]
            · by_cases eh : v = ctx.h₂
              · subst v; simp [onSet, single, rv]
              · simp [onSet, single, rv, eh]
          have hon2 : onSet O_ns v + single ctx.h₁ 1 v ≤ onSet (fun t => O_ns t ∨ t = ctx.h₁) v := by
            by_cases ov : O_ns v
            · have nh1 : v ≠ ctx.h₁ := fun e => ov.1.2.1 (e ▸ hh₁)
              simp [onSet, single, ov, nh1]
            · by_cases eh : v = ctx.h₁
              · subst v; simp [onSet, single, ov]
              · simp [onSet, single, ov, eh]
          simp only [addBoard] at *; omega
        · -- Neither `a₁` nor `b₁` reaches `h₂` in `R'`: `X_no` has `N(X_no) ⊆ {h₁, d₁}`!
          have ha1_no : X_no ctx.a₁ := ⟨⟨ha₁, ctx.a₁_ne.2.2.2.2.1⟩, ha1_go⟩
          have Xno_ex : ∀ a b, X_no a → G.adj a b → ¬ X_no b → b = ctx.h₁ ∨ b = ctx.d₁ := fun a b ha ab nb => by
            by_cases rb : R b
            · by_cases bh1 : b = ctx.h₁; · exact .inl bh1
              exfalso
              have ⟨t, jt, th2⟩ : ∃ t, Join G R' b t ∧ G.adj t ctx.h₂ :=
                Classical.byContradiction fun no => nb ⟨⟨rb, bh1⟩, no⟩
              exact ha.2 ⟨t, ((Join.refl ha.1).tail ab ⟨rb, bh1⟩).trans jt, th2⟩
            · exact .inr ((ex a b ha.1.1 ab rb).resolve_right fun e => ha.2 ⟨a, .refl ha.1, e ▸ ab⟩)
          -- `a₁` reaches `d₁` inside `X_no` (by `cut_two_reach`!)
          obtain ⟨ta, jta, tad1⟩ := cut_two_reach ctx.conn ha1_no (fun h => nRr h.1.1) ctx.h₁r (fun a b ha ab nb => (Xno_ex a b ha ab nb).symm)
          have ca1_d1 : Can G (onSet X_no ⊞ single ctx.a₁ 2) (single ctx.d₁ 1) :=
            (go jta tad1 (fun h => (sub _ h.1.1).1.2.1 rfl)).more fun v => by have := Tri.single_two ctx.a₁ v; simp only [addBoard]; omega
          have w1 : Can G (onSet X_no ⊞ onSet O_ns ⊞ single ctx.a₁ 2 ⊞ single ctx.p 2) (single r 1) :=
            (LeafFiveProof.can_join_door ctx.d₁r ca1_d1 cp_d1).more fun v => by simp only [addBoard]; omega
          -- If `h₁ ~ h₂` directly, `b₁ + h₁ → h₂(1)` + `a₂, b₂, h₂ → h₂(4) → d₂(2) → r(1)` wins immediately!
          by_cases h12_adj : G.adj ctx.h₁ ctx.h₂
          · have cb1_h2 : Can G (single ctx.h₁ 1 ⊞ single ctx.b₁ 2) (single ctx.h₂ 1) :=
              (((Can.refl (G := G) (single ctx.h₁ 1)).add (Can.move ctx.b₁h₁)).less fun v => by
                by_cases e : v = ctx.h₁ <;> simp [addBoard, single, e]).trans (Can.move h12_adj)
            have w2 : Can G (single ctx.h₁ 1 ⊞ single ctx.h₂ 1 ⊞ single ctx.b₁ 2 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2) (single r 1) :=
              (((((cb1_h2.add (Can.refl (G := G) (single ctx.h₂ 1))).add (Can.move ctx.a₂h₂)).add (Can.move ctx.b₂h₂)).more fun v => by
                simp only [addBoard]; omega).less fun v => by
                by_cases e : v = ctx.h₂ <;> simp [addBoard, single, e]).trans (Can.deliver.2 (hub_four_delivers ctx.hd₂ ctx.d₂r))
            refine ctx.wins_of_split_E (fun v => ?_) w1 w2
            have hle := ctx.le_E_parts (P₁ := fun t => X_no t ∨ O_ns t) (P₂ := fun t => t = ctx.h₁ ∨ t = ctx.h₂)
              (fun t ht => ht.elim (fun h => ⟨(sub t h.1.1).1.1, (sub t h.1.1).1.2.1, (sub t h.1.1).1.2.2, fun e => hsR (e ▸ h.1.1)⟩)
                (fun h => ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2, h.2⟩))
              (fun t ht => ht.elim (fun e => e ▸ ctx.h₁_odE) (fun e => e ▸ ctx.h₂_odE))
              (fun t ht h2 => ht.elim
                (fun x => h2.elim x.1.2 (fun e => (sub t x.1.1).2 e))
                (fun o => h2.elim (fun e => o.1.2.1 (e ▸ hh₁)) o.1.2.2)) v
            have hon1 : onSet X_no v + onSet O_ns v ≤ onSet (fun t => X_no t ∨ O_ns t) v := by
              by_cases x : X_no v
              · have no : ¬ O_ns v := fun o => o.1.2.1 x.1.1
                simp [onSet, x, no]
              · by_cases o : O_ns v <;> simp [onSet, x, o]
            have hon2 : single ctx.h₁ 1 v + single ctx.h₂ 1 v ≤ onSet (fun t => t = ctx.h₁ ∨ t = ctx.h₂) v := by
              by_cases e1 : v = ctx.h₁
              · subst v; simp [onSet, single, ctx.h₁₂]
              · by_cases e2 : v = ctx.h₂
                · subst v; simp [onSet, single, ctx.h₁₂.symm]
                · simp [onSet, single, e1, e2]
            simp only [addBoard] at *; omega
          -- `h₁` touches `R' \ X_no` (else `X_no ∪ {h₁}` has only exit `d₁`!)
          let Y : V → Prop := fun v => R' v ∧ ¬ X_no v
          have h1_to_Y : ∃ y, Y y ∧ G.adj ctx.h₁ y := Classical.byContradiction fun no =>
            ctx.no_one_exit (W := fun v => X_no v ∨ v = ctx.h₁) (x₀ := ctx.a₁) (u := ctx.d₁) (.inl ha1_no)
              (by rintro (h | e); exact nRr h.1.1; exact ctx.h₁r e.symm) ctx.d₁_ne_r fun a b ha ab nb => by
                rcases ha with xna | rfl
                · exact (Xno_ex a b xna ab (fun h => nb (.inl h))).resolve_left fun e => nb (.inr e)
                · by_cases rb : R b
                  · by_cases bh1 : b = ctx.h₁; · exact absurd (.inr bh1) nb
                    by_cases xnb : X_no b; · exact absurd (.inl xnb) nb
                    exact absurd ⟨b, ⟨⟨rb, bh1⟩, xnb⟩, ab⟩ no
                  · exact (ex ctx.h₁ b hh₁ ab rb).resolve_right fun e => h12_adj (e ▸ ab)
          obtain ⟨y, hy, h1y⟩ := h1_to_Y
          obtain ⟨ty, jty_R', tyh2⟩ : ∃ ty, Join G R' y ty ∧ G.adj ty ctx.h₂ :=
            Classical.byContradiction fun no => hy.2 ⟨hy.1, no⟩
          have jty_Y : Join G Y y ty := by
            have stay : ∀ {u}, (ju : Join G R' y u) → Join G Y y u := by
              intro u ju
              induction ju with
              | refl _ => exact .refl hy
              | @tail a b j' ab rb ih =>
                have nxb : ¬ X_no b := fun xb => ih.last.2 ⟨ih.last.1, fun ⟨t, jt, th2⟩ =>
                  xb.2 ⟨t, ((Join.refl xb.1).tail (G.symm ab) ih.last.1).trans jt, th2⟩⟩
                exact ih.tail ab ⟨rb, nxb⟩
            exact stay jty_R'
          have cb1_h2 : Can G (onSet Y ⊞ single ctx.h₁ 1 ⊞ single ctx.b₁ 2) (single ctx.h₂ 1) := by
            have c2 : Can G (single ctx.h₁ 1 ⊞ single ctx.b₁ 2) (single ctx.h₁ 2) :=
              ((Can.refl (G := G) (single ctx.h₁ 1)).add (Can.move ctx.b₁h₁)).less fun v => by
                by_cases e : v = ctx.h₁ <;> simp [addBoard, single, e]
            exact (((c2.trans (Can.move h1y)).left (onSet Y)).more fun v => by simp only [addBoard]; omega).trans
              ((go jty_Y tyh2 (fun h => (sub _ h.1.1).2 rfl)).more fun v => by simp only [addBoard]; omega)
          have w2 : Can G (onSet Y ⊞ single ctx.h₁ 1 ⊞ single ctx.h₂ 1 ⊞ single ctx.b₁ 2 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2) (single r 1) :=
            (((((cb1_h2.add (Can.refl (G := G) (single ctx.h₂ 1))).add (Can.move ctx.a₂h₂)).add (Can.move ctx.b₂h₂)).more fun v => by
              simp only [addBoard]; omega).less fun v => by
              by_cases e : v = ctx.h₂ <;> simp [addBoard, single, e]).trans (Can.deliver.2 (hub_four_delivers ctx.hd₂ ctx.d₂r))
          refine ctx.wins_of_split_E (fun v => ?_) w1 w2
          have hle := ctx.le_E_parts (P₁ := fun t => X_no t ∨ O_ns t) (P₂ := fun t => Y t ∨ t = ctx.h₁ ∨ t = ctx.h₂)
            (fun t ht => ht.elim (fun h => ⟨(sub t h.1.1).1.1, (sub t h.1.1).1.2.1, (sub t h.1.1).1.2.2, fun e => hsR (e ▸ h.1.1)⟩)
              (fun h => ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2, h.2⟩))
            (fun t ht => ht.elim (fun h => ⟨(sub t h.1.1).1.1, (sub t h.1.1).1.2.1, (sub t h.1.1).1.2.2, fun e => hsR (e ▸ h.1.1)⟩)
              (fun h => h.elim (fun e => e ▸ ctx.h₁_odE) (fun e => e ▸ ctx.h₂_odE)))
            (fun t ht h2 => ht.elim
              (fun x => h2.elim (fun y => y.2 x) (fun h => h.elim x.1.2 (fun e => (sub t x.1.1).2 e)))
              (fun o => h2.elim (fun y => o.1.2.1 y.1.1) (fun h => h.elim (fun e => o.1.2.1 (e ▸ hh₁)) o.1.2.2))) v
          have hon1 : onSet X_no v + onSet O_ns v ≤ onSet (fun t => X_no t ∨ O_ns t) v := by
            by_cases x : X_no v
            · have no : ¬ O_ns v := fun o => o.1.2.1 x.1.1
              simp [onSet, x, no]
            · by_cases o : O_ns v <;> simp [onSet, x, o]
          have hon2 : onSet Y v + single ctx.h₁ 1 v + single ctx.h₂ 1 v ≤ onSet (fun t => Y t ∨ t = ctx.h₁ ∨ t = ctx.h₂) v := by
            by_cases y : Y v
            · simp [onSet, single, y, y.1.2, (sub v y.1.1).2]
            · by_cases e1 : v = ctx.h₁
              · subst v; simp [onSet, single, y, ctx.h₁₂]
              · by_cases e2 : v = ctx.h₂
                · subst v; simp [onSet, single, y, ctx.h₁₂.symm]
                · simp [onSet, single, y, e1, e2]
          simp only [addBoard] at *; omega
    -- Check `p` reaching `r`, `d₁`, `d₂`, or `h₂` in `O_ns`!
    by_cases hp_r : ReachR G r O_ns ctx.p
    · have w1 : Can G (onSet O_ns ⊞ single ctx.p 2) (single r 1) :=
        (hp_r.can (fun h => h.1.1.1 rfl)).more fun v => by have := Tri.single_two ctx.p v; simp only [addBoard]; omega
      have w2 := win_R_d1 ⟨ha₂, ctx.a₂_ne.2.2.2.2.1⟩
      refine ctx.wins_of_split_E (fun v => ?_) w1 w2
      have hle := ctx.le_E_parts (P₁ := O_ns) (P₂ := R)
        (fun t ht => ⟨ht.1.1.1, ht.1.1.2.1, ht.1.1.2.2, ht.2⟩)
        (fun t ht => ⟨(sub t ht).1.1, (sub t ht).1.2.1, (sub t ht).1.2.2, fun e => hsR (e ▸ ht)⟩)
        (fun t ht rt => ht.1.2.1 rt) v
      simp only [addBoard] at *; omega
    by_cases hp_d1 : ∃ t, Join G O_ns ctx.p t ∧ G.adj t ctx.d₁
    · exact win_p_d1 hp_d1
    by_cases hp_d2 : ∃ t, Join G O_ns ctx.p t ∧ G.adj t ctx.d₂
    · obtain ⟨tp, jtp, tpd2⟩ := hp_d2
      have cp_d2 : Can G (onSet O_ns ⊞ single ctx.p 2) (single ctx.d₂ 1) :=
        (go jtp tpd2 (fun h => h.1.1.2.2 rfl)).more fun v => by have := Tri.single_two ctx.p v; simp only [addBoard]; omega
      have ca2 : Can G (single ctx.h₂ 1 ⊞ single ctx.a₂ 2) (single ctx.d₂ 1) :=
        (((Can.refl (G := G) (single ctx.h₂ 1)).add (Can.move ctx.a₂h₂)).less fun v => by
          by_cases e : v = ctx.h₂ <;> simp [addBoard, single, e]).trans (Can.move ctx.hd₂)
      have w1 : Can G (onSet O_ns ⊞ single ctx.h₂ 1 ⊞ single ctx.a₂ 2 ⊞ single ctx.p 2) (single r 1) :=
        (LeafFiveProof.can_join_door ctx.d₂r cp_d2 ca2).more fun v => by simp only [addBoard]; omega
      have w2 := win_R_d1 ⟨hb₂, ctx.b₂_ne.2.2.2.2.1⟩
      refine ctx.wins_of_split_E (fun v => ?_) w1 w2
      have hle := ctx.le_E_parts (P₁ := fun t => O_ns t ∨ t = ctx.h₂) (P₂ := R)
        (fun t ht => ht.elim (fun h => ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2, h.2⟩) (fun e => e ▸ ctx.h₂_odE))
        (fun t ht => ⟨(sub t ht).1.1, (sub t ht).1.2.1, (sub t ht).1.2.2, fun e => hsR (e ▸ ht)⟩)
        (fun t ht rt => ht.elim (fun o => o.1.2.1 rt) (fun e => (sub t rt).2 e)) v
      have hon : onSet O_ns v + single ctx.h₂ 1 v ≤ onSet (fun t => O_ns t ∨ t = ctx.h₂) v := by
        by_cases ov : O_ns v
        · simp [onSet, single, ov, ov.1.2.2]
        · by_cases eh : v = ctx.h₂
          · subst v; simp [onSet, single, ov]
          · simp [onSet, single, ov, eh]
      simp only [addBoard] at *; omega
    by_cases hp_h2 : ∃ t, Join G O_ns ctx.p t ∧ G.adj t ctx.h₂
    · -- `p → h₂(1)` in `O_ns` → `a₂, b₂, p, h₂ → h₂(4) → d₂(2) → r(1)`!
      -- If `a₁` or `b₁` reaches `d₁` in `R'`, we win twice; else `comp_{R'}(a₁)` has `N ⊆ {h₁, h₂}` (`|L₁| = 2`), killed by `upN_two_layers` with `L₂ = {d₁, d₂}`!
      by_cases ha1_d1 : ∃ t, Join G R' ctx.a₁ t ∧ G.adj t ctx.d₁
      · obtain ⟨ta, jta, tad1⟩ := ha1_d1
        have ca1 : Can G (onSet R' ⊞ single ctx.a₁ 2) (single ctx.d₁ 1) :=
          (go jta tad1 (fun h => (sub _ h.1).1.2.1 rfl)).more fun v => by have := Tri.single_two ctx.a₁ v; simp only [addBoard]; omega
        have cb1 : Can G (single ctx.h₁ 1 ⊞ single ctx.b₁ 2) (single ctx.d₁ 1) :=
          (((Can.refl (G := G) (single ctx.h₁ 1)).add (Can.move ctx.b₁h₁)).less fun v => by
            by_cases e : v = ctx.h₁ <;> simp [addBoard, single, e]).trans (Can.move ctx.hd₁)
        have w1 : Can G (onSet R ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2) (single r 1) :=
          (LeafFiveProof.can_join_door ctx.d₁r ca1 cb1).more fun v => by
            have hon : onSet R' v + single ctx.h₁ 1 v ≤ onSet R v := by
              by_cases rv : R v
              · by_cases eh : v = ctx.h₁
                · subst v; simp [onSet, single, R', rv]
                · simp [onSet, single, R', rv, eh]
              · have nh : v ≠ ctx.h₁ := fun e => rv (e ▸ hh₁)
                simp [onSet, single, R', rv, nh]
            simp only [addBoard]; omega
        have w2 := ctx.win_hub_of_reach ctx.a₂h₂ ctx.b₂h₂ ctx.hd₂ ctx.d₂r (fun h => h.1.2.2 rfl) hp_h2
        refine ctx.wins_of_split_E (fun v => ?_) w1 w2
        have hle := ctx.le_E_parts (P₁ := R) (P₂ := fun t => O_ns t ∨ t = ctx.h₂)
          (fun t ht => ⟨(sub t ht).1.1, (sub t ht).1.2.1, (sub t ht).1.2.2, fun e => hsR (e ▸ ht)⟩)
          (fun t ht => ht.elim (fun h => ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2, h.2⟩) (fun e => e ▸ ctx.h₂_odE))
          (fun t rt ht => ht.elim (fun o => o.1.2.1 rt) (fun e => (sub t rt).2 e)) v
        have hon : onSet O_ns v + single ctx.h₂ 1 v ≤ onSet (fun t => O_ns t ∨ t = ctx.h₂) v := by
          by_cases ov : O_ns v
          · simp [onSet, single, ov, ov.1.2.2]
          · by_cases eh : v = ctx.h₂
            · subst v; simp [onSet, single, ov]
            · simp [onSet, single, ov, eh]
        simp only [addBoard] at *; omega
      · exfalso
        let X₁ : V → Prop := Join G R' ctx.a₁
        let L₁ : V → Prop := fun v => v = ctx.h₁ ∨ v = ctx.h₂
        let M₃ : V → Prop := fun v => (R v ∨ K v) ∧ ¬ X₁ v ∧ ¬ L₁ v
        let L₂ : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂
        let kl : V → Nat := fun v => if X₁ v then 1 else if L₁ v then 2 else if M₃ v then 3 else if L₂ v then 4 else 0
        have hkr : kl r = 0 := by
          have h1 : ¬ X₁ r := fun h => nRr h.last.1
          have h2 : ¬ L₁ r := fun h => h.elim ctx.h₁r.symm ctx.h₂r.symm
          have h3 : ¬ M₃ r := fun h => h.1.elim nRr (fun k => k.1.1.1 rfl)
          have h4 : ¬ L₂ r := fun h => h.elim ctx.d₁_ne_r.symm ctx.d₂_ne_r.symm
          simp [kl, h1, h2, h3, h4]
        have hka1 : kl ctx.a₁ = 1 := by
          have ha1' : X₁ ctx.a₁ := Join.refl (⟨ha₁, ctx.a₁_ne.2.2.2.2.1⟩ : R' ctx.a₁)
          simp [kl, ha1']
        have hbig := upN_two_layers ctx.up kl hkr hka1
          (fun a b ab ha => by
            have ax : X₁ a := by
              by_cases h : X₁ a; · exact h
              simp only [kl, if_neg h] at ha
              split at ha; · omega
              split at ha; · omega
              split at ha <;> omega
            by_cases bx : X₁ b
            · left; simp [kl, bx]
            · right
              have bl1 : L₁ b := by
                by_cases rb : R b
                · by_cases bh1 : b = ctx.h₁; · exact .inl bh1
                  exact absurd (ax.tail ab ⟨rb, bh1⟩) bx
                · exact .inr ((ex a b ax.last.1 ab rb).resolve_left fun e => ha1_d1 ⟨a, ax, e ▸ ab⟩)
              simp [kl, bx, bl1])
          (fun a b ab ha => by
            have aLM : L₁ a ∨ M₃ a := by
              by_cases h1 : X₁ a; · simp [kl, h1] at ha
              by_cases h2 : L₁ a; · exact .inl h2
              by_cases h3 : M₃ a; · exact .inr h3
              simp only [kl, if_neg h1, if_neg h2, if_neg h3] at ha; split at ha <;> omega
            have hstep : X₁ b ∨ L₁ b ∨ M₃ b ∨ L₂ b := by
              by_cases bX : X₁ b; · exact .inl bX
              by_cases bL : L₁ b; · exact .inr (.inl bL)
              by_cases bM : M₃ b; · exact .inr (.inr (.inl bM))
              right; right; right
              by_cases bd1 : b = ctx.d₁; · exact .inl bd1
              by_cases bd2 : b = ctx.d₂; · exact .inr bd2
              exfalso
              rcases aLM with (rfl | rfl) | ⟨ra | ka, _, _⟩
              · by_cases rb : R b
                · exact bM ⟨.inl rb, bX, bL⟩
                · rcases ex ctx.h₁ b hh₁ ab rb with eb | eb
                  · exact bd1 eb
                  · exact bL (.inr eb)
              · by_cases rb : R b
                · exact bM ⟨.inl rb, bX, bL⟩
                · exact bM ⟨.inr (h2_to_K b ab rb bd1 bd2), bX, bL⟩
              · by_cases rb : R b
                · exact bM ⟨.inl rb, bX, bL⟩
                · rcases ex a b ra ab rb with eb | eb
                  · exact bd1 eb
                  · exact bL (.inr eb)
              · by_cases kb : K b
                · exact bM ⟨.inr kb, bX, bL⟩
                · rcases K_ex a b ka ab kb with eb | eb | eb
                  · exact bd1 eb
                  · exact bd2 eb
                  · exact bL (.inr eb)
            rcases hstep with h | h | h | h
            · simp [kl, h]
            · by_cases hx : X₁ b
              · simp [kl, hx]
              · simp [kl, hx, h]
            · by_cases hx : X₁ b; · simp [kl, hx]
              by_cases hl : L₁ b; · simp [kl, hx, hl]
              simp [kl, hx, hl, h]
            · by_cases hx : X₁ b; · simp [kl, hx]
              by_cases hl : L₁ b; · simp [kl, hx, hl]
              by_cases hm : M₃ b; · simp [kl, hx, hl, hm]
              simp [kl, hx, hl, hm, h])
          (fun v => by simp only [kl]; split; omega; split; omega; split; omega; split <;> omega)
        have hsmall : sites G (fun v => kl v = 2 ∨ kl v = 4) ≤ sites G (fun v => L₁ v ∨ L₂ v) :=
          sites_mono fun v hv => by
            by_cases h1 : X₁ v; · simp [kl, h1] at hv
            by_cases h2 : L₁ v; · exact .inl h2
            by_cases h3 : M₃ v; · simp [kl, h1, h2, h3] at hv
            by_cases h4 : L₂ v; · exact .inr h4
            simp [kl, h1, h2, h3, h4] at hv
        have s0 := sites_or (G := G) L₁ L₂
        have s1 : sites G L₁ ≤ 2 := by
          change sites G (fun v => v = ctx.h₁ ∨ v = ctx.h₂) ≤ 2
          have := sites_or (G := G) (fun v => v = ctx.h₁) (fun v => v = ctx.h₂)
          simp only [sites_eq] at this; omega
        have s2 : sites G L₂ ≤ 2 := by
          change sites G (fun v => v = ctx.d₁ ∨ v = ctx.d₂) ≤ 2
          have := sites_or (G := G) (fun v => v = ctx.d₁) (fun v => v = ctx.d₂)
          simp only [sites_eq] at this; omega
        omega
    -- Otherwise `comp_{O_ns}(p)` has ONLY exit `s` (`no_one_exit` contradiction)!
    exfalso
    let Cp : V → Prop := Join G O_ns ctx.p
    refine ctx.no_one_exit (W := Cp) (x₀ := ctx.p) (u := ctx.s) (.refl hp_ns) (fun h => h.last.1.1.1 rfl) ctx.sr fun a b ha ab nb => ?_
    by_cases bs : b = ctx.s; · exact bs
    exfalso
    have br : b ≠ r := fun e => hp_r ⟨a, ha, e ▸ ab⟩
    have bd1 : b ≠ ctx.d₁ := fun e => hp_d1 ⟨a, ha, e ▸ ab⟩
    have bd2 : b ≠ ctx.d₂ := fun e => hp_d2 ⟨a, ha, e ▸ ab⟩
    have bh2 : b ≠ ctx.h₂ := fun e => hp_h2 ⟨a, ha, e ▸ ab⟩
    have nRb : ¬ R b := fun rb => by
      rcases ex b a rb (G.symm ab) ha.last.1.2.1 with e | e
      · exact ha.last.1.1.2.1 e
      · exact ha.last.1.2.2 e
    exact nb (ha.tail ab ⟨⟨⟨br, bd1, bd2⟩, nRb, bh2⟩, bs⟩)

/-- **Helper 4a (`case_h₁_h₂_q_h1_esc`):**
    Inside Cut B (`N(R) ⊆ {h₁, h₂, q}`, `a₁, b₁, a₂, b₂ ∈ R`), if `h₁` reaches `r` in `O_out' := Od₀ \ (R ∪ {h₁, h₂, q})`,
    then `Delivers G E r 2` (closed entirely on `D₀`!). -/
theorem case_h₁_h₂_q_h1_esc {R : V → Prop} {q : V}
    (sub : ∀ v, R v → ctx.Od₀ v ∧ v ≠ ctx.h₁ ∧ v ≠ ctx.h₂)
    (q_od : ctx.Od₀ q) (q_nh₁ : q ≠ ctx.h₁) (q_nh₂ : q ≠ ctx.h₂) (nRq : ¬ R q)
    (ex : ∀ a b, R a → G.adj a b → ¬ R b → b = ctx.h₁ ∨ b = ctx.h₂ ∨ b = q)
    (ha₁ : R ctx.a₁) (hb₁ : R ctx.b₁) (ha₂ : R ctx.a₂) (hb₂ : R ctx.b₂)
    (h1_esc : ∃ v, (ctx.Od₀ v ∧ ¬ R v ∧ v ≠ ctx.h₁ ∧ v ≠ ctx.h₂ ∧ v ≠ q) ∧
      G.adj ctx.h₁ v ∧ ReachR G r (fun t => ctx.Od₀ t ∧ ¬ R t ∧ t ≠ ctx.h₁ ∧ t ≠ ctx.h₂ ∧ t ≠ q) v) :
    Delivers G E r 2 := by
  classical
  have nRr : ¬ R r := fun h => (sub r h).1.1 rfl
  let O_out' : V → Prop := fun t => ctx.Od₀ t ∧ ¬ R t ∧ t ≠ ctx.h₁ ∧ t ≠ ctx.h₂ ∧ t ≠ q
  obtain ⟨v1, ov1, h1v1, hr1'⟩ := h1_esc
  have hr1 : ReachR G r O_out' v1 := hr1'
  -- Fast path: if `b₁` or `a₁` reaches `h₂` in `R`, `h₁ → O_out' → r` + `R ∪ {h₂}` wins on `D₀`!
  have win_of_cross : ∀ {p₁ q₁ : V}, (∀ v, single p₁ 2 v + single q₁ 2 v = single ctx.a₁ 2 v + single ctx.b₁ 2 v) →
      G.adj p₁ ctx.h₁ → (∃ t, Join G R q₁ t ∧ G.adj t ctx.h₂) → Delivers G E r 2 := by
    intro p₁ q₁ hperm p₁h₁ hq1_h2
    have w1 := ctx.win_h₁_path p₁h₁ h1v1 hr1 (fun h => h.1.1 rfl)
    have w2 := ctx.win_hub_of_reach ctx.a₂h₂ ctx.b₂h₂ ctx.hd₂ ctx.d₂r (fun h => (sub _ h).2.2 rfl) hq1_h2
    refine ctx.wins_of_split_D₀ (fun v => ?_) w1 w2
    have hle := ctx.le_D₀_parts (P₁ := fun t => O_out' t ∨ t = ctx.h₁) (P₂ := fun t => R t ∨ t = ctx.h₂)
      (fun t ht => ht.elim (fun h => h.1) (fun e => e ▸ ctx.h₁_od₀))
      (fun t ht => ht.elim (fun h => (sub t h).1) (fun e => e ▸ ctx.h₂_od₀))
      (fun t ht h2 => ht.elim (fun o => h2.elim o.2.1 o.2.2.2.1)
        (fun e => h2.elim (fun rt => (sub t rt).2.1 e) (fun e' => ctx.h₁₂ (e.symm.trans e')))) v
    have hon1 : onSet O_out' v + single ctx.h₁ 1 v ≤ onSet (fun t => O_out' t ∨ t = ctx.h₁) v := by
      by_cases ov : O_out' v
      · simp [onSet, single, ov, ov.2.2.1]
      · by_cases eh : v = ctx.h₁
        · subst v; simp [onSet, single, ov]
        · simp [onSet, single, ov, eh]
    have hon2 : onSet R v + single ctx.h₂ 1 v ≤ onSet (fun t => R t ∨ t = ctx.h₂) v := by
      by_cases rv : R v
      · simp [onSet, single, rv, (sub v rv).2.2]
      · by_cases eh : v = ctx.h₂
        · subst v; simp [onSet, single, rv]
        · simp [onSet, single, rv, eh]
    have hpm := hperm v; simp only [addBoard] at *; omega
  by_cases hb1_h2 : ∃ t, Join G R ctx.b₁ t ∧ G.adj t ctx.h₂
  · exact win_of_cross (fun _ => rfl) ctx.a₁h₁ hb1_h2
  by_cases ha1_h2 : ∃ t, Join G R ctx.a₁ t ∧ G.adj t ctx.h₂
  · exact win_of_cross (fun _ => by omega) ctx.b₁h₁ ha1_h2
  -- Neither `a₁` nor `b₁` reaches `h₂` in `R`. Split `C₁ := comp_R(a₁, b₁)` (`N(C₁) ⊆ {h₁, q}`) and `C₂ := R \ C₁`!
  let C₁ : V → Prop := fun v => Join G R ctx.a₁ v ∨ Join G R ctx.b₁ v
  have C₁_sub : ∀ v, C₁ v → R v := fun _ hv => hv.elim (fun j => j.last) (fun j => j.last)
  have C₁_ex : ∀ a b, C₁ a → G.adj a b → ¬ C₁ b → b = ctx.h₁ ∨ b = q := fun a b ha ab nb => by
    have nRb : ¬ R b := fun rb => nb (ha.imp (fun j => j.tail ab rb) (fun j => j.tail ab rb))
    rcases ex a b (C₁_sub a ha) ab nRb with rfl | rfl | rfl
    · exact .inl rfl
    · exact absurd (ha.elim (fun j => Or.inl ⟨a, j, ab⟩) (fun j => Or.inr ⟨a, j, ab⟩)) (not_or.2 ⟨ha1_h2, hb1_h2⟩)
    · exact .inr rfl
  let C₂ : V → Prop := fun v => R v ∧ ¬ C₁ v
  have ha₂C2 : C₂ ctx.a₂ := ⟨ha₂, fun h => h.elim (fun j => ha1_h2 ⟨ctx.a₂, j, ctx.a₂h₂⟩) (fun j => hb1_h2 ⟨ctx.a₂, j, ctx.a₂h₂⟩)⟩
  have hb₂C2 : C₂ ctx.b₂ := ⟨hb₂, fun h => h.elim (fun j => ha1_h2 ⟨ctx.b₂, j, ctx.b₂h₂⟩) (fun j => hb1_h2 ⟨ctx.b₂, j, ctx.b₂h₂⟩)⟩
  -- `b₁` reaches `q` inside `C₁`:
  obtain ⟨tq1, jtq1, tq1q⟩ := cut_two_reach ctx.conn (Or.inr (Join.refl hb₁) : C₁ ctx.b₁)
    (fun h => nRr (C₁_sub r h)) ctx.h₁r (fun a b ha ab nb => (C₁_ex a b ha ab nb).symm)
  have cb1_q : Can G (onSet C₁ ⊞ single ctx.b₁ 2) (single q 1) :=
    (go jtq1 tq1q (fun h => nRq (C₁_sub q h))).more fun v => by have := Tri.single_two ctx.b₁ v; simp only [addBoard]; omega
  -- Subcase 1a: `a₂` or `b₂` reaches `q` inside `C₂` → `b₁ → C₁ → q(1) → C₂ → h₂(1)` + `a₂, b₂, h₂ → d₂` AND `a₁ + h₁ → O_out' → r`!
  by_cases h2_q : (∃ t, Join G C₂ ctx.a₂ t ∧ G.adj t q) ∨ (∃ t, Join G C₂ ctx.b₂ t ∧ G.adj t q)
  · have c_q_h2 : Can G (onSet C₂ ⊞ single q 2) (single ctx.h₂ 1) := by
      rcases h2_q with ⟨t, jt, tq⟩ | ⟨t, jt, tq⟩
      · exact (((Can.move (G.symm tq)).left (onSet C₂)).more fun v => by simp only [addBoard]; omega).trans
          ((go jt.symm ctx.a₂h₂ (fun h => (sub _ h.1).2.2 rfl)).more fun v => by simp only [addBoard]; omega)
      · exact (((Can.move (G.symm tq)).left (onSet C₂)).more fun v => by simp only [addBoard]; omega).trans
          ((go jt.symm ctx.b₂h₂ (fun h => (sub _ h.1).2.2 rfl)).more fun v => by simp only [addBoard]; omega)
    have c_q2 : Can G (onSet C₁ ⊞ single q 1 ⊞ single ctx.b₁ 2) (single q 2) :=
      ((cb1_q.add (Can.refl (G := G) (single q 1))).more fun v => by simp only [addBoard]; omega).less fun v => by
        by_cases e : v = q <;> simp [addBoard, single, e]
    have cb1_h2 : Can G (onSet C₁ ⊞ onSet C₂ ⊞ single q 1 ⊞ single ctx.b₁ 2) (single ctx.h₂ 1) :=
      ((c_q2.left (onSet C₂)).more fun v => by simp only [addBoard]; omega).trans
        (c_q_h2.more fun v => by simp only [addBoard]; omega)
    have w1 := ctx.win_h₁_path ctx.a₁h₁ h1v1 hr1 (fun h => h.1.1 rfl)
    have w2 : Can G (onSet C₁ ⊞ onSet C₂ ⊞ single q 1 ⊞ single ctx.h₂ 1 ⊞ single ctx.b₁ 2 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2) (single r 1) :=
      (((((cb1_h2.add (Can.refl (G := G) (single ctx.h₂ 1))).add (Can.move ctx.a₂h₂)).add (Can.move ctx.b₂h₂)).more fun v => by
        simp only [addBoard]; omega).less fun v => by
        by_cases e : v = ctx.h₂ <;> simp [addBoard, single, e]).trans (Can.deliver.2 (hub_four_delivers ctx.hd₂ ctx.d₂r))
    refine ctx.wins_of_split_D₀ (fun v => ?_) w1 w2
    have hle := ctx.le_D₀_parts (P₁ := fun t => O_out' t ∨ t = ctx.h₁) (P₂ := fun t => R t ∨ t = q ∨ t = ctx.h₂)
      (fun t ht => ht.elim (fun h => h.1) (fun e => e ▸ ctx.h₁_od₀))
      (fun t ht => ht.elim (fun h => (sub t h).1) (fun h => h.elim (fun e => e ▸ q_od) (fun e => e ▸ ctx.h₂_od₀)))
      (fun t ht h2 => ht.elim
        (fun o => h2.elim o.2.1 (fun h => h.elim o.2.2.2.2 o.2.2.2.1))
        (fun e => h2.elim (fun rt => (sub t rt).2.1 e) (fun h => h.elim (fun eq' => q_nh₁ (eq'.symm.trans e)) (fun eh => ctx.h₁₂ (e.symm.trans eh))))) v
    have hon1 : onSet O_out' v + single ctx.h₁ 1 v ≤ onSet (fun t => O_out' t ∨ t = ctx.h₁) v := by
      by_cases ov : O_out' v
      · simp [onSet, single, ov, ov.2.2.1]
      · by_cases eh : v = ctx.h₁
        · subst v; simp [onSet, single, ov]
        · simp [onSet, single, ov, eh]
    have hon2 : onSet C₁ v + onSet C₂ v + single q 1 v + single ctx.h₂ 1 v ≤ onSet (fun t => R t ∨ t = q ∨ t = ctx.h₂) v := by
      by_cases c1 : C₁ v
      · have nc2 : ¬ C₂ v := fun h => h.2 c1
        have nq : v ≠ q := fun e => nRq (e ▸ C₁_sub v c1)
        simp [onSet, single, c1, nc2, C₁_sub v c1, nq, (sub v (C₁_sub v c1)).2.2]
      · by_cases c2 : C₂ v
        · have nq : v ≠ q := fun e => nRq (e ▸ c2.1)
          simp [onSet, single, c1, c2, c2.1, nq, (sub v c2.1).2.2]
        · by_cases eqv : v = q
          · subst v; simp [onSet, single, c1, c2, q_nh₂]
          · by_cases eh : v = ctx.h₂
            · subst v; simp [onSet, single, c1, c2, q_nh₂.symm]
            · simp [onSet, single, c1, c2, eqv, eh]
    simp only [addBoard] at *; omega
  -- Subcase 1b: Neither `a₂` nor `b₂` reaches `q` in `C₂`! So `C₂' := comp_{C₂}(a₂, b₂)` has `N(C₂') ⊆ {h₁, h₂}`!
  let C₂' : V → Prop := fun v => Join G C₂ ctx.a₂ v ∨ Join G C₂ ctx.b₂ v
  have C₂'_sub : ∀ v, C₂' v → C₂ v := fun _ hv => hv.elim (fun j => j.last) (fun j => j.last)
  have C₂'_ex : ∀ a b, C₂' a → G.adj a b → ¬ C₂' b → b = ctx.h₁ ∨ b = ctx.h₂ := fun a b ha ab nb => by
    have nC2b : ¬ C₂ b := fun c2b => nb (ha.imp (fun j => j.tail ab c2b) (fun j => j.tail ab c2b))
    have nRb : ¬ R b := fun rb => by
      have c1b : C₁ b := Classical.byContradiction fun nc1 => nC2b ⟨rb, nc1⟩
      rcases C₁_ex b a c1b (G.symm ab) (C₂'_sub a ha).2 with e | e
      · exact (sub _ (C₂'_sub a ha).1).2.1 e
      · exact nRq (e ▸ (C₂'_sub a ha).1)
    rcases ex a b (C₂'_sub a ha).1 ab nRb with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd (ha.elim (fun j => Or.inl ⟨a, j, ab⟩) (fun j => Or.inr ⟨a, j, ab⟩)) h2_q
  -- If `h₂` ALSO reaches `r` in `O_out'`: `a₂ + h₂ → O_out' → r` AND `b₂ → C₂' → h₁ + a₁, b₁, h₁ → d₁`!
  by_cases h2_esc : ∃ v, O_out' v ∧ G.adj ctx.h₂ v ∧ ReachR G r O_out' v
  · obtain ⟨v2, ov2, h2v2, hr2⟩ := h2_esc
    have w1 := ctx.win_h₂_path ctx.a₂h₂ h2v2 hr2 (fun h => h.1.1 rfl)
    have hb2_h1 := cut_two_reach ctx.conn (Or.inr (Join.refl hb₂C2) : C₂' ctx.b₂)
      (fun h => nRr (C₂'_sub r h).1) ctx.h₂r C₂'_ex
    have w2 := ctx.win_hub_of_reach ctx.a₁h₁ ctx.b₁h₁ ctx.hd₁ ctx.d₁r (fun h => (sub _ (C₂'_sub _ h).1).2.1 rfl) hb2_h1
    refine ctx.wins_of_split_D₀ (fun v => ?_) w1 w2
    have hle := ctx.le_D₀_parts (P₁ := fun t => O_out' t ∨ t = ctx.h₂) (P₂ := fun t => C₂' t ∨ t = ctx.h₁)
      (fun t ht => ht.elim (fun h => h.1) (fun e => e ▸ ctx.h₂_od₀))
      (fun t ht => ht.elim (fun h => (sub t (C₂'_sub t h).1).1) (fun e => e ▸ ctx.h₁_od₀))
      (fun t ht h2 => ht.elim (fun o => h2.elim (fun c => o.2.1 (C₂'_sub t c).1) o.2.2.1)
        (fun e => h2.elim (fun c => (sub t (C₂'_sub t c).1).2.2 e) (fun e' => ctx.h₁₂ (e'.symm.trans e)))) v
    have hon1 : onSet O_out' v + single ctx.h₂ 1 v ≤ onSet (fun t => O_out' t ∨ t = ctx.h₂) v := by
      by_cases ov : O_out' v
      · simp [onSet, single, ov, ov.2.2.2.1]
      · by_cases eh : v = ctx.h₂
        · subst v; simp [onSet, single, ov]
        · simp [onSet, single, ov, eh]
    have hon2 : onSet C₂' v + single ctx.h₁ 1 v ≤ onSet (fun t => C₂' t ∨ t = ctx.h₁) v := by
      by_cases cv : C₂' v
      · simp [onSet, single, cv, (sub v (C₂'_sub v cv).1).2.1]
      · by_cases eh : v = ctx.h₁
        · subst v; simp [onSet, single, cv]
        · simp [onSet, single, cv, eh]
    simp only [addBoard] at *; omega
  -- Now `h₂` does NOT reach `r` in `O_out'`. Split `O_out'` into `O_live'` and `O_dead'`!
  let O_live' : V → Prop := fun t => O_out' t ∧ ReachR G r O_out' t
  let O_dead' : V → Prop := fun t => O_out' t ∧ ¬ ReachR G r O_out' t
  have hr1_live : ReachR G r O_live' v1 := by
    obtain ⟨w0, jw0, w0r⟩ := hr1
    have lift : ∀ {u}, (ju : Join G O_out' v1 u) → Join G O_live' v1 u := by
      intro u ju
      induction ju with
      | refl h => exact .refl ⟨h, ⟨w0, jw0, w0r⟩⟩
      | @tail a b j' ab ob ih => exact ih.tail ab ⟨ob, ⟨w0, (j'.tail ab ob).symm.trans jw0, w0r⟩⟩
    exact ⟨w0, lift jw0, w0r⟩
  have w_h1_live : Can G (onSet O_live' ⊞ single ctx.h₁ 1 ⊞ single ctx.a₁ 2) (single r 1) :=
    ctx.win_h₁_path ctx.a₁h₁ h1v1 hr1_live (fun h => h.1.1.1 rfl)
  -- Helper: if `h₂` does NOT reach `d₁` in `O_dead'`, then `{a₂, b₂}` MUST send `2` to `h₁` inside `C₂'`!
  -- (Else `reach_two_or_cut` gives `Y₂ ⊆ C₂'` with `N(Y₂) ⊆ {h₂} ∪ Shell` (`|L₁| ≤ 2`), `L₂ = {d₂, h₁, q}`, `2 + 3 = 5 < 6`!)
  let K₂ : V → Prop := fun t => O_dead' t ∧ ∃ u, O_dead' u ∧ G.adj ctx.h₂ u ∧ Join G O_dead' u t
  have K₂_ex : ∀ a b, K₂ a → G.adj a b → ¬ K₂ b → b = ctx.d₁ ∨ b = ctx.d₂ ∨ b = ctx.h₁ ∨ b = ctx.h₂ ∨ b = q ∨ (R b ∧ ¬ C₁ b) := by
    intro a b ⟨oa, u, ou, h2u, ju⟩ ab nkb
    have br : b ≠ r := fun e => oa.2 ⟨a, .refl oa.1, e ▸ ab⟩
    by_cases bd1 : b = ctx.d₁; · exact .inl bd1
    by_cases bd2 : b = ctx.d₂; · exact .inr (.inl bd2)
    by_cases bh1 : b = ctx.h₁; · exact .inr (.inr (.inl bh1))
    by_cases bh2 : b = ctx.h₂; · exact .inr (.inr (.inr (.inl bh2)))
    by_cases bq : b = q; · exact .inr (.inr (.inr (.inr (.inl bq))))
    by_cases rb : R b
    · have nc1 : ¬ C₁ b := fun c1b => by
        rcases C₁_ex b a c1b (G.symm ab) (fun h => oa.1.2.1 (C₁_sub a h)) with e | e
        · exact oa.1.2.2.1 e
        · exact oa.1.2.2.2.2 e
      exact .inr (.inr (.inr (.inr (.inr ⟨rb, nc1⟩))))
    · exfalso
      have ob : O_out' b := ⟨⟨br, bd1, bd2⟩, rb, bh1, bh2, bq⟩
      have ndb : ¬ ReachR G r O_out' b := fun hr => oa.2 (hr.step oa.1 ab)
      exact nkb ⟨⟨ob, ndb⟩, u, ou, h2u, ju.tail ab ⟨ob, ndb⟩⟩
  have kill_Y2 : (¬ ∃ t, K₂ t ∧ G.adj t ctx.d₁) → ¬ G.adj ctx.h₂ ctx.d₁ →
      ∀ (Y₂ : V → Prop), (∀ v, Y₂ v → C₂' v) → (∀ a b, Y₂ a → G.adj a b → b ≠ ctx.h₁) →
      sites G (Shell G C₂' Y₂) ≤ 1 → (∃ y₀, Y₂ y₀) → False := by
    intro nK2d1 nh2d1 Y₂ hY2C hY2nh1 hS1 ⟨y₀, hy₀⟩
    let L₁ : V → Prop := fun v => v = ctx.h₂ ∨ Shell G C₂' Y₂ v
    let M₃ : V → Prop := fun v => ((R v ∧ ¬ C₁ v) ∨ K₂ v) ∧ ¬ Y₂ v ∧ ¬ L₁ v
    let L₂ : V → Prop := fun v => v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = q
    let kl : V → Nat := fun v => if Y₂ v then 1 else if L₁ v then 2 else if M₃ v then 3 else if L₂ v then 4 else 0
    have hkr : kl r = 0 := by
      have h1 : ¬ Y₂ r := fun h => nRr (C₂'_sub r (hY2C r h)).1
      have h2 : ¬ L₁ r := fun h => h.elim ctx.h₂r.symm (fun s => nRr (C₂'_sub r s.2.1).1)
      have h3 : ¬ M₃ r := fun h => h.1.elim (fun rc => nRr rc.1) (fun k => k.1.1.1.1 rfl)
      have h4 : ¬ L₂ r := fun h => h.elim ctx.d₂_ne_r.symm (fun h' => h'.elim ctx.h₁r.symm q_od.1.symm)
      simp [kl, h1, h2, h3, h4]
    have hky0 : kl y₀ = 1 := by simp [kl, hy₀]
    have hbig := upN_two_layers ctx.up kl hkr hky0
      (fun a b ab ha => by
        have ay : Y₂ a := by
          by_cases h : Y₂ a; · exact h
          simp only [kl, if_neg h] at ha
          split at ha; · omega
          split at ha; · omega
          split at ha <;> omega
        by_cases by' : Y₂ b
        · left; simp [kl, by']
        · right
          have bl1 : L₁ b := by
            by_cases cb : C₂' b
            · exact .inr ⟨by', cb, a, ay, ab⟩
            · exact .inl ((C₂'_ex a b (hY2C a ay) ab cb).resolve_left fun e => hY2nh1 a b ay ab e)
          simp [kl, by', bl1])
      (fun a b ab ha => by
        have aLM : L₁ a ∨ M₃ a := by
          by_cases h1 : Y₂ a; · simp [kl, h1] at ha
          by_cases h2 : L₁ a; · exact .inl h2
          by_cases h3 : M₃ a; · exact .inr h3
          simp only [kl, if_neg h1, if_neg h2, if_neg h3] at ha; split at ha <;> omega
        have hstep : Y₂ b ∨ L₁ b ∨ M₃ b ∨ L₂ b := by
          by_cases bY : Y₂ b; · exact .inl bY
          by_cases bL : L₁ b; · exact .inr (.inl bL)
          by_cases bM : M₃ b; · exact .inr (.inr (.inl bM))
          right; right; right
          by_cases bd2 : b = ctx.d₂; · exact .inl bd2
          by_cases bh1 : b = ctx.h₁; · exact .inr (.inl bh1)
          by_cases bq : b = q; · exact .inr (.inr bq)
          exfalso
          have bh2 : b ≠ ctx.h₂ := fun e => bL (.inl e)
          rcases aLM with (rfl | sh) | ⟨⟨ra, nc1a⟩ | ka, _, _⟩
          · have br : b ≠ r := fun e => ctx.h₂_nr (e ▸ ab)
            have bd1 : b ≠ ctx.d₁ := fun e => nh2d1 (e ▸ ab)
            by_cases rb : R b
            · have nc1b : ¬ C₁ b := fun c1b => by
                rcases C₁_ex b ctx.h₂ c1b (G.symm ab) (fun h => (sub _ (C₁_sub _ h)).2.2 rfl) with e | e
                · exact ctx.h₁₂ e.symm
                · exact q_nh₂ e.symm
              exact bM ⟨.inl ⟨rb, nc1b⟩, bY, bL⟩
            · have ob : O_out' b := ⟨⟨br, bd1, bd2⟩, rb, bh1, bh2, bq⟩
              have ndb : ¬ ReachR G r O_out' b := fun hr => h2_esc ⟨b, ob, ab, hr⟩
              exact bM ⟨.inr ⟨⟨ob, ndb⟩, b, ⟨ob, ndb⟩, ab, .refl ⟨ob, ndb⟩⟩, bY, bL⟩
          · by_cases rb : R b
            · have nc1b : ¬ C₁ b := fun c1b => by
                rcases C₁_ex b a c1b (G.symm ab) (C₂'_sub a sh.2.1).2 with e | e
                · exact (sub _ (C₂'_sub a sh.2.1).1).2.1 e
                · exact nRq (e ▸ (C₂'_sub a sh.2.1).1)
              exact bM ⟨.inl ⟨rb, nc1b⟩, bY, bL⟩
            · rcases ex a b (C₂'_sub a sh.2.1).1 ab rb with eb | eb | eb
              · exact bh1 eb
              · exact bh2 eb
              · exact bq eb
          · by_cases rb : R b
            · have nc1b : ¬ C₁ b := fun c1b => by
                rcases C₁_ex b a c1b (G.symm ab) nc1a with e | e
                · exact (sub _ ra).2.1 e
                · exact nRq (e ▸ ra)
              exact bM ⟨.inl ⟨rb, nc1b⟩, bY, bL⟩
            · rcases ex a b ra ab rb with eb | eb | eb
              · exact bh1 eb
              · exact bh2 eb
              · exact bq eb
          · by_cases kb : K₂ b
            · exact bM ⟨.inr kb, bY, bL⟩
            · rcases K₂_ex a b ka ab kb with eb | eb | eb | eb | eb | ⟨rb, nc1b⟩
              · exact nK2d1 ⟨a, ka, eb ▸ ab⟩
              · exact bd2 eb
              · exact bh1 eb
              · exact bh2 eb
              · exact bq eb
              · exact bM ⟨.inl ⟨rb, nc1b⟩, bY, bL⟩
        rcases hstep with h | h | h | h
        · simp [kl, h]
        · by_cases hy : Y₂ b
          · simp [kl, hy]
          · simp [kl, hy, h]
        · by_cases hy : Y₂ b; · simp [kl, hy]
          by_cases hl : L₁ b; · simp [kl, hy, hl]
          simp [kl, hy, hl, h]
        · by_cases hy : Y₂ b; · simp [kl, hy]
          by_cases hl : L₁ b; · simp [kl, hy, hl]
          by_cases hm : M₃ b; · simp [kl, hy, hl, hm]
          simp [kl, hy, hl, hm, h])
      (fun v => by simp only [kl]; split; omega; split; omega; split; omega; split <;> omega)
    have hsmall : sites G (fun v => kl v = 2 ∨ kl v = 4) ≤ sites G (fun v => L₁ v ∨ L₂ v) :=
      sites_mono fun v hv => by
        by_cases h1 : Y₂ v; · simp [kl, h1] at hv
        by_cases h2 : L₁ v; · exact .inl h2
        by_cases h3 : M₃ v; · simp [kl, h1, h2, h3] at hv
        by_cases h4 : L₂ v; · exact .inr h4
        simp [kl, h1, h2, h3, h4] at hv
    have s0 := sites_or (G := G) L₁ L₂
    have s1 : sites G L₁ ≤ 2 := by
      change sites G (fun v => v = ctx.h₂ ∨ Shell G C₂' Y₂ v) ≤ 2
      have := sites_or (G := G) (fun v => v = ctx.h₂) (Shell G C₂' Y₂)
      simp only [sites_eq] at this; omega
    have s2 : sites G L₂ ≤ 3 := by
      change sites G (fun v => v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = q) ≤ 3
      have a := sites_or (G := G) (fun v => v = ctx.d₂) (fun v => v = ctx.h₁ ∨ v = q)
      have b := sites_or (G := G) (fun v => v = ctx.h₁) (fun v => v = q)
      simp only [sites_eq] at a b; omega
    omega
  -- Check if `q` reaches `r` in `O_out'` (`q ~ r` or `q ~ vq ∈ O_live'`)!
  by_cases hq_esc : G.adj q r ∨ ∃ v, O_live' v ∧ G.adj q v
  · have wq_live : Can G (onSet C₁ ⊞ onSet O_live' ⊞ single q 1 ⊞ single ctx.b₁ 2) (single r 1) := by
      have c2 : Can G (onSet C₁ ⊞ single q 1 ⊞ single ctx.b₁ 2) (single q 2) :=
        ((cb1_q.add (Can.refl (G := G) (single q 1))).more fun v => by simp only [addBoard]; omega).less fun v => by
          by_cases e : v = q <;> simp [addBoard, single, e]
      rcases hq_esc with qr | ⟨vq, ⟨ovq, hvq⟩, qvq⟩
      · exact (c2.trans (Can.move qr)).more fun v => by simp only [addBoard]; omega
      · have hrl : ReachR G r O_live' vq := by
          obtain ⟨w0, jw0, w0r⟩ := hvq
          have lift : ∀ {u}, (ju : Join G O_out' vq u) → Join G O_live' vq u := by
            intro u ju
            induction ju with
            | refl h => exact .refl ⟨h, ⟨w0, jw0, w0r⟩⟩
            | @tail a b j' ab ob ih => exact ih.tail ab ⟨ob, ⟨w0, (j'.tail ab ob).symm.trans jw0, w0r⟩⟩
          exact ⟨w0, lift jw0, w0r⟩
        exact (((c2.trans (Can.move qvq)).left (onSet O_live')).more fun v => by simp only [addBoard]; omega).trans
          ((hrl.can (fun h => h.1.1.1 rfl)).more fun v => by simp only [addBoard]; omega)
    -- If `h₂` reaches `d₁` in `O_dead'` (or `h₂ ~ d₁`), `a₂ + h₂ → d₁` + `a₁ + h₁ → d₁` AND `wq_live` wins!
    by_cases h2_d1 : G.adj ctx.h₂ ctx.d₁ ∨ ∃ t, K₂ t ∧ G.adj t ctx.d₁
    · have c_h2_d1 : Can G (onSet O_dead' ⊞ single ctx.h₂ 1 ⊞ single ctx.a₂ 2) (single ctx.d₁ 1) := by
        have c2 : Can G (single ctx.h₂ 1 ⊞ single ctx.a₂ 2) (single ctx.h₂ 2) :=
          ((Can.refl (G := G) (single ctx.h₂ 1)).add (Can.move ctx.a₂h₂)).less fun v => by
            by_cases e : v = ctx.h₂ <;> simp [addBoard, single, e]
        rcases h2_d1 with hd | ⟨t, ⟨_, u, _, h2u, ju⟩, td1⟩
        · exact (c2.trans (Can.move hd)).more fun v => by simp only [addBoard]; omega
        · exact (((c2.trans (Can.move h2u)).left (onSet O_dead')).more fun v => by simp only [addBoard]; omega).trans
            ((go ju td1 (fun h => h.1.1.2.1 rfl)).more fun v => by simp only [addBoard]; omega)
      have c_h1_d1 : Can G (single ctx.h₁ 1 ⊞ single ctx.a₁ 2) (single ctx.d₁ 1) :=
        (((Can.refl (G := G) (single ctx.h₁ 1)).add (Can.move ctx.a₁h₁)).less fun v => by
          by_cases e : v = ctx.h₁ <;> simp [addBoard, single, e]).trans (Can.move ctx.hd₁)
      have w2 : Can G (onSet O_dead' ⊞ single ctx.h₁ 1 ⊞ single ctx.h₂ 1 ⊞ single ctx.a₁ 2 ⊞ single ctx.a₂ 2) (single r 1) :=
        (LeafFiveProof.can_join_door ctx.d₁r c_h2_d1 c_h1_d1).more fun v => by simp only [addBoard]; omega
      refine ctx.wins_of_split_D₀ (fun v => ?_) wq_live w2
      have hle := ctx.le_D₀_parts (P₁ := fun t => C₁ t ∨ O_live' t ∨ t = q)
        (P₂ := fun t => O_dead' t ∨ t = ctx.h₁ ∨ t = ctx.h₂)
        (fun t ht => ht.elim (fun h => (sub t (C₁_sub t h)).1) (fun h => h.elim (fun o => o.1.1) (fun e => e ▸ q_od)))
        (fun t ht => ht.elim (fun o => o.1.1) (fun h => h.elim (fun e => e ▸ ctx.h₁_od₀) (fun e => e ▸ ctx.h₂_od₀)))
        (fun t ht h2 => ht.elim
          (fun c => h2.elim (fun o => o.1.2.1 (C₁_sub t c)) (fun h => h.elim (sub t (C₁_sub t c)).2.1 (sub t (C₁_sub t c)).2.2))
          (fun h => h.elim
            (fun o => h2.elim (fun od => od.2 o.2) (fun h' => h'.elim o.1.2.2.1 o.1.2.2.2.1))
            (fun eq' => h2.elim (fun od => od.1.2.2.2.2 eq') (fun h' => h'.elim (fun e => q_nh₁ (eq'.symm.trans e)) (fun e => q_nh₂ (eq'.symm.trans e)))))) v
      have hon1 : onSet C₁ v + onSet O_live' v + single q 1 v ≤ onSet (fun t => C₁ t ∨ O_live' t ∨ t = q) v := by
        by_cases c1 : C₁ v
        · have no : ¬ O_live' v := fun o => o.1.2.1 (C₁_sub v c1)
          have nq : v ≠ q := fun e => nRq (e ▸ C₁_sub v c1)
          simp [onSet, single, c1, no, nq]
        · by_cases ol : O_live' v
          · simp [onSet, single, c1, ol, ol.1.2.2.2.2]
          · by_cases eqv : v = q
            · subst v; simp [onSet, single, c1, ol]
            · simp [onSet, single, c1, ol, eqv]
      have hon2 : onSet O_dead' v + single ctx.h₁ 1 v + single ctx.h₂ 1 v ≤ onSet (fun t => O_dead' t ∨ t = ctx.h₁ ∨ t = ctx.h₂) v := by
        by_cases od : O_dead' v
        · simp [onSet, single, od, od.1.2.2.1, od.1.2.2.2.1]
        · by_cases e1 : v = ctx.h₁
          · subst v; simp [onSet, single, od, ctx.h₁₂]
          · by_cases e2 : v = ctx.h₂
            · subst v; simp [onSet, single, od, ctx.h₁₂.symm]
            · simp [onSet, single, od, e1, e2]
      simp only [addBoard] at *; omega
    · -- Neither `h₂ ~ d₁` nor `K₂` touches `d₁`: `reach_two_or_cut` on `C₂'` to `h₁` MUST send `2` to `h₁`!
      rcases reach_two_or_cut (R := C₂') (a := ctx.a₂) (b := ctx.b₂) (t := ctx.h₁)
          (.inl (.refl ha₂C2)) (.inr (.refl hb₂C2)) (fun h => (sub _ (C₂'_sub _ h).1).2.1 rfl) with send2 | ⟨Y₂, hY2C, hY2nh1, hY2cases⟩
      · have w2 : Can G (onSet C₂' ⊞ single ctx.h₁ 1 ⊞ single ctx.a₁ 2 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2) (single r 1) :=
          ((((send2.add (Can.refl (G := G) (single ctx.h₁ 1))).add (Can.move ctx.a₁h₁)).more fun v => by
            simp only [addBoard]; omega).less fun v => by
            by_cases e : v = ctx.h₁ <;> simp [addBoard, single, e]).trans (Can.deliver.2 (hub_four_delivers ctx.hd₁ ctx.d₁r))
        refine ctx.wins_of_split_D₀ (fun v => ?_) wq_live w2
        have hle := ctx.le_D₀_parts (P₁ := fun t => C₁ t ∨ O_live' t ∨ t = q) (P₂ := fun t => C₂' t ∨ t = ctx.h₁)
          (fun t ht => ht.elim (fun h => (sub t (C₁_sub t h)).1) (fun h => h.elim (fun o => o.1.1) (fun e => e ▸ q_od)))
          (fun t ht => ht.elim (fun h => (sub t (C₂'_sub t h).1).1) (fun e => e ▸ ctx.h₁_od₀))
          (fun t ht h2 => ht.elim
            (fun c => h2.elim (fun c2 => (C₂'_sub t c2).2 c) (sub t (C₁_sub t c)).2.1)
            (fun h => h.elim
              (fun o => h2.elim (fun c2 => o.1.2.1 (C₂'_sub t c2).1) o.1.2.2.1)
              (fun eq' => h2.elim (fun c2 => nRq (eq' ▸ (C₂'_sub t c2).1)) (fun e => q_nh₁ (eq'.symm.trans e))))) v
        have hon1 : onSet C₁ v + onSet O_live' v + single q 1 v ≤ onSet (fun t => C₁ t ∨ O_live' t ∨ t = q) v := by
          by_cases c1 : C₁ v
          · have no : ¬ O_live' v := fun o => o.1.2.1 (C₁_sub v c1)
            have nq : v ≠ q := fun e => nRq (e ▸ C₁_sub v c1)
            simp [onSet, single, c1, no, nq]
          · by_cases ol : O_live' v
            · simp [onSet, single, c1, ol, ol.1.2.2.2.2]
            · by_cases eqv : v = q
              · subst v; simp [onSet, single, c1, ol]
              · simp [onSet, single, c1, ol, eqv]
        have hon2 : onSet C₂' v + single ctx.h₁ 1 v ≤ onSet (fun t => C₂' t ∨ t = ctx.h₁) v := by
          by_cases c2 : C₂' v
          · simp [onSet, single, c2, (sub v (C₂'_sub v c2).1).2.1]
          · by_cases eh : v = ctx.h₁
            · subst v; simp [onSet, single, c2]
            · simp [onSet, single, c2, eh]
        simp only [addBoard] at *; omega
      · exfalso
        have hS1 : sites G (Shell G C₂' Y₂) ≤ 1 := by rcases hY2cases with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
        obtain ⟨y₀, hy₀⟩ : ∃ y₀, Y₂ y₀ := by rcases hY2cases with ⟨ha, _, _⟩ | ⟨ha | hb, _⟩ <;> exact ⟨_, by assumption⟩
        exact kill_Y2 (fun h => h2_d1 (.inr h)) (fun h => h2_d1 (.inl h)) Y₂ hY2C hY2nh1 hS1 ⟨y₀, hy₀⟩
  -- Now `q` does NOT reach `r` in `O_out'`! Let `M_q := O_dead' ∪ (C₂ \ C₂')` and `Kq := comp_{M_q}(N(q))`!
  let M_q : V → Prop := fun t => O_dead' t ∨ (C₂ t ∧ ¬ C₂' t)
  have Mq_od : ∀ t, M_q t → ctx.Od₀ t := fun t ht => ht.elim (fun o => o.1.1) (fun c => (sub t c.1.1).1)
  have Mq_nh1 : ∀ t, M_q t → t ≠ ctx.h₁ := fun t ht => ht.elim (fun o => o.1.2.2.1) (fun c => (sub t c.1.1).2.1)
  have Mq_nh2 : ∀ t, M_q t → t ≠ ctx.h₂ := fun t ht => ht.elim (fun o => o.1.2.2.2.1) (fun c => (sub t c.1.1).2.2)
  have Mq_nq : ∀ t, M_q t → t ≠ q := fun t ht => ht.elim (fun o => o.1.2.2.2.2) (fun c e => nRq (e ▸ c.1.1))
  have Mq_nC1 : ∀ t, M_q t → ¬ C₁ t := fun t ht c1 => ht.elim (fun o => o.1.2.1 (C₁_sub t c1)) (fun c => c.1.2 c1)
  have Mq_nC2' : ∀ t, M_q t → ¬ C₂' t := fun t ht c2' => ht.elim (fun o => o.1.2.1 (C₂'_sub t c2').1) (fun c => c.2 c2')
  have Mq_nLive : ∀ t, M_q t → ¬ O_live' t := fun t ht ol => ht.elim (fun od => od.2 ol.2) (fun c => ol.1.2.1 c.1.1)
  let Kq : V → Prop := fun t => M_q t ∧ ∃ u, M_q u ∧ G.adj q u ∧ Join G M_q u t
  have Kq_reach : ∀ {z : V}, (G.adj q z ∨ ∃ t, Kq t ∧ G.adj t z) → ¬ Kq z →
      Can G (onSet C₁ ⊞ onSet Kq ⊞ single q 1 ⊞ single ctx.b₁ 2) (single z 1) := by
    intro z hz nkz
    have c2 : Can G (onSet C₁ ⊞ single q 1 ⊞ single ctx.b₁ 2) (single q 2) :=
      ((cb1_q.add (Can.refl (G := G) (single q 1))).more fun v => by simp only [addBoard]; omega).less fun v => by
        by_cases e : v = q <;> simp [addBoard, single, e]
    rcases hz with qz | ⟨t, ⟨_, u, ou, qu, ju⟩, tz⟩
    · exact (c2.trans (Can.move qz)).more fun v => by simp only [addBoard]; omega
    · have ju_K : Join G Kq u t := by
        have lift : ∀ {x}, (jx : Join G M_q u x) → Join G Kq u x := by
          intro x jx
          induction jx with
          | refl _ => exact .refl ⟨ou, u, ou, qu, .refl ou⟩
          | @tail a b j' ab ob ih => exact ih.tail ab ⟨ob, u, ou, qu, j'.tail ab ob⟩
        exact lift ju
      exact (((c2.trans (Can.move qu)).left (onSet Kq)).more fun v => by simp only [addBoard]; omega).trans
        ((go ju_K tz nkz).more fun v => by simp only [addBoard]; omega)
  -- Check `q` reaching `h₂`, `d₂`, or `d₁` via `Kq`:
  by_cases hq_h2 : G.adj q ctx.h₂ ∨ ∃ t, Kq t ∧ G.adj t ctx.h₂
  · have cq_h2 := Kq_reach hq_h2 (fun h => Mq_nh2 _ h.1 rfl)
    have w2 : Can G (onSet C₁ ⊞ onSet Kq ⊞ single q 1 ⊞ single ctx.h₂ 1 ⊞ single ctx.b₁ 2 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2) (single r 1) :=
      (((((cq_h2.add (Can.refl (G := G) (single ctx.h₂ 1))).add (Can.move ctx.a₂h₂)).add (Can.move ctx.b₂h₂)).more fun v => by
        simp only [addBoard]; omega).less fun v => by
        by_cases e : v = ctx.h₂ <;> simp [addBoard, single, e]).trans (Can.deliver.2 (hub_four_delivers ctx.hd₂ ctx.d₂r))
    refine ctx.wins_of_split_D₀ (fun v => ?_) w_h1_live w2
    have hle := ctx.le_D₀_parts (P₁ := fun t => O_live' t ∨ t = ctx.h₁) (P₂ := fun t => C₁ t ∨ Kq t ∨ t = q ∨ t = ctx.h₂)
      (fun t ht => ht.elim (fun o => o.1.1) (fun e => e ▸ ctx.h₁_od₀))
      (fun t ht => ht.elim (fun c => (sub t (C₁_sub t c)).1)
        (fun h => h.elim (fun k => Mq_od t k.1) (fun h' => h'.elim (fun e => e ▸ q_od) (fun e => e ▸ ctx.h₂_od₀))))
      (fun t ht h2 => ht.elim
        (fun ol => h2.elim (fun c => ol.1.2.1 (C₁_sub t c))
          (fun h => h.elim (fun k => Mq_nLive t k.1 ol) (fun h' => h'.elim ol.1.2.2.2.2 ol.1.2.2.2.1)))
        (fun e => h2.elim (fun c => (sub t (C₁_sub t c)).2.1 e)
          (fun h => h.elim (fun k => Mq_nh1 t k.1 e) (fun h' => h'.elim (fun eq' => q_nh₁ (eq'.symm.trans e)) (fun eh => ctx.h₁₂ (e.symm.trans eh)))))) v
    have hon1 : onSet O_live' v + single ctx.h₁ 1 v ≤ onSet (fun t => O_live' t ∨ t = ctx.h₁) v := by
      by_cases ol : O_live' v
      · simp [onSet, single, ol, ol.1.2.2.1]
      · by_cases eh : v = ctx.h₁
        · subst v; simp [onSet, single, ol]
        · simp [onSet, single, ol, eh]
    have hon2 : onSet C₁ v + onSet Kq v + single q 1 v + single ctx.h₂ 1 v ≤
        onSet (fun t => C₁ t ∨ Kq t ∨ t = q ∨ t = ctx.h₂) v := by
      by_cases c1 : C₁ v
      · have nk : ¬ Kq v := fun k => Mq_nC1 v k.1 c1
        have nq : v ≠ q := fun e => nRq (e ▸ C₁_sub v c1)
        simp [onSet, single, c1, nk, nq, (sub v (C₁_sub v c1)).2.2]
      · by_cases kv : Kq v
        · simp [onSet, single, c1, kv, Mq_nq v kv.1, Mq_nh2 v kv.1]
        · by_cases eqv : v = q
          · subst v; simp [onSet, single, c1, kv, q_nh₂]
          · by_cases eh : v = ctx.h₂
            · subst v; simp [onSet, single, c1, kv, q_nh₂.symm]
            · simp [onSet, single, c1, kv, eqv, eh]
    simp only [addBoard] at *; omega
  by_cases hq_d2 : G.adj q ctx.d₂ ∨ ∃ t, Kq t ∧ G.adj t ctx.d₂
  · have cq_d2 := Kq_reach hq_d2 (fun h => (Mq_od _ h.1).2.2 rfl)
    have ca2 : Can G (single ctx.h₂ 1 ⊞ single ctx.a₂ 2) (single ctx.d₂ 1) :=
      (((Can.refl (G := G) (single ctx.h₂ 1)).add (Can.move ctx.a₂h₂)).less fun v => by
        by_cases e : v = ctx.h₂ <;> simp [addBoard, single, e]).trans (Can.move ctx.hd₂)
    have w2 : Can G (onSet C₁ ⊞ onSet Kq ⊞ single q 1 ⊞ single ctx.h₂ 1 ⊞ single ctx.b₁ 2 ⊞ single ctx.a₂ 2) (single r 1) :=
      (LeafFiveProof.can_join_door ctx.d₂r cq_d2 ca2).more fun v => by simp only [addBoard]; omega
    refine ctx.wins_of_split_D₀ (fun v => ?_) w_h1_live w2
    have hle := ctx.le_D₀_parts (P₁ := fun t => O_live' t ∨ t = ctx.h₁) (P₂ := fun t => C₁ t ∨ Kq t ∨ t = q ∨ t = ctx.h₂)
      (fun t ht => ht.elim (fun o => o.1.1) (fun e => e ▸ ctx.h₁_od₀))
      (fun t ht => ht.elim (fun c => (sub t (C₁_sub t c)).1)
        (fun h => h.elim (fun k => Mq_od t k.1) (fun h' => h'.elim (fun e => e ▸ q_od) (fun e => e ▸ ctx.h₂_od₀))))
      (fun t ht h2 => ht.elim
        (fun ol => h2.elim (fun c => ol.1.2.1 (C₁_sub t c))
          (fun h => h.elim (fun k => Mq_nLive t k.1 ol) (fun h' => h'.elim ol.1.2.2.2.2 ol.1.2.2.2.1)))
        (fun e => h2.elim (fun c => (sub t (C₁_sub t c)).2.1 e)
          (fun h => h.elim (fun k => Mq_nh1 t k.1 e) (fun h' => h'.elim (fun eq' => q_nh₁ (eq'.symm.trans e)) (fun eh => ctx.h₁₂ (e.symm.trans eh)))))) v
    have hon1 : onSet O_live' v + single ctx.h₁ 1 v ≤ onSet (fun t => O_live' t ∨ t = ctx.h₁) v := by
      by_cases ol : O_live' v
      · simp [onSet, single, ol, ol.1.2.2.1]
      · by_cases eh : v = ctx.h₁
        · subst v; simp [onSet, single, ol]
        · simp [onSet, single, ol, eh]
    have hon2 : onSet C₁ v + onSet Kq v + single q 1 v + single ctx.h₂ 1 v ≤
        onSet (fun t => C₁ t ∨ Kq t ∨ t = q ∨ t = ctx.h₂) v := by
      by_cases c1 : C₁ v
      · have nk : ¬ Kq v := fun k => Mq_nC1 v k.1 c1
        have nq : v ≠ q := fun e => nRq (e ▸ C₁_sub v c1)
        simp [onSet, single, c1, nk, nq, (sub v (C₁_sub v c1)).2.2]
      · by_cases kv : Kq v
        · simp [onSet, single, c1, kv, Mq_nq v kv.1, Mq_nh2 v kv.1]
        · by_cases eqv : v = q
          · subst v; simp [onSet, single, c1, kv, q_nh₂]
          · by_cases eh : v = ctx.h₂
            · subst v; simp [onSet, single, c1, kv, q_nh₂.symm]
            · simp [onSet, single, c1, kv, eqv, eh]
    simp only [addBoard] at *; omega
  by_cases hq_d1 : G.adj q ctx.d₁ ∨ ∃ t, Kq t ∧ G.adj t ctx.d₁
  · -- `q` reaches `d₁` in `Kq`, and `Kq` is DISJOINT from `K₂` (since `K₂ ⊆ O_dead' ⊆ M_q` and `¬ hq_h2`)!
    have cq_d1 := Kq_reach hq_d1 (fun h => (Mq_od _ h.1).2.1 rfl)
    have disj_Kq_K2 : ∀ t, Kq t → ¬ K₂ t := fun t ⟨_, uq, ouq, quq, juq⟩ ⟨_, u2, _, h2u2, ju2⟩ =>
      hq_h2 (.inr ⟨u2, ⟨.inl ju2.first, uq, ouq, quq, juq.trans (ju2.symm.mono fun _ h => .inl h)⟩, G.symm h2u2⟩)
    by_cases h2_d1 : G.adj ctx.h₂ ctx.d₁ ∨ ∃ t, K₂ t ∧ G.adj t ctx.d₁
    · have c_h2_d1 : Can G (onSet K₂ ⊞ single ctx.h₂ 1 ⊞ single ctx.a₂ 2) (single ctx.d₁ 1) := by
        have c2 : Can G (single ctx.h₂ 1 ⊞ single ctx.a₂ 2) (single ctx.h₂ 2) :=
          ((Can.refl (G := G) (single ctx.h₂ 1)).add (Can.move ctx.a₂h₂)).less fun v => by
            by_cases e : v = ctx.h₂ <;> simp [addBoard, single, e]
        rcases h2_d1 with hd | ⟨t, ⟨_, u, ou, h2u, ju⟩, td1⟩
        · exact (c2.trans (Can.move hd)).more fun v => by simp only [addBoard]; omega
        · have ju_K : Join G K₂ u t := by
            have lift : ∀ {x}, (jx : Join G O_dead' u x) → Join G K₂ u x := by
              intro x jx
              induction jx with
              | refl _ => exact .refl ⟨ou, u, ou, h2u, .refl ou⟩
              | @tail a b j' ab ob ih => exact ih.tail ab ⟨ob, u, ou, h2u, j'.tail ab ob⟩
            exact lift ju
          exact (((c2.trans (Can.move h2u)).left (onSet K₂)).more fun v => by simp only [addBoard]; omega).trans
            ((go ju_K td1 (fun h => h.1.1.1.2.1 rfl)).more fun v => by simp only [addBoard]; omega)
      have w2 : Can G (onSet C₁ ⊞ onSet Kq ⊞ onSet K₂ ⊞ single q 1 ⊞ single ctx.h₂ 1 ⊞ single ctx.b₁ 2 ⊞ single ctx.a₂ 2) (single r 1) :=
        (LeafFiveProof.can_join_door ctx.d₁r cq_d1 c_h2_d1).more fun v => by simp only [addBoard]; omega
      refine ctx.wins_of_split_D₀ (fun v => ?_) w_h1_live w2
      have hle := ctx.le_D₀_parts (P₁ := fun t => O_live' t ∨ t = ctx.h₁)
        (P₂ := fun t => C₁ t ∨ Kq t ∨ K₂ t ∨ t = q ∨ t = ctx.h₂)
        (fun t ht => ht.elim (fun o => o.1.1) (fun e => e ▸ ctx.h₁_od₀))
        (fun t ht => ht.elim (fun c => (sub t (C₁_sub t c)).1)
          (fun h => h.elim (fun k => Mq_od t k.1) (fun h' => h'.elim (fun k => k.1.1.1)
            (fun h'' => h''.elim (fun e => e ▸ q_od) (fun e => e ▸ ctx.h₂_od₀)))))
        (fun t ht h2 => ht.elim
          (fun ol => h2.elim (fun c => ol.1.2.1 (C₁_sub t c))
            (fun h => h.elim (fun k => Mq_nLive t k.1 ol) (fun h' => h'.elim (fun k => k.1.2 ol.2)
              (fun h'' => h''.elim ol.1.2.2.2.2 ol.1.2.2.2.1))))
          (fun e => h2.elim (fun c => (sub t (C₁_sub t c)).2.1 e)
            (fun h => h.elim (fun k => Mq_nh1 t k.1 e) (fun h' => h'.elim (fun k => k.1.1.2.2.1 e)
              (fun h'' => h''.elim (fun eq' => q_nh₁ (eq'.symm.trans e)) (fun eh => ctx.h₁₂ (e.symm.trans eh))))))) v
      have hon1 : onSet O_live' v + single ctx.h₁ 1 v ≤ onSet (fun t => O_live' t ∨ t = ctx.h₁) v := by
        by_cases ol : O_live' v
        · simp [onSet, single, ol, ol.1.2.2.1]
        · by_cases eh : v = ctx.h₁
          · subst v; simp [onSet, single, ol]
          · simp [onSet, single, ol, eh]
      have hon2 : onSet C₁ v + onSet Kq v + onSet K₂ v + single q 1 v + single ctx.h₂ 1 v ≤
          onSet (fun t => C₁ t ∨ Kq t ∨ K₂ t ∨ t = q ∨ t = ctx.h₂) v := by
        by_cases c1 : C₁ v
        · have nkq : ¬ Kq v := fun k => Mq_nC1 v k.1 c1
          have nk2 : ¬ K₂ v := fun k => k.1.1.2.1 (C₁_sub v c1)
          have nq : v ≠ q := fun e => nRq (e ▸ C₁_sub v c1)
          simp [onSet, single, c1, nkq, nk2, nq, (sub v (C₁_sub v c1)).2.2]
        · by_cases kqv : Kq v
          · simp [onSet, single, c1, kqv, disj_Kq_K2 v kqv, Mq_nq v kqv.1, Mq_nh2 v kqv.1]
          · by_cases k2v : K₂ v
            · simp [onSet, single, c1, kqv, k2v, k2v.1.1.2.2.2.2, k2v.1.1.2.2.2.1]
            · by_cases eqv : v = q
              · subst v; simp [onSet, single, c1, kqv, k2v, q_nh₂]
              · by_cases eh : v = ctx.h₂
                · subst v; simp [onSet, single, c1, kqv, k2v, q_nh₂.symm]
                · simp [onSet, single, c1, kqv, k2v, eqv, eh]
      simp only [addBoard] at *; omega
    · rcases reach_two_or_cut (R := C₂') (a := ctx.a₂) (b := ctx.b₂) (t := ctx.h₁)
          (.inl (.refl ha₂C2)) (.inr (.refl hb₂C2)) (fun h => (sub _ (C₂'_sub _ h).1).2.1 rfl) with send2 | ⟨Y₂, hY2C, hY2nh1, hY2cases⟩
      · have c_c2_d1 : Can G (onSet C₂' ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2) (single ctx.d₁ 1) :=
          send2.trans (Can.move ctx.hd₁)
        have w2 : Can G (onSet C₁ ⊞ onSet Kq ⊞ onSet C₂' ⊞ single q 1 ⊞ single ctx.b₁ 2 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2) (single r 1) :=
          (LeafFiveProof.can_join_door ctx.d₁r cq_d1 c_c2_d1).more fun v => by simp only [addBoard]; omega
        refine ctx.wins_of_split_D₀ (fun v => ?_) w_h1_live w2
        have hle := ctx.le_D₀_parts (P₁ := fun t => O_live' t ∨ t = ctx.h₁) (P₂ := fun t => C₁ t ∨ Kq t ∨ C₂' t ∨ t = q)
          (fun t ht => ht.elim (fun o => o.1.1) (fun e => e ▸ ctx.h₁_od₀))
          (fun t ht => ht.elim (fun c => (sub t (C₁_sub t c)).1)
            (fun h => h.elim (fun k => Mq_od t k.1) (fun h' => h'.elim (fun c => (sub t (C₂'_sub t c).1).1) (fun e => e ▸ q_od))))
          (fun t ht h2 => ht.elim
            (fun ol => h2.elim (fun c => ol.1.2.1 (C₁_sub t c))
              (fun h => h.elim (fun k => Mq_nLive t k.1 ol) (fun h' => h'.elim (fun c => ol.1.2.1 (C₂'_sub t c).1) ol.1.2.2.2.2)))
            (fun e => h2.elim (fun c => (sub t (C₁_sub t c)).2.1 e)
              (fun h => h.elim (fun k => Mq_nh1 t k.1 e) (fun h' => h'.elim (fun c => (sub t (C₂'_sub t c).1).2.1 e)
                (fun eq' => q_nh₁ (eq'.symm.trans e)))))) v
        have hon1 : onSet O_live' v + single ctx.h₁ 1 v ≤ onSet (fun t => O_live' t ∨ t = ctx.h₁) v := by
          by_cases ol : O_live' v
          · simp [onSet, single, ol, ol.1.2.2.1]
          · by_cases eh : v = ctx.h₁
            · subst v; simp [onSet, single, ol]
            · simp [onSet, single, ol, eh]
        have hon2 : onSet C₁ v + onSet Kq v + onSet C₂' v + single q 1 v ≤
            onSet (fun t => C₁ t ∨ Kq t ∨ C₂' t ∨ t = q) v := by
          by_cases c1 : C₁ v
          · have nkq : ¬ Kq v := fun k => Mq_nC1 v k.1 c1
            have nc2 : ¬ C₂' v := fun c => (C₂'_sub v c).2 c1
            have nq : v ≠ q := fun e => nRq (e ▸ C₁_sub v c1)
            simp [onSet, single, c1, nkq, nc2, nq]
          · by_cases kqv : Kq v
            · have nc2 : ¬ C₂' v := fun c => Mq_nC2' v kqv.1 c
              simp [onSet, single, c1, kqv, nc2, Mq_nq v kqv.1]
            · by_cases c2 : C₂' v
              · have nq : v ≠ q := fun e => nRq (e ▸ (C₂'_sub v c2).1)
                simp [onSet, single, c1, kqv, c2, nq]
              · by_cases eqv : v = q
                · subst v; simp [onSet, single, c1, kqv, c2]
                · simp [onSet, single, c1, kqv, c2, eqv]
        simp only [addBoard] at *; omega
      · exfalso
        have hS1 : sites G (Shell G C₂' Y₂) ≤ 1 := by rcases hY2cases with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
        obtain ⟨y₀, hy₀⟩ : ∃ y₀, Y₂ y₀ := by rcases hY2cases with ⟨ha, _, _⟩ | ⟨ha | hb, _⟩ <;> exact ⟨_, by assumption⟩
        exact kill_Y2 (fun h => h2_d1 (.inr h)) (fun h => h2_d1 (.inl h)) Y₂ hY2C hY2nh1 hS1 ⟨y₀, hy₀⟩
  -- Otherwise `Wq := C₁ ∪ {q} ∪ Kq` has ONLY exit `h₁` (`no_one_exit` contradiction)!
  exfalso
  let Wq : V → Prop := fun v => C₁ v ∨ v = q ∨ Kq v
  refine ctx.no_one_exit (W := Wq) (x₀ := ctx.a₁) (u := ctx.h₁) (.inl (.inl (.refl ha₁)))
    (by rintro (c | e | k); exact nRr (C₁_sub r c); exact q_od.1 e.symm; exact (Mq_od r k.1).1 rfl)
    ctx.h₁r fun a b ha ab nb => ?_
  by_cases bh1 : b = ctx.h₁; · exact bh1
  exfalso
  have nc1b : ¬ C₁ b := fun h => nb (.inl h)
  have bq : b ≠ q := fun h => nb (.inr (.inl h))
  have nkqb : ¬ Kq b := fun h => nb (.inr (.inr h))
  rcases ha with c1a | rfl | ⟨ma, u, ou, qu, ju⟩
  · rcases C₁_ex a b c1a ab nc1b with e | e
    · exact bh1 e
    · exact bq e
  · have br : b ≠ r := fun e => hq_esc (.inl (e ▸ ab))
    have bd1 : b ≠ ctx.d₁ := fun e => hq_d1 (.inl (e ▸ ab))
    have bd2 : b ≠ ctx.d₂ := fun e => hq_d2 (.inl (e ▸ ab))
    have bh2 : b ≠ ctx.h₂ := fun e => hq_h2 (.inl (e ▸ ab))
    by_cases rb : R b
    · have c2b : C₂ b := ⟨rb, nc1b⟩
      by_cases c2'b : C₂' b
      · exact h2_q (c2'b.imp (fun j => ⟨b, j, G.symm ab⟩) (fun j => ⟨b, j, G.symm ab⟩))
      · exact nkqb ⟨.inr ⟨c2b, c2'b⟩, b, .inr ⟨c2b, c2'b⟩, ab, .refl (.inr ⟨c2b, c2'b⟩)⟩
    · have ob : O_out' b := ⟨⟨br, bd1, bd2⟩, rb, bh1, bh2, bq⟩
      have ndb : ¬ ReachR G r O_out' b := fun hr => hq_esc (.inr ⟨b, ⟨ob, hr⟩, ab⟩)
      exact nkqb ⟨.inl ⟨ob, ndb⟩, b, .inl ⟨ob, ndb⟩, ab, .refl (.inl ⟨ob, ndb⟩)⟩
  · have bh2 : b ≠ ctx.h₂ := fun e => hq_h2 (.inr ⟨a, ⟨ma, u, ou, qu, ju⟩, e ▸ ab⟩)
    rcases ma with oa | ⟨c2a, nc2'a⟩
    · have br : b ≠ r := fun e => oa.2 ⟨a, .refl oa.1, e ▸ ab⟩
      have bd1 : b ≠ ctx.d₁ := fun e => hq_d1 (.inr ⟨a, ⟨.inl oa, u, ou, qu, ju⟩, e ▸ ab⟩)
      have bd2 : b ≠ ctx.d₂ := fun e => hq_d2 (.inr ⟨a, ⟨.inl oa, u, ou, qu, ju⟩, e ▸ ab⟩)
      by_cases rb : R b
      · have c2b : C₂ b := ⟨rb, nc1b⟩
        by_cases c2'b : C₂' b
        · rcases C₂'_ex b a c2'b (G.symm ab) (fun h => oa.1.2.1 (C₂'_sub a h).1) with e | e
          · exact oa.1.2.2.1 e
          · exact oa.1.2.2.2.1 e
        · exact nkqb ⟨.inr ⟨c2b, c2'b⟩, u, ou, qu, ju.tail ab (.inr ⟨c2b, c2'b⟩)⟩
      · have ob : O_out' b := ⟨⟨br, bd1, bd2⟩, rb, bh1, bh2, bq⟩
        have ndb : ¬ ReachR G r O_out' b := fun hr => oa.2 (hr.step oa.1 ab)
        exact nkqb ⟨.inl ⟨ob, ndb⟩, u, ou, qu, ju.tail ab (.inl ⟨ob, ndb⟩)⟩
    · by_cases rb : R b
      · have c2b : C₂ b := ⟨rb, nc1b⟩
        by_cases c2'b : C₂' b
        · exact nc2'a (c2'b.imp (fun j => j.tail (G.symm ab) c2a) (fun j => j.tail (G.symm ab) c2a))
        · exact nkqb ⟨.inr ⟨c2b, c2'b⟩, u, ou, qu, ju.tail ab (.inr ⟨c2b, c2'b⟩)⟩
      · rcases ex a b c2a.1 ab rb with eb | eb | eb
        · exact bh1 eb
        · exact bh2 eb
        · exact bq eb

/-- **Helper 4 (`case_h₁_h₂_q` — Cut B on `D₀`):**
    `R ⊆ Od₀ \ {h₁, h₂}`, `q ∈ Od₀ \ (R ∪ {h₁, h₂})`, `N(R) ⊆ {h₁, h₂, q}`, `a₁, b₁, a₂, b₂ ∈ R`. -/
theorem case_h₁_h₂_q {R : V → Prop} {q : V}
    (sub : ∀ v, R v → ctx.Od₀ v ∧ v ≠ ctx.h₁ ∧ v ≠ ctx.h₂)
    (q_od : ctx.Od₀ q) (q_nh₁ : q ≠ ctx.h₁) (q_nh₂ : q ≠ ctx.h₂) (nRq : ¬ R q)
    (ex : ∀ a b, R a → G.adj a b → ¬ R b → b = ctx.h₁ ∨ b = ctx.h₂ ∨ b = q)
    (ha₁ : R ctx.a₁) (hb₁ : R ctx.b₁) (ha₂ : R ctx.a₂) (hb₂ : R ctx.b₂) :
    Delivers G E r 2 := by
  classical
  have nRr : ¬ R r := fun h => (sub r h).1.1 rfl
  have hR_no_r : ∀ v, R v → ¬ G.adj v r := fun v hv vr => by
    rcases ex v r hv vr nRr with e | e | e
    · exact ctx.h₁r e.symm
    · exact ctx.h₂r e.symm
    · exact q_od.1 e.symm
  let O_out' : V → Prop := fun t => ctx.Od₀ t ∧ ¬ R t ∧ t ≠ ctx.h₁ ∧ t ≠ ctx.h₂ ∧ t ≠ q
  by_cases h1_esc : ∃ v, O_out' v ∧ G.adj ctx.h₁ v ∧ ReachR G r O_out' v
  · exact ctx.case_h₁_h₂_q_h1_esc sub q_od q_nh₁ q_nh₂ nRq ex ha₁ hb₁ ha₂ hb₂ h1_esc
  by_cases h2_esc : ∃ v, O_out' v ∧ G.adj ctx.h₂ v ∧ ReachR G r O_out' v
  · exact ctx.swap.case_h₁_h₂_q_h1_esc
      (fun v hv => ⟨⟨(sub v hv).1.1, (sub v hv).1.2.2, (sub v hv).1.2.1⟩, (sub v hv).2.2, (sub v hv).2.1⟩)
      ⟨q_od.1, q_od.2.2, q_od.2.1⟩ q_nh₂ q_nh₁ nRq
      (fun a b ha ab nb => by rcases ex a b ha ab nb with h | h | h; exact .inr (.inl h); exact .inl h; exact .inr (.inr h))
      ha₂ hb₂ ha₁ hb₁
      (by obtain ⟨v, ov, hv, ⟨w, jw, wr⟩⟩ := h2_esc
          exact ⟨v, ⟨⟨ov.1.1, ov.1.2.2, ov.1.2.1⟩, ov.2.1, ov.2.2.2.1, ov.2.2.1, ov.2.2.2.2⟩, hv,
            ⟨w, jw.mono fun _ h => ⟨⟨h.1.1, h.1.2.2, h.1.2.1⟩, h.2.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2⟩, wr⟩⟩)
  -- Neither `h₁` nor `h₂` reaches `r` in `O_out'`. By `escape_of_three_pairs` (`Z = {d₁, d₂, h₁, h₂, q}`), `q` reaches `r` in `O_out'`!
  have q_esc : G.adj q r ∨ ∃ v, O_out' v ∧ G.adj q v ∧ ReachR G r O_out' v := by
    let Z : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ v = q
    have hZr : ¬ Z r := by
      rintro (e | e | e | e | e)
      · exact ctx.d₁_ne_r e.symm
      · exact ctx.d₂_ne_r e.symm
      · exact ctx.h₁r e.symm
      · exact ctx.h₂r e.symm
      · exact q_od.1 e.symm
    have hZ5 : sites G Z ≤ 5 := by
      change sites G (fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ v = q) ≤ 5
      have s1 := sites_or (G := G) (fun v => v = ctx.d₁) (fun v => v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ v = q)
      have s2 := sites_or (G := G) (fun v => v = ctx.d₂) (fun v => v = ctx.h₁ ∨ v = ctx.h₂ ∨ v = q)
      have s3 := sites_or (G := G) (fun v => v = ctx.h₁) (fun v => v = ctx.h₂ ∨ v = q)
      have s4 := sites_or (G := G) (fun v => v = ctx.h₂) (fun v => v = q)
      simp only [sites_eq] at s1 s2 s3 s4; omega
    obtain ⟨z, hz, ⟨u, hu, uz⟩, hzr | ⟨v0, ov0, zv0, ⟨w0, jw0, w0r⟩⟩⟩ :=
      escape_of_three_pairs ctx.up hZr hZ5
        (fun v hv => ⟨(sub v hv).1.1, by
          rintro (rfl | rfl | rfl | rfl | rfl)
          · exact (sub _ hv).1.2.1 rfl
          · exact (sub _ hv).1.2.2 rfl
          · exact (sub _ hv).2.1 rfl
          · exact (sub _ hv).2.2 rfl
          · exact nRq hv⟩) ha₁ fun a b ha ab nb =>
          (ex a b ha ab nb).elim (fun e => .inr (.inr (.inl e)))
            (fun h => h.elim (fun e => .inr (.inr (.inr (.inl e)))) (fun e => .inr (.inr (.inr (.inr e)))))
    · have nRz : ¬ R z := fun rz => by
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · exact (sub _ rz).1.2.1 rfl
        · exact (sub _ rz).1.2.2 rfl
        · exact (sub _ rz).2.1 rfl
        · exact (sub _ rz).2.2 rfl
        · exact nRq rz
      rcases ex u z hu uz nRz with ez | ez | ez
      · exact absurd (ez ▸ hzr) ctx.h₁_nr
      · exact absurd (ez ▸ hzr) ctx.h₂_nr
      · exact .inl (ez ▸ hzr)
    · have nRz : ¬ R z := fun rz => by
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · exact (sub _ rz).1.2.1 rfl
        · exact (sub _ rz).1.2.2 rfl
        · exact (sub _ rz).2.1 rfl
        · exact (sub _ rz).2.2 rfl
        · exact nRq rz
      have nRv0 : ¬ R v0 := fun rv0 => by
        have rw0 : R w0 := jw0.stay rv0 fun a b ha ab ob => Classical.byContradiction fun nb => by
          rcases ex a b ha ab nb with eb | eb | eb
          · exact ob.2 (.inr (.inr (.inl eb)))
          · exact ob.2 (.inr (.inr (.inr (.inl eb))))
          · exact ob.2 (.inr (.inr (.inr (.inr eb))))
        exact hR_no_r w0 rw0 w0r
      have oz_out : ∀ t, (t ≠ r ∧ ¬ Z t) → ¬ R t → O_out' t := fun t ⟨tr, nzt⟩ nrt =>
        ⟨⟨tr, fun e => nzt (.inl e), fun e => nzt (.inr (.inl e))⟩, nrt,
          fun e => nzt (.inr (.inr (.inl e))), fun e => nzt (.inr (.inr (.inr (.inl e)))),
          fun e => nzt (.inr (.inr (.inr (.inr e))))⟩
      have stay_nR : ∀ t, Join G (fun a => a ≠ r ∧ ¬ Z a) v0 t → ¬ R t := fun t jt rt => by
        have rw0 : R w0 := (jt.symm.trans jw0).stay rt fun a b ha ab ob => Classical.byContradiction fun nb => by
          rcases ex a b ha ab nb with eb | eb | eb
          · exact ob.2 (.inr (.inr (.inl eb)))
          · exact ob.2 (.inr (.inr (.inr (.inl eb))))
          · exact ob.2 (.inr (.inr (.inr (.inr eb))))
        exact hR_no_r w0 rw0 w0r
      have lift : ∀ {t}, (jt : Join G (fun a => a ≠ r ∧ ¬ Z a) v0 t) → Join G O_out' v0 t := by
        intro t jt
        induction jt with
        | refl _ => exact .refl (oz_out v0 ov0 nRv0)
        | @tail a b j' ab ob ih => exact ih.tail ab (oz_out b ob (stay_nR b (j'.tail ab ob)))
      have hr_out : ReachR G r O_out' v0 := ⟨w0, lift jw0, w0r⟩
      rcases ex u z hu uz nRz with ez | ez | ez
      · exact absurd ⟨v0, oz_out v0 ov0 nRv0, ez ▸ zv0, hr_out⟩ h1_esc
      · exact absurd ⟨v0, oz_out v0 ov0 nRv0, ez ▸ zv0, hr_out⟩ h2_esc
      · exact .inr ⟨v0, oz_out v0 ov0 nRv0, ez ▸ zv0, hr_out⟩
  have win_q : Can G (onSet O_out' ⊞ single q 2) (single r 1) := by
    rcases q_esc with qr | ⟨v, ov, qv, hr⟩
    · exact (Can.move qr).more fun w => by simp only [addBoard]; omega
    · exact (((Can.move qv).left (onSet O_out')).more fun w => by simp only [addBoard]; omega).trans
        ((hr.can (fun h => h.1.1 rfl)).more fun w => by simp only [addBoard]; omega)
  -- Helper: dead region outside `R` reachable from `h₁, h₂` (`K_dead`), so `upN_two_layers` rules out any `Y ⊆ R` with `|L₁| ≤ 2` (`L₁ ⊆ R ∪ {h₁, h₂}`) and `L₂ = {d₁, d₂, q}`.
  let K_dead : V → Prop := fun t => O_out' t ∧ ¬ ReachR G r O_out' t
  have K_dead_ex : ∀ a b, K_dead a → G.adj a b → ¬ K_dead b →
      b = ctx.d₁ ∨ b = ctx.d₂ ∨ b = ctx.h₁ ∨ b = ctx.h₂ ∨ b = q ∨ R b := fun a b ka ab nkb => by
    have br : b ≠ r := fun e => ka.2 ⟨a, .refl ka.1, e ▸ ab⟩
    by_cases bd1 : b = ctx.d₁; · exact .inl bd1
    by_cases bd2 : b = ctx.d₂; · exact .inr (.inl bd2)
    by_cases bh1 : b = ctx.h₁; · exact .inr (.inr (.inl bh1))
    by_cases bh2 : b = ctx.h₂; · exact .inr (.inr (.inr (.inl bh2)))
    by_cases bq : b = q; · exact .inr (.inr (.inr (.inr (.inl bq))))
    by_cases rb : R b; · exact .inr (.inr (.inr (.inr (.inr rb))))
    exfalso
    have ob : O_out' b := ⟨⟨br, bd1, bd2⟩, rb, bh1, bh2, bq⟩
    exact ka.2 ((Classical.byContradiction fun n => nkb ⟨ob, n⟩).step ka.1 ab)
  have kill_2layer_q : ∀ (Y L₁ : V → Prop) (y₀ : V), (∀ v, Y v → R v) → Y y₀ →
      (∀ v, L₁ v → R v ∨ v = ctx.h₁ ∨ v = ctx.h₂) → sites G L₁ ≤ 2 →
      (∀ a b, Y a → G.adj a b → ¬ Y b → L₁ b) → False := by
    intro Y L₁ y₀ hYR hy0 hL1sub hL1_2 hYex
    let M₃ : V → Prop := fun v => (R v ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ K_dead v) ∧ ¬ Y v ∧ ¬ L₁ v
    let L₂ : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = q
    let kl : V → Nat := fun v => if Y v then 1 else if L₁ v then 2 else if M₃ v then 3 else if L₂ v then 4 else 0
    have hkr : kl r = 0 := by
      have h1 : ¬ Y r := fun h => nRr (hYR r h)
      have h2 : ¬ L₁ r := fun h => (hL1sub r h).elim nRr (fun h' => h'.elim ctx.h₁r.symm ctx.h₂r.symm)
      have h3 : ¬ M₃ r := fun h => h.1.elim nRr (fun h' => h'.elim ctx.h₁r.symm (fun h'' => h''.elim ctx.h₂r.symm (fun k => k.1.1.1 rfl)))
      have h4 : ¬ L₂ r := fun h => h.elim ctx.d₁_ne_r.symm (fun h' => h'.elim ctx.d₂_ne_r.symm q_od.1.symm)
      simp [kl, h1, h2, h3, h4]
    have hky0 : kl y₀ = 1 := by simp [kl, hy0]
    have hbig := upN_two_layers ctx.up kl hkr hky0
      (fun a b ab ha => by
        have ay : Y a := by
          by_cases h : Y a; · exact h
          simp only [kl, if_neg h] at ha
          split at ha; · omega
          split at ha; · omega
          split at ha <;> omega
        by_cases by' : Y b
        · left; simp [kl, by']
        · right; have bl1 : L₁ b := hYex a b ay ab by'; simp [kl, by', bl1])
      (fun a b ab ha => by
        have aLM : L₁ a ∨ M₃ a := by
          by_cases h1 : Y a; · simp [kl, h1] at ha
          by_cases h2 : L₁ a; · exact .inl h2
          by_cases h3 : M₃ a; · exact .inr h3
          simp only [kl, if_neg h1, if_neg h2, if_neg h3] at ha; split at ha <;> omega
        have hstep : Y b ∨ L₁ b ∨ M₃ b ∨ L₂ b := by
          by_cases bY : Y b; · exact .inl bY
          by_cases bL : L₁ b; · exact .inr (.inl bL)
          by_cases bM : M₃ b; · exact .inr (.inr (.inl bM))
          right; right; right
          by_cases bd1 : b = ctx.d₁; · exact .inl bd1
          by_cases bd2 : b = ctx.d₂; · exact .inr (.inl bd2)
          by_cases bq : b = q; · exact .inr (.inr bq)
          exfalso
          have ha' : R a ∨ a = ctx.h₁ ∨ a = ctx.h₂ ∨ K_dead a :=
            aLM.elim (fun h => (hL1sub a h).elim Or.inl (fun h' => h'.elim (fun e => .inr (.inl e)) (fun e => .inr (.inr (.inl e))))) (fun h => h.1)
          rcases ha' with ra | rfl | rfl | ka
          · by_cases rb : R b
            · exact bM ⟨.inl rb, bY, bL⟩
            · rcases ex a b ra ab rb with eb | eb | eb
              · exact bM ⟨.inr (.inl eb), bY, bL⟩
              · exact bM ⟨.inr (.inr (.inl eb)), bY, bL⟩
              · exact bq eb
          · by_cases rb : R b
            · exact bM ⟨.inl rb, bY, bL⟩
            · by_cases bh2 : b = ctx.h₂
              · exact bM ⟨.inr (.inr (.inl bh2)), bY, bL⟩
              · have br : b ≠ r := fun e => ctx.h₁_nr (e ▸ ab)
                have bh1 : b ≠ ctx.h₁ := fun e => G.irrefl _ (e ▸ ab)
                have ob : O_out' b := ⟨⟨br, bd1, bd2⟩, rb, bh1, bh2, bq⟩
                exact bM ⟨.inr (.inr (.inr ⟨ob, fun hr => h1_esc ⟨b, ob, ab, hr⟩⟩)), bY, bL⟩
          · by_cases rb : R b
            · exact bM ⟨.inl rb, bY, bL⟩
            · by_cases bh1 : b = ctx.h₁
              · exact bM ⟨.inr (.inl bh1), bY, bL⟩
              · have br : b ≠ r := fun e => ctx.h₂_nr (e ▸ ab)
                have bh2 : b ≠ ctx.h₂ := fun e => G.irrefl _ (e ▸ ab)
                have ob : O_out' b := ⟨⟨br, bd1, bd2⟩, rb, bh1, bh2, bq⟩
                exact bM ⟨.inr (.inr (.inr ⟨ob, fun hr => h2_esc ⟨b, ob, ab, hr⟩⟩)), bY, bL⟩
          · by_cases kb : K_dead b
            · exact bM ⟨.inr (.inr (.inr kb)), bY, bL⟩
            · rcases K_dead_ex a b ka ab kb with eb | eb | eb | eb | eb | rb
              · exact bd1 eb
              · exact bd2 eb
              · exact bM ⟨.inr (.inl eb), bY, bL⟩
              · exact bM ⟨.inr (.inr (.inl eb)), bY, bL⟩
              · exact bq eb
              · exact bM ⟨.inl rb, bY, bL⟩
        rcases hstep with h | h | h | h
        · simp [kl, h]
        · by_cases hy : Y b
          · simp [kl, hy]
          · simp [kl, hy, h]
        · by_cases hy : Y b; · simp [kl, hy]
          by_cases hl : L₁ b; · simp [kl, hy, hl]
          simp [kl, hy, hl, h]
        · by_cases hy : Y b; · simp [kl, hy]
          by_cases hl : L₁ b; · simp [kl, hy, hl]
          by_cases hm : M₃ b; · simp [kl, hy, hl, hm]
          simp [kl, hy, hl, hm, h])
      (fun v => by simp only [kl]; split; omega; split; omega; split; omega; split <;> omega)
    have hsmall : sites G (fun v => kl v = 2 ∨ kl v = 4) ≤ sites G (fun v => L₁ v ∨ L₂ v) :=
      sites_mono fun v hv => by
        by_cases h1 : Y v; · simp [kl, h1] at hv
        by_cases h2 : L₁ v; · exact .inl h2
        by_cases h3 : M₃ v; · simp [kl, h1, h2, h3] at hv
        by_cases h4 : L₂ v; · exact .inr h4
        simp [kl, h1, h2, h3, h4] at hv
    have s0 := sites_or (G := G) L₁ L₂
    have s2 : sites G L₂ ≤ 3 := by
      change sites G (fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = q) ≤ 3
      have a := sites_or (G := G) (fun v => v = ctx.d₁) (fun v => v = ctx.d₂ ∨ v = q)
      have b := sites_or (G := G) (fun v => v = ctx.d₂) (fun v => v = q)
      simp only [sites_eq] at a b; omega
    omega
  -- Helper: run `menger_cap` (`k = 4`) on `R` (`D₀`, 4 pairs `{a₁, b₁, a₂, b₂}`) to `{h (3), q (1)}`!
  have flow_or_cut : ∀ (h a b a' b' : V), (h = ctx.h₁ ∧ a = ctx.a₁ ∧ b = ctx.b₁ ∧ a' = ctx.a₂ ∧ b' = ctx.b₂ ∨
      h = ctx.h₂ ∧ a = ctx.a₂ ∧ b = ctx.b₂ ∧ a' = ctx.a₁ ∧ b' = ctx.b₁) →
      Delivers G E r 2 ∨ ∃ X' : V → Prop, (∀ v, X' v → R v) ∧ X' a' ∧ X' b' ∧
        ∀ x y, X' x → G.adj x y → ¬ X' y → y = (if h = ctx.h₁ then ctx.h₂ else ctx.h₁) ∨ y = q := by
    intro h a b a' b' hrole
    have h_ne_q : h ≠ q := by rcases hrole with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact q_nh₁.symm; exact q_nh₂.symm
    have h_hd : ∃ d, G.adj h d ∧ G.adj d r ∧ d ≠ r := by
      rcases hrole with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ⟨ctx.d₁, ctx.hd₁, ctx.d₁r, ctx.d₁_ne_r⟩
      · exact ⟨ctx.d₂, ctx.hd₂, ctx.d₂r, ctx.d₂_ne_r⟩
    have h_od : ctx.Od₀ h := by rcases hrole with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact ctx.h₁_od₀; exact ctx.h₂_od₀
    have nRh : ¬ R h := by rcases hrole with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact fun x => (sub _ x).2.1 rfl; exact fun x => (sub _ x).2.2 rfl
    let h' : V := if h = ctx.h₁ then ctx.h₂ else ctx.h₁
    have hh' : h' ≠ h := by dsimp [h']; rcases hrole with ⟨rfl, _⟩ | ⟨rfl, _⟩; simp [ctx.h₁₂.symm]; simp [ctx.h₁₂.symm, ctx.h₁₂]
    have ah : G.adj a h := by rcases hrole with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩; exact ctx.a₁h₁; exact ctx.a₂h₂
    have bh : G.adj b h := by rcases hrole with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩; exact ctx.b₁h₁; exact ctx.b₂h₂
    have ha' : R a' := by rcases hrole with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩; exact ha₂; exact ha₁
    have hb' : R b' := by rcases hrole with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩; exact hb₂; exact hb₁
    have ha : R a := by rcases hrole with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩; exact ha₁; exact ha₂
    have hb : R b := by rcases hrole with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩; exact hb₁; exact hb₂
    have a'h' : G.adj a' h' := by dsimp [h']; rcases hrole with ⟨rfl, _, _, rfl, _⟩ | ⟨rfl, _, _, rfl, _⟩; simp [ctx.a₂h₂]; simp [ctx.h₁₂.symm, ctx.a₁h₁]
    have b'h' : G.adj b' h' := by dsimp [h']; rcases hrole with ⟨rfl, _, _, _, rfl⟩ | ⟨rfl, _, _, _, rfl⟩; simp [ctx.b₂h₂]; simp [ctx.h₁₂.symm, ctx.b₁h₁]
    have h'_r : h' ≠ r := by dsimp [h']; split; exact ctx.h₂r; exact ctx.h₁r
    let Sink : V → Prop := fun v => v = h ∨ v = q
    have hsup0 : ∀ v, Sink v → ctx.sup₀ v = 0 := by
      rintro v (rfl | ev)
      · rcases hrole with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · simp [sup₀, ctx.a₁_ne.2.2.2.2.1.symm, ctx.b₁_ne.2.2.2.2.1.symm, ctx.a₂_ne.2.2.2.2.1.symm, ctx.b₂_ne.2.2.2.2.1.symm]
        · simp [sup₀, ctx.a₁_ne.2.2.2.2.2.symm, ctx.b₁_ne.2.2.2.2.2.symm, ctx.a₂_ne.2.2.2.2.2.symm, ctx.b₂_ne.2.2.2.2.2.symm]
      · subst v
        have n1 : q ≠ ctx.a₁ := fun e => nRq (e ▸ ha₁)
        have n2 : q ≠ ctx.b₁ := fun e => nRq (e ▸ hb₁)
        have n3 : q ≠ ctx.a₂ := fun e => nRq (e ▸ ha₂)
        have n4 : q ≠ ctx.b₂ := fun e => nRq (e ▸ hb₂)
        simp [sup₀, n1, n2, n3, n4]
    rcases menger_cap (G := G) ctx.sup₀ (fun w => if w = h then 3 else 1) R Sink 4 hsup0 with
        ⟨m, madj, mstop, mhit, mcap, mbal⟩ | ⟨X, nX, sm⟩
    · left
      have hcan := can_of_menger_cap (B := onSet R ⊞ (fun v => 2 * ctx.sup₀ v)) madj mstop mbal fun v hv => by
        by_cases rv : R v
        · simp only [if_pos rv, addBoard, onSet]; omega
        · simp only [if_neg rv, addBoard, onSet]; omega
      have hsum : into G m h + into G m q = 4 := by
        have eq1 : total G.verts (fun v => if Sink v then into G m v else 0) =
            total G.verts (fun v => (if v = h then into G m h else 0) + (if v = q then into G m q else 0)) := by
          refine total_congr fun v _ => ?_
          by_cases e1 : v = h
          · subst v; simp [Sink, h_ne_q]
          · by_cases e2 : v = q
            · subst v; simp [Sink, h_ne_q.symm]
            · simp [Sink, e1, e2]
        rw [total_add, total_ite_eq G.nodup (G.complete h), total_ite_eq G.nodup (G.complete q)] at eq1
        rw [← eq1]; exact (total_congr fun v _ => by by_cases e : Sink v <;> simp [e]).trans mhit
      have ch : into G m h ≤ 3 := by have := mcap h (.inl rfl); simp at this; exact this
      have cq : into G m q ≤ 1 := by have := mcap q (.inr rfl); simp [h_ne_q.symm] at this; exact this
      have hh3 : into G m h = 3 := by omega
      have hq1 : into G m q = 1 := by omega
      obtain ⟨d, hd, dr, _⟩ := h_hd
      have c_end : Can G (onSet O_out' ⊞ single h 1 ⊞ single q 1 ⊞
          (fun v => if Sink v then (onSet R ⊞ (fun u => 2 * ctx.sup₀ u)) v + into G m v else 0)) (single r 2) := by
        have wh : Can G (single h 4) (single r 1) := Can.deliver.2 (hub_four_delivers hd dr)
        refine ((wh.add win_q).more fun v => ?_).less fun v => by by_cases vr : v = r <;> simp [addBoard, single, vr]
        by_cases e1 : v = h
        · subst v; simp [Sink, addBoard, single, h_ne_q, hh3]; omega
        · by_cases e2 : v = q
          · subst v; simp [Sink, addBoard, single, h_ne_q.symm, hq1]; omega
          · simp [Sink, addBoard, single, e1, e2]
      refine ctx.delivers_of_D₀ (Can.deliver.1 (((hcan.left (onSet O_out' ⊞ single h 1 ⊞ single q 1)).trans
        (c_end.more fun v => by by_cases sv : Sink v <;> simp only [addBoard, sv, if_pos, if_neg] <;> omega)).more fun v => ?_))
      have hle := ctx.le_D₀_parts (P₁ := O_out') (P₂ := fun t => R t ∨ t = h ∨ t = q)
        (fun _ o => o.1)
        (fun t ht => ht.elim (fun rt => (sub t rt).1) (fun ht' => ht'.elim (fun e => e ▸ h_od) (fun e => e ▸ q_od)))
        (fun t o h2 => h2.elim o.2.1 (fun ht' => ht'.elim (fun e => by
          rcases hrole with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact o.2.2.1 e; exact o.2.2.2.1 e) o.2.2.2.2)) v
      have hon : onSet R v + single h 1 v + single q 1 v ≤ onSet (fun t => R t ∨ t = h ∨ t = q) v := by
        by_cases rv : R v
        · have nhv : v ≠ h := fun e => nRh (e ▸ rv)
          have nqv : v ≠ q := fun e => nRq (e ▸ rv)
          simp [onSet, single, rv, nhv, nqv]
        · by_cases e1 : v = h
          · subst v; simp [onSet, single, rv, h_ne_q]
          · by_cases e2 : v = q
            · subst v; simp [onSet, single, rv, h_ne_q.symm]
            · simp [onSet, single, rv, e1, e2]
      have h2v := ctx.two_sup₀ v; simp only [addBoard] at *; omega
    · have nXh : ¬ X h := fun hx => nX h hx (.inl rfl)
      have nXq : ¬ X q := fun hx => nX q hx (.inr rfl)
      have hsup_eq := ctx.sup₀_out_eq X
      let CostX : V → Nat := fun w => if ¬ X w ∧ ∃ u, X u ∧ G.adj u w then
        (if Sink w then (if w = h then 3 else 1) else if R w then 1 else 0) else 0
      have hsm : total G.verts (fun v => if ¬ X v then ctx.sup₀ v else 0) + total G.verts CostX ≤ 3 :=
        add_lt_of_eq_hf
          (total_congr fun v _ => by by_cases c : ¬ X v <;> simp [c])
          (total_congr fun w _ => by
            dsimp only [CostX]
            by_cases c1 : ¬ X w ∧ ∃ u, X u ∧ G.adj u w
            · rw [if_pos c1, if_pos c1]
              by_cases c2 : Sink w
              · by_cases c3 : w = h <;> simp [c2, c3]
              · by_cases c3 : R w <;> simp [c2, c3]
            · rw [if_neg c1, if_neg c1]) sm
      let Sx : V → Prop := fun w => ¬ X w ∧ R w ∧ ∃ u, X u ∧ G.adj u w
      have hSx_le : sites G Sx + (if ∃ u, X u ∧ G.adj u h then 3 else 0) +
          (if ∃ u, X u ∧ G.adj u q then 1 else 0) ≤ total G.verts CostX := by
        have := total_le_total (xs := G.verts)
          (f := fun w => (if Sx w then 1 else 0) +
            (if w = h then (if ∃ u, X u ∧ G.adj u h then 3 else 0) else 0) +
            (if w = q then (if ∃ u, X u ∧ G.adj u q then 1 else 0) else 0))
          (g := CostX) fun w _ => by
            by_cases e1 : w = h
            · subst w
              have ns : ¬ Sx h := fun hx => nRh hx.2.1
              rw [if_neg ns, if_pos rfl, if_neg h_ne_q]
              by_cases hex : ∃ u, X u ∧ G.adj u h
              · rw [if_pos hex]; dsimp only [CostX]
                rw [if_pos ⟨nXh, hex⟩, if_pos (Or.inl rfl : Sink h), if_pos rfl]; omega
              · rw [if_neg hex]; omega
            · by_cases e2 : w = q
              · subst w
                have ns : ¬ Sx q := fun hx => nRq hx.2.1
                rw [if_neg ns, if_neg e1, if_pos rfl]
                by_cases hex : ∃ u, X u ∧ G.adj u q
                · rw [if_pos hex]; dsimp only [CostX]
                  rw [if_pos ⟨nXq, hex⟩, if_pos (Or.inr rfl : Sink q), if_neg h_ne_q.symm]; omega
                · rw [if_neg hex]; omega
              · simp only [if_neg e1, if_neg e2, Nat.add_zero]
                by_cases hsx : Sx w
                · rw [if_pos hsx]; dsimp only [CostX]
                  have nSw : ¬ Sink w := by rintro (rfl | rfl); exact e1 rfl; exact e2 rfl
                  rw [if_pos ⟨hsx.1, hsx.2.2⟩, if_neg nSw, if_pos hsx.2.1]; omega
                · rw [if_neg hsx]; omega
        rw [total_add, total_add, ← sites_eq_total_hf, total_ite_eq G.nodup (G.complete h),
          total_ite_eq G.nodup (G.complete q)] at this
        exact this
      let X' : V → Prop := fun v => R v ∧ X v
      by_cases hhN : ∃ u, X u ∧ G.adj u h
      · -- `h ∈ N(X)` (cost 3!) → `a₁, b₁, a₂, b₂ ∈ X'`, `q ∉ N(X)`, `Sx = ∅` → `N(X') ⊆ {h₁, h₂}` → `case_two_hubs_4pairs`!
        left
        rw [if_pos hhN] at hSx_le
        have ha1X : X ctx.a₁ := Classical.byContradiction fun h' => by rw [if_pos h'] at hsup_eq; omega
        have hb1X : X ctx.b₁ := Classical.byContradiction fun h' => by rw [if_pos h'] at hsup_eq; omega
        have ha2X : X ctx.a₂ := Classical.byContradiction fun h' => by rw [if_pos h'] at hsup_eq; omega
        have hb2X : X ctx.b₂ := Classical.byContradiction fun h' => by rw [if_pos h'] at hsup_eq; omega
        have nqN : ¬ ∃ u, X u ∧ G.adj u q := fun h' => by rw [if_pos h'] at hSx_le; omega
        have hS0 : sites G Sx = 0 := by omega
        refine ctx.case_two_hubs_4pairs (R := X') (fun v hv => sub v hv.1) (fun x y hx xy ny => ?_)
          ⟨ha₁, ha1X⟩ ⟨hb₁, hb1X⟩ ⟨ha₂, ha2X⟩ ⟨hb₂, hb2X⟩
        by_cases ry : R y
        · exfalso
          have := sites_drop (G := G) (p := Sx) (a := y) ⟨fun xy' => ny ⟨ry, xy'⟩, ry, x, hx.2, xy⟩; omega
        · rcases ex x y hx.1 xy ry with ey | ey | ey
          · exact .inl ey
          · exact .inr ey
          · exact absurd ⟨x, hx.2, ey ▸ xy⟩ nqN
      · -- `h ∉ N(X)` → `a, b ∉ X` (`sup_out ≥ 2`), so `a', b' ∈ X'` (else `N(X') = {h'}`!), and `|Sx| + (q ∈ N(X)) ≤ 1`!
        have naX : ¬ X a := fun hx => hhN ⟨a, hx, ah⟩
        have nbX : ¬ X b := fun hx => hhN ⟨b, hx, bh⟩
        have hsup_ge2 : 2 ≤ (if ¬ X ctx.a₁ then 1 else 0) + (if ¬ X ctx.b₁ then 1 else 0) +
            (if ¬ X ctx.a₂ then 1 else 0) + (if ¬ X ctx.b₂ then 1 else 0) := by
          rcases hrole with ⟨_, rfl, rfl, _, _⟩ | ⟨_, rfl, rfl, _, _⟩
          · rw [if_pos naX, if_pos nbX]; omega
          · rw [if_pos naX, if_pos nbX]; omega
        have hsup_a' : X a' := Classical.byContradiction fun na' => by
          have hsup_ge3 : 3 ≤ (if ¬ X ctx.a₁ then 1 else 0) + (if ¬ X ctx.b₁ then 1 else 0) +
              (if ¬ X ctx.a₂ then 1 else 0) + (if ¬ X ctx.b₂ then 1 else 0) := by
            rcases hrole with ⟨_, rfl, rfl, rfl, _⟩ | ⟨_, rfl, rfl, rfl, _⟩
            · rw [if_pos naX, if_pos nbX, if_pos na']; omega
            · rw [if_pos naX, if_pos nbX, if_pos na']; omega
          have hb'X : X b' := Classical.byContradiction fun nb' => by
            rcases hrole with ⟨_, rfl, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl, rfl⟩
            · rw [if_pos naX, if_pos nbX, if_pos na', if_pos nb'] at hsup_eq; omega
            · rw [if_pos naX, if_pos nbX, if_pos na', if_pos nb'] at hsup_eq; omega
          have nqN : ¬ ∃ u, X u ∧ G.adj u q := fun h' => by rw [if_pos h'] at hSx_le; omega
          have hS0 : sites G Sx = 0 := by omega
          refine ctx.no_one_exit (W := X') (x₀ := b') (u := h') ⟨hb', hb'X⟩ (fun x => nRr x.1) h'_r fun x y hx xy ny => ?_
          by_cases ry : R y
          · exfalso
            have := sites_drop (G := G) (p := Sx) (a := y) ⟨fun xy' => ny ⟨ry, xy'⟩, ry, x, hx.2, xy⟩; omega
          · rcases ex x y hx.1 xy ry with ey | ey | ey
            · rcases hrole with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact absurd ⟨x, hx.2, ey ▸ xy⟩ hhN
              · dsimp [h']; rw [if_neg ctx.h₁₂.symm]; exact ey
            · rcases hrole with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · dsimp [h']; rw [if_pos rfl]; exact ey
              · exact absurd ⟨x, hx.2, ey ▸ xy⟩ hhN
            · exact absurd ⟨x, hx.2, ey ▸ xy⟩ nqN
        have hsup_b' : X b' := Classical.byContradiction fun nb' => by
          have hsup_ge3 : 3 ≤ (if ¬ X ctx.a₁ then 1 else 0) + (if ¬ X ctx.b₁ then 1 else 0) +
              (if ¬ X ctx.a₂ then 1 else 0) + (if ¬ X ctx.b₂ then 1 else 0) := by
            rcases hrole with ⟨_, rfl, rfl, _, rfl⟩ | ⟨_, rfl, rfl, _, rfl⟩
            · rw [if_pos naX, if_pos nbX, if_pos nb']; omega
            · rw [if_pos naX, if_pos nbX, if_pos nb']; omega
          have nqN : ¬ ∃ u, X u ∧ G.adj u q := fun h' => by rw [if_pos h'] at hSx_le; omega
          have hS0 : sites G Sx = 0 := by omega
          refine ctx.no_one_exit (W := X') (x₀ := a') (u := h') ⟨ha', hsup_a'⟩ (fun x => nRr x.1) h'_r fun x y hx xy ny => ?_
          by_cases ry : R y
          · exfalso
            have := sites_drop (G := G) (p := Sx) (a := y) ⟨fun xy' => ny ⟨ry, xy'⟩, ry, x, hx.2, xy⟩; omega
          · rcases ex x y hx.1 xy ry with ey | ey | ey
            · rcases hrole with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact absurd ⟨x, hx.2, ey ▸ xy⟩ hhN
              · dsimp [h']; rw [if_neg ctx.h₁₂.symm]; exact ey
            · rcases hrole with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · dsimp [h']; rw [if_pos rfl]; exact ey
              · exact absurd ⟨x, hx.2, ey ▸ xy⟩ hhN
            · exact absurd ⟨x, hx.2, ey ▸ xy⟩ nqN
        by_cases hqN : ∃ u, X u ∧ G.adj u q
        · right
          rw [if_pos hqN] at hSx_le
          have hS0 : sites G Sx = 0 := by omega
          refine ⟨X', fun _ hv => hv.1, ⟨ha', hsup_a'⟩, ⟨hb', hsup_b'⟩, fun x y hx xy ny => ?_⟩
          by_cases ry : R y
          · exfalso
            have := sites_drop (G := G) (p := Sx) (a := y) ⟨fun xy' => ny ⟨ry, xy'⟩, ry, x, hx.2, xy⟩; omega
          · rcases ex x y hx.1 xy ry with ey | ey | ey
            · rcases hrole with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact absurd ⟨x, hx.2, ey ▸ xy⟩ hhN
              · left; rw [if_neg ctx.h₁₂.symm]; exact ey
            · rcases hrole with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · left; rw [if_pos rfl]; exact ey
              · exact absurd ⟨x, hx.2, ey ▸ xy⟩ hhN
            · exact .inr ey
        · -- `q ∉ N(X)` → `|Sx| ≤ 1`, so `L₁ := {h'} ∪ Sx` has `|L₁| ≤ 2` → killed by `kill_2layer_q`!
          exfalso
          have hS1 : sites G Sx ≤ 1 := by omega
          let L₁ : V → Prop := fun v => v = h' ∨ Sx v
          refine kill_2layer_q X' L₁ a' (fun _ hv => hv.1) ⟨ha', hsup_a'⟩
            (fun v hv => hv.elim (fun e => by subst v; dsimp [h']; split; exact .inr (.inr rfl); exact .inr (.inl rfl))
              (fun hsx => .inl hsx.2.1))
            (by change sites G (fun v => v = h' ∨ Sx v) ≤ 2
                have := sites_or (G := G) (fun v => v = h') Sx; simp only [sites_eq] at this; omega)
            fun x y hx xy ny => ?_
          by_cases ry : R y
          · exact .inr ⟨fun xy' => ny ⟨ry, xy'⟩, ry, x, hx.2, xy⟩
          · rcases ex x y hx.1 xy ry with ey | ey | ey
            · rcases hrole with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact absurd ⟨x, hx.2, ey ▸ xy⟩ hhN
              · left; dsimp [h']; rw [if_neg ctx.h₁₂.symm]; exact ey
            · rcases hrole with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · left; dsimp [h']; rw [if_pos rfl]; exact ey
              · exact absurd ⟨x, hx.2, ey ▸ xy⟩ hhN
            · exact absurd ⟨x, hx.2, ey ▸ xy⟩ hqN
  -- Run `flow_or_cut` for BOTH `h₁` and `h₂`!
  rcases flow_or_cut ctx.h₁ ctx.a₁ ctx.b₁ ctx.a₂ ctx.b₂ (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩) with win | ⟨X₁, hX1R, ha2X1, hb2X1, exX1'⟩
  · exact win
  rcases flow_or_cut ctx.h₂ ctx.a₂ ctx.b₂ ctx.a₁ ctx.b₁ (.inr ⟨rfl, rfl, rfl, rfl, rfl⟩) with win | ⟨X₂, hX2R, ha1X2, hb1X2, exX2'⟩
  · exact win
  have exX1 : ∀ x y, X₁ x → G.adj x y → ¬ X₁ y → y = ctx.h₂ ∨ y = q := fun x y hx xy ny => by
    have := exX1' x y hx xy ny; rw [if_pos rfl] at this; exact this
  have exX2 : ∀ x y, X₂ x → G.adj x y → ¬ X₂ y → y = ctx.h₁ ∨ y = q := fun x y hx xy ny => by
    have := exX2' x y hx xy ny; rw [if_neg ctx.h₁₂.symm] at this; exact this
  -- If `X₁ ∩ X₂` is nonempty, submodularity gives `N(X₁ ∪ X₂) ⊆ {h₁, h₂}` → `case_two_hubs_4pairs`!
  by_cases hinter : ∃ x₀, X₁ x₀ ∧ X₂ x₀
  · obtain ⟨x₀, hx1, hx2⟩ := hinter
    let U : V → Prop := fun v => X₁ v ∨ X₂ v
    let I : V → Prop := fun v => X₁ v ∧ X₂ v
    let NU : V → Prop := fun w => ¬ U w ∧ ∃ a, U a ∧ G.adj a w
    let NI : V → Prop := fun w => ¬ I w ∧ ∃ a, I a ∧ G.adj a w
    let N1 : V → Prop := fun w => ¬ X₁ w ∧ ∃ a, X₁ a ∧ G.adj a w
    let N2 : V → Prop := fun w => ¬ X₂ w ∧ ∃ a, X₂ a ∧ G.adj a w
    have hsubmod : sites G NU + sites G NI ≤ sites G N1 + sites G N2 := by
      rw [sites_eq_total_hf, sites_eq_total_hf, sites_eq_total_hf, sites_eq_total_hf, ← total_add, ← total_add]
      refine total_le_total fun w _ => ?_
      by_cases hu : NU w <;> by_cases hi : NI w <;> simp only [if_pos, if_neg, hu, hi]
      · obtain ⟨nUw, a, ha, aw⟩ := hu
        obtain ⟨_, b, ⟨hb1, hb2⟩, bw⟩ := hi
        have m1 : N1 w := ⟨fun h => nUw (.inl h), b, hb1, bw⟩
        have m2 : N2 w := ⟨fun h => nUw (.inr h), b, hb2, bw⟩
        simp [m1, m2]
      · obtain ⟨nUw, a, ha, aw⟩ := hu
        rcases ha with h1 | h2
        · have m1 : N1 w := ⟨fun h => nUw (.inl h), a, h1, aw⟩; simp [m1]
        · have m2 : N2 w := ⟨fun h => nUw (.inr h), a, h2, aw⟩; simp [m2]
      · obtain ⟨nIw, b, ⟨hb1, hb2⟩, bw⟩ := hi
        by_cases x1 : X₁ w
        · have m2 : N2 w := ⟨fun x2 => nIw ⟨x1, x2⟩, b, hb2, bw⟩; simp [m2]
        · have m1 : N1 w := ⟨x1, b, hb1, bw⟩; simp [m1]
      · simp
    have hN1_le : sites G N1 ≤ 2 := by
      have := sites_mono (G := G) (p := N1) (q := fun w => w = ctx.h₂ ∨ w = q) fun w ⟨nw, a, ha, aw⟩ => exX1 a w ha aw nw
      have s1 := sites_or (G := G) (fun w => w = ctx.h₂) (fun w => w = q); simp only [sites_eq] at s1; omega
    have hN2_le : sites G N2 ≤ 2 := by
      have := sites_mono (G := G) (p := N2) (q := fun w => w = ctx.h₁ ∨ w = q) fun w ⟨nw, a, ha, aw⟩ => exX2 a w ha aw nw
      have s1 := sites_or (G := G) (fun w => w = ctx.h₁) (fun w => w = q); simp only [sites_eq] at s1; omega
    have hNI_ge2 : 2 ≤ sites G NI := Classical.byContradiction fun hlt => by
      have nIr : ¬ I r := fun h => nRr (hX1R r h.1)
      have nNIr : ¬ NI r := fun ⟨_, a, ha, ar⟩ => hR_no_r a (hX1R a ha.1) ar
      by_cases hne : ∃ w, NI w
      · obtain ⟨w, hw⟩ := hne
        refine ctx.no_one_exit (W := I) (x₀ := x₀) (u := w) ⟨hx1, hx2⟩ nIr (fun e => nNIr (e ▸ hw)) fun a b ha ab nb =>
          Classical.byContradiction fun bw => by
            have d1 := sites_drop (G := G) (p := NI) hw
            have d2 := sites_drop (G := G) (p := fun t => NI t ∧ t ≠ w) (a := b) ⟨⟨nb, a, ha, ab⟩, bw⟩; omega
      · exact ctx.no_one_exit (W := I) (x₀ := x₀) (u := ctx.h₁) ⟨hx1, hx2⟩ nIr ctx.h₁r fun a b ha ab nb =>
          absurd ⟨b, nb, a, ha, ab⟩ hne
    have hNU_le2 : sites G NU ≤ 2 := by omega
    have hNU_h1 : NU ctx.h₁ := ⟨fun h => h.elim (fun x => (sub _ (hX1R _ x)).2.1 rfl)
      (fun x => (sub _ (hX2R _ x)).2.1 rfl), ctx.a₁, .inr ha1X2, ctx.a₁h₁⟩
    have hNU_h2 : NU ctx.h₂ := ⟨fun h => h.elim (fun x => (sub _ (hX1R _ x)).2.2 rfl)
      (fun x => (sub _ (hX2R _ x)).2.2 rfl), ctx.a₂, .inl ha2X1, ctx.a₂h₂⟩
    refine ctx.case_two_hubs_4pairs (R := U) (fun v hv => hv.elim (fun x => sub v (hX1R v x)) (fun x => sub v (hX2R v x)))
      (fun a b ha ab nb => ?_) (.inr ha1X2) (.inr hb1X2) (.inl ha2X1) (.inl hb2X1)
    by_cases e1 : b = ctx.h₁; · exact .inl e1
    by_cases e2 : b = ctx.h₂; · exact .inr e2
    exfalso
    have d1 := sites_drop (G := G) (p := NU) hNU_h1
    have d2 := sites_drop (G := G) (p := fun t => NU t ∧ t ≠ ctx.h₁) (a := ctx.h₂) ⟨hNU_h2, ctx.h₁₂.symm⟩
    have d3 := sites_drop (G := G) (p := fun t => (NU t ∧ t ≠ ctx.h₁) ∧ t ≠ ctx.h₂) (a := b) ⟨⟨⟨nb, a, ha, ab⟩, e1⟩, e2⟩
    omega
  -- Now `X₁` (`a₂, b₂`, `N ⊆ {h₂, q}`) and `X₂` (`a₁, b₁`, `N ⊆ {h₁, q}`) are DISJOINT!
  have disj12 : ∀ v, X₁ v → ¬ X₂ v := fun v h1 h2 => hinter ⟨v, h1, h2⟩
  -- Helper: any `X ∈ {X₁, X₂}` NOT containing `s` sends `2` to `q` (by `reach_two_or_cut` + `kill_2layer_q`)!
  have X1_send2_q : Can G (onSet X₁ ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2) (single q 2) := by
    rcases reach_two_or_cut (R := X₁) (a := ctx.a₂) (b := ctx.b₂) (t := q) ha2X1 hb2X1 (fun h => nRq (hX1R q h)) with send | ⟨Y, hYX, hYnq, hYcases⟩
    · exact send
    · exfalso
      have hS1 : sites G (Shell G X₁ Y) ≤ 1 := by rcases hYcases with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
      obtain ⟨y₀, hy₀⟩ : ∃ y₀, Y y₀ := by rcases hYcases with ⟨ha, _, _⟩ | ⟨ha | hb, _⟩ <;> exact ⟨_, by assumption⟩
      refine kill_2layer_q Y (fun v => v = ctx.h₂ ∨ Shell G X₁ Y v) y₀ (fun v hv => hX1R v (hYX v hv)) hy₀
        (fun v hv => hv.elim (fun e => .inr (.inr e)) (fun s => .inl (hX1R v s.2.1)))
        (by have := sites_or (G := G) (fun v => v = ctx.h₂) (Shell G X₁ Y); simp only [sites_eq] at this; omega)
        fun a b ha ab nb => ?_
      by_cases x1b : X₁ b
      · exact .inr ⟨nb, x1b, a, ha, ab⟩
      · exact .inl ((exX1 a b (hYX a ha) ab x1b).resolve_right fun e => hYnq a b ha ab e)
  have X2_send2_q : Can G (onSet X₂ ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2) (single q 2) := by
    rcases reach_two_or_cut (R := X₂) (a := ctx.a₁) (b := ctx.b₁) (t := q) ha1X2 hb1X2 (fun h => nRq (hX2R q h)) with send | ⟨Y, hYX, hYnq, hYcases⟩
    · exact send
    · exfalso
      have hS1 : sites G (Shell G X₂ Y) ≤ 1 := by rcases hYcases with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
      obtain ⟨y₀, hy₀⟩ : ∃ y₀, Y y₀ := by rcases hYcases with ⟨ha, _, _⟩ | ⟨ha | hb, _⟩ <;> exact ⟨_, by assumption⟩
      refine kill_2layer_q Y (fun v => v = ctx.h₁ ∨ Shell G X₂ Y v) y₀ (fun v hv => hX2R v (hYX v hv)) hy₀
        (fun v hv => hv.elim (fun e => .inr (.inl e)) (fun s => .inl (hX2R v s.2.1)))
        (by have := sites_or (G := G) (fun v => v = ctx.h₁) (Shell G X₂ Y); simp only [sites_eq] at this; omega)
        fun a b ha ab nb => ?_
      by_cases x2b : X₂ b
      · exact .inr ⟨nb, x2b, a, ha, ab⟩
      · exact .inl ((exX2 a b (hYX a ha) ab x2b).resolve_right fun e => hYnq a b ha ab e)
  -- Helper: `q(2) → X₁` (`a₂, b₂, h₂ → d₂ → r`) and `q(2) → X₂` (`a₁, b₁, h₁ → d₁ → r`)!
  obtain ⟨tq1, jtq1, tq1q⟩ := cut_two_reach ctx.conn ha2X1 (fun h => nRr (hX1R r h)) ctx.h₂r (fun a b ha ab nb => (exX1 a b ha ab nb).symm)
  obtain ⟨tq2, jtq2, tq2q⟩ := cut_two_reach ctx.conn ha1X2 (fun h => nRr (hX2R r h)) ctx.h₁r (fun a b ha ab nb => (exX2 a b ha ab nb).symm)
  have q2_win_X1 : Can G (onSet X₁ ⊞ single ctx.h₂ 1 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2 ⊞ single q 2) (single r 1) := by
    have c1 : Can G (onSet X₁ ⊞ single q 2) (single ctx.h₂ 1) :=
      (((Can.move (G.symm tq1q)).left (onSet X₁)).more fun v => by simp only [addBoard]; omega).trans
        ((go jtq1.symm ctx.a₂h₂ (fun h => (sub _ (hX1R _ h)).2.2 rfl)).more fun v => by simp only [addBoard]; omega)
    exact (((((c1.add (Can.refl (G := G) (single ctx.h₂ 1))).add (Can.move ctx.a₂h₂)).add (Can.move ctx.b₂h₂)).more fun v => by
      simp only [addBoard]; omega).less fun v => by by_cases e : v = ctx.h₂ <;> simp [addBoard, single, e]).trans
      (Can.deliver.2 (hub_four_delivers ctx.hd₂ ctx.d₂r))
  have q2_win_X2 : Can G (onSet X₂ ⊞ single ctx.h₁ 1 ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2 ⊞ single q 2) (single r 1) := by
    have c1 : Can G (onSet X₂ ⊞ single q 2) (single ctx.h₁ 1) :=
      (((Can.move (G.symm tq2q)).left (onSet X₂)).more fun v => by simp only [addBoard]; omega).trans
        ((go jtq2.symm ctx.a₁h₁ (fun h => (sub _ (hX2R _ h)).2.1 rfl)).more fun v => by simp only [addBoard]; omega)
    exact (((((c1.add (Can.refl (G := G) (single ctx.h₁ 1))).add (Can.move ctx.a₁h₁)).add (Can.move ctx.b₁h₁)).more fun v => by
      simp only [addBoard]; omega).less fun v => by by_cases e : v = ctx.h₁ <;> simp [addBoard, single, e]).trans
      (Can.deliver.2 (hub_four_delivers ctx.hd₁ ctx.d₁r))
  have X2_to_X1_win : Can G (onSet X₁ ⊞ onSet X₂ ⊞ single ctx.h₂ 1 ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2) (single r 1) :=
    ((X2_send2_q.left (onSet X₁ ⊞ single ctx.h₂ 1 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2)).more fun v => by
      simp only [addBoard]; omega).trans (q2_win_X1.more fun v => by simp only [addBoard]; omega)
  have close_p_in_X1 : X₁ ctx.p → Delivers G E r 2 := fun hpX1 => by
    have nX2s : ¬ X₂ ctx.s := fun hs2 => by
      have : ctx.p = ctx.h₁ ∨ ctx.p = q := exX2 ctx.s ctx.p hs2 (G.symm ctx.ps) (fun hp2 => disj12 ctx.p hpX1 hp2)
      rcases this with e | e
      · exact ctx.p_ne.2.2.2.2.1 e
      · exact nRq (e ▸ hX1R ctx.p hpX1)
    by_cases hsX1 : X₁ ctx.s
    · have qs : q ≠ ctx.s := fun e => nRq (e ▸ hX1R ctx.s hsX1)
      have nOs : ¬ O_out' ctx.s := fun o => o.2.1 (hX1R ctx.s hsX1)
      let X₁ns : V → Prop := fun v => X₁ v ∧ v ≠ ctx.s
      by_cases ph2 : ∃ t, Join G X₁ns ctx.p t ∧ G.adj t ctx.h₂
      · -- `p → h₂` in `X₁ \ {s}` → `X₁ns` wins #1 (`h₂(4)`), `a₁ → X₂ → q(2) → O_out' → r` wins #2!
        have w1 := ctx.win_hub_of_reach ctx.a₂h₂ ctx.b₂h₂ ctx.hd₂ ctx.d₂r (fun h => (sub _ (hX1R _ h.1)).2.2 rfl) ph2
        have ca1_q : Can G (onSet X₂ ⊞ single ctx.a₁ 2 ⊞ single q 1) (single q 2) :=
          (((go jtq2 tq2q (fun h => nRq (hX2R q h))).more fun v => by
            have := Tri.single_two ctx.a₁ v; simp only [addBoard]; omega).add (Can.refl (G := G) (single q 1))).less fun v => by
            by_cases e : v = q <;> simp [addBoard, single, e]
        have w2 : Can G (onSet X₂ ⊞ onSet O_out' ⊞ single q 1 ⊞ single ctx.a₁ 2) (single r 1) :=
          ((ca1_q.left (onSet O_out')).more fun v => by simp only [addBoard]; omega).trans
            (win_q.more fun v => by simp only [addBoard]; omega)
        refine ctx.wins_of_split_E (fun v => ?_) w1 w2
        have hle := ctx.le_E_parts (P₁ := fun t => X₁ns t ∨ t = ctx.h₂) (P₂ := fun t => X₂ t ∨ O_out' t ∨ t = q)
          (fun t ht => ht.elim (fun h => ⟨(sub t (hX1R t h.1)).1.1, (sub t (hX1R t h.1)).1.2.1, (sub t (hX1R t h.1)).1.2.2, h.2⟩)
            (fun e => e ▸ ctx.h₂_odE))
          (fun t ht => ht.elim (fun h => ⟨(sub t (hX2R t h)).1.1, (sub t (hX2R t h)).1.2.1, (sub t (hX2R t h)).1.2.2, fun e => nX2s (e ▸ h)⟩)
            (fun h => h.elim (fun o => ⟨o.1.1, o.1.2.1, o.1.2.2, fun e => nOs (e ▸ o)⟩) (fun e => ⟨e ▸ q_od.1, e ▸ q_od.2.1, e ▸ q_od.2.2, fun es => qs (e.symm.trans es)⟩)))
          (fun t ht h2 => ht.elim
            (fun x1 => h2.elim (fun x2 => disj12 t x1.1 x2) (fun h => h.elim (fun o => o.2.1 (hX1R t x1.1)) (fun e => nRq (e ▸ hX1R t x1.1))))
            (fun e => h2.elim (fun x2 => (sub t (hX2R t x2)).2.2 e) (fun h => h.elim (fun o => o.2.2.2.1 e) (fun eq' => q_nh₂ (eq'.symm.trans e))))) v
        have hon1 : onSet X₁ns v + single ctx.h₂ 1 v ≤ onSet (fun t => X₁ns t ∨ t = ctx.h₂) v := by
          by_cases x : X₁ns v
          · simp [onSet, single, x, (sub v (hX1R v x.1)).2.2]
          · by_cases e : v = ctx.h₂
            · subst v; simp [onSet, single, x]
            · simp [onSet, single, x, e]
        have hon2 : onSet X₂ v + onSet O_out' v + single q 1 v ≤ onSet (fun t => X₂ t ∨ O_out' t ∨ t = q) v := by
          by_cases x2 : X₂ v
          · have no : ¬ O_out' v := fun o => o.2.1 (hX2R v x2)
            have nq : v ≠ q := fun e => nRq (e ▸ hX2R v x2)
            simp [onSet, single, x2, no, nq]
          · by_cases o : O_out' v
            · simp [onSet, single, x2, o, o.2.2.2.2]
            · by_cases eqv : v = q
              · subst v; simp [onSet, single, x2, o]
              · simp [onSet, single, x2, o, eqv]
        simp only [addBoard] at *; omega
      · -- `p` does NOT reach `h₂` in `X₁ \ {s}`! Let `Cp := comp_{X₁ns}(p)` (`N(Cp) ⊆ {s, q}`) and `A₂ := X₁ns \ Cp`!
        let Cp : V → Prop := Join G X₁ns ctx.p
        let A₂ : V → Prop := fun v => X₁ns v ∧ ¬ Cp v
        have ha2A : A₂ ctx.a₂ := ⟨⟨ha2X1, ctx.a₂_ne.2.2.2.1⟩, fun j => ph2 ⟨ctx.a₂, j, ctx.a₂h₂⟩⟩
        have hb2A : A₂ ctx.b₂ := ⟨⟨hb2X1, ctx.b₂_ne.2.2.2.1⟩, fun j => ph2 ⟨ctx.b₂, j, ctx.b₂h₂⟩⟩
        have Cp_ex : ∀ a b, Cp a → G.adj a b → ¬ Cp b → b = ctx.s ∨ b = q := fun a b ha ab nb => by
          by_cases x1b : X₁ b
          · by_cases bs : b = ctx.s; · exact .inl bs
            exact absurd (ha.tail ab ⟨x1b, bs⟩) nb
          · exact .inr ((exX1 a b ha.last.1 ab x1b).resolve_left fun e => ph2 ⟨a, ha, e ▸ ab⟩)
        -- `p` reaches `q` in `Cp` (by `cut_two_reach`!) → `p → Cp → q(2) → O_out' → r` wins #1!
        obtain ⟨tpq, jtpq, tpqq⟩ := cut_two_reach ctx.conn (Join.refl (G := G) (P := X₁ns) ⟨hpX1, ctx.ps_ne⟩)
          (fun h => nRr (hX1R r h.last.1)) ctx.sr (fun a b ha ab nb => (Cp_ex a b ha ab nb).symm)
        -- If `q ∈ N(A₂)` (`a₂` reaches `q` in `A₂`), `X₂ → q(2) → A₂` (`a₂, b₂, h₂ → d₂ → r`) wins #2!
        by_cases hA2q : ∃ t, Join G A₂ ctx.a₂ t ∧ G.adj t q
        · obtain ⟨ta2, jta2, ta2q⟩ := hA2q
          have cp_q : Can G (onSet Cp ⊞ single ctx.p 2 ⊞ single q 1) (single q 2) :=
            (((go jtpq tpqq (fun h => nRq (hX1R q h.last.1))).more fun v => by
              have := Tri.single_two ctx.p v; simp only [addBoard, Cp]; omega).add (Can.refl (G := G) (single q 1))).less fun v => by
              by_cases e : v = q <;> simp [addBoard, single, e]
          have w1 : Can G (onSet Cp ⊞ onSet O_out' ⊞ single q 1 ⊞ single ctx.p 2) (single r 1) :=
            ((cp_q.left (onSet O_out')).more fun v => by simp only [addBoard]; omega).trans
              (win_q.more fun v => by simp only [addBoard]; omega)
          have q2_win_A2 : Can G (onSet A₂ ⊞ single ctx.h₂ 1 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2 ⊞ single q 2) (single r 1) := by
            have c1 : Can G (onSet A₂ ⊞ single q 2) (single ctx.h₂ 1) :=
              (((Can.move (G.symm ta2q)).left (onSet A₂)).more fun v => by simp only [addBoard]; omega).trans
                ((go jta2.symm ctx.a₂h₂ (fun h => (sub _ (hX1R _ h.1.1)).2.2 rfl)).more fun v => by simp only [addBoard]; omega)
            exact (((((c1.add (Can.refl (G := G) (single ctx.h₂ 1))).add (Can.move ctx.a₂h₂)).add (Can.move ctx.b₂h₂)).more fun v => by
              simp only [addBoard]; omega).less fun v => by by_cases e : v = ctx.h₂ <;> simp [addBoard, single, e]).trans
              (Can.deliver.2 (hub_four_delivers ctx.hd₂ ctx.d₂r))
          have w2 : Can G (onSet A₂ ⊞ onSet X₂ ⊞ single ctx.h₂ 1 ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2) (single r 1) :=
            ((X2_send2_q.left (onSet A₂ ⊞ single ctx.h₂ 1 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2)).more fun v => by
              simp only [addBoard]; omega).trans (q2_win_A2.more fun v => by simp only [addBoard]; omega)
          refine ctx.wins_of_split_E (fun v => ?_) w1 w2
          have hle := ctx.le_E_parts (P₁ := fun t => Cp t ∨ O_out' t ∨ t = q) (P₂ := fun t => A₂ t ∨ X₂ t ∨ t = ctx.h₂)
            (fun t ht => ht.elim (fun c => ⟨(sub t (hX1R t c.last.1)).1.1, (sub t (hX1R t c.last.1)).1.2.1, (sub t (hX1R t c.last.1)).1.2.2, c.last.2⟩)
              (fun h => h.elim (fun o => ⟨o.1.1, o.1.2.1, o.1.2.2, fun e => nOs (e ▸ o)⟩) (fun e => ⟨e ▸ q_od.1, e ▸ q_od.2.1, e ▸ q_od.2.2, fun es => qs (e.symm.trans es)⟩)))
            (fun t ht => ht.elim (fun a => ⟨(sub t (hX1R t a.1.1)).1.1, (sub t (hX1R t a.1.1)).1.2.1, (sub t (hX1R t a.1.1)).1.2.2, a.1.2⟩)
              (fun h => h.elim (fun x2 => ⟨(sub t (hX2R t x2)).1.1, (sub t (hX2R t x2)).1.2.1, (sub t (hX2R t x2)).1.2.2, fun e => nX2s (e ▸ x2)⟩)
                (fun e => e ▸ ctx.h₂_odE)))
            (fun t ht h2 => ht.elim
              (fun c => h2.elim (fun a => a.2 c) (fun h => h.elim (fun x2 => disj12 t c.last.1 x2) (fun e => (sub t (hX1R t c.last.1)).2.2 e)))
              (fun h => h.elim
                (fun o => h2.elim (fun a => o.2.1 (hX1R t a.1.1)) (fun h' => h'.elim (fun x2 => o.2.1 (hX2R t x2)) o.2.2.2.1))
                (fun eq' => h2.elim (fun a => nRq (eq' ▸ hX1R t a.1.1)) (fun h' => h'.elim (fun x2 => nRq (eq' ▸ hX2R t x2)) (fun e => q_nh₂ (eq'.symm.trans e)))))) v
          have hon1 : onSet Cp v + onSet O_out' v + single q 1 v ≤ onSet (fun t => Cp t ∨ O_out' t ∨ t = q) v := by
            by_cases cv : Cp v
            · have no : ¬ O_out' v := fun o => o.2.1 (hX1R v cv.last.1)
              have nq : v ≠ q := fun e => nRq (e ▸ hX1R v cv.last.1)
              simp [onSet, single, cv, no, nq]
            · by_cases o : O_out' v
              · simp [onSet, single, cv, o, o.2.2.2.2]
              · by_cases eqv : v = q
                · subst v; simp [onSet, single, cv, o]
                · simp [onSet, single, cv, o, eqv]
          have hon2 : onSet A₂ v + onSet X₂ v + single ctx.h₂ 1 v ≤ onSet (fun t => A₂ t ∨ X₂ t ∨ t = ctx.h₂) v := by
            by_cases av : A₂ v
            · have nx2 : ¬ X₂ v := fun x2 => disj12 v av.1.1 x2
              simp [onSet, single, av, nx2, (sub v (hX1R v av.1.1)).2.2]
            · by_cases x2 : X₂ v
              · simp [onSet, single, av, x2, (sub v (hX2R v x2)).2.2]
              · by_cases eh : v = ctx.h₂
                · subst v; simp [onSet, single, av, x2]
                · simp [onSet, single, av, x2, eh]
          simp only [addBoard] at *; omega
        · -- `a₂` does NOT reach `q` in `A₂` → `Y := comp_{A₂}(a₂)` has `N(Y) ⊆ {h₂, s}` (`|L₁| ≤ 2`) → `kill_2layer_q`!
          exfalso
          let Y : V → Prop := Join G A₂ ctx.a₂
          refine kill_2layer_q Y (fun v => v = ctx.h₂ ∨ v = ctx.s) ctx.a₂ (fun v hv => hX1R v hv.last.1.1) (.refl ha2A)
            (fun v hv => hv.elim (fun e => .inr (.inr e)) (fun e => .inl (e ▸ hX1R ctx.s hsX1)))
            (by have := sites_or (G := G) (fun v => v = ctx.h₂) (fun v => v = ctx.s); simp only [sites_eq] at this; omega)
            fun a b ha ab nb => ?_
          by_cases x1b : X₁ b
          · by_cases bs : b = ctx.s; · exact .inr bs
            by_cases cpb : Cp b
            · exact absurd (cpb.tail (G.symm ab) ha.last.1) ha.last.2
            · exact absurd (ha.tail ab ⟨⟨x1b, bs⟩, cpb⟩) nb
          · exact .inl ((exX1 a b ha.last.1.1 ab x1b).resolve_right fun e => hA2q ⟨a, ha, e ▸ ab⟩)
    · -- `s ∉ X₁` (`p ∈ X₁`, `p ~ s`, `N(X₁) ⊆ {h₂, q}`, `s ≠ h₂`) → `s = q`!
      have sq : ctx.s = q := (exX1 ctx.p ctx.s hpX1 ctx.ps hsX1).resolve_left ctx.sh₂
      have nOs : ¬ O_out' ctx.s := fun o => o.2.2.2.2 sq
      -- `p` reaches `h₂` in `X₁` (`X₁ ⊆ OdE`!), so `X₁ ∪ {h₂}` wins #1, AND `X₂ → q(2) → O_out' → r` wins #2!
      have hp_h2 := cut_two_reach ctx.conn hpX1 (fun h => nRr (hX1R r h)) q_od.1 exX1
      have w1 := ctx.win_hub_of_reach ctx.a₂h₂ ctx.b₂h₂ ctx.hd₂ ctx.d₂r (fun h => (sub _ (hX1R _ h)).2.2 rfl) hp_h2
      have w2 : Can G (onSet X₂ ⊞ onSet O_out' ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2) (single r 1) :=
        ((X2_send2_q.left (onSet O_out')).more fun v => by simp only [addBoard]; omega).trans
          (win_q.more fun v => by simp only [addBoard]; omega)
      refine ctx.wins_of_split_E (fun v => ?_) w1 w2
      have hle := ctx.le_E_parts (P₁ := fun t => X₁ t ∨ t = ctx.h₂) (P₂ := fun t => X₂ t ∨ O_out' t)
        (fun t ht => ht.elim (fun x1 => ⟨(sub t (hX1R t x1)).1.1, (sub t (hX1R t x1)).1.2.1, (sub t (hX1R t x1)).1.2.2, fun e => hsX1 (e ▸ x1)⟩)
          (fun e => e ▸ ctx.h₂_odE))
        (fun t ht => ht.elim (fun x2 => ⟨(sub t (hX2R t x2)).1.1, (sub t (hX2R t x2)).1.2.1, (sub t (hX2R t x2)).1.2.2, fun e => nX2s (e ▸ x2)⟩)
          (fun o => ⟨o.1.1, o.1.2.1, o.1.2.2, fun e => nOs (e ▸ o)⟩))
        (fun t ht h2 => ht.elim
          (fun x1 => h2.elim (fun x2 => disj12 t x1 x2) (fun o => o.2.1 (hX1R t x1)))
          (fun e => h2.elim (fun x2 => (sub t (hX2R t x2)).2.2 e) (fun o => o.2.2.2.1 e))) v
      have hon1 : onSet X₁ v + single ctx.h₂ 1 v ≤ onSet (fun t => X₁ t ∨ t = ctx.h₂) v := by
        by_cases x1 : X₁ v
        · simp [onSet, single, x1, (sub v (hX1R v x1)).2.2]
        · by_cases eh : v = ctx.h₂
          · subst v; simp [onSet, single, x1]
          · simp [onSet, single, x1, eh]
      have hon2 : onSet X₂ v + onSet O_out' v ≤ onSet (fun t => X₂ t ∨ O_out' t) v := by
        by_cases x2 : X₂ v
        · have no : ¬ O_out' v := fun o => o.2.1 (hX2R v x2)
          simp [onSet, x2, no]
        · by_cases o : O_out' v <;> simp [onSet, x2, o]
      simp only [addBoard] at *; omega
  by_cases hpX1 : X₁ ctx.p
  · exact close_p_in_X1 hpX1
  by_cases hpX2 : X₂ ctx.p
  · -- Symmetric to `close_p_in_X1`!
    have nX1s : ¬ X₁ ctx.s := fun hs1 => by
      have : ctx.p = ctx.h₂ ∨ ctx.p = q := exX1 ctx.s ctx.p hs1 (G.symm ctx.ps) hpX1
      rcases this with e | e
      · exact ctx.p_ne.2.2.2.2.2 e
      · exact nRq (e ▸ hX2R ctx.p hpX2)
    by_cases hsX2 : X₂ ctx.s
    · have qs : q ≠ ctx.s := fun e => nRq (e ▸ hX2R ctx.s hsX2)
      have nOs : ¬ O_out' ctx.s := fun o => o.2.1 (hX2R ctx.s hsX2)
      let X₂ns : V → Prop := fun v => X₂ v ∧ v ≠ ctx.s
      by_cases ph1 : ∃ t, Join G X₂ns ctx.p t ∧ G.adj t ctx.h₁
      · have w1 := ctx.win_hub_of_reach ctx.a₁h₁ ctx.b₁h₁ ctx.hd₁ ctx.d₁r (fun h => (sub _ (hX2R _ h.1)).2.1 rfl) ph1
        have ca2_q : Can G (onSet X₁ ⊞ single ctx.a₂ 2 ⊞ single q 1) (single q 2) :=
          (((go jtq1 tq1q (fun h => nRq (hX1R q h))).more fun v => by
            have := Tri.single_two ctx.a₂ v; simp only [addBoard]; omega).add (Can.refl (G := G) (single q 1))).less fun v => by
            by_cases e : v = q <;> simp [addBoard, single, e]
        have w2 : Can G (onSet X₁ ⊞ onSet O_out' ⊞ single q 1 ⊞ single ctx.a₂ 2) (single r 1) :=
          ((ca2_q.left (onSet O_out')).more fun v => by simp only [addBoard]; omega).trans
            (win_q.more fun v => by simp only [addBoard]; omega)
        refine ctx.wins_of_split_E (fun v => ?_) w1 w2
        have hle := ctx.le_E_parts (P₁ := fun t => X₂ns t ∨ t = ctx.h₁) (P₂ := fun t => X₁ t ∨ O_out' t ∨ t = q)
          (fun t ht => ht.elim (fun h => ⟨(sub t (hX2R t h.1)).1.1, (sub t (hX2R t h.1)).1.2.1, (sub t (hX2R t h.1)).1.2.2, h.2⟩)
            (fun e => e ▸ ctx.h₁_odE))
          (fun t ht => ht.elim (fun h => ⟨(sub t (hX1R t h)).1.1, (sub t (hX1R t h)).1.2.1, (sub t (hX1R t h)).1.2.2, fun e => nX1s (e ▸ h)⟩)
            (fun h => h.elim (fun o => ⟨o.1.1, o.1.2.1, o.1.2.2, fun e => nOs (e ▸ o)⟩) (fun e => ⟨e ▸ q_od.1, e ▸ q_od.2.1, e ▸ q_od.2.2, fun es => qs (e.symm.trans es)⟩)))
          (fun t ht h2 => ht.elim
            (fun x2 => h2.elim (fun x1 => disj12 t x1 x2.1) (fun h => h.elim (fun o => o.2.1 (hX2R t x2.1)) (fun e => nRq (e ▸ hX2R t x2.1))))
            (fun e => h2.elim (fun x1 => (sub t (hX1R t x1)).2.1 e) (fun h => h.elim (fun o => o.2.2.1 e) (fun eq' => q_nh₁ (eq'.symm.trans e))))) v
        have hon1 : onSet X₂ns v + single ctx.h₁ 1 v ≤ onSet (fun t => X₂ns t ∨ t = ctx.h₁) v := by
          by_cases x : X₂ns v
          · simp [onSet, single, x, (sub v (hX2R v x.1)).2.1]
          · by_cases e : v = ctx.h₁
            · subst v; simp [onSet, single, x]
            · simp [onSet, single, x, e]
        have hon2 : onSet X₁ v + onSet O_out' v + single q 1 v ≤ onSet (fun t => X₁ t ∨ O_out' t ∨ t = q) v := by
          by_cases x1 : X₁ v
          · have no : ¬ O_out' v := fun o => o.2.1 (hX1R v x1)
            have nq : v ≠ q := fun e => nRq (e ▸ hX1R v x1)
            simp [onSet, single, x1, no, nq]
          · by_cases o : O_out' v
            · simp [onSet, single, x1, o, o.2.2.2.2]
            · by_cases eqv : v = q
              · subst v; simp [onSet, single, x1, o]
              · simp [onSet, single, x1, o, eqv]
        simp only [addBoard] at *; omega
      · let Cp : V → Prop := Join G X₂ns ctx.p
        let A₁ : V → Prop := fun v => X₂ns v ∧ ¬ Cp v
        have ha1A : A₁ ctx.a₁ := ⟨⟨ha1X2, ctx.a₁_ne.2.2.2.1⟩, fun j => ph1 ⟨ctx.a₁, j, ctx.a₁h₁⟩⟩
        have hb1A : A₁ ctx.b₁ := ⟨⟨hb1X2, ctx.b₁_ne.2.2.2.1⟩, fun j => ph1 ⟨ctx.b₁, j, ctx.b₁h₁⟩⟩
        have Cp_ex : ∀ a b, Cp a → G.adj a b → ¬ Cp b → b = ctx.s ∨ b = q := fun a b ha ab nb => by
          by_cases x2b : X₂ b
          · by_cases bs : b = ctx.s; · exact .inl bs
            exact absurd (ha.tail ab ⟨x2b, bs⟩) nb
          · exact .inr ((exX2 a b ha.last.1 ab x2b).resolve_left fun e => ph1 ⟨a, ha, e ▸ ab⟩)
        obtain ⟨tpq, jtpq, tpqq⟩ := cut_two_reach ctx.conn (Join.refl (G := G) (P := X₂ns) ⟨hpX2, ctx.ps_ne⟩)
          (fun h => nRr (hX2R r h.last.1)) ctx.sr (fun a b ha ab nb => (Cp_ex a b ha ab nb).symm)
        by_cases hA1q : ∃ t, Join G A₁ ctx.a₁ t ∧ G.adj t q
        · obtain ⟨ta1, jta1, ta1q⟩ := hA1q
          have cp_q : Can G (onSet Cp ⊞ single ctx.p 2 ⊞ single q 1) (single q 2) :=
            (((go jtpq tpqq (fun h => nRq (hX2R q h.last.1))).more fun v => by
              have := Tri.single_two ctx.p v; simp only [addBoard, Cp]; omega).add (Can.refl (G := G) (single q 1))).less fun v => by
              by_cases e : v = q <;> simp [addBoard, single, e]
          have w1 : Can G (onSet Cp ⊞ onSet O_out' ⊞ single q 1 ⊞ single ctx.p 2) (single r 1) :=
            ((cp_q.left (onSet O_out')).more fun v => by simp only [addBoard]; omega).trans
              (win_q.more fun v => by simp only [addBoard]; omega)
          have q2_win_A1 : Can G (onSet A₁ ⊞ single ctx.h₁ 1 ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2 ⊞ single q 2) (single r 1) := by
            have c1 : Can G (onSet A₁ ⊞ single q 2) (single ctx.h₁ 1) :=
              (((Can.move (G.symm ta1q)).left (onSet A₁)).more fun v => by simp only [addBoard]; omega).trans
                ((go jta1.symm ctx.a₁h₁ (fun h => (sub _ (hX2R _ h.1.1)).2.1 rfl)).more fun v => by simp only [addBoard]; omega)
            exact (((((c1.add (Can.refl (G := G) (single ctx.h₁ 1))).add (Can.move ctx.a₁h₁)).add (Can.move ctx.b₁h₁)).more fun v => by
              simp only [addBoard]; omega).less fun v => by by_cases e : v = ctx.h₁ <;> simp [addBoard, single, e]).trans
              (Can.deliver.2 (hub_four_delivers ctx.hd₁ ctx.d₁r))
          have w2 : Can G (onSet A₁ ⊞ onSet X₁ ⊞ single ctx.h₁ 1 ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2) (single r 1) :=
            ((X1_send2_q.left (onSet A₁ ⊞ single ctx.h₁ 1 ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2)).more fun v => by
              simp only [addBoard]; omega).trans (q2_win_A1.more fun v => by simp only [addBoard]; omega)
          refine ctx.wins_of_split_E (fun v => ?_) w1 w2
          have hle := ctx.le_E_parts (P₁ := fun t => Cp t ∨ O_out' t ∨ t = q) (P₂ := fun t => A₁ t ∨ X₁ t ∨ t = ctx.h₁)
            (fun t ht => ht.elim (fun c => ⟨(sub t (hX2R t c.last.1)).1.1, (sub t (hX2R t c.last.1)).1.2.1, (sub t (hX2R t c.last.1)).1.2.2, c.last.2⟩)
              (fun h => h.elim (fun o => ⟨o.1.1, o.1.2.1, o.1.2.2, fun e => nOs (e ▸ o)⟩) (fun e => ⟨e ▸ q_od.1, e ▸ q_od.2.1, e ▸ q_od.2.2, fun es => qs (e.symm.trans es)⟩)))
            (fun t ht => ht.elim (fun a => ⟨(sub t (hX2R t a.1.1)).1.1, (sub t (hX2R t a.1.1)).1.2.1, (sub t (hX2R t a.1.1)).1.2.2, a.1.2⟩)
              (fun h => h.elim (fun x1 => ⟨(sub t (hX1R t x1)).1.1, (sub t (hX1R t x1)).1.2.1, (sub t (hX1R t x1)).1.2.2, fun e => nX1s (e ▸ x1)⟩)
                (fun e => e ▸ ctx.h₁_odE)))
            (fun t ht h2 => ht.elim
              (fun c => h2.elim (fun a => a.2 c) (fun h => h.elim (fun x1 => disj12 t x1 c.last.1) (fun e => (sub t (hX2R t c.last.1)).2.1 e)))
              (fun h => h.elim
                (fun o => h2.elim (fun a => o.2.1 (hX2R t a.1.1)) (fun h' => h'.elim (fun x1 => o.2.1 (hX1R t x1)) o.2.2.1))
                (fun eq' => h2.elim (fun a => nRq (eq' ▸ hX2R t a.1.1)) (fun h' => h'.elim (fun x1 => nRq (eq' ▸ hX1R t x1)) (fun e => q_nh₁ (eq'.symm.trans e)))))) v
          have hon1 : onSet Cp v + onSet O_out' v + single q 1 v ≤ onSet (fun t => Cp t ∨ O_out' t ∨ t = q) v := by
            by_cases cv : Cp v
            · have no : ¬ O_out' v := fun o => o.2.1 (hX2R v cv.last.1)
              have nq : v ≠ q := fun e => nRq (e ▸ hX2R v cv.last.1)
              simp [onSet, single, cv, no, nq]
            · by_cases o : O_out' v
              · simp [onSet, single, cv, o, o.2.2.2.2]
              · by_cases eqv : v = q
                · subst v; simp [onSet, single, cv, o]
                · simp [onSet, single, cv, o, eqv]
          have hon2 : onSet A₁ v + onSet X₁ v + single ctx.h₁ 1 v ≤ onSet (fun t => A₁ t ∨ X₁ t ∨ t = ctx.h₁) v := by
            by_cases av : A₁ v
            · have nx1 : ¬ X₁ v := fun x1 => disj12 v x1 av.1.1
              simp [onSet, single, av, nx1, (sub v (hX2R v av.1.1)).2.1]
            · by_cases x1 : X₁ v
              · simp [onSet, single, av, x1, (sub v (hX1R v x1)).2.1]
              · by_cases eh : v = ctx.h₁
                · subst v; simp [onSet, single, av, x1]
                · simp [onSet, single, av, x1, eh]
          simp only [addBoard] at *; omega
        · exfalso
          let Y : V → Prop := Join G A₁ ctx.a₁
          refine kill_2layer_q Y (fun v => v = ctx.h₁ ∨ v = ctx.s) ctx.a₁ (fun v hv => hX2R v hv.last.1.1) (.refl ha1A)
            (fun v hv => hv.elim (fun e => .inr (.inl e)) (fun e => .inl (e ▸ hX2R ctx.s hsX2)))
            (by have := sites_or (G := G) (fun v => v = ctx.h₁) (fun v => v = ctx.s); simp only [sites_eq] at this; omega)
            fun a b ha ab nb => ?_
          by_cases x2b : X₂ b
          · by_cases bs : b = ctx.s; · exact .inr bs
            by_cases cpb : Cp b
            · exact absurd (cpb.tail (G.symm ab) ha.last.1) ha.last.2
            · exact absurd (ha.tail ab ⟨⟨x2b, bs⟩, cpb⟩) nb
          · exact .inl ((exX2 a b ha.last.1.1 ab x2b).resolve_right fun e => hA1q ⟨a, ha, e ▸ ab⟩)
    · have sq : ctx.s = q := (exX2 ctx.p ctx.s hpX2 ctx.ps hsX2).resolve_left ctx.sh₁
      have nOs : ¬ O_out' ctx.s := fun o => o.2.2.2.2 sq
      have hp_h1 := cut_two_reach ctx.conn hpX2 (fun h => nRr (hX2R r h)) q_od.1 exX2
      have w1 := ctx.win_hub_of_reach ctx.a₁h₁ ctx.b₁h₁ ctx.hd₁ ctx.d₁r (fun h => (sub _ (hX2R _ h)).2.1 rfl) hp_h1
      have w2 : Can G (onSet X₁ ⊞ onSet O_out' ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2) (single r 1) :=
        ((X1_send2_q.left (onSet O_out')).more fun v => by simp only [addBoard]; omega).trans
          (win_q.more fun v => by simp only [addBoard]; omega)
      refine ctx.wins_of_split_E (fun v => ?_) w1 w2
      have hle := ctx.le_E_parts (P₁ := fun t => X₂ t ∨ t = ctx.h₁) (P₂ := fun t => X₁ t ∨ O_out' t)
        (fun t ht => ht.elim (fun x2 => ⟨(sub t (hX2R t x2)).1.1, (sub t (hX2R t x2)).1.2.1, (sub t (hX2R t x2)).1.2.2, fun e => hsX2 (e ▸ x2)⟩)
          (fun e => e ▸ ctx.h₁_odE))
        (fun t ht => ht.elim (fun x1 => ⟨(sub t (hX1R t x1)).1.1, (sub t (hX1R t x1)).1.2.1, (sub t (hX1R t x1)).1.2.2, fun e => nX1s (e ▸ x1)⟩)
          (fun o => ⟨o.1.1, o.1.2.1, o.1.2.2, fun e => nOs (e ▸ o)⟩))
        (fun t ht h2 => ht.elim
          (fun x2 => h2.elim (fun x1 => disj12 t x1 x2) (fun o => o.2.1 (hX2R t x2)))
          (fun e => h2.elim (fun x1 => (sub t (hX1R t x1)).2.1 e) (fun o => o.2.2.1 e))) v
      have hon1 : onSet X₂ v + single ctx.h₁ 1 v ≤ onSet (fun t => X₂ t ∨ t = ctx.h₁) v := by
        by_cases x2 : X₂ v
        · simp [onSet, single, x2, (sub v (hX2R v x2)).2.1]
        · by_cases eh : v = ctx.h₁
          · subst v; simp [onSet, single, x2]
          · simp [onSet, single, x2, eh]
      have hon2 : onSet X₁ v + onSet O_out' v ≤ onSet (fun t => X₁ t ∨ O_out' t) v := by
        by_cases x1 : X₁ v
        · have no : ¬ O_out' v := fun o => o.2.1 (hX1R v x1)
          simp [onSet, x1, no]
        · by_cases o : O_out' v <;> simp [onSet, x1, o]
      simp only [addBoard] at *; omega
  -- First check if `q` reaches `r` in `O_ns := O_out' \ {s}` (`q ~ r` or `∃ v ∈ O_ns, q ~ v ∧ ReachR G r O_ns v`)!
  let O_ns : V → Prop := fun t => O_out' t ∧ t ≠ ctx.s
  have hq_ns : G.adj q r ∨ ∃ v, O_ns v ∧ G.adj q v ∧ ReachR G r O_ns v := Classical.byContradiction fun no_q => by
    -- `s` cuts `q` (and `R ∪ {h₁, h₂} ∪ K_dead`) from `r`! Apply `upN_two_layers` to `X₁` (`L₁ = {h₂, q}`, `L₂ = {d₁, d₂, s}`)!
    let K_ns : V → Prop := fun t => O_ns t ∧ ¬ ReachR G r O_ns t
    let L₁ : V → Prop := fun v => v = ctx.h₂ ∨ v = q
    let M₃ : V → Prop := fun v => (R v ∨ v = ctx.h₁ ∨ K_ns v) ∧ ¬ X₁ v ∧ ¬ L₁ v
    let L₂ : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.s
    let kl : V → Nat := fun v => if X₁ v then 1 else if L₁ v then 2 else if M₃ v then 3 else if L₂ v then 4 else 0
    have hkr : kl r = 0 := by
      have h1 : ¬ X₁ r := fun h => nRr (hX1R r h)
      have h2 : ¬ L₁ r := fun h => h.elim ctx.h₂r.symm q_od.1.symm
      have h3 : ¬ M₃ r := fun h => h.1.elim nRr (fun h' => h'.elim ctx.h₁r.symm (fun k => k.1.1.1.1 rfl))
      have h4 : ¬ L₂ r := fun h => h.elim ctx.d₁_ne_r.symm (fun h' => h'.elim ctx.d₂_ne_r.symm ctx.sr.symm)
      simp [kl, h1, h2, h3, h4]
    have hka2 : kl ctx.a₂ = 1 := by simp [kl, ha2X1]
    have hbig := upN_two_layers ctx.up kl hkr hka2
      (fun a b ab ha => by
        have ax : X₁ a := by
          by_cases h : X₁ a; · exact h
          simp only [kl, if_neg h] at ha
          split at ha; · omega
          split at ha; · omega
          split at ha <;> omega
        by_cases bx : X₁ b
        · left; simp [kl, bx]
        · right; have bl1 : L₁ b := exX1 a b ax ab bx; simp [kl, bx, bl1])
      (fun a b ab ha => by
        have aLM : L₁ a ∨ M₃ a := by
          by_cases h1 : X₁ a; · simp [kl, h1] at ha
          by_cases h2 : L₁ a; · exact .inl h2
          by_cases h3 : M₃ a; · exact .inr h3
          simp only [kl, if_neg h1, if_neg h2, if_neg h3] at ha; split at ha <;> omega
        have hstep : X₁ b ∨ L₁ b ∨ M₃ b ∨ L₂ b := by
          by_cases bX : X₁ b; · exact .inl bX
          by_cases bL : L₁ b; · exact .inr (.inl bL)
          by_cases bM : M₃ b; · exact .inr (.inr (.inl bM))
          right; right; right
          by_cases bd1 : b = ctx.d₁; · exact .inl bd1
          by_cases bd2 : b = ctx.d₂; · exact .inr (.inl bd2)
          by_cases bs : b = ctx.s; · exact .inr (.inr bs)
          exfalso
          have bh2 : b ≠ ctx.h₂ := fun e => bL (.inl e)
          have bq : b ≠ q := fun e => bL (.inr e)
          rcases aLM with (rfl | rfl) | ⟨ra | rfl | ka, _, _⟩
          · by_cases rb : R b
            · exact bM ⟨.inl rb, bX, bL⟩
            · by_cases bh1 : b = ctx.h₁
              · exact bM ⟨.inr (.inl bh1), bX, bL⟩
              · have br : b ≠ r := fun e => ctx.h₂_nr (e ▸ ab)
                have ob : O_ns b := ⟨⟨⟨br, bd1, bd2⟩, rb, bh1, bh2, bq⟩, bs⟩
                exact bM ⟨.inr (.inr ⟨ob, fun hr => h2_esc ⟨b, ob.1, ab, ⟨hr.choose, hr.choose_spec.1.mono fun _ h => h.1, hr.choose_spec.2⟩⟩⟩), bX, bL⟩
          · by_cases rb : R b
            · exact bM ⟨.inl rb, bX, bL⟩
            · by_cases bh1 : b = ctx.h₁
              · exact bM ⟨.inr (.inl bh1), bX, bL⟩
              · have br : b ≠ r := fun e => no_q (.inl (e ▸ ab))
                have ob : O_ns b := ⟨⟨⟨br, bd1, bd2⟩, rb, bh1, bh2, bq⟩, bs⟩
                exact bM ⟨.inr (.inr ⟨ob, fun hr => no_q (.inr ⟨b, ob, ab, hr⟩)⟩), bX, bL⟩
          · by_cases rb : R b
            · exact bM ⟨.inl rb, bX, bL⟩
            · rcases ex a b ra ab rb with eb | eb | eb
              · exact bM ⟨.inr (.inl eb), bX, bL⟩
              · exact bh2 eb
              · exact bq eb
          · by_cases rb : R b
            · exact bM ⟨.inl rb, bX, bL⟩
            · have br : b ≠ r := fun e => ctx.h₁_nr (e ▸ ab)
              have bh1 : b ≠ ctx.h₁ := fun e => G.irrefl _ (e ▸ ab)
              have ob : O_ns b := ⟨⟨⟨br, bd1, bd2⟩, rb, bh1, bh2, bq⟩, bs⟩
              exact bM ⟨.inr (.inr ⟨ob, fun hr => h1_esc ⟨b, ob.1, ab, ⟨hr.choose, hr.choose_spec.1.mono fun _ h => h.1, hr.choose_spec.2⟩⟩⟩), bX, bL⟩
          · by_cases rb : R b
            · exact bM ⟨.inl rb, bX, bL⟩
            · by_cases bh1 : b = ctx.h₁
              · exact bM ⟨.inr (.inl bh1), bX, bL⟩
              · have br : b ≠ r := fun e => ka.2 ⟨a, .refl ka.1, e ▸ ab⟩
                have ob : O_ns b := ⟨⟨⟨br, bd1, bd2⟩, rb, bh1, bh2, bq⟩, bs⟩
                exact bM ⟨.inr (.inr ⟨ob, fun hr => ka.2 (hr.step ka.1 ab)⟩), bX, bL⟩
        rcases hstep with h | h | h | h
        · simp [kl, h]
        · by_cases hx : X₁ b
          · simp [kl, hx]
          · simp [kl, hx, h]
        · by_cases hx : X₁ b; · simp [kl, hx]
          by_cases hl : L₁ b; · simp [kl, hx, hl]
          simp [kl, hx, hl, h]
        · by_cases hx : X₁ b; · simp [kl, hx]
          by_cases hl : L₁ b; · simp [kl, hx, hl]
          by_cases hm : M₃ b; · simp [kl, hx, hl, hm]
          simp [kl, hx, hl, hm, h])
      (fun v => by simp only [kl]; split; omega; split; omega; split; omega; split <;> omega)
    have hsmall : sites G (fun v => kl v = 2 ∨ kl v = 4) ≤ sites G (fun v => L₁ v ∨ L₂ v) :=
      sites_mono fun v hv => by
        by_cases h1 : X₁ v; · simp [kl, h1] at hv
        by_cases h2 : L₁ v; · exact .inl h2
        by_cases h3 : M₃ v; · simp [kl, h1, h2, h3] at hv
        by_cases h4 : L₂ v; · exact .inr h4
        simp [kl, h1, h2, h3, h4] at hv
    have s0 := sites_or (G := G) L₁ L₂
    have s1 : sites G L₁ ≤ 2 := by
      change sites G (fun v => v = ctx.h₂ ∨ v = q) ≤ 2
      have := sites_or (G := G) (fun v => v = ctx.h₂) (fun v => v = q); simp only [sites_eq] at this; omega
    have s2 : sites G L₂ ≤ 3 := by
      change sites G (fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.s) ≤ 3
      have a := sites_or (G := G) (fun v => v = ctx.d₁) (fun v => v = ctx.d₂ ∨ v = ctx.s)
      have b := sites_or (G := G) (fun v => v = ctx.d₂) (fun v => v = ctx.s)
      simp only [sites_eq] at a b; omega
    omega
  -- Now `q` reaches `r` in `O_live_ns := {t ∈ O_ns | ReachR G r O_ns t}` (`s ∉ O_live_ns`!)
  let O_live_ns : V → Prop := fun t => O_ns t ∧ ReachR G r O_ns t
  have win_q_live : Can G (onSet O_live_ns ⊞ single q 2) (single r 1) := by
    rcases hq_ns with qr | ⟨v, ov, qv, ⟨w0, jw0, w0r⟩⟩
    · exact (Can.move qr).more fun u => by simp only [addBoard]; omega
    · have lift : ∀ {u}, (ju : Join G O_ns v u) → Join G O_live_ns v u := by
        intro u ju
        induction ju with
        | refl h => exact .refl ⟨h, ⟨w0, jw0, w0r⟩⟩
        | @tail a b j' ab ob ih => exact ih.tail ab ⟨ob, ⟨w0, (j'.tail ab ob).symm.trans jw0, w0r⟩⟩
      exact (((Can.move qv).left (onSet O_live_ns)).more fun u => by simp only [addBoard]; omega).trans
        ((ReachR.can ⟨w0, lift jw0, w0r⟩ (fun h => h.1.1.1.1 rfl)).more fun u => by simp only [addBoard]; omega)
  -- Check `p = q` FIRST (so `s` might lie in `X₁`, `X₂`, or outside both):
  by_cases hpq : ctx.p = q
  · by_cases hsX1 : X₁ ctx.s
    · have nsX2' : ¬ X₂ ctx.s := fun h => disj12 ctx.s hsX1 h
      let X₁ns : V → Prop := fun v => X₁ v ∧ v ≠ ctx.s
      by_cases ha2q : ∃ t, Join G X₁ns ctx.a₂ t ∧ G.adj t q
      · obtain ⟨ta2, jta2, ta2q⟩ := ha2q
        have ca2_q : Can G (onSet X₁ns ⊞ single ctx.a₂ 2 ⊞ single q 1) (single q 2) :=
          (((go jta2 ta2q (fun h => nRq (hX1R q h.1))).more fun v => by
            have := Tri.single_two ctx.a₂ v; simp only [addBoard]; omega).add (Can.refl (G := G) (single q 1))).less fun v => by
            by_cases e : v = q <;> simp [addBoard, single, e]
        have w2 : Can G (onSet X₁ns ⊞ onSet X₂ ⊞ single q 1 ⊞ single ctx.h₁ 1 ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2 ⊞ single ctx.a₂ 2) (single r 1) :=
          ((ca2_q.left (onSet X₂ ⊞ single ctx.h₁ 1 ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2)).more fun v => by
            simp only [addBoard]; omega).trans (q2_win_X2.more fun v => by simp only [addBoard]; omega)
        have w1 : Can G (onSet O_live_ns ⊞ single ctx.p 2) (single r 1) := hpq ▸ win_q_live
        refine ctx.wins_of_split_E (fun v => ?_) w1 w2
        have hle := ctx.le_E_parts (P₁ := O_live_ns) (P₂ := fun t => X₁ns t ∨ X₂ t ∨ t = q ∨ t = ctx.h₁)
          (fun t ht => ⟨ht.1.1.1.1, ht.1.1.1.2.1, ht.1.1.1.2.2, ht.1.2⟩)
          (fun t ht => ht.elim (fun x1 => ⟨(sub t (hX1R t x1.1)).1.1, (sub t (hX1R t x1.1)).1.2.1, (sub t (hX1R t x1.1)).1.2.2, x1.2⟩)
            (fun h => h.elim (fun x2 => ⟨(sub t (hX2R t x2)).1.1, (sub t (hX2R t x2)).1.2.1, (sub t (hX2R t x2)).1.2.2, fun e => nsX2' (e ▸ x2)⟩)
              (fun h' => h'.elim (fun e => ⟨e ▸ q_od.1, e ▸ q_od.2.1, e ▸ q_od.2.2, fun es => ctx.ps_ne (hpq.trans (e.symm.trans es))⟩)
                (fun e => e ▸ ctx.h₁_odE))))
          (fun t o h2 => h2.elim (fun x1 => o.1.1.2.1 (hX1R t x1.1))
            (fun h => h.elim (fun x2 => o.1.1.2.1 (hX2R t x2)) (fun h' => h'.elim o.1.1.2.2.2.2 o.1.1.2.2.1))) v
        have hon : onSet X₁ns v + onSet X₂ v + single q 1 v + single ctx.h₁ 1 v ≤
            onSet (fun t => X₁ns t ∨ X₂ t ∨ t = q ∨ t = ctx.h₁) v := by
          by_cases x1 : X₁ns v
          · have nx2 : ¬ X₂ v := fun x2 => disj12 v x1.1 x2
            have nq : v ≠ q := fun e => nRq (e ▸ hX1R v x1.1)
            simp [onSet, single, x1, nx2, nq, (sub v (hX1R v x1.1)).2.1]
          · by_cases x2 : X₂ v
            · have nq : v ≠ q := fun e => nRq (e ▸ hX2R v x2)
              simp [onSet, single, x1, x2, nq, (sub v (hX2R v x2)).2.1]
            · by_cases eqv : v = q
              · subst v; simp [onSet, single, x1, x2, q_nh₁]
              · by_cases eh : v = ctx.h₁
                · subst v; simp [onSet, single, x1, x2, q_nh₁.symm]
                · simp [onSet, single, x1, x2, eqv, eh]
        simp only [addBoard] at *; omega
      · exfalso
        let Y : V → Prop := Join G X₁ns ctx.a₂
        refine kill_2layer_q Y (fun v => v = ctx.h₂ ∨ v = ctx.s) ctx.a₂ (fun v hv => hX1R v hv.last.1)
          (.refl ⟨ha2X1, ctx.a₂_ne.2.2.2.1⟩)
          (fun v hv => hv.elim (fun e => .inr (.inr e)) (fun e => .inl (e ▸ hX1R ctx.s hsX1)))
          (by have := sites_or (G := G) (fun v => v = ctx.h₂) (fun v => v = ctx.s); simp only [sites_eq] at this; omega)
          fun a b ha ab nb => ?_
        by_cases x1b : X₁ b
        · by_cases bs : b = ctx.s; · exact .inr bs
          exact absurd (ha.tail ab ⟨x1b, bs⟩) nb
        · exact .inl ((exX1 a b ha.last.1 ab x1b).resolve_right fun e => ha2q ⟨a, ha, e ▸ ab⟩)
    · by_cases hsX2 : X₂ ctx.s
      · let X₂ns : V → Prop := fun v => X₂ v ∧ v ≠ ctx.s
        by_cases ha1q : ∃ t, Join G X₂ns ctx.a₁ t ∧ G.adj t q
        · obtain ⟨ta1, jta1, ta1q⟩ := ha1q
          have ca1_q : Can G (onSet X₂ns ⊞ single ctx.a₁ 2 ⊞ single q 1) (single q 2) :=
            (((go jta1 ta1q (fun h => nRq (hX2R q h.1))).more fun v => by
              have := Tri.single_two ctx.a₁ v; simp only [addBoard]; omega).add (Can.refl (G := G) (single q 1))).less fun v => by
              by_cases e : v = q <;> simp [addBoard, single, e]
          have w2 : Can G (onSet X₂ns ⊞ onSet X₁ ⊞ single q 1 ⊞ single ctx.h₂ 1 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2 ⊞ single ctx.a₁ 2) (single r 1) :=
            ((ca1_q.left (onSet X₁ ⊞ single ctx.h₂ 1 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2)).more fun v => by
              simp only [addBoard]; omega).trans (q2_win_X1.more fun v => by simp only [addBoard]; omega)
          have w1 : Can G (onSet O_live_ns ⊞ single ctx.p 2) (single r 1) := hpq ▸ win_q_live
          refine ctx.wins_of_split_E (fun v => ?_) w1 w2
          have hle := ctx.le_E_parts (P₁ := O_live_ns) (P₂ := fun t => X₂ns t ∨ X₁ t ∨ t = q ∨ t = ctx.h₂)
            (fun t ht => ⟨ht.1.1.1.1, ht.1.1.1.2.1, ht.1.1.1.2.2, ht.1.2⟩)
            (fun t ht => ht.elim (fun x2 => ⟨(sub t (hX2R t x2.1)).1.1, (sub t (hX2R t x2.1)).1.2.1, (sub t (hX2R t x2.1)).1.2.2, x2.2⟩)
              (fun h => h.elim (fun x1 => ⟨(sub t (hX1R t x1)).1.1, (sub t (hX1R t x1)).1.2.1, (sub t (hX1R t x1)).1.2.2, fun e => hsX1 (e ▸ x1)⟩)
                (fun h' => h'.elim (fun e => ⟨e ▸ q_od.1, e ▸ q_od.2.1, e ▸ q_od.2.2, fun es => ctx.ps_ne (hpq.trans (e.symm.trans es))⟩)
                  (fun e => e ▸ ctx.h₂_odE))))
            (fun t o h2 => h2.elim (fun x2 => o.1.1.2.1 (hX2R t x2.1))
              (fun h => h.elim (fun x1 => o.1.1.2.1 (hX1R t x1)) (fun h' => h'.elim o.1.1.2.2.2.2 o.1.1.2.2.2.1))) v
          have hon : onSet X₂ns v + onSet X₁ v + single q 1 v + single ctx.h₂ 1 v ≤
              onSet (fun t => X₂ns t ∨ X₁ t ∨ t = q ∨ t = ctx.h₂) v := by
            by_cases x2 : X₂ns v
            · have nx1 : ¬ X₁ v := fun x1 => disj12 v x1 x2.1
              have nq : v ≠ q := fun e => nRq (e ▸ hX2R v x2.1)
              simp [onSet, single, x2, nx1, nq, (sub v (hX2R v x2.1)).2.2]
            · by_cases x1 : X₁ v
              · have nq : v ≠ q := fun e => nRq (e ▸ hX1R v x1)
                simp [onSet, single, x2, x1, nq, (sub v (hX1R v x1)).2.2]
              · by_cases eqv : v = q
                · subst v; simp [onSet, single, x2, x1, q_nh₂]
                · by_cases eh : v = ctx.h₂
                  · subst v; simp [onSet, single, x2, x1, q_nh₂.symm]
                  · simp [onSet, single, x2, x1, eqv, eh]
          simp only [addBoard] at *; omega
        · exfalso
          let Y : V → Prop := Join G X₂ns ctx.a₁
          refine kill_2layer_q Y (fun v => v = ctx.h₁ ∨ v = ctx.s) ctx.a₁ (fun v hv => hX2R v hv.last.1)
            (.refl ⟨ha1X2, ctx.a₁_ne.2.2.2.1⟩)
            (fun v hv => hv.elim (fun e => .inr (.inl e)) (fun e => .inl (e ▸ hX2R ctx.s hsX2)))
            (by have := sites_or (G := G) (fun v => v = ctx.h₁) (fun v => v = ctx.s); simp only [sites_eq] at this; omega)
            fun a b ha ab nb => ?_
          by_cases x2b : X₂ b
          · by_cases bs : b = ctx.s; · exact .inr bs
            exact absurd (ha.tail ab ⟨x2b, bs⟩) nb
          · exact .inl ((exX2 a b ha.last.1 ab x2b).resolve_right fun e => ha1q ⟨a, ha, e ▸ ab⟩)
      · have w1 : Can G (onSet O_live_ns ⊞ single ctx.p 2) (single r 1) := hpq ▸ win_q_live
        refine ctx.wins_of_split_E (fun v => ?_) w1 X2_to_X1_win
        have hle := ctx.le_E_parts (P₁ := O_live_ns) (P₂ := fun t => X₁ t ∨ X₂ t ∨ t = ctx.h₂)
          (fun t ht => ⟨ht.1.1.1.1, ht.1.1.1.2.1, ht.1.1.1.2.2, ht.1.2⟩)
          (fun t ht => ht.elim (fun x1 => ⟨(sub t (hX1R t x1)).1.1, (sub t (hX1R t x1)).1.2.1, (sub t (hX1R t x1)).1.2.2, fun e => hsX1 (e ▸ x1)⟩)
            (fun h => h.elim (fun x2 => ⟨(sub t (hX2R t x2)).1.1, (sub t (hX2R t x2)).1.2.1, (sub t (hX2R t x2)).1.2.2, fun e => hsX2 (e ▸ x2)⟩)
              (fun e => e ▸ ctx.h₂_odE)))
          (fun t o h2 => h2.elim (fun x1 => o.1.1.2.1 (hX1R t x1)) (fun h => h.elim (fun x2 => o.1.1.2.1 (hX2R t x2)) o.1.1.2.2.2.1)) v
        have hon : onSet X₁ v + onSet X₂ v + single ctx.h₂ 1 v ≤ onSet (fun t => X₁ t ∨ X₂ t ∨ t = ctx.h₂) v := by
          by_cases x1 : X₁ v
          · simp [onSet, single, x1, disj12 v x1, (sub v (hX1R v x1)).2.2]
          · by_cases x2 : X₂ v
            · simp [onSet, single, x1, x2, (sub v (hX2R v x2)).2.2]
            · by_cases eh : v = ctx.h₂
              · subst v; simp [onSet, single, x1, x2]
              · simp [onSet, single, x1, x2, eh]
        simp only [addBoard] at *; omega
  -- Now `p ∉ X₁ ∪ X₂ ∪ {q}`! Hence `s ∉ X₁` and `s ∉ X₂` too!
  have nsX1 : ¬ X₁ ctx.s := fun hs1 => by
    rcases exX1 ctx.s ctx.p hs1 (G.symm ctx.ps) hpX1 with e | e
    · exact ctx.p_ne.2.2.2.2.2 e
    · exact hpq e
  have nsX2 : ¬ X₂ ctx.s := fun hs2 => by
    rcases exX2 ctx.s ctx.p hs2 (G.symm ctx.ps) hpX2 with e | e
    · exact ctx.p_ne.2.2.2.2.1 e
    · exact hpq e
  -- Now `p ∉ X₁ ∪ X₂ ∪ {q}`! Let `M_p := (R \ (X₁ ∪ X₂) ∧ · ≠ s) ∨ (O_ns ∧ ¬ ReachR G r O_ns)`!
  -- First, if `p` reaches `r` in `O_ns`: `p` wins #1 in `O_ns` + `X₂ → q(2) → X₁` wins #2!
  by_cases hp_live : O_ns ctx.p ∧ ReachR G r O_ns ctx.p
  · have w1 : Can G (onSet O_ns ⊞ single ctx.p 2) (single r 1) :=
      (hp_live.2.can (fun h => h.1.1.1 rfl)).more fun v => by have := Tri.single_two ctx.p v; simp only [addBoard]; omega
    refine ctx.wins_of_split_E (fun v => ?_) w1 X2_to_X1_win
    have hle := ctx.le_E_parts (P₁ := O_ns) (P₂ := fun t => X₁ t ∨ X₂ t ∨ t = ctx.h₂)
      (fun t ht => ⟨ht.1.1.1, ht.1.1.2.1, ht.1.1.2.2, ht.2⟩)
      (fun t ht => ht.elim (fun x1 => ⟨(sub t (hX1R t x1)).1.1, (sub t (hX1R t x1)).1.2.1, (sub t (hX1R t x1)).1.2.2, fun e => nsX1 (e ▸ x1)⟩)
        (fun h => h.elim (fun x2 => ⟨(sub t (hX2R t x2)).1.1, (sub t (hX2R t x2)).1.2.1, (sub t (hX2R t x2)).1.2.2, fun e => nsX2 (e ▸ x2)⟩)
          (fun e => e ▸ ctx.h₂_odE)))
      (fun t o h2 => h2.elim (fun x1 => o.1.2.1 (hX1R t x1)) (fun h => h.elim (fun x2 => o.1.2.1 (hX2R t x2)) o.1.2.2.2.1)) v
    have hon : onSet X₁ v + onSet X₂ v + single ctx.h₂ 1 v ≤ onSet (fun t => X₁ t ∨ X₂ t ∨ t = ctx.h₂) v := by
      by_cases x1 : X₁ v
      · simp [onSet, single, x1, disj12 v x1, (sub v (hX1R v x1)).2.2]
      · by_cases x2 : X₂ v
        · simp [onSet, single, x1, x2, (sub v (hX2R v x2)).2.2]
        · by_cases eh : v = ctx.h₂
          · subst v; simp [onSet, single, x1, x2]
          · simp [onSet, single, x1, x2, eh]
    simp only [addBoard] at *; omega
  -- Otherwise `p ∈ M_p`, and `Cp := comp_{M_p}(p)` is disjoint from `X₁, X₂, O_live_ns, {h₁, h₂, q}`!
  let M_p : V → Prop := fun t => (R t ∧ ¬ X₁ t ∧ ¬ X₂ t ∧ t ≠ ctx.s) ∨ (O_ns t ∧ ¬ ReachR G r O_ns t)
  have hpMp : M_p ctx.p := by
    by_cases rp : R ctx.p
    · exact .inl ⟨rp, hpX1, hpX2, ctx.ps_ne⟩
    · have op : O_ns ctx.p := ⟨⟨⟨ctx.p_ne.1, ctx.p_ne.2.1, ctx.p_ne.2.2.1⟩, rp, ctx.p_ne.2.2.2.2.1, ctx.p_ne.2.2.2.2.2, hpq⟩, ctx.ps_ne⟩
      exact .inr ⟨op, fun hr => hp_live ⟨op, hr⟩⟩
  have Mp_odE : ∀ t, M_p t → ctx.OdE t := fun t ht => ht.elim
    (fun h => ⟨(sub t h.1).1.1, (sub t h.1).1.2.1, (sub t h.1).1.2.2, h.2.2.2⟩)
    (fun h => ⟨h.1.1.1.1, h.1.1.1.2.1, h.1.1.1.2.2, h.1.2⟩)
  have Mp_nX1 : ∀ t, M_p t → ¬ X₁ t := fun t ht x1 => ht.elim (fun h => h.2.1 x1) (fun h => h.1.1.2.1 (hX1R t x1))
  have Mp_nX2 : ∀ t, M_p t → ¬ X₂ t := fun t ht x2 => ht.elim (fun h => h.2.2.1 x2) (fun h => h.1.1.2.1 (hX2R t x2))
  have Mp_nLive : ∀ t, M_p t → ¬ O_live_ns t := fun t ht ol => ht.elim (fun h => ol.1.1.2.1 h.1) (fun h => h.2 ol.2)
  have Mp_nh1 : ∀ t, M_p t → t ≠ ctx.h₁ := fun t ht => ht.elim (fun h => (sub t h.1).2.1) (fun h => h.1.1.2.2.1)
  have Mp_nh2 : ∀ t, M_p t → t ≠ ctx.h₂ := fun t ht => ht.elim (fun h => (sub t h.1).2.2) (fun h => h.1.1.2.2.2.1)
  have Mp_nq : ∀ t, M_p t → t ≠ q := fun t ht => ht.elim (fun h e => nRq (e ▸ h.1)) (fun h => h.1.1.2.2.2.2)
  let Cp : V → Prop := Join G M_p ctx.p
  -- Check `Cp` touching `h₁`, `h₂`, `d₁`, `d₂`, or `q` (else `N(Cp) ⊆ {s}` → `no_one_exit`!):
  by_cases hCp_h1 : ∃ t, Cp t ∧ G.adj t ctx.h₁
  · have w1 := ctx.win_hub_of_reach ctx.a₁h₁ ctx.b₁h₁ ctx.hd₁ ctx.d₁r (fun h => Mp_nh1 _ h rfl) hCp_h1
    have w2 : Can G (onSet X₁ ⊞ onSet O_live_ns ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2) (single r 1) :=
      ((X1_send2_q.left (onSet O_live_ns)).more fun v => by simp only [addBoard]; omega).trans
        (win_q_live.more fun v => by simp only [addBoard]; omega)
    refine ctx.wins_of_split_E (fun v => ?_) w1 w2
    have hle := ctx.le_E_parts (P₁ := fun t => M_p t ∨ t = ctx.h₁) (P₂ := fun t => X₁ t ∨ O_live_ns t)
      (fun t ht => ht.elim (fun c => Mp_odE t c) (fun e => e ▸ ctx.h₁_odE))
      (fun t ht => ht.elim (fun x1 => ⟨(sub t (hX1R t x1)).1.1, (sub t (hX1R t x1)).1.2.1, (sub t (hX1R t x1)).1.2.2, fun e => nsX1 (e ▸ x1)⟩)
        (fun o => ⟨o.1.1.1.1, o.1.1.1.2.1, o.1.1.1.2.2, o.1.2⟩))
      (fun t ht h2 => ht.elim
        (fun c => h2.elim (fun x1 => Mp_nX1 t c x1) (fun o => Mp_nLive t c o))
        (fun e => h2.elim (fun x1 => (sub t (hX1R t x1)).2.1 e) (fun o => o.1.1.2.2.1 e))) v
    have hon1 : onSet M_p v + single ctx.h₁ 1 v ≤ onSet (fun t => M_p t ∨ t = ctx.h₁) v := by
      by_cases c : M_p v
      · simp [onSet, single, c, Mp_nh1 v c]
      · by_cases e : v = ctx.h₁
        · subst v; simp [onSet, single, c]
        · simp [onSet, single, c, e]
    have hon2 : onSet X₁ v + onSet O_live_ns v ≤ onSet (fun t => X₁ t ∨ O_live_ns t) v := by
      by_cases x1 : X₁ v
      · have no : ¬ O_live_ns v := fun o => o.1.1.2.1 (hX1R v x1)
        simp [onSet, x1, no]
      · by_cases o : O_live_ns v <;> simp [onSet, x1, o]
    simp only [addBoard] at *; omega
  by_cases hCp_h2 : ∃ t, Cp t ∧ G.adj t ctx.h₂
  · have w1 := ctx.win_hub_of_reach ctx.a₂h₂ ctx.b₂h₂ ctx.hd₂ ctx.d₂r (fun h => Mp_nh2 _ h rfl) hCp_h2
    have w2 : Can G (onSet X₂ ⊞ onSet O_live_ns ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2) (single r 1) :=
      ((X2_send2_q.left (onSet O_live_ns)).more fun v => by simp only [addBoard]; omega).trans
        (win_q_live.more fun v => by simp only [addBoard]; omega)
    refine ctx.wins_of_split_E (fun v => ?_) w1 w2
    have hle := ctx.le_E_parts (P₁ := fun t => M_p t ∨ t = ctx.h₂) (P₂ := fun t => X₂ t ∨ O_live_ns t)
      (fun t ht => ht.elim (fun c => Mp_odE t c) (fun e => e ▸ ctx.h₂_odE))
      (fun t ht => ht.elim (fun x2 => ⟨(sub t (hX2R t x2)).1.1, (sub t (hX2R t x2)).1.2.1, (sub t (hX2R t x2)).1.2.2, fun e => nsX2 (e ▸ x2)⟩)
        (fun o => ⟨o.1.1.1.1, o.1.1.1.2.1, o.1.1.1.2.2, o.1.2⟩))
      (fun t ht h2 => ht.elim
        (fun c => h2.elim (fun x2 => Mp_nX2 t c x2) (fun o => Mp_nLive t c o))
        (fun e => h2.elim (fun x2 => (sub t (hX2R t x2)).2.2 e) (fun o => o.1.1.2.2.2.1 e))) v
    have hon1 : onSet M_p v + single ctx.h₂ 1 v ≤ onSet (fun t => M_p t ∨ t = ctx.h₂) v := by
      by_cases c : M_p v
      · simp [onSet, single, c, Mp_nh2 v c]
      · by_cases e : v = ctx.h₂
        · subst v; simp [onSet, single, c]
        · simp [onSet, single, c, e]
    have hon2 : onSet X₂ v + onSet O_live_ns v ≤ onSet (fun t => X₂ t ∨ O_live_ns t) v := by
      by_cases x2 : X₂ v
      · have no : ¬ O_live_ns v := fun o => o.1.1.2.1 (hX2R v x2)
        simp [onSet, x2, no]
      · by_cases o : O_live_ns v <;> simp [onSet, x2, o]
    simp only [addBoard] at *; omega
  by_cases hCp_d1 : ∃ t, Cp t ∧ G.adj t ctx.d₁
  · obtain ⟨t, jt, td1⟩ := hCp_d1
    have cp_d1 : Can G (onSet M_p ⊞ single ctx.p 2) (single ctx.d₁ 1) :=
      (go jt td1 (fun h => (Mp_odE _ h).2.1 rfl)).more fun v => by have := Tri.single_two ctx.p v; simp only [addBoard]; omega
    have ca1 : Can G (single ctx.h₁ 1 ⊞ single ctx.a₁ 2) (single ctx.d₁ 1) :=
      (((Can.refl (G := G) (single ctx.h₁ 1)).add (Can.move ctx.a₁h₁)).less fun v => by
        by_cases e : v = ctx.h₁ <;> simp [addBoard, single, e]).trans (Can.move ctx.hd₁)
    have w1 : Can G (onSet M_p ⊞ single ctx.h₁ 1 ⊞ single ctx.a₁ 2 ⊞ single ctx.p 2) (single r 1) :=
      (LeafFiveProof.can_join_door ctx.d₁r cp_d1 ca1).more fun v => by simp only [addBoard]; omega
    have w2 : Can G (onSet X₁ ⊞ onSet O_live_ns ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2) (single r 1) :=
      ((X1_send2_q.left (onSet O_live_ns)).more fun v => by simp only [addBoard]; omega).trans
        (win_q_live.more fun v => by simp only [addBoard]; omega)
    refine ctx.wins_of_split_E (fun v => ?_) w1 w2
    have hle := ctx.le_E_parts (P₁ := fun t => M_p t ∨ t = ctx.h₁) (P₂ := fun t => X₁ t ∨ O_live_ns t)
      (fun t ht => ht.elim (fun c => Mp_odE t c) (fun e => e ▸ ctx.h₁_odE))
      (fun t ht => ht.elim (fun x1 => ⟨(sub t (hX1R t x1)).1.1, (sub t (hX1R t x1)).1.2.1, (sub t (hX1R t x1)).1.2.2, fun e => nsX1 (e ▸ x1)⟩)
        (fun o => ⟨o.1.1.1.1, o.1.1.1.2.1, o.1.1.1.2.2, o.1.2⟩))
      (fun t ht h2 => ht.elim
        (fun c => h2.elim (fun x1 => Mp_nX1 t c x1) (fun o => Mp_nLive t c o))
        (fun e => h2.elim (fun x1 => (sub t (hX1R t x1)).2.1 e) (fun o => o.1.1.2.2.1 e))) v
    have hon1 : onSet M_p v + single ctx.h₁ 1 v ≤ onSet (fun t => M_p t ∨ t = ctx.h₁) v := by
      by_cases c : M_p v
      · simp [onSet, single, c, Mp_nh1 v c]
      · by_cases e : v = ctx.h₁
        · subst v; simp [onSet, single, c]
        · simp [onSet, single, c, e]
    have hon2 : onSet X₁ v + onSet O_live_ns v ≤ onSet (fun t => X₁ t ∨ O_live_ns t) v := by
      by_cases x1 : X₁ v
      · have no : ¬ O_live_ns v := fun o => o.1.1.2.1 (hX1R v x1)
        simp [onSet, x1, no]
      · by_cases o : O_live_ns v <;> simp [onSet, x1, o]
    simp only [addBoard] at *; omega
  by_cases hCp_d2 : ∃ t, Cp t ∧ G.adj t ctx.d₂
  · obtain ⟨t, jt, td2⟩ := hCp_d2
    have cp_d2 : Can G (onSet M_p ⊞ single ctx.p 2) (single ctx.d₂ 1) :=
      (go jt td2 (fun h => (Mp_odE _ h).2.2.1 rfl)).more fun v => by have := Tri.single_two ctx.p v; simp only [addBoard]; omega
    have ca2 : Can G (single ctx.h₂ 1 ⊞ single ctx.a₂ 2) (single ctx.d₂ 1) :=
      (((Can.refl (G := G) (single ctx.h₂ 1)).add (Can.move ctx.a₂h₂)).less fun v => by
        by_cases e : v = ctx.h₂ <;> simp [addBoard, single, e]).trans (Can.move ctx.hd₂)
    have w1 : Can G (onSet M_p ⊞ single ctx.h₂ 1 ⊞ single ctx.a₂ 2 ⊞ single ctx.p 2) (single r 1) :=
      (LeafFiveProof.can_join_door ctx.d₂r cp_d2 ca2).more fun v => by simp only [addBoard]; omega
    have w2 : Can G (onSet X₂ ⊞ onSet O_live_ns ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2) (single r 1) :=
      ((X2_send2_q.left (onSet O_live_ns)).more fun v => by simp only [addBoard]; omega).trans
        (win_q_live.more fun v => by simp only [addBoard]; omega)
    refine ctx.wins_of_split_E (fun v => ?_) w1 w2
    have hle := ctx.le_E_parts (P₁ := fun t => M_p t ∨ t = ctx.h₂) (P₂ := fun t => X₂ t ∨ O_live_ns t)
      (fun t ht => ht.elim (fun c => Mp_odE t c) (fun e => e ▸ ctx.h₂_odE))
      (fun t ht => ht.elim (fun x2 => ⟨(sub t (hX2R t x2)).1.1, (sub t (hX2R t x2)).1.2.1, (sub t (hX2R t x2)).1.2.2, fun e => nsX2 (e ▸ x2)⟩)
        (fun o => ⟨o.1.1.1.1, o.1.1.1.2.1, o.1.1.1.2.2, o.1.2⟩))
      (fun t ht h2 => ht.elim
        (fun c => h2.elim (fun x2 => Mp_nX2 t c x2) (fun o => Mp_nLive t c o))
        (fun e => h2.elim (fun x2 => (sub t (hX2R t x2)).2.2 e) (fun o => o.1.1.2.2.2.1 e))) v
    have hon1 : onSet M_p v + single ctx.h₂ 1 v ≤ onSet (fun t => M_p t ∨ t = ctx.h₂) v := by
      by_cases c : M_p v
      · simp [onSet, single, c, Mp_nh2 v c]
      · by_cases e : v = ctx.h₂
        · subst v; simp [onSet, single, c]
        · simp [onSet, single, c, e]
    have hon2 : onSet X₂ v + onSet O_live_ns v ≤ onSet (fun t => X₂ t ∨ O_live_ns t) v := by
      by_cases x2 : X₂ v
      · have no : ¬ O_live_ns v := fun o => o.1.1.2.1 (hX2R v x2)
        simp [onSet, x2, no]
      · by_cases o : O_live_ns v <;> simp [onSet, x2, o]
    simp only [addBoard] at *; omega
  by_cases hCp_q : ∃ t, Cp t ∧ G.adj t q
  · -- `p → Cp → q(1)`! Note: if `q ≠ s`, `q` is odd (`+ E q = 1 → q(2) → O_live_ns → r`) + `X₂ → q(2) → X₁`!
    -- If `q = s`: `Cp` touching `q = s` is NOT enough; if `q = s` then `hCp_q` ALREADY holds (since `p ~ s = q`!),
    -- so we only take the `hCp_q` win when `q ≠ s`! When `q = s`, `N(Cp) ⊆ {s}` IS already a `no_one_exit` contradiction.
    by_cases hqs : q = ctx.s
    · exfalso
      refine ctx.no_one_exit (W := Cp) (x₀ := ctx.p) (u := ctx.s) (.refl hpMp) (fun h => (Mp_odE r h.last).1 rfl) ctx.sr fun a b ha ab nb => ?_
      by_cases bs : b = ctx.s; · exact bs
      exfalso
      have bq : b ≠ q := fun e => bs (e.trans hqs)
      have bh1 : b ≠ ctx.h₁ := fun e => hCp_h1 ⟨a, ha, e ▸ ab⟩
      have bh2 : b ≠ ctx.h₂ := fun e => hCp_h2 ⟨a, ha, e ▸ ab⟩
      have bd1 : b ≠ ctx.d₁ := fun e => hCp_d1 ⟨a, ha, e ▸ ab⟩
      have bd2 : b ≠ ctx.d₂ := fun e => hCp_d2 ⟨a, ha, e ▸ ab⟩
      rcases ha.last with ⟨ra, nx1, nx2, _⟩ | ⟨oa, nda⟩
      · by_cases rb : R b
        · by_cases x1b : X₁ b
          · rcases exX1 b a x1b (G.symm ab) nx1 with e | e
            · exact (sub a ra).2.2 e
            · exact nRq (e ▸ ra)
          · by_cases x2b : X₂ b
            · rcases exX2 b a x2b (G.symm ab) nx2 with e | e
              · exact (sub a ra).2.1 e
              · exact nRq (e ▸ ra)
            · exact nb (ha.tail ab (.inl ⟨rb, x1b, x2b, bs⟩))
        · rcases ex a b ra ab rb with eb | eb | eb
          · exact bh1 eb
          · exact bh2 eb
          · exact bq eb
      · have br : b ≠ r := fun e => nda ⟨a, .refl oa, e ▸ ab⟩
        by_cases rb : R b
        · by_cases x1b : X₁ b
          · rcases exX1 b a x1b (G.symm ab) (fun h => oa.1.2.1 (hX1R a h)) with e | e
            · exact oa.1.2.2.2.1 e
            · exact oa.1.2.2.2.2 e
          · by_cases x2b : X₂ b
            · rcases exX2 b a x2b (G.symm ab) (fun h => oa.1.2.1 (hX2R a h)) with e | e
              · exact oa.1.2.2.1 e
              · exact oa.1.2.2.2.2 e
            · exact nb (ha.tail ab (.inl ⟨rb, x1b, x2b, bs⟩))
        · have ob : O_ns b := ⟨⟨⟨br, bd1, bd2⟩, rb, bh1, bh2, bq⟩, bs⟩
          exact nb (ha.tail ab (.inr ⟨ob, fun hr => nda (hr.step oa ab)⟩))
    · obtain ⟨t, jt, tq⟩ := hCp_q
      have cp_q : Can G (onSet M_p ⊞ single ctx.p 2 ⊞ single q 1) (single q 2) :=
        (((go jt tq (fun h => Mp_nq _ h rfl)).more fun v => by
          have := Tri.single_two ctx.p v; simp only [addBoard]; omega).add (Can.refl (G := G) (single q 1))).less fun v => by
          by_cases e : v = q <;> simp [addBoard, single, e]
      have w1 : Can G (onSet M_p ⊞ onSet O_live_ns ⊞ single q 1 ⊞ single ctx.p 2) (single r 1) :=
        ((cp_q.left (onSet O_live_ns)).more fun v => by simp only [addBoard]; omega).trans
          (win_q_live.more fun v => by simp only [addBoard]; omega)
      refine ctx.wins_of_split_E (fun v => ?_) w1 X2_to_X1_win
      have hle := ctx.le_E_parts (P₁ := fun t => M_p t ∨ O_live_ns t ∨ t = q) (P₂ := fun t => X₁ t ∨ X₂ t ∨ t = ctx.h₂)
        (fun t ht => ht.elim (fun c => Mp_odE t c)
          (fun h => h.elim (fun o => ⟨o.1.1.1.1, o.1.1.1.2.1, o.1.1.1.2.2, o.1.2⟩) (fun e => ⟨e ▸ q_od.1, e ▸ q_od.2.1, e ▸ q_od.2.2, fun es => hqs (e.symm.trans es)⟩)))
        (fun t ht => ht.elim (fun x1 => ⟨(sub t (hX1R t x1)).1.1, (sub t (hX1R t x1)).1.2.1, (sub t (hX1R t x1)).1.2.2, fun e => nsX1 (e ▸ x1)⟩)
          (fun h => h.elim (fun x2 => ⟨(sub t (hX2R t x2)).1.1, (sub t (hX2R t x2)).1.2.1, (sub t (hX2R t x2)).1.2.2, fun e => nsX2 (e ▸ x2)⟩)
            (fun e => e ▸ ctx.h₂_odE)))
        (fun t ht h2 => ht.elim
          (fun c => h2.elim (fun x1 => Mp_nX1 t c x1) (fun h => h.elim (fun x2 => Mp_nX2 t c x2) (fun e => Mp_nh2 t c e)))
          (fun h => h.elim
            (fun o => h2.elim (fun x1 => o.1.1.2.1 (hX1R t x1)) (fun h' => h'.elim (fun x2 => o.1.1.2.1 (hX2R t x2)) o.1.1.2.2.2.1))
            (fun eq' => h2.elim (fun x1 => nRq (eq' ▸ hX1R t x1)) (fun h' => h'.elim (fun x2 => nRq (eq' ▸ hX2R t x2)) (fun e => q_nh₂ (eq'.symm.trans e)))))) v
      have hon1 : onSet M_p v + onSet O_live_ns v + single q 1 v ≤ onSet (fun t => M_p t ∨ O_live_ns t ∨ t = q) v := by
        by_cases c : M_p v
        · simp [onSet, single, c, Mp_nLive v c, Mp_nq v c]
        · by_cases o : O_live_ns v
          · simp [onSet, single, c, o, o.1.1.2.2.2.2]
          · by_cases eqv : v = q
            · subst v; simp [onSet, single, c, o]
            · simp [onSet, single, c, o, eqv]
      have hon2 : onSet X₁ v + onSet X₂ v + single ctx.h₂ 1 v ≤ onSet (fun t => X₁ t ∨ X₂ t ∨ t = ctx.h₂) v := by
        by_cases x1 : X₁ v
        · simp [onSet, single, x1, disj12 v x1, (sub v (hX1R v x1)).2.2]
        · by_cases x2 : X₂ v
          · simp [onSet, single, x1, x2, (sub v (hX2R v x2)).2.2]
          · by_cases eh : v = ctx.h₂
            · subst v; simp [onSet, single, x1, x2]
            · simp [onSet, single, x1, x2, eh]
      simp only [addBoard] at *; omega
  -- Otherwise `N(Cp) ⊆ {s}` → `no_one_exit` contradiction!
  exfalso
  refine ctx.no_one_exit (W := Cp) (x₀ := ctx.p) (u := ctx.s) (.refl hpMp) (fun h => (Mp_odE r h.last).1 rfl) ctx.sr fun a b ha ab nb => ?_
  by_cases bs : b = ctx.s; · exact bs
  exfalso
  have bq : b ≠ q := fun e => hCp_q ⟨a, ha, e ▸ ab⟩
  have bh1 : b ≠ ctx.h₁ := fun e => hCp_h1 ⟨a, ha, e ▸ ab⟩
  have bh2 : b ≠ ctx.h₂ := fun e => hCp_h2 ⟨a, ha, e ▸ ab⟩
  have bd1 : b ≠ ctx.d₁ := fun e => hCp_d1 ⟨a, ha, e ▸ ab⟩
  have bd2 : b ≠ ctx.d₂ := fun e => hCp_d2 ⟨a, ha, e ▸ ab⟩
  rcases ha.last with ⟨ra, nx1, nx2, _⟩ | ⟨oa, nda⟩
  · by_cases rb : R b
    · by_cases x1b : X₁ b
      · rcases exX1 b a x1b (G.symm ab) nx1 with e | e
        · exact (sub a ra).2.2 e
        · exact nRq (e ▸ ra)
      · by_cases x2b : X₂ b
        · rcases exX2 b a x2b (G.symm ab) nx2 with e | e
          · exact (sub a ra).2.1 e
          · exact nRq (e ▸ ra)
        · exact nb (ha.tail ab (.inl ⟨rb, x1b, x2b, bs⟩))
    · rcases ex a b ra ab rb with eb | eb | eb
      · exact bh1 eb
      · exact bh2 eb
      · exact bq eb
  · have br : b ≠ r := fun e => nda ⟨a, .refl oa, e ▸ ab⟩
    by_cases rb : R b
    · by_cases x1b : X₁ b
      · rcases exX1 b a x1b (G.symm ab) (fun h => oa.1.2.1 (hX1R a h)) with e | e
        · exact oa.1.2.2.2.1 e
        · exact oa.1.2.2.2.2 e
      · by_cases x2b : X₂ b
        · rcases exX2 b a x2b (G.symm ab) (fun h => oa.1.2.1 (hX2R a h)) with e | e
          · exact oa.1.2.2.1 e
          · exact oa.1.2.2.2.2 e
        · exact nb (ha.tail ab (.inl ⟨rb, x1b, x2b, bs⟩))
    · have ob : O_ns b := ⟨⟨⟨br, bd1, bd2⟩, rb, bh1, bh2, bq⟩, bs⟩
      exact nb (ha.tail ab (.inr ⟨ob, fun hr => nda (hr.step oa ab)⟩))

/-- **Main Theorem (`HopFiveCtx.delivers_two`):** Every `HopFiveCtx` board delivers `2` pebbles to `r`! -/
theorem delivers_two (ctx : HopFiveCtx G r E) : Delivers G E r 2 := by
  classical
  let D2 : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂
  let Sink : V → Prop := fun v => v = r ∨ D2 v ∨ (G.adj v r ∧ 1 ≤ ctx.D₀ v)
  let Pass : V → Prop := fun v => ctx.Od₀ v ∧ ¬ Sink v
  have hsup0 : ∀ v, Sink v → ctx.sup₀ v = 0 := by
    rintro v (rfl | (rfl | rfl) | ⟨vr, _⟩)
    · simp [sup₀, ctx.a₁_ne.1.symm, ctx.b₁_ne.1.symm, ctx.a₂_ne.1.symm, ctx.b₂_ne.1.symm]
    · simp [sup₀, ctx.a₁_ne.2.1.symm, ctx.b₁_ne.2.1.symm, ctx.a₂_ne.2.1.symm, ctx.b₂_ne.2.1.symm]
    · simp [sup₀, ctx.a₁_ne.2.2.1.symm, ctx.b₁_ne.2.2.1.symm, ctx.a₂_ne.2.2.1.symm, ctx.b₂_ne.2.2.1.symm]
    · have n1 : v ≠ ctx.a₁ := fun e => ctx.a₁_nr (e ▸ vr)
      have n2 : v ≠ ctx.b₁ := fun e => ctx.b₁_nr (e ▸ vr)
      have n3 : v ≠ ctx.a₂ := fun e => ctx.a₂_nr (e ▸ vr)
      have n4 : v ≠ ctx.b₂ := fun e => ctx.b₂_nr (e ▸ vr)
      simp [sup₀, n1, n2, n3, n4]
  have hD2_2 : sites G D2 = 2 := by
    have eq1 : total G.verts (fun v => if D2 v then 1 else 0) =
        total G.verts (fun v => (if v = ctx.d₁ then 1 else 0) + (if v = ctx.d₂ then 1 else 0)) :=
      total_congr fun v _ => by
        by_cases e1 : v = ctx.d₁
        · subst v; simp [D2, ctx.d₁₂]
        · by_cases e2 : v = ctx.d₂
          · subst v; simp [D2, ctx.d₁₂.symm]
          · simp [D2, e1, e2]
    rw [sites_eq_total_hf, eq1, total_add, total_ite_eq G.nodup (G.complete ctx.d₁), total_ite_eq G.nodup (G.complete ctx.d₂)]
  rcases menger_doors (B := ctx.D₀) (sup := ctx.sup₀) (Pass := Pass) (D := D2)
      (fun v hv => hv.elim (fun e => e ▸ ctx.d₁r) (fun e => e ▸ ctx.d₂r))
      (fun v hv => hv.elim (fun e => e ▸ ctx.D₀_d₁) (fun e => e ▸ ctx.D₀_d₂))
      Sink (fun _ => Iff.rfl) hsup0
      (fun v hv => by
        by_cases pv : Pass v
        · rw [if_pos pv]; exact ctx.le_D₀_of_od pv.1
        · rw [if_neg pv]; have := ctx.pairs_le_D₀ v; rw [ctx.two_sup₀]; omega) with win | ⟨R, nR, small⟩
  · exact ctx.delivers_of_D₀ win
  · rw [hD2_2] at small
    have nRr : ¬ R r := fun h => nR r h (.inl rfl)
    have nRd1 : ¬ R ctx.d₁ := fun h => nR ctx.d₁ h (.inr (.inl (.inl rfl)))
    have nRd2 : ¬ R ctx.d₂ := fun h => nR ctx.d₂ h (.inr (.inl (.inr rfl)))
    have hsup_eq := ctx.sup₀_out_eq R
    let Cost : V → Nat := fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then
      (if Sink w then (if w = r ∨ D2 w then 2 else 1) else if Pass w then 1 else 0) else 0
    have hsmall : total G.verts (fun v => if ¬ R v then ctx.sup₀ v else 0) + total G.verts Cost ≤ 3 :=
      add_lt_of_eq_hf
        (total_congr fun v _ => by by_cases c : ¬ R v <;> simp [c])
        (total_congr fun w _ => by
          dsimp only [Cost]
          by_cases c1 : ¬ R w ∧ ∃ u, R u ∧ G.adj u w
          · rw [if_pos c1, if_pos c1]
            by_cases c2 : Sink w
            · rw [if_pos c2, if_pos c2]
              by_cases c3 : w = r ∨ D2 w <;> simp [c3]
            · rw [if_neg c2, if_neg c2]
              by_cases c3 : Pass w <;> simp [c3]
          · rw [if_neg c1, if_neg c1]) small
    have hCost_d : ∀ w, ¬ R w → (∃ u, R u ∧ G.adj u w) →
        (w = r ∨ w = ctx.d₁ ∨ w = ctx.d₂ → 2 ≤ Cost w) ∧ (ctx.Od₀ w → 1 ≤ Cost w) := fun w nw hex => by
      refine ⟨fun hd => ?_, fun ho => ?_⟩
      · dsimp only [Cost]
        have sw : Sink w := by rcases hd with rfl | rfl | rfl; exact .inl rfl; exact .inr (.inl (.inl rfl)); exact .inr (.inl (.inr rfl))
        have hw2 : w = r ∨ D2 w := by rcases hd with rfl | rfl | rfl; exact .inl rfl; exact .inr (.inl rfl); exact .inr (.inr rfl)
        rw [if_pos ⟨nw, hex⟩, if_pos sw, if_pos hw2]; omega
      · dsimp only [Cost]; rw [if_pos ⟨nw, hex⟩]
        by_cases sw : Sink w
        · rw [if_pos sw]; split <;> omega
        · rw [if_neg sw, if_pos ⟨ho, sw⟩]; omega
    let Other : V → Prop := fun w => ¬ R w ∧ (∃ u, R u ∧ G.adj u w) ∧ ctx.Od₀ w ∧ w ≠ ctx.h₁ ∧ w ≠ ctx.h₂
    have hCost_split : (if ∃ u, R u ∧ G.adj u r then 2 else 0) +
        (if ∃ u, R u ∧ G.adj u ctx.d₁ then 2 else 0) +
        (if ∃ u, R u ∧ G.adj u ctx.d₂ then 2 else 0) +
        (if ¬ R ctx.h₁ ∧ ∃ u, R u ∧ G.adj u ctx.h₁ then 1 else 0) +
        (if ¬ R ctx.h₂ ∧ ∃ u, R u ∧ G.adj u ctx.h₂ then 1 else 0) + sites G Other ≤ total G.verts Cost := by
      have := total_le_total (xs := G.verts)
        (f := fun w =>
          (if w = r then (if ∃ u, R u ∧ G.adj u r then 2 else 0) else 0) +
          (if w = ctx.d₁ then (if ∃ u, R u ∧ G.adj u ctx.d₁ then 2 else 0) else 0) +
          (if w = ctx.d₂ then (if ∃ u, R u ∧ G.adj u ctx.d₂ then 2 else 0) else 0) +
          (if w = ctx.h₁ then (if ¬ R ctx.h₁ ∧ ∃ u, R u ∧ G.adj u ctx.h₁ then 1 else 0) else 0) +
          (if w = ctx.h₂ then (if ¬ R ctx.h₂ ∧ ∃ u, R u ∧ G.adj u ctx.h₂ then 1 else 0) else 0) +
          (if Other w then 1 else 0))
        (g := Cost) fun w _ => by
          by_cases e0 : w = r
          · subst w
            have no : ¬ Other r := fun h => h.2.2.1.1 rfl
            rw [if_pos rfl, if_neg ctx.d₁_ne_r.symm, if_neg ctx.d₂_ne_r.symm, if_neg ctx.h₁r.symm, if_neg ctx.h₂r.symm, if_neg no]
            by_cases hex : ∃ u, R u ∧ G.adj u r
            · rw [if_pos hex]; have := (hCost_d r nRr hex).1 (.inl rfl); omega
            · rw [if_neg hex]; omega
          · by_cases e1 : w = ctx.d₁
            · subst w
              have no : ¬ Other ctx.d₁ := fun h => h.2.2.1.2.1 rfl
              rw [if_neg e0, if_pos rfl, if_neg ctx.d₁₂, if_neg ctx.h₁_ne_d₁.symm, if_neg ctx.h₂d₁.symm, if_neg no]
              by_cases hex : ∃ u, R u ∧ G.adj u ctx.d₁
              · rw [if_pos hex]; have := (hCost_d ctx.d₁ nRd1 hex).1 (.inr (.inl rfl)); omega
              · rw [if_neg hex]; omega
            · by_cases e2 : w = ctx.d₂
              · subst w
                have no : ¬ Other ctx.d₂ := fun h => h.2.2.1.2.2 rfl
                rw [if_neg e0, if_neg e1, if_pos rfl, if_neg ctx.h₁d₂.symm, if_neg ctx.h₂_ne_d₂.symm, if_neg no]
                by_cases hex : ∃ u, R u ∧ G.adj u ctx.d₂
                · rw [if_pos hex]; have := (hCost_d ctx.d₂ nRd2 hex).1 (.inr (.inr rfl)); omega
                · rw [if_neg hex]; omega
              · by_cases e3 : w = ctx.h₁
                · subst w
                  have no : ¬ Other ctx.h₁ := fun h => h.2.2.2.1 rfl
                  rw [if_neg e0, if_neg e1, if_neg e2, if_pos rfl, if_neg ctx.h₁₂, if_neg no]
                  by_cases hex : ¬ R ctx.h₁ ∧ ∃ u, R u ∧ G.adj u ctx.h₁
                  · rw [if_pos hex]; have := (hCost_d ctx.h₁ hex.1 hex.2).2 ctx.h₁_od₀; omega
                  · rw [if_neg hex]; omega
                · by_cases e4 : w = ctx.h₂
                  · subst w
                    have no : ¬ Other ctx.h₂ := fun h => h.2.2.2.2 rfl
                    rw [if_neg e0, if_neg e1, if_neg e2, if_neg e3, if_pos rfl, if_neg no]
                    by_cases hex : ¬ R ctx.h₂ ∧ ∃ u, R u ∧ G.adj u ctx.h₂
                    · rw [if_pos hex]; have := (hCost_d ctx.h₂ hex.1 hex.2).2 ctx.h₂_od₀; omega
                    · rw [if_neg hex]; omega
                  · simp only [if_neg e0, if_neg e1, if_neg e2, if_neg e3, if_neg e4, Nat.add_zero, Nat.zero_add]
                    by_cases ho : Other w
                    · rw [if_pos ho]; have := (hCost_d w ho.1 ho.2.1).2 ho.2.2.1; omega
                    · rw [if_neg ho]; omega
      rw [total_add, total_add, total_add, total_add, total_add, ← sites_eq_total_hf,
        total_ite_eq G.nodup (G.complete r), total_ite_eq G.nodup (G.complete ctx.d₁),
        total_ite_eq G.nodup (G.complete ctx.d₂), total_ite_eq G.nodup (G.complete ctx.h₁),
        total_ite_eq G.nodup (G.complete ctx.h₂)] at this
      exact this
    have hgrp1 : (R ctx.a₁ ∨ R ctx.b₁) →
        (if ∃ u, R u ∧ G.adj u ctx.d₁ then 2 else 0) + (if ¬ R ctx.h₁ ∧ ∃ u, R u ∧ G.adj u ctx.h₁ then 1 else 0) ≥ 1 := by
      intro h
      by_cases rh1 : R ctx.h₁
      · rw [if_pos ⟨ctx.h₁, rh1, ctx.hd₁⟩]; omega
      · rw [if_pos (⟨rh1, h.elim (fun ha => ⟨ctx.a₁, ha, ctx.a₁h₁⟩) (fun hb => ⟨ctx.b₁, hb, ctx.b₁h₁⟩)⟩ :
          ¬ R ctx.h₁ ∧ ∃ u, R u ∧ G.adj u ctx.h₁)]; omega
    have hgrp2 : (R ctx.a₂ ∨ R ctx.b₂) →
        (if ∃ u, R u ∧ G.adj u ctx.d₂ then 2 else 0) + (if ¬ R ctx.h₂ ∧ ∃ u, R u ∧ G.adj u ctx.h₂ then 1 else 0) ≥ 1 := by
      intro h
      by_cases rh2 : R ctx.h₂
      · rw [if_pos ⟨ctx.h₂, rh2, ctx.hd₂⟩]; omega
      · rw [if_pos (⟨rh2, h.elim (fun ha => ⟨ctx.a₂, ha, ctx.a₂h₂⟩) (fun hb => ⟨ctx.b₂, hb, ctx.b₂h₂⟩)⟩ :
          ¬ R ctx.h₂ ∧ ∃ u, R u ∧ G.adj u ctx.h₂)]; omega
    have h1_in : R ctx.a₁ ∨ R ctx.b₁ := Classical.byContradiction fun no1 => by
      have na1 : ¬ R ctx.a₁ := fun h => no1 (.inl h)
      have nb1 : ¬ R ctx.b₁ := fun h => no1 (.inr h)
      rw [if_pos na1, if_pos nb1] at hsup_eq
      have h2 : R ctx.a₂ ∨ R ctx.b₂ := Classical.byContradiction fun no2 => by
        have na2 : ¬ R ctx.a₂ := fun h => no2 (.inl h)
        have nb2 : ¬ R ctx.b₂ := fun h => no2 (.inr h)
        rw [if_pos na2, if_pos nb2] at hsup_eq; omega
      have c2 := hgrp2 h2
      have nrN : ¬ ∃ u, R u ∧ G.adj u r := fun h => by rw [if_pos h] at hCost_split; omega
      have nd1N : ¬ ∃ u, R u ∧ G.adj u ctx.d₁ := fun h => by rw [if_pos h] at hCost_split; omega
      have nd2N : ¬ ∃ u, R u ∧ G.adj u ctx.d₂ := fun h => by rw [if_pos h] at hCost_split; omega
      have nRh2 : ¬ R ctx.h₂ := fun h => nd2N ⟨ctx.h₂, h, ctx.hd₂⟩
      have hh2N : ¬ R ctx.h₂ ∧ ∃ u, R u ∧ G.adj u ctx.h₂ :=
        ⟨nRh2, h2.elim (fun ha => ⟨ctx.a₂, ha, ctx.a₂h₂⟩) (fun hb => ⟨ctx.b₂, hb, ctx.b₂h₂⟩)⟩
      rw [if_pos hh2N] at hCost_split
      have nh1N : ¬ (¬ R ctx.h₁ ∧ ∃ u, R u ∧ G.adj u ctx.h₁) := fun h => by rw [if_pos h] at hCost_split; omega
      have nRh1 : ¬ R ctx.h₁ := fun h => nd1N ⟨ctx.h₁, h, ctx.hd₁⟩
      have hO0 : sites G Other = 0 := by omega
      obtain ⟨x₀, hx₀⟩ : ∃ x₀, R x₀ := h2.elim (fun h => ⟨ctx.a₂, h⟩) (fun h => ⟨ctx.b₂, h⟩)
      refine ctx.no_one_exit (W := R) (x₀ := x₀) (u := ctx.h₂) hx₀ nRr ctx.h₂r fun a b ha ab nb => ?_
      by_cases e : b = ctx.h₂; · exact e
      exfalso
      have br : b ≠ r := fun er => nrN ⟨a, ha, er ▸ ab⟩
      have bd1 : b ≠ ctx.d₁ := fun er => nd1N ⟨a, ha, er ▸ ab⟩
      have bd2 : b ≠ ctx.d₂ := fun er => nd2N ⟨a, ha, er ▸ ab⟩
      have bh1 : b ≠ ctx.h₁ := fun er => nh1N ⟨nRh1, a, ha, er ▸ ab⟩
      have := sites_drop (G := G) (p := Other) (a := b) ⟨nb, ⟨a, ha, ab⟩, ⟨br, bd1, bd2⟩, bh1, e⟩; omega
    have h2_in : R ctx.a₂ ∨ R ctx.b₂ := Classical.byContradiction fun no2 => by
      have na2 : ¬ R ctx.a₂ := fun h => no2 (.inl h)
      have nb2 : ¬ R ctx.b₂ := fun h => no2 (.inr h)
      rw [if_pos na2, if_pos nb2] at hsup_eq
      have c1 := hgrp1 h1_in
      have nrN : ¬ ∃ u, R u ∧ G.adj u r := fun h => by rw [if_pos h] at hCost_split; omega
      have nd1N : ¬ ∃ u, R u ∧ G.adj u ctx.d₁ := fun h => by rw [if_pos h] at hCost_split; omega
      have nd2N : ¬ ∃ u, R u ∧ G.adj u ctx.d₂ := fun h => by rw [if_pos h] at hCost_split; omega
      have nRh1 : ¬ R ctx.h₁ := fun h => nd1N ⟨ctx.h₁, h, ctx.hd₁⟩
      have hh1N : ¬ R ctx.h₁ ∧ ∃ u, R u ∧ G.adj u ctx.h₁ :=
        ⟨nRh1, h1_in.elim (fun ha => ⟨ctx.a₁, ha, ctx.a₁h₁⟩) (fun hb => ⟨ctx.b₁, hb, ctx.b₁h₁⟩)⟩
      rw [if_pos hh1N] at hCost_split
      have nh2N : ¬ (¬ R ctx.h₂ ∧ ∃ u, R u ∧ G.adj u ctx.h₂) := fun h => by rw [if_pos h] at hCost_split; omega
      have nRh2 : ¬ R ctx.h₂ := fun h => nd2N ⟨ctx.h₂, h, ctx.hd₂⟩
      have hO0 : sites G Other = 0 := by omega
      obtain ⟨x₀, hx₀⟩ : ∃ x₀, R x₀ := h1_in.elim (fun h => ⟨ctx.a₁, h⟩) (fun h => ⟨ctx.b₁, h⟩)
      refine ctx.no_one_exit (W := R) (x₀ := x₀) (u := ctx.h₁) hx₀ nRr ctx.h₁r fun a b ha ab nb => ?_
      by_cases e : b = ctx.h₁; · exact e
      exfalso
      have br : b ≠ r := fun er => nrN ⟨a, ha, er ▸ ab⟩
      have bd1 : b ≠ ctx.d₁ := fun er => nd1N ⟨a, ha, er ▸ ab⟩
      have bd2 : b ≠ ctx.d₂ := fun er => nd2N ⟨a, ha, er ▸ ab⟩
      have bh2 : b ≠ ctx.h₂ := fun er => nh2N ⟨nRh2, a, ha, er ▸ ab⟩
      have := sites_drop (G := G) (p := Other) (a := b) ⟨nb, ⟨a, ha, ab⟩, ⟨br, bd1, bd2⟩, e, bh2⟩; omega
    have c1 := hgrp1 h1_in
    have c2 := hgrp2 h2_in
    have nrN : ¬ ∃ u, R u ∧ G.adj u r := fun h => by rw [if_pos h] at hCost_split; omega
    rw [if_neg nrN] at hCost_split
    by_cases hd1N : ∃ u, R u ∧ G.adj u ctx.d₁
    · rw [if_pos hd1N] at hCost_split
      have ha1 : R ctx.a₁ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
      have hb1 : R ctx.b₁ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
      have ha2 : R ctx.a₂ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
      have hb2 : R ctx.b₂ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
      have nd2N : ¬ ∃ u, R u ∧ G.adj u ctx.d₂ := fun h => by rw [if_pos h] at hCost_split; omega
      have nRh2 : ¬ R ctx.h₂ := fun h => nd2N ⟨ctx.h₂, h, ctx.hd₂⟩
      have hh2N : ¬ R ctx.h₂ ∧ ∃ u, R u ∧ G.adj u ctx.h₂ := ⟨nRh2, ctx.a₂, ha2, ctx.a₂h₂⟩
      rw [if_pos hh2N] at hCost_split
      have hh1 : R ctx.h₁ := Classical.byContradiction fun nh1 => by
        rw [if_pos (⟨nh1, ctx.a₁, ha1, ctx.a₁h₁⟩ : ¬ R ctx.h₁ ∧ ∃ u, R u ∧ G.adj u ctx.h₁)] at hCost_split; omega
      have hO0 : sites G Other = 0 := by omega
      refine ctx.case_d₁_h₂ (R := R) (fun v hv => ⟨⟨fun e => nRr (e ▸ hv), fun e => nRd1 (e ▸ hv), fun e => nRd2 (e ▸ hv)⟩,
          fun e => nRh2 (e ▸ hv)⟩) (fun a b ha ab nb => ?_) ha1 hb1 ha2 hb2 hh1
      by_cases e1 : b = ctx.d₁; · exact .inl e1
      by_cases e2 : b = ctx.h₂; · exact .inr e2
      exfalso
      have br : b ≠ r := fun er => nrN ⟨a, ha, er ▸ ab⟩
      have bd2 : b ≠ ctx.d₂ := fun er => nd2N ⟨a, ha, er ▸ ab⟩
      have bh1 : b ≠ ctx.h₁ := fun er => nb (er ▸ hh1)
      have := sites_drop (G := G) (p := Other) (a := b) ⟨nb, ⟨a, ha, ab⟩, ⟨br, e1, bd2⟩, bh1, e2⟩; omega
    · by_cases hd2N : ∃ u, R u ∧ G.adj u ctx.d₂
      · rw [if_pos hd2N] at hCost_split
        have ha1 : R ctx.a₁ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
        have hb1 : R ctx.b₁ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
        have ha2 : R ctx.a₂ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
        have hb2 : R ctx.b₂ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
        have nRh1 : ¬ R ctx.h₁ := fun h => hd1N ⟨ctx.h₁, h, ctx.hd₁⟩
        have hh1N : ¬ R ctx.h₁ ∧ ∃ u, R u ∧ G.adj u ctx.h₁ := ⟨nRh1, ctx.a₁, ha1, ctx.a₁h₁⟩
        rw [if_pos hh1N] at hCost_split
        have hh2 : R ctx.h₂ := Classical.byContradiction fun nh2 => by
          rw [if_pos (⟨nh2, ctx.a₂, ha2, ctx.a₂h₂⟩ : ¬ R ctx.h₂ ∧ ∃ u, R u ∧ G.adj u ctx.h₂)] at hCost_split; omega
        have hO0 : sites G Other = 0 := by omega
        refine ctx.swap.case_d₁_h₂ (R := R) (fun v hv => ⟨⟨fun e => nRr (e ▸ hv), fun e => by dsimp [swap] at e; exact nRd2 (e ▸ hv),
            fun e => by dsimp [swap] at e; exact nRd1 (e ▸ hv)⟩, fun e => by dsimp [swap] at e; exact nRh1 (e ▸ hv)⟩)
          (fun a b ha ab nb => ?_) ha2 hb2 ha1 hb1 hh2
        by_cases e1 : b = ctx.d₂; · exact .inl e1
        by_cases e2 : b = ctx.h₁; · exact .inr e2
        exfalso
        have br : b ≠ r := fun er => nrN ⟨a, ha, er ▸ ab⟩
        have bd1 : b ≠ ctx.d₁ := fun er => hd1N ⟨a, ha, er ▸ ab⟩
        have bh2 : b ≠ ctx.h₂ := fun er => nb (er ▸ hh2)
        have := sites_drop (G := G) (p := Other) (a := b) ⟨nb, ⟨a, ha, ab⟩, ⟨br, bd1, e1⟩, e2, bh2⟩; omega
      · rw [if_neg hd1N, if_neg hd2N] at hCost_split
        have nRh1 : ¬ R ctx.h₁ := fun h => hd1N ⟨ctx.h₁, h, ctx.hd₁⟩
        have nRh2 : ¬ R ctx.h₂ := fun h => hd2N ⟨ctx.h₂, h, ctx.hd₂⟩
        have hh1N : ¬ R ctx.h₁ ∧ ∃ u, R u ∧ G.adj u ctx.h₁ :=
          ⟨nRh1, h1_in.elim (fun ha => ⟨ctx.a₁, ha, ctx.a₁h₁⟩) (fun hb => ⟨ctx.b₁, hb, ctx.b₁h₁⟩)⟩
        have hh2N : ¬ R ctx.h₂ ∧ ∃ u, R u ∧ G.adj u ctx.h₂ :=
          ⟨nRh2, h2_in.elim (fun ha => ⟨ctx.a₂, ha, ctx.a₂h₂⟩) (fun hb => ⟨ctx.b₂, hb, ctx.b₂h₂⟩)⟩
        rw [if_pos hh1N, if_pos hh2N] at hCost_split
        have hsub : ∀ v, R v → ctx.Od₀ v ∧ v ≠ ctx.h₁ ∧ v ≠ ctx.h₂ := fun v hv =>
          ⟨⟨fun e => nRr (e ▸ hv), fun e => nRd1 (e ▸ hv), fun e => nRd2 (e ▸ hv)⟩,
            fun e => nRh1 (e ▸ hv), fun e => nRh2 (e ▸ hv)⟩
        by_cases hO : ∃ q, Other q
        · obtain ⟨q, hq⟩ := hO
          have hO_pos := sites_drop (G := G) (p := Other) hq
          have ha1 : R ctx.a₁ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
          have hb1 : R ctx.b₁ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
          have ha2 : R ctx.a₂ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
          have hb2 : R ctx.b₂ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
          refine ctx.case_h₁_h₂_q hsub hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2 hq.1 (fun a b ha ab nb => ?_) ha1 hb1 ha2 hb2
          by_cases e1 : b = ctx.h₁; · exact .inl e1
          by_cases e2 : b = ctx.h₂; · exact .inr (.inl e2)
          right; right
          exact Classical.byContradiction fun bq => by
            have br : b ≠ r := fun er => nrN ⟨a, ha, er ▸ ab⟩
            have bd1 : b ≠ ctx.d₁ := fun er => hd1N ⟨a, ha, er ▸ ab⟩
            have bd2 : b ≠ ctx.d₂ := fun er => hd2N ⟨a, ha, er ▸ ab⟩
            have d2 := sites_drop (G := G) (p := fun t => Other t ∧ t ≠ q) (a := b)
              ⟨⟨nb, ⟨a, ha, ab⟩, ⟨br, bd1, bd2⟩, e1, e2⟩, bq⟩; omega
        · have hex2 : ∀ a b, R a → G.adj a b → ¬ R b → b = ctx.h₁ ∨ b = ctx.h₂ := fun a b ha ab nb => by
            by_cases e1 : b = ctx.h₁; · exact .inl e1
            by_cases e2 : b = ctx.h₂; · exact .inr e2
            exfalso
            have br : b ≠ r := fun er => nrN ⟨a, ha, er ▸ ab⟩
            have bd1 : b ≠ ctx.d₁ := fun er => hd1N ⟨a, ha, er ▸ ab⟩
            have bd2 : b ≠ ctx.d₂ := fun er => hd2N ⟨a, ha, er ▸ ab⟩
            exact hO ⟨b, nb, ⟨a, ha, ab⟩, ⟨br, bd1, bd2⟩, e1, e2⟩
          by_cases ha1 : R ctx.a₁
          · by_cases hb1 : R ctx.b₁
            · by_cases ha2 : R ctx.a₂
              · by_cases hb2 : R ctx.b₂
                · exact ctx.case_two_hubs_4pairs hsub hex2 ha1 hb1 ha2 hb2
                · exact ctx.swap.case_two_hubs_3pairs (p₁ := ctx.b₂) (q₁ := ctx.a₂) (fun _ => by dsimp [swap]; omega)
                    ctx.b₂h₂ ctx.a₂h₂ ⟨ctx.b₂_ne.1, ctx.b₂_ne.2.2.1, ctx.b₂_ne.2.1⟩
                    (fun v hv => ⟨⟨(hsub v hv).1.1, (hsub v hv).1.2.2, (hsub v hv).1.2.1⟩, (hsub v hv).2.2, (hsub v hv).2.1⟩)
                    (fun a b ha ab nb => (hex2 a b ha ab nb).symm) hb2 ha2 ha1 hb1
              · have hb2 : R ctx.b₂ := Classical.byContradiction fun h => by rw [if_pos ha2, if_pos h] at hsup_eq; omega
                exact ctx.swap.case_two_hubs_3pairs (p₁ := ctx.a₂) (q₁ := ctx.b₂) (fun _ => rfl)
                  ctx.a₂h₂ ctx.b₂h₂ ⟨ctx.a₂_ne.1, ctx.a₂_ne.2.2.1, ctx.a₂_ne.2.1⟩
                  (fun v hv => ⟨⟨(hsub v hv).1.1, (hsub v hv).1.2.2, (hsub v hv).1.2.1⟩, (hsub v hv).2.2, (hsub v hv).2.1⟩)
                  (fun a b ha ab nb => (hex2 a b ha ab nb).symm) ha2 hb2 ha1 hb1
            · have ha2 : R ctx.a₂ := Classical.byContradiction fun h => by rw [if_pos hb1, if_pos h] at hsup_eq; omega
              have hb2 : R ctx.b₂ := Classical.byContradiction fun h => by rw [if_pos hb1, if_pos h] at hsup_eq; omega
              exact ctx.case_two_hubs_3pairs (p₁ := ctx.b₁) (q₁ := ctx.a₁) (fun _ => by omega)
                ctx.b₁h₁ ctx.a₁h₁ ⟨ctx.b₁_ne.1, ctx.b₁_ne.2.1, ctx.b₁_ne.2.2.1⟩ hsub hex2 hb1 ha1 ha2 hb2
          · have hb1 : R ctx.b₁ := Classical.byContradiction fun h => by rw [if_pos ha1, if_pos h] at hsup_eq; omega
            have ha2 : R ctx.a₂ := Classical.byContradiction fun h => by rw [if_pos ha1, if_pos h] at hsup_eq; omega
            have hb2 : R ctx.b₂ := Classical.byContradiction fun h => by rw [if_pos ha1, if_pos h] at hsup_eq; omega
            exact ctx.case_two_hubs_3pairs (p₁ := ctx.a₁) (q₁ := ctx.b₁) (fun _ => rfl)
              ctx.a₁h₁ ctx.b₁h₁ ⟨ctx.a₁_ne.1, ctx.a₁_ne.2.1, ctx.a₁_ne.2.2.1⟩ hsub hex2 ha1 hb1 ha2 hb2

end HopFiveCtx

/-! ## Unified Dispatcher for Case 5-B (`leafSix_fiveB`) -/

private theorem two_sites {p : V → Prop} (h : sites G p = 2) :
    ∃ a b, p a ∧ p b ∧ a ≠ b ∧ ∀ v, p v → v = a ∨ v = b := by
  classical
  obtain ⟨a, ha⟩ := site_of (G := G) (p := p) (by omega)
  have h1 := sites_drop (G := G) ha
  obtain ⟨b, hb⟩ := site_of (G := G) (p := fun v => p v ∧ v ≠ a) (by omega)
  have h2 := sites_drop (G := G) (p := fun v => p v ∧ v ≠ a) hb
  refine ⟨a, b, ha, hb.1, hb.2.symm, fun v hv => Classical.byContradiction fun no => ?_⟩
  have h3 := sites_drop (G := G) (p := fun v => (p v ∧ v ≠ a) ∧ v ≠ b) (a := v)
    ⟨⟨hv, fun e => no (.inl e)⟩, fun e => no (.inr e)⟩
  omega

/-- **Complete closure of Case 5-B:** EVERY 5-pair non-`FillFree` board `E` one fill-step above a
    4-pair `FillFree` board `D₀` delivers `2` pebbles to `r`! -/
theorem leafSix_fiveB {C E D₀ : Board V} (up : UpN G r) (conn : IsKConnected G 2) (d : Within G r)
    (FE : Filled G r C E) (F₀ : Filled G r C D₀) (ff₀ : FillFree G D₀)
    (h4 : pairSum G D₀ = 4) (h3 : evenCount G D₀ = 3)
    (hstep : (∃ s, E s % 2 = 0 ∧ 2 ≤ E s ∧ D₀ = fun v => if v = s then E v - 1 else E v) ∨
      ((∀ v, E v = 0 ∨ E v % 2 = 1) ∧ ∃ p s, 2 ≤ E p ∧ G.adj p s ∧ E s = 0 ∧ D₀ = hop E p s)) :
    Delivers G E r 2 := by
  classical
  obtain ⟨q, H⟩ := F₀.shape ff₀ d
  have hev := even_empty (G := G) F₀.root ff₀.1
  obtain ⟨d₁, d₂, pd₁, pd₂, d₁₂, only_d⟩ := two_sites (G := G) (p := fun v => v ≠ r ∧ D₀ v = 0) (by omega)
  have ld1 : mass G (load D₀ q d₁) = 2 := (F₀.doors H).2 d₁ pd₁ (by omega)
  have ld2 : mass G (load D₀ q d₂) = 2 := (F₀.doors H).2 d₂ pd₂ (by omega)
  obtain ⟨a₁, b₁, le1⟩ := two_units ld1
  obtain ⟨a₂, b₂, le2⟩ := two_units ld2
  have ha₁_ld : 1 ≤ load D₀ q d₁ a₁ := by have := le1 a₁; simp only [single, if_true] at this; omega
  have hb₁_ld : 1 ≤ load D₀ q d₁ b₁ := by have := le1 b₁; simp only [single, if_true] at this; omega
  have ha₂_ld : 1 ≤ load D₀ q d₂ a₂ := by have := le2 a₂; simp only [single, if_true] at this; omega
  have hb₂_ld : 1 ≤ load D₀ q d₂ b₂ := by have := le2 b₂; simp only [single, if_true] at this; omega
  obtain ⟨qa₁, ca₁⟩ := load_at ha₁_ld
  obtain ⟨qb₁, cb₁⟩ := load_at hb₁_ld
  obtain ⟨qa₂, ca₂⟩ := load_at ha₂_ld
  obtain ⟨qb₂, cb₂⟩ := load_at hb₂_ld
  obtain ⟨h₁, hh₁⟩ : ∃ h₁, h₁ = (q a₁).1 := ⟨_, rfl⟩
  obtain ⟨h₂, hh₂⟩ : ∃ h₂, h₂ = (q a₂).1 := ⟨_, rfl⟩
  obtain ⟨a₁h₁', D₀h₁', hd₁', d₁r', _⟩ := H.pick a₁ ca₁
  have a₁h₁ : G.adj a₁ h₁ := hh₁.symm ▸ a₁h₁'
  have D₀h₁ : D₀ h₁ = 1 := hh₁.symm ▸ D₀h₁'
  have b₁h₁ : G.adj b₁ h₁ := (hh₁.trans (F₀.same H cb₁ ca₁ (qb₁.trans qa₁.symm)).symm).symm ▸ (H.pick b₁ cb₁).1
  obtain ⟨a₂h₂', D₀h₂', hd₂', d₂r', _⟩ := H.pick a₂ ca₂
  have a₂h₂ : G.adj a₂ h₂ := hh₂.symm ▸ a₂h₂'
  have D₀h₂ : D₀ h₂ = 1 := hh₂.symm ▸ D₀h₂'
  have b₂h₂ : G.adj b₂ h₂ := (hh₂.trans (F₀.same H cb₂ ca₂ (qb₂.trans qa₂.symm)).symm).symm ▸ (H.pick b₂ cb₂).1
  have hd₁ : G.adj h₁ d₁ := hh₁.symm ▸ (qa₁ ▸ hd₁')
  have d₁r : G.adj d₁ r := qa₁ ▸ d₁r'
  have hd₂ : G.adj h₂ d₂ := hh₂.symm ▸ (qa₂ ▸ hd₂')
  have d₂r : G.adj d₂ r := qa₂ ▸ d₂r'
  have h₁r : h₁ ≠ r := fun e => by rw [e, F₀.root] at D₀h₁; omega
  have h₂r : h₂ ≠ r := fun e => by rw [e, F₀.root] at D₀h₂; omega
  have h₁d₂ : h₁ ≠ d₂ := fun e => by rw [e, pd₂.2] at D₀h₁; omega
  have h₂d₁ : h₂ ≠ d₁ := fun e => by rw [e, pd₁.2] at D₀h₂; omega
  have h₁₂ : h₁ ≠ h₂ := fun eq_h => by
    -- If `h₁ = h₂`, then `a₁, b₁, a₂ ~ h₁` and `D₀ h₁ = 1` gives `h₁(4) → d₁(2) → r(1)` with `dear ≤ 8 < 9`!
    have a₂h₁ : G.adj a₂ h₁ := eq_h ▸ a₂h₂
    have ha12 : a₁ ≠ a₂ := fun e => d₁₂ (qa₁.symm.trans (by rw [e]; exact qa₂))
    have hb1a2 : b₁ ≠ a₂ := fun e => d₁₂ (qb₁.symm.trans (by rw [e]; exact qa₂))
    have win : Solves G (single a₁ 2 ⊞ single b₁ 2 ⊞ single a₂ 2 ⊞ single h₁ 1) r := by
      have c4 : Can G (single a₁ 2 ⊞ single b₁ 2 ⊞ single a₂ 2 ⊞ single h₁ 1) (single h₁ 4) :=
        ((((Can.move a₁h₁).add (Can.move b₁h₁)).add ((Can.move a₂h₁).add (Can.refl (G := G) (single h₁ 1)))).more fun v => by
          simp only [addBoard]; omega).less fun v => by by_cases e : v = h₁ <;> simp [addBoard, single, e]
      exact Can.deliver.1 (c4.trans (Can.deliver.2 (hub_four_delivers hd₁ d₁r))) |> fun h => by
        obtain ⟨B, reach, hr⟩ := h; exact ⟨B, reach, by omega⟩
    have h4le : ∀ v, single a₁ 2 v + single b₁ 2 v + single a₂ 2 v ≤ 2 * (D₀ v / 2) := fun v => by
      have l1 := le1 v; have l2 := le2 v
      rw [Tri.single_two, Tri.single_two, Tri.single_two]
      by_cases c1 : (q v).2 = d₁
      · have nc2 : (q v).2 ≠ d₂ := fun e => d₁₂ (c1.symm.trans e)
        simp only [load, if_pos c1, if_neg nc2] at l1 l2; omega
      · by_cases c2 : (q v).2 = d₂
        · simp only [load, if_neg c1, if_pos c2] at l1 l2; omega
        · simp only [load, if_neg c1, if_neg c2] at l1 l2; omega
    refine F₀.cheap (W := single a₁ 2 ⊞ single b₁ 2 ⊞ single a₂ 2 ⊞ single h₁ 1)
      (T := single a₁ 2 ⊞ single b₁ 2 ⊞ single a₂ 2 ⊞ single h₁ 2) (fun v => ?_) win
      (by simp only [mass_add, mass_single]; omega) (fun v => ?_)
    · have hl := h4le v
      have nh1a : h₁ ≠ a₁ := fun h => G.irrefl _ (h ▸ a₁h₁)
      have nh1b : h₁ ≠ b₁ := fun h => G.irrefl _ (h ▸ b₁h₁)
      have nh1c : h₁ ≠ a₂ := fun h => G.irrefl _ (h ▸ a₂h₁)
      by_cases e : v = h₁
      · subst v; simp only [addBoard, single, if_true, if_neg nh1a, if_neg nh1b, if_neg nh1c]; omega
      · simp only [addBoard, single, if_neg e] at hl ⊢; omega
    · have nh1a : h₁ ≠ a₁ := fun h => G.irrefl _ (h ▸ a₁h₁)
      have nh1b : h₁ ≠ b₁ := fun h => G.irrefl _ (h ▸ b₁h₁)
      have nh1c : h₁ ≠ a₂ := fun h => G.irrefl _ (h ▸ a₂h₁)
      by_cases e : v = h₁
      · subst v
        simp only [dear, addBoard, single, if_true, if_neg nh1a, if_neg nh1b, if_neg nh1c]; split <;> omega
      · by_cases h1 : v = a₁
        · subst v; have := F₀.pile a₁ ca₁; simp only [dear]; split <;> first | omega | simp [addBoard, single, e]
        · by_cases h2 : v = b₁
          · subst v; have := F₀.pile b₁ cb₁; simp only [dear]; split <;> first | omega | simp [addBoard, single, e]
          · by_cases h3 : v = a₂
            · subst v; have := F₀.pile a₂ ca₂; simp only [dear]; split <;> first | omega | simp [addBoard, single, e]
            · simp [dear, addBoard, single, e, h1, h2, h3]
  have no_hub_r : ∀ (a h : V), 2 ≤ D₀ a → G.adj a h → D₀ h = 1 → ¬ G.adj h r := fun a h ca ah Dh hr => by
    have win : Solves G (single a 2 ⊞ single h 1) r := by
      have c : Can G (single a 2 ⊞ single h 1) (single h 2) :=
        ((Can.move ah).add (Can.refl (G := G) (single h 1))).less fun v => by
          by_cases e : v = h <;> simp [addBoard, single, e]
      exact Can.deliver.1 (c.trans (Can.move hr)) |> fun ⟨B, rc, br⟩ => ⟨B, rc, by omega⟩
    have ah_ne : a ≠ h := fun e => G.irrefl _ (e ▸ ah)
    refine F₀.cheap (W := single a 2 ⊞ single h 1) (T := single a 2 ⊞ single h 2) (fun v => ?_) win
      (by simp only [mass_add, mass_single]; omega) (fun v => ?_)
    · by_cases e1 : v = a
      · subst v; simp [addBoard, single, ah_ne]; omega
      · by_cases e2 : v = h
        · subst v; simp [addBoard, single, e1]; omega
        · simp [addBoard, single, e1, e2]
    · by_cases e1 : v = a
      · subst v; have := F₀.pile a ca; simp only [dear, addBoard, single, if_true, if_neg ah_ne]; rw [if_neg (by omega)]; omega
      · by_cases e2 : v = h
        · subst v; simp only [dear, addBoard, single, if_neg e1, if_true]; split <;> omega
        · simp [dear, addBoard, single, e1, e2]
  have h₁_nr : ¬ G.adj h₁ r := no_hub_r a₁ h₁ ca₁ a₁h₁ D₀h₁
  have h₂_nr : ¬ G.adj h₂ r := no_hub_r a₂ h₂ ca₂ a₂h₂ D₀h₂
  have no_pair_r : ∀ v, 2 ≤ E v → ¬ G.adj v r := fun v ev vr => by
    refine FE.cheap (W := single v 2) (T := single v 2) (fun u => ?_) (near_two vr (lone v 2))
      (by rw [mass_single]; omega) (fun u => ?_)
    · by_cases e : u = v
      · subst u; simp [single]; exact ev
      · simp [single, e]
    · by_cases e : u = v
      · subst u; have := FE.pile v ev; simp only [dear, single, if_true]; rw [if_neg (by omega)]; omega
      · simp [dear, single, e]
  have pairs4_le : ∀ v, single a₁ 2 v + single b₁ 2 v + single a₂ 2 v + single b₂ 2 v ≤ 2 * (D₀ v / 2) := fun v => by
    have l1 := le1 v; have l2 := le2 v
    rw [Tri.single_two, Tri.single_two, Tri.single_two, Tri.single_two]
    by_cases c1 : (q v).2 = d₁
    · have nc2 : (q v).2 ≠ d₂ := fun e => d₁₂ (c1.symm.trans e)
      simp only [load, if_pos c1, if_neg nc2] at l1 l2; omega
    · by_cases c2 : (q v).2 = d₂
      · simp only [load, if_neg c1, if_pos c2] at l1 l2; omega
      · simp only [load, if_neg c1, if_neg c2] at l1 l2; omega
  rcases hstep with ⟨s, s_ev, s_ge2, hD₀_eq⟩ | ⟨E_odd, p, s, Ep2, ps, Es0, hD₀_eq⟩
  · -- **Case 5-B1 (`EvenPileFiveCtx`):** `2 ≤ E s` even, `D₀ = fun v => if v = s then E v - 1 else E v`!
    have sr : s ≠ r := fun e => by rw [e, FE.root] at s_ge2; omega
    have sd₁ : s ≠ d₁ := fun e => by have := pd₁.2; rw [hD₀_eq] at this; subst e; simp at this; omega
    have sd₂ : s ≠ d₂ := fun e => by have := pd₂.2; rw [hD₀_eq] at this; subst e; simp at this; omega
    have D₀_le_E : ∀ v, D₀ v ≤ E v := fun v => by rw [hD₀_eq]; dsimp only; split <;> omega
    have sh_ne : ∀ (a b h d' : V), 2 ≤ D₀ a → 2 ≤ D₀ b → G.adj a h → G.adj b h → G.adj h d' → G.adj d' r →
        (∀ v, single a 2 v + single b 2 v ≤ 2 * (D₀ v / 2)) → D₀ h = 1 → s ≠ h := by
      intro a b h d' ca cb ah bh hd' dr' hle Dh e; subst h
      have Eh2 : E s = 2 := by rw [hD₀_eq] at Dh; simp at Dh; omega
      have win : Solves G (single a 2 ⊞ single b 2 ⊞ single s 2) r := by
        have c4 : Can G (single a 2 ⊞ single b 2 ⊞ single s 2) (single s 4) :=
          (((Can.move ah).add (Can.move bh)).add (Can.refl (G := G) (single s 2))).less fun v => by
            by_cases ev : v = s <;> simp [addBoard, single, ev]
        exact Can.deliver.1 (c4.trans (Can.deliver.2 (hub_four_delivers hd' dr'))) |> fun ⟨B, rc, br⟩ => ⟨B, rc, by omega⟩
      have as_ne : a ≠ s := fun h => G.irrefl _ (h ▸ ah)
      have bs_ne : b ≠ s := fun h => G.irrefl _ (h ▸ bh)
      refine FE.cheap (W := single a 2 ⊞ single b 2 ⊞ single s 2) (T := single a 2 ⊞ single b 2 ⊞ single s 2)
        (fun v => ?_) win (by simp only [mass_add, mass_single]; omega) (fun v => ?_)
      · have hl := hle v; have de := D₀_le_E v
        by_cases ev : v = s
        · subst v; simp only [addBoard, single, if_true, if_neg as_ne.symm, if_neg bs_ne.symm]; omega
        · simp only [addBoard, single, if_neg ev] at hl ⊢; omega
      · by_cases ev : v = s
        · subst v; have := FE.pile s s_ge2; simp only [dear]; split <;> omega
        · by_cases e1 : v = a
          · subst v; have := FE.pile a (Nat.le_trans ca (D₀_le_E a)); simp only [dear]; split <;> omega
          · by_cases e2 : v = b
            · subst v; have := FE.pile b (Nat.le_trans cb (D₀_le_E b)); simp only [dear]; split <;> omega
            · simp [dear, addBoard, single, ev, e1, e2]
    have sh₁ : s ≠ h₁ := sh_ne a₁ b₁ h₁ d₁ ca₁ cb₁ a₁h₁ b₁h₁ hd₁ d₁r
      (fun v => by have := pairs4_le v; omega) D₀h₁
    have sh₂ : s ≠ h₂ := sh_ne a₂ b₂ h₂ d₂ ca₂ cb₂ a₂h₂ b₂h₂ hd₂ d₂r
      (fun v => by have := pairs4_le v; omega) D₀h₂
    have ctx : EvenPileFiveCtx G r E := {
      up := up, conn := conn, d₁ := d₁, d₂ := d₂, h₁ := h₁, h₂ := h₂, s := s
      a₁ := a₁, b₁ := b₁, a₂ := a₂, b₂ := b₂
      d₁r := d₁r, d₂r := d₂r, d₁₂ := d₁₂, hd₁ := hd₁, hd₂ := hd₂
      h₁d₂ := h₁d₂, h₂d₁ := h₂d₁, h₁₂ := h₁₂, h₁r := h₁r, h₂r := h₂r
      h₁_nr := h₁_nr, h₂_nr := h₂_nr, sr := sr, sd₁ := sd₁, sd₂ := sd₂, sh₁ := sh₁, sh₂ := sh₂
      s_nr := no_pair_r s s_ge2
      Er := FE.root
      Ed₁ := by have := pd₁.2; rw [hD₀_eq] at this; simp [sd₁.symm] at this; exact this
      Ed₂ := by have := pd₂.2; rw [hD₀_eq] at this; simp [sd₂.symm] at this; exact this
      Eh₁ := by rw [hD₀_eq] at D₀h₁; simp [sh₁.symm] at D₀h₁; exact D₀h₁
      Eh₂ := by rw [hD₀_eq] at D₀h₂; simp [sh₂.symm] at D₀h₂; exact D₀h₂
      odd := fun v vr vd1 vd2 vs => by
        have hnz : D₀ v ≠ 0 := fun z => by rcases only_d v ⟨vr, z⟩ with e | e; exact vd1 e; exact vd2 e
        have hodd := (ff₀.1 v).resolve_left hnz
        rw [hD₀_eq] at hodd; simp [vs] at hodd; exact hodd
      a₁h₁ := a₁h₁, b₁h₁ := b₁h₁, a₂h₂ := a₂h₂, b₂h₂ := b₂h₂
      pairs_le := fun v => by
        have h4l := pairs4_le v
        rw [hD₀_eq] at h4l
        by_cases vs : v = s
        · subst vs; simp only [if_true, single] at h4l ⊢; omega
        · simp only [if_neg vs, single] at h4l ⊢; omega
      a₁_nr := no_pair_r a₁ (Nat.le_trans ca₁ (D₀_le_E a₁))
      b₁_nr := no_pair_r b₁ (Nat.le_trans cb₁ (D₀_le_E b₁))
      a₂_nr := no_pair_r a₂ (Nat.le_trans ca₂ (D₀_le_E a₂))
      b₂_nr := no_pair_r b₂ (Nat.le_trans cb₂ (D₀_le_E b₂))
    }
    exact ctx.delivers_two
  · -- **Hop branch (`D₀ = hop E p s`):** `E s = 0`, `2 ≤ E p`, `p ~ s`!
    have ps_ne : p ≠ s := fun e => G.irrefl _ (e ▸ ps)
    have sr : s ≠ r := fun e => by have := F₀.root; rw [hD₀_eq, hop] at this; subst e; simp [ps_ne.symm] at this
    have sd₁ : s ≠ d₁ := fun e => by have := pd₁.2; rw [hD₀_eq, hop] at this; subst e; simp [ps_ne.symm] at this
    have sd₂ : s ≠ d₂ := fun e => by have := pd₂.2; rw [hD₀_eq, hop] at this; subst e; simp [ps_ne.symm] at this
    have hE_ge_D₀_pair : ∀ v, 2 ≤ D₀ v → 2 ≤ E v := fun v hv => by
      rw [hD₀_eq, hop] at hv
      by_cases vp : v = p; · subst vp; exact Ep2
      by_cases vs : v = s; · subst vs; simp [vp, Es0] at hv
      simp [vp, vs] at hv; exact hv
    have hpairs5 : ∀ v, single a₁ 2 v + single b₁ 2 v + single a₂ 2 v + single b₂ 2 v + single p 2 v ≤ 2 * (E v / 2) := fun v => by
      have h4l := pairs4_le v
      rw [hD₀_eq, hop] at h4l
      by_cases vp : v = p
      · subst vp; simp only [if_true, single] at h4l ⊢; omega
      · by_cases vs : v = s
        · subst vs; simp only [if_neg vp, if_true, Es0, single] at h4l ⊢; omega
        · simp only [if_neg vp, if_neg vs, single] at h4l ⊢; omega
    have Ed₁ : E d₁ = 0 := by
      have h0 := pd₁.2; rw [hD₀_eq, hop] at h0
      by_cases ep : d₁ = p
      · subst ep; simp only [if_true] at h0
        have := E_odd d₁; omega
      · simp only [if_neg ep, if_neg sd₁.symm] at h0; exact h0
    have Ed₂ : E d₂ = 0 := by
      have h0 := pd₂.2; rw [hD₀_eq, hop] at h0
      by_cases ep : d₂ = p
      · subst ep; simp only [if_true] at h0
        have := E_odd d₂; omega
      · simp only [if_neg ep, if_neg sd₂.symm] at h0; exact h0
    have hE_odd_all : ∀ v, v ≠ r → v ≠ d₁ → v ≠ d₂ → v ≠ s → E v % 2 = 1 := fun v vr vd1 vd2 vs => by
      have hnz : D₀ v ≠ 0 := fun z => by rcases only_d v ⟨vr, z⟩ with e | e; exact vd1 e; exact vd2 e
      have ho := (ff₀.1 v).resolve_left hnz
      rw [hD₀_eq, hop] at ho
      by_cases vp : v = p
      · subst vp; simp only [if_true] at ho; omega
      · simp only [if_neg vp, if_neg vs] at ho; exact ho
    have no_p_hub : ∀ (a b h d' : V), 2 ≤ D₀ a → 2 ≤ D₀ b → G.adj a h → G.adj b h → G.adj h d' → G.adj d' r →
        (∀ v, single a 2 v + single b 2 v ≤ 2 * (D₀ v / 2)) → D₀ h = 1 → h ≠ p := by
      intro a b h d' ca cb ah bh hd' dr' hle Dh ep; subst h
      have win : Solves G (single a 2 ⊞ single b 2 ⊞ single p 2) r := by
        have c4 : Can G (single a 2 ⊞ single b 2 ⊞ single p 2) (single p 4) :=
          (((Can.move ah).add (Can.move bh)).add (Can.refl (G := G) (single p 2))).less fun v => by
            by_cases ev : v = p <;> simp [addBoard, single, ev]
        exact Can.deliver.1 (c4.trans (Can.deliver.2 (hub_four_delivers hd' dr'))) |> fun ⟨B, rc, br⟩ => ⟨B, rc, by omega⟩
      have ap_ne : a ≠ p := fun e => G.irrefl _ (e ▸ ah)
      have bp_ne : b ≠ p := fun e => G.irrefl _ (e ▸ bh)
      refine FE.cheap (W := single a 2 ⊞ single b 2 ⊞ single p 2) (T := single a 2 ⊞ single b 2 ⊞ single p 2)
        (fun v => ?_) win (by simp only [mass_add, mass_single]; omega) (fun v => ?_)
      · have hl := hle v
        by_cases ev : v = p
        · subst v; simp only [addBoard, single, if_true, if_neg ap_ne.symm, if_neg bp_ne.symm]; omega
        · have de : D₀ v / 2 ≤ E v / 2 := by
            rw [hD₀_eq]; dsimp only [hop]
            by_cases vs : v = s
            · subst vs; simp [ev, Es0]
            · simp [ev, vs]
          simp only [addBoard, single, if_neg ev] at hl ⊢; omega
      · by_cases ev : v = p
        · subst v; have := FE.pile p Ep2; simp only [dear]; split <;> omega
        · by_cases e1 : v = a
          · subst v; have := FE.pile a (hE_ge_D₀_pair a ca); simp only [dear]; split <;> omega
          · by_cases e2 : v = b
            · subst v; have := FE.pile b (hE_ge_D₀_pair b cb); simp only [dear]; split <;> omega
            · simp [dear, addBoard, single, ev, e1, e2]
    have h₁p : h₁ ≠ p := no_p_hub a₁ b₁ h₁ d₁ ca₁ cb₁ a₁h₁ b₁h₁ hd₁ d₁r (fun v => by have := pairs4_le v; omega) D₀h₁
    have h₂p : h₂ ≠ p := no_p_hub a₂ b₂ h₂ d₂ ca₂ cb₂ a₂h₂ b₂h₂ hd₂ d₂r (fun v => by have := pairs4_le v; omega) D₀h₂
    by_cases sh₁ : s = h₁
    · -- **Case 5-B3a (`EmptyHubCtx` at `h₁`):**
      subst sh₁
      have Eh₂ : E h₂ = 1 := by
        rw [hD₀_eq, hop] at D₀h₂; simp only [if_neg h₂p, if_neg h₁₂.symm] at D₀h₂; exact D₀h₂
      have ctx : EmptyHubCtx G r E := {
        up := up, conn := conn, d₁ := d₁, d₂ := d₂, h₁ := s, h₂ := h₂
        a₁ := a₁, b₁ := b₁, x := p, a₂ := a₂, b₂ := b₂
        d₁r := d₁r, d₂r := d₂r, d₁₂ := d₁₂, hd₁ := hd₁, hd₂ := hd₂
        h₁d₂ := h₁d₂, h₂d₁ := h₂d₁, h₁₂ := h₁₂, h₁r := h₁r, h₂r := h₂r
        h₁_nr := h₁_nr, h₂_nr := h₂_nr
        Er := FE.root, Ed₁ := Ed₁, Ed₂ := Ed₂, Eh₁ := Es0, Eh₂ := Eh₂
        odd := hE_odd_all
        a₁h₁ := a₁h₁, b₁h₁ := b₁h₁, xh₁ := ps, a₂h₂ := a₂h₂, b₂h₂ := b₂h₂
        pairs_le := fun v => by have := hpairs5 v; omega
        a₁_nr := no_pair_r a₁ (hE_ge_D₀_pair a₁ ca₁)
        b₁_nr := no_pair_r b₁ (hE_ge_D₀_pair b₁ cb₁)
        x_nr := no_pair_r p Ep2
        a₂_nr := no_pair_r a₂ (hE_ge_D₀_pair a₂ ca₂)
        b₂_nr := no_pair_r b₂ (hE_ge_D₀_pair b₂ cb₂)
      }
      exact ctx.delivers_two
    · by_cases sh₂ : s = h₂
      · -- **Case 5-B3b (`EmptyHubCtx` at `h₂`):**
        subst sh₂
        have Eh₁ : E h₁ = 1 := by
          rw [hD₀_eq, hop] at D₀h₁; simp only [if_neg h₁p, if_neg h₁₂] at D₀h₁; exact D₀h₁
        have ctx : EmptyHubCtx G r E := {
          up := up, conn := conn, d₁ := d₂, d₂ := d₁, h₁ := s, h₂ := h₁
          a₁ := a₂, b₁ := b₂, x := p, a₂ := a₁, b₂ := b₁
          d₁r := d₂r, d₂r := d₁r, d₁₂ := d₁₂.symm, hd₁ := hd₂, hd₂ := hd₁
          h₁d₂ := h₂d₁, h₂d₁ := h₁d₂, h₁₂ := h₁₂.symm, h₁r := h₂r, h₂r := h₁r
          h₁_nr := h₂_nr, h₂_nr := h₁_nr
          Er := FE.root, Ed₁ := Ed₂, Ed₂ := Ed₁, Eh₁ := Es0, Eh₂ := Eh₁
          odd := fun v vr vd2 vd1 vs => hE_odd_all v vr vd1 vd2 vs
          a₁h₁ := a₂h₂, b₁h₁ := b₂h₂, xh₁ := ps, a₂h₂ := a₁h₁, b₂h₂ := b₁h₁
          pairs_le := fun v => by have := hpairs5 v; omega
          a₁_nr := no_pair_r a₂ (hE_ge_D₀_pair a₂ ca₂)
          b₁_nr := no_pair_r b₂ (hE_ge_D₀_pair b₂ cb₂)
          x_nr := no_pair_r p Ep2
          a₂_nr := no_pair_r a₁ (hE_ge_D₀_pair a₁ ca₁)
          b₂_nr := no_pair_r b₁ (hE_ge_D₀_pair b₁ cb₁)
        }
        exact ctx.delivers_two
      · -- **Case 5-B2 (`HopFiveCtx`):** `s ∉ {r, d₁, d₂, h₁, h₂}`!
        have Eh₁ : E h₁ = 1 := by rw [hD₀_eq, hop] at D₀h₁; simp only [if_neg h₁p, if_neg (Ne.symm sh₁)] at D₀h₁; exact D₀h₁
        have Eh₂ : E h₂ = 1 := by rw [hD₀_eq, hop] at D₀h₂; simp only [if_neg h₂p, if_neg (Ne.symm sh₂)] at D₀h₂; exact D₀h₂
        have ctx : HopFiveCtx G r E := {
          up := up, conn := conn, d₁ := d₁, d₂ := d₂, h₁ := h₁, h₂ := h₂, p := p, s := s
          a₁ := a₁, b₁ := b₁, a₂ := a₂, b₂ := b₂
          d₁r := d₁r, d₂r := d₂r, d₁₂ := d₁₂, hd₁ := hd₁, hd₂ := hd₂
          h₁d₂ := h₁d₂, h₂d₁ := h₂d₁, h₁₂ := h₁₂, h₁r := h₁r, h₂r := h₂r
          h₁_nr := h₁_nr, h₂_nr := h₂_nr
          sr := sr, sd₁ := sd₁, sd₂ := sd₂, sh₁ := sh₁, sh₂ := sh₂, ps := ps
          Er := FE.root, Ed₁ := Ed₁, Ed₂ := Ed₂, Es := Es0, Eh₁ := Eh₁, Eh₂ := Eh₂
          odd := hE_odd_all
          a₁h₁ := a₁h₁, b₁h₁ := b₁h₁, a₂h₂ := a₂h₂, b₂h₂ := b₂h₂
          pairs_le := hpairs5
          a₁_nr := no_pair_r a₁ (hE_ge_D₀_pair a₁ ca₁)
          b₁_nr := no_pair_r b₁ (hE_ge_D₀_pair b₁ cb₁)
          a₂_nr := no_pair_r a₂ (hE_ge_D₀_pair a₂ ca₂)
          b₂_nr := no_pair_r b₂ (hE_ge_D₀_pair b₂ cb₂)
          p_nr := no_pair_r p Ep2
        }
        exact ctx.delivers_two

end Seven

#print axioms Seven.HopFiveCtx.delivers_two
#print axioms Seven.leafSix_fiveB
