import SevenLeafSixTools

/-! # Closure of Case B1 (`EvenPileFiveCtx`) in `LeafSix` (`m = 5`, even pile `E s ≥ 2`)

    Board `E`: `E r = E d₁ = E d₂ = 0`, `E h₁ = E h₂ = 1`, `2 ≤ E s` even (`s ≁ r`),
    all sites outside `{r, d₁, d₂, s}` odd;
    2 pairs `a₁, b₁ ~ h₁ ~ d₁ ~ r`, 2 pairs `a₂, b₂ ~ h₂ ~ d₂ ~ r`, 5th pair on `s`;
    `UpN G r`, `IsKConnected G 2`, no pair adjacent to `r`, `h₁, h₂ ≁ r`.
    Main theorem: `EvenPileFiveCtx.delivers_two : Delivers G E r 2`. -/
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

private theorem sites_eq_total_ep (p : V → Prop) [DecidablePred p] :
    sites G p = total G.verts (fun v => if p v then 1 else 0) :=
  total_congr fun v _ => by by_cases h : p v <;> simp [h]

private theorem add_lt_of_eq_ep {a b c d k : Nat} (h1 : a = c) (h2 : b = d) (h : a + b < k) :
    c + d ≤ k - 1 := by omega

structure EvenPileFiveCtx (G : Graph V) (r : V) (E : Board V) where
  up : UpN G r
  conn : IsKConnected G 2
  d₁ : V
  d₂ : V
  h₁ : V
  h₂ : V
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
  s_nr : ¬ G.adj s r
  Er : E r = 0
  Ed₁ : E d₁ = 0
  Ed₂ : E d₂ = 0
  Eh₁ : E h₁ = 1
  Eh₂ : E h₂ = 1
  odd : ∀ v, v ≠ r → v ≠ d₁ → v ≠ d₂ → v ≠ s → E v % 2 = 1
  a₁h₁ : G.adj a₁ h₁
  b₁h₁ : G.adj b₁ h₁
  a₂h₂ : G.adj a₂ h₂
  b₂h₂ : G.adj b₂ h₂
  pairs_le : ∀ v, single a₁ 2 v + single b₁ 2 v + single a₂ 2 v + single b₂ 2 v + single s 2 v ≤ 2 * (E v / 2)
  a₁_nr : ¬ G.adj a₁ r
  b₁_nr : ¬ G.adj b₁ r
  a₂_nr : ¬ G.adj a₂ r
  b₂_nr : ¬ G.adj b₂ r

namespace EvenPileFiveCtx
variable {E : Board V} (ctx : EvenPileFiveCtx G r E)

def swap : EvenPileFiveCtx G r E where
  up := ctx.up; conn := ctx.conn
  d₁ := ctx.d₂; d₂ := ctx.d₁; h₁ := ctx.h₂; h₂ := ctx.h₁; s := ctx.s
  a₁ := ctx.a₂; b₁ := ctx.b₂; a₂ := ctx.a₁; b₂ := ctx.b₁
  d₁r := ctx.d₂r; d₂r := ctx.d₁r; d₁₂ := ctx.d₁₂.symm
  hd₁ := ctx.hd₂; hd₂ := ctx.hd₁; h₁d₂ := ctx.h₂d₁; h₂d₁ := ctx.h₁d₂; h₁₂ := ctx.h₁₂.symm
  h₁r := ctx.h₂r; h₂r := ctx.h₁r; h₁_nr := ctx.h₂_nr; h₂_nr := ctx.h₁_nr
  sr := ctx.sr; sd₁ := ctx.sd₂; sd₂ := ctx.sd₁; sh₁ := ctx.sh₂; sh₂ := ctx.sh₁; s_nr := ctx.s_nr
  Er := ctx.Er; Ed₁ := ctx.Ed₂; Ed₂ := ctx.Ed₁; Eh₁ := ctx.Eh₂; Eh₂ := ctx.Eh₁
  odd := fun v vr vd2 vd1 vs => ctx.odd v vr vd1 vd2 vs
  a₁h₁ := ctx.a₂h₂; b₁h₁ := ctx.b₂h₂; a₂h₂ := ctx.a₁h₁; b₂h₂ := ctx.b₁h₁
  pairs_le := fun v => by have := ctx.pairs_le v; omega
  a₁_nr := ctx.a₂_nr; b₁_nr := ctx.b₂_nr; a₂_nr := ctx.a₁_nr; b₂_nr := ctx.b₁_nr

def sup (v : V) : Nat :=
  (if v = ctx.a₁ then 1 else 0) + (if v = ctx.b₁ then 1 else 0) +
  (if v = ctx.a₂ then 1 else 0) + (if v = ctx.b₂ then 1 else 0) + (if v = ctx.s then 1 else 0)

def Od (v : V) : Prop := v ≠ r ∧ v ≠ ctx.d₁ ∧ v ≠ ctx.d₂ ∧ v ≠ ctx.s

theorem d₁_ne_r : ctx.d₁ ≠ r := fun e => G.irrefl _ (e ▸ ctx.d₁r)
theorem d₂_ne_r : ctx.d₂ ≠ r := fun e => G.irrefl _ (e ▸ ctx.d₂r)
theorem h₁_ne_d₁ : ctx.h₁ ≠ ctx.d₁ := fun e => G.irrefl _ (e ▸ ctx.hd₁)
theorem h₂_ne_d₂ : ctx.h₂ ≠ ctx.d₂ := fun e => G.irrefl _ (e ▸ ctx.hd₂)
theorem h₁_od : ctx.Od ctx.h₁ := ⟨ctx.h₁r, ctx.h₁_ne_d₁, ctx.h₁d₂, ctx.sh₁.symm⟩
theorem h₂_od : ctx.Od ctx.h₂ := ⟨ctx.h₂r, ctx.h₂d₁, ctx.h₂_ne_d₂, ctx.sh₂.symm⟩

theorem odd_pos {v : V} (hv : ctx.Od v) : 1 ≤ E v := by
  have := ctx.odd v hv.1 hv.2.1 hv.2.2.1 hv.2.2.2; omega

theorem two_sup (v : V) : 2 * ctx.sup v =
    single ctx.a₁ 2 v + single ctx.b₁ 2 v + single ctx.a₂ 2 v + single ctx.b₂ 2 v + single ctx.s 2 v := by
  unfold sup single
  have f : ∀ (p : Prop) [Decidable p], 2 * (if p then 1 else 0) = if p then 2 else 0 := fun p _ => by split <;> rfl
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, f, f, f, f, f]

theorem le_E_of_od {v : V} (hv : ctx.Od v) : 1 + 2 * ctx.sup v ≤ E v := by
  have h1 := ctx.odd v hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
  have h2 := ctx.pairs_le v
  rw [ctx.two_sup]; omega

theorem pair_ne_zeros {v : V} (h : 1 ≤ ctx.sup v) : v ≠ r ∧ v ≠ ctx.d₁ ∧ v ≠ ctx.d₂ ∧ v ≠ ctx.h₁ ∧ v ≠ ctx.h₂ := by
  have hle := ctx.pairs_le v
  rw [← ctx.two_sup] at hle
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst v
  · rw [ctx.Er] at hle; omega
  · rw [ctx.Ed₁] at hle; omega
  · rw [ctx.Ed₂] at hle; omega
  · rw [ctx.Eh₁] at hle; omega
  · rw [ctx.Eh₂] at hle; omega

theorem a₁_ne : ctx.a₁ ≠ r ∧ ctx.a₁ ≠ ctx.d₁ ∧ ctx.a₁ ≠ ctx.d₂ ∧ ctx.a₁ ≠ ctx.h₁ ∧ ctx.a₁ ≠ ctx.h₂ :=
  ctx.pair_ne_zeros (by unfold sup; rw [if_pos rfl]; omega)
theorem b₁_ne : ctx.b₁ ≠ r ∧ ctx.b₁ ≠ ctx.d₁ ∧ ctx.b₁ ≠ ctx.d₂ ∧ ctx.b₁ ≠ ctx.h₁ ∧ ctx.b₁ ≠ ctx.h₂ :=
  ctx.pair_ne_zeros (by unfold sup; rw [if_pos rfl]; omega)
theorem a₂_ne : ctx.a₂ ≠ r ∧ ctx.a₂ ≠ ctx.d₁ ∧ ctx.a₂ ≠ ctx.d₂ ∧ ctx.a₂ ≠ ctx.h₁ ∧ ctx.a₂ ≠ ctx.h₂ :=
  ctx.pair_ne_zeros (by unfold sup; rw [if_pos rfl]; omega)
theorem b₂_ne : ctx.b₂ ≠ r ∧ ctx.b₂ ≠ ctx.d₁ ∧ ctx.b₂ ≠ ctx.d₂ ∧ ctx.b₂ ≠ ctx.h₁ ∧ ctx.b₂ ≠ ctx.h₂ :=
  ctx.pair_ne_zeros (by unfold sup; rw [if_pos rfl]; omega)

theorem sup_zero_of_adj_r {v : V} (vr : G.adj v r) : ctx.sup v = 0 := by
  unfold sup
  have n1 : v ≠ ctx.a₁ := fun e => ctx.a₁_nr (e ▸ vr)
  have n2 : v ≠ ctx.b₁ := fun e => ctx.b₁_nr (e ▸ vr)
  have n3 : v ≠ ctx.a₂ := fun e => ctx.a₂_nr (e ▸ vr)
  have n4 : v ≠ ctx.b₂ := fun e => ctx.b₂_nr (e ▸ vr)
  have n5 : v ≠ ctx.s := fun e => ctx.s_nr (e ▸ vr)
  simp [n1, n2, n3, n4, n5]

theorem sup_out_eq (P : V → Prop) [DecidablePred P] :
    total G.verts (fun v => if ¬ P v then ctx.sup v else 0) =
      (if ¬ P ctx.a₁ then 1 else 0) + (if ¬ P ctx.b₁ then 1 else 0) +
      (if ¬ P ctx.a₂ then 1 else 0) + (if ¬ P ctx.b₂ then 1 else 0) + (if ¬ P ctx.s then 1 else 0) := by
  have eq1 : total G.verts (fun v => if ¬ P v then ctx.sup v else 0) =
      total G.verts (fun v =>
        (if v = ctx.a₁ then (if ¬ P ctx.a₁ then 1 else 0) else 0) +
        (if v = ctx.b₁ then (if ¬ P ctx.b₁ then 1 else 0) else 0) +
        (if v = ctx.a₂ then (if ¬ P ctx.a₂ then 1 else 0) else 0) +
        (if v = ctx.b₂ then (if ¬ P ctx.b₂ then 1 else 0) else 0) +
        (if v = ctx.s then (if ¬ P ctx.s then 1 else 0) else 0)) := by
    refine total_congr fun v _ => ?_
    unfold sup
    by_cases pv : P v
    · rw [if_neg (fun h => h pv)]
      have h : ∀ y, (if v = y then if ¬ P y then 1 else 0 else 0) = 0 := fun y => by
        by_cases e : v = y
        · subst e; simp [pv]
        · simp [e]
      rw [h, h, h, h, h]
    · rw [if_pos pv]
      have h : ∀ y, (if v = y then if ¬ P y then 1 else 0 else 0) = if v = y then 1 else 0 := fun y => by
        by_cases e : v = y
        · subst e; simp [pv]
        · simp [e]
      rw [h, h, h, h, h]
  rw [eq1, total_add, total_add, total_add, total_add,
    total_ite_eq G.nodup (G.complete ctx.a₁), total_ite_eq G.nodup (G.complete ctx.b₁),
    total_ite_eq G.nodup (G.complete ctx.a₂), total_ite_eq G.nodup (G.complete ctx.b₂),
    total_ite_eq G.nodup (G.complete ctx.s)]

theorem wins_of_split (ctx : EvenPileFiveCtx G r E) {A B : Board V} (le : ∀ v, A v + B v ≤ E v)
    (wA : Can G A (single r 1)) (wB : Can G B (single r 1)) : Delivers G E r 2 :=
  Can.deliver.1 (((wA.add wB).more le).less fun v => by
    by_cases vr : v = r <;> simp [addBoard, single, vr])

theorem le_E_parts {P₁ P₂ : V → Prop} (sub₁ : ∀ v, P₁ v → ctx.Od v) (sub₂ : ∀ v, P₂ v → ctx.Od v)
    (disj : ∀ v, P₁ v → ¬ P₂ v) (v : V) :
    onSet P₁ v + onSet P₂ v +
    (single ctx.a₁ 2 v + single ctx.b₁ 2 v + single ctx.a₂ 2 v + single ctx.b₂ 2 v + single ctx.s 2 v) ≤ E v := by
  classical
  have hp := ctx.pairs_le v
  by_cases h1 : P₁ v
  · have h2 : ¬ P₂ v := disj v h1
    have ho := ctx.odd v (sub₁ v h1).1 (sub₁ v h1).2.1 (sub₁ v h1).2.2.1 (sub₁ v h1).2.2.2
    simp only [onSet, if_pos h1, if_neg h2]; omega
  · by_cases h2 : P₂ v
    · have ho := ctx.odd v (sub₂ v h2).1 (sub₂ v h2).2.1 (sub₂ v h2).2.2.1 (sub₂ v h2).2.2.2
      simp only [onSet, if_neg h1, if_pos h2]; omega
    · simp only [onSet, if_neg h1, if_neg h2]; omega

theorem no_one_exit (ctx : EvenPileFiveCtx G r E) {W : V → Prop} {x₀ u : V} (hx₀ : W x₀) (nr : ¬ W r) (ur : u ≠ r)
    (ex : ∀ a b, W a → G.adj a b → ¬ W b → b = u) : False := by
  obtain ⟨a, b, ha, nb, ab, bu, _⟩ :=
    cutless_of_two (r := r) ctx.conn W u ur ⟨x₀, hx₀⟩ nr (fun _ _ => id)
  exact bu (ex a b ha ab nb)

/-- Any walk `Join G P s t` ending at `t ~ z` (`¬ P z`) lets `single s 2` send `1` to `z`
    using ONLY `onSet (fun v => P v ∧ v ≠ s)` (zero odd pebble needed on `s`!). -/
theorem send_from_s {P : V → Prop} {t z : V} (js : Join G P ctx.s t) (tz : G.adj t z) (nz : ¬ P z) :
    Can G (onSet (fun v => P v ∧ v ≠ ctx.s) ⊞ single ctx.s 2) (single z 1) := by
  classical
  by_cases ts : t = ctx.s
  · subst ts; exact (Can.move tz).more fun v => by simp only [addBoard]; omega
  · rcases js.suffix_out (P := fun v => v = ctx.s) ts with ⟨ns, _⟩ | ⟨p, c, _, hp, pc, jc⟩
    · exact absurd rfl ns
    · subst p
      have c1 : Can G (single ctx.s 2) (single c 1) := Can.move pc
      have c2 : Can G (onSet (fun v => P v ∧ v ≠ ctx.s) ⊞ single c 1) (single z 1) :=
        go jc tz (fun h => nz h.1)
      exact ((c1.left (onSet (fun v => P v ∧ v ≠ ctx.s))).more fun v => by
        simp only [addBoard]; omega).trans (c2.more fun v => by simp only [addBoard]; omega)

/-- Same as `send_from_s` when starting from ANY `p` (might equal `s` or not). -/
theorem send_from_p {P : V → Prop} {p t z : V} (jp : Join G P p t) (tz : G.adj t z) (nz : ¬ P z) :
    Can G (onSet (fun v => P v ∧ v ≠ ctx.s) ⊞ single p 2 ⊞ single ctx.s 2) (single z 1) := by
  classical
  by_cases hit : ∃ w, Join G P p w ∧ w = ctx.s
  · obtain ⟨_, jps, rfl⟩ := hit
    exact (ctx.send_from_s (jps.symm.trans jp) tz nz).more fun v => by simp only [addBoard]; omega
  · have lift : ∀ {u}, (ju : Join G P p u) → Join G (fun v => P v ∧ v ≠ ctx.s) p u := by
      intro u ju
      induction ju with
      | refl hp => exact .refl ⟨hp, fun e => hit ⟨p, .refl hp, e⟩⟩
      | @tail a b j' ab hb ih => exact ih.tail ab ⟨hb, fun e => hit ⟨b, j'.tail ab hb, e⟩⟩
    exact ((go (lift jp) tz (fun h => nz h.1)).more fun v => by
      have := Tri.single_two p v; simp only [addBoard]; omega)

theorem win_h₁_three {P : V → Prop} {t : V} (js : Join G P ctx.s t) (th : G.adj t ctx.h₁) (nh : ¬ P ctx.h₁) :
    Can G (onSet (fun v => P v ∧ v ≠ ctx.s) ⊞ single ctx.h₁ 1 ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2 ⊞ single ctx.s 2)
      (single r 1) := by
  have c1 : Can G (single ctx.a₁ 2) (single ctx.h₁ 1) := Can.move ctx.a₁h₁
  have c2 : Can G (single ctx.b₁ 2) (single ctx.h₁ 1) := Can.move ctx.b₁h₁
  have c3 := ctx.send_from_s js th nh
  have c0 : Can G (single ctx.h₁ 1) (single ctx.h₁ 1) := Can.refl _
  have h4 : Can G (single ctx.h₁ 4) (single r 1) := Can.deliver.2 (hub_four_delivers ctx.hd₁ ctx.d₁r)
  refine ((((c3.add c0).add c1).add c2).more fun v => ?_).trans (h4.more fun v => ?_)
  · simp only [addBoard]; omega
  · by_cases e : v = ctx.h₁ <;> simp [addBoard, single, e]

theorem win_h₂_three {P : V → Prop} {t : V} (js : Join G P ctx.s t) (th : G.adj t ctx.h₂) (nh : ¬ P ctx.h₂) :
    Can G (onSet (fun v => P v ∧ v ≠ ctx.s) ⊞ single ctx.h₂ 1 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2 ⊞ single ctx.s 2)
      (single r 1) := by
  have c1 : Can G (single ctx.a₂ 2) (single ctx.h₂ 1) := Can.move ctx.a₂h₂
  have c2 : Can G (single ctx.b₂ 2) (single ctx.h₂ 1) := Can.move ctx.b₂h₂
  have c3 := ctx.send_from_s js th nh
  have c0 : Can G (single ctx.h₂ 1) (single ctx.h₂ 1) := Can.refl _
  have h4 : Can G (single ctx.h₂ 4) (single r 1) := Can.deliver.2 (hub_four_delivers ctx.hd₂ ctx.d₂r)
  refine ((((c3.add c0).add c1).add c2).more fun v => ?_).trans (h4.more fun v => ?_)
  · simp only [addBoard]; omega
  · by_cases e : v = ctx.h₂ <;> simp [addBoard, single, e]

theorem win_h₁_path {Q : V → Prop} {p v : V} (ph : G.adj p ctx.h₁)
    (hv : G.adj ctx.h₁ v) (hr : ReachR G r Q v) (nr : ¬ Q r) :
    Can G (onSet Q ⊞ single ctx.h₁ 1 ⊞ single p 2) (single r 1) := by
  have c2 : Can G (single ctx.h₁ 1 ⊞ single p 2) (single ctx.h₁ 2) :=
    ((Can.refl (single ctx.h₁ 1)).add (Can.move ph)).less fun u => by by_cases e : u = ctx.h₁ <;> simp [addBoard, single, e]
  have cv : Can G (single ctx.h₁ 2) (single v 1) := Can.move hv
  exact (((c2.trans cv).left (onSet Q)).more fun u => by simp only [addBoard]; omega).trans
    ((hr.can nr).more fun u => by simp only [addBoard]; omega)

theorem win_h₂_path {Q : V → Prop} {p v : V} (ph : G.adj p ctx.h₂)
    (hv : G.adj ctx.h₂ v) (hr : ReachR G r Q v) (nr : ¬ Q r) :
    Can G (onSet Q ⊞ single ctx.h₂ 1 ⊞ single p 2) (single r 1) := by
  have c2 : Can G (single ctx.h₂ 1 ⊞ single p 2) (single ctx.h₂ 2) :=
    ((Can.refl (single ctx.h₂ 1)).add (Can.move ph)).less fun u => by by_cases e : u = ctx.h₂ <;> simp [addBoard, single, e]
  have cv : Can G (single ctx.h₂ 2) (single v 1) := Can.move hv
  exact (((c2.trans cv).left (onSet Q)).more fun u => by simp only [addBoard]; omega).trans
    ((hr.can nr).more fun u => by simp only [addBoard]; omega)

/-- **Helper 1 (`closed_two_hubs_no_s` — Cut A-in):**
    Any region `R` disjoint from `{r, d₁, d₂, h₁, h₂}` with `s ∈ R` and `N(R) ⊆ {h₁, h₂}` delivers `2` to `r`! -/
theorem closed_two_hubs_no_s {R : V → Prop}
    (sub : ∀ v, R v → v ≠ r ∧ v ≠ ctx.d₁ ∧ v ≠ ctx.d₂ ∧ v ≠ ctx.h₁ ∧ v ≠ ctx.h₂)
    (hs : R ctx.s) (ex : ∀ a b, R a → G.adj a b → ¬ R b → b = ctx.h₁ ∨ b = ctx.h₂) :
    Delivers G E r 2 := by
  classical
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
  have hRsub : ∀ v, R v → v ≠ r ∧ ¬ Z v := fun v hv => by
    refine ⟨(sub v hv).1, ?_⟩
    rintro (rfl | rfl | rfl | rfl)
    · exact (sub _ hv).2.1 rfl
    · exact (sub _ hv).2.2.1 rfl
    · exact (sub _ hv).2.2.2.1 rfl
    · exact (sub _ hv).2.2.2.2 rfl
  obtain ⟨z, hz, ⟨u, hu, uz⟩, hzr | ⟨v, ov, zv, hreach⟩⟩ :=
    escape_of_three_pairs ctx.up hZr hZ5 hRsub hs fun a b ha ab nb =>
      (ex a b ha ab nb).elim (fun e => .inr (.inr (.inl e))) (fun e => .inr (.inr (.inr e)))
  · rcases ex u z hu uz fun hzR => (hRsub z hzR).2 hz with ez | ez
    · exact absurd (ez ▸ hzr) ctx.h₁_nr
    · exact absurd (ez ▸ hzr) ctx.h₂_nr
  · let O_Z : V → Prop := fun t => t ≠ r ∧ ¬ Z t
    let O_out : V → Prop := fun t => O_Z t ∧ ¬ R t
    have nRr : ¬ R r := fun hr => (sub r hr).1 rfl
    have hreach_out : ReachR G r O_out v := by
      obtain ⟨w, jw, wr⟩ := hreach
      have stay : ∀ t, Join G O_Z v t → ¬ R t := fun t jt rt => by
        have hRw : R w := (jt.symm.trans jw).stay rt fun a b ha ab ob =>
          Classical.byContradiction fun nb => (ex a b ha ab nb).elim
            (fun e => ob.2 (.inr (.inr (.inl e)))) (fun e => ob.2 (.inr (.inr (.inr e))))
        rcases ex w r hRw wr nRr with e | e
        · exact ctx.h₁r e.symm
        · exact ctx.h₂r e.symm
      have lift : ∀ {t}, (jt : Join G O_Z v t) → Join G O_out v t := by
        intro t jt
        induction jt with
        | refl _ => exact .refl ⟨ov, stay v (.refl ov)⟩
        | @tail a b j' ab ob ih => exact ih.tail ab ⟨ob, stay b (j'.tail ab ob)⟩
      exact ⟨w, lift jw, wr⟩
    have sub_out : ∀ t, O_out t → ctx.Od t ∧ t ≠ ctx.h₁ ∧ t ≠ ctx.h₂ := fun t ⟨⟨tr, nzt⟩, nrt⟩ =>
      ⟨⟨tr, fun e => nzt (.inl e), fun e => nzt (.inr (.inl e)), fun e => nrt (e ▸ hs)⟩,
       fun e => nzt (.inr (.inr (.inl e))), fun e => nzt (.inr (.inr (.inr e)))⟩
    rcases ex u z hu uz fun hzR => (hRsub z hzR).2 hz with ez | ez
    · rw [ez] at zv
      obtain ⟨t, jt, th₂⟩ := cut_two_reach ctx.conn hs nRr ctx.h₁r (fun a b ha ab nb => (ex a b ha ab nb).symm)
      have w1 := ctx.win_h₁_path ctx.a₁h₁ zv hreach_out (fun h => h.1.1 rfl)
      have w2 := ctx.win_h₂_three jt th₂ (fun h => (sub _ h).2.2.2.2 rfl)
      refine ctx.wins_of_split (fun w => ?_) w1 w2
      have hle := ctx.le_E_parts (P₁ := fun t => O_out t ∨ t = ctx.h₁)
        (P₂ := fun t => (R t ∧ t ≠ ctx.s) ∨ t = ctx.h₂)
        (fun t ht => ht.elim (fun h => (sub_out t h).1) (fun e => e ▸ ctx.h₁_od))
        (fun t ht => ht.elim (fun h => ⟨(sub t h.1).1, (sub t h.1).2.1, (sub t h.1).2.2.1, h.2⟩) (fun e => e ▸ ctx.h₂_od))
        (fun t ht h2 => ht.elim
          (fun h => h2.elim (fun r' => h.2 r'.1) (fun e => (sub_out t h).2.2 e))
          (fun e => h2.elim (fun r' => (sub t r'.1).2.2.2.1 e) (fun e2 => ctx.h₁₂ (e.symm.trans e2)))) w
      have hon1 : onSet O_out w + single ctx.h₁ 1 w ≤ onSet (fun t => O_out t ∨ t = ctx.h₁) w := by
        by_cases ow : O_out w
        · simp [onSet, single, ow, (sub_out w ow).2.1]
        · by_cases eh : w = ctx.h₁
          · subst w; simp [onSet, single, ow]
          · simp [onSet, single, ow, eh]
      have hon2 : onSet (fun t => R t ∧ t ≠ ctx.s) w + single ctx.h₂ 1 w ≤
          onSet (fun t => (R t ∧ t ≠ ctx.s) ∨ t = ctx.h₂) w := by
        by_cases rw' : R w ∧ w ≠ ctx.s
        · simp [onSet, single, rw', (sub w rw'.1).2.2.2.2]
        · by_cases eh : w = ctx.h₂
          · subst w; simp [onSet, single, rw']
          · simp [onSet, single, rw', eh]
      simp only [addBoard] at *; omega
    · rw [ez] at zv
      obtain ⟨t, jt, th₁⟩ := cut_two_reach ctx.conn hs nRr ctx.h₂r ex
      have w1 := ctx.win_h₂_path ctx.a₂h₂ zv hreach_out (fun h => h.1.1 rfl)
      have w2 := ctx.win_h₁_three jt th₁ (fun h => (sub _ h).2.2.2.1 rfl)
      refine ctx.wins_of_split (fun w => ?_) w1 w2
      have hle := ctx.le_E_parts (P₁ := fun t => O_out t ∨ t = ctx.h₂)
        (P₂ := fun t => (R t ∧ t ≠ ctx.s) ∨ t = ctx.h₁)
        (fun t ht => ht.elim (fun h => (sub_out t h).1) (fun e => e ▸ ctx.h₂_od))
        (fun t ht => ht.elim (fun h => ⟨(sub t h.1).1, (sub t h.1).2.1, (sub t h.1).2.2.1, h.2⟩) (fun e => e ▸ ctx.h₁_od))
        (fun t ht h2 => ht.elim
          (fun h => h2.elim (fun r' => h.2 r'.1) (fun e => (sub_out t h).2.1 e))
          (fun e => h2.elim (fun r' => (sub t r'.1).2.2.2.2 e) (fun e1 => ctx.h₁₂ (e1.symm.trans e)))) w
      have hon1 : onSet O_out w + single ctx.h₂ 1 w ≤ onSet (fun t => O_out t ∨ t = ctx.h₂) w := by
        by_cases ow : O_out w
        · simp [onSet, single, ow, (sub_out w ow).2.2]
        · by_cases eh : w = ctx.h₂
          · subst w; simp [onSet, single, ow]
          · simp [onSet, single, ow, eh]
      have hon2 : onSet (fun t => R t ∧ t ≠ ctx.s) w + single ctx.h₁ 1 w ≤
          onSet (fun t => (R t ∧ t ≠ ctx.s) ∨ t = ctx.h₁) w := by
        by_cases rw' : R w ∧ w ≠ ctx.s
        · simp [onSet, single, rw', (sub w rw'.1).2.2.2.1]
        · by_cases eh : w = ctx.h₁
          · subst w; simp [onSet, single, rw']
          · simp [onSet, single, rw', eh]
      simp only [addBoard] at *; omega

/-- **Helper 2 (`case_d₁_h₂` — Cut C):**
    `R` disjoint from `{r, d₁, d₂, h₂}` with `a₁, b₁, a₂, b₂, s, h₁ ∈ R` and `N(R) ⊆ {d₁, h₂}` delivers `2` to `r`! -/
theorem case_d₁_h₂ {R : V → Prop}
    (sub : ∀ v, R v → v ≠ r ∧ v ≠ ctx.d₁ ∧ v ≠ ctx.d₂ ∧ v ≠ ctx.h₂)
    (ex : ∀ a b, R a → G.adj a b → ¬ R b → b = ctx.d₁ ∨ b = ctx.h₂)
    (ha₁ : R ctx.a₁) (hb₁ : R ctx.b₁) (ha₂ : R ctx.a₂) (hb₂ : R ctx.b₂) (hs : R ctx.s) (hh₁ : R ctx.h₁) :
    Delivers G E r 2 := by
  classical
  let O_out : V → Prop := fun v => ctx.Od v ∧ ¬ R v ∧ v ≠ ctx.h₂
  have nRr : ¬ R r := fun h => (sub r h).1 rfl
  have hR_no_r : ∀ v, R v → ¬ G.adj v r := fun v hv vr => by
    rcases ex v r hv vr nRr with e | e
    · exact ctx.d₁_ne_r e.symm
    · exact ctx.h₂r e.symm
  by_cases h2_esc : ∃ v, O_out v ∧ G.adj ctx.h₂ v ∧ ReachR G r O_out v
  · obtain ⟨v, ov, hv, hreach⟩ := h2_esc
    have w1 := ctx.win_h₂_path ctx.a₂h₂ hv hreach (fun h => h.1.1 rfl)
    obtain ⟨t, jt, td₁⟩ := cut_two_reach ctx.conn hs nRr ctx.h₂r ex
    let R0 : V → Prop := fun u => R u ∧ u ≠ ctx.h₁
    by_cases hit : ∃ u, Join G R0 ctx.s u ∧ G.adj u ctx.h₁
    · obtain ⟨u, ju, uh₁⟩ := hit
      have w2 := ctx.win_h₁_three ju uh₁ (fun h => h.2 rfl)
      refine ctx.wins_of_split (fun w => ?_) w1 w2
      have hle := ctx.le_E_parts (P₁ := fun t => O_out t ∨ t = ctx.h₂) (P₂ := fun t => R t ∧ t ≠ ctx.s)
        (fun t ht => ht.elim (fun h => h.1) (fun e => e ▸ ctx.h₂_od))
        (fun t ht => ⟨(sub t ht.1).1, (sub t ht.1).2.1, (sub t ht.1).2.2.1, ht.2⟩)
        (fun t ht hr' => ht.elim (fun h => h.2.1 hr'.1) (fun e => (sub t hr'.1).2.2.2 e)) w
      have hon1 : onSet O_out w + single ctx.h₂ 1 w ≤ onSet (fun t => O_out t ∨ t = ctx.h₂) w := by
        by_cases ow : O_out w
        · simp [onSet, single, ow, ow.2.2]
        · by_cases eh : w = ctx.h₂
          · subst w; simp [onSet, single, ow]
          · simp [onSet, single, ow, eh]
      have hon2 : onSet (fun t => R0 t ∧ t ≠ ctx.s) w + single ctx.h₁ 1 w ≤ onSet (fun t => R t ∧ t ≠ ctx.s) w := by
        by_cases eh : w = ctx.h₁
        · subst w; simp [onSet, single, R0, hh₁, ctx.sh₁.symm]
        · by_cases r0 : R0 w ∧ w ≠ ctx.s
          · simp [onSet, single, R0, eh, r0, r0.1.1, r0.2]
          · simp [onSet, single, eh, r0]
      simp only [addBoard] at *; omega
    · have lift : ∀ {u}, (ju : Join G R ctx.s u) → Join G R0 ctx.s u := by
        intro u ju
        induction ju with
        | refl _ => exact .refl ⟨hs, ctx.sh₁⟩
        | @tail a b j' ab rb ih =>
          have bh1 : b ≠ ctx.h₁ := fun e => hit ⟨a, ih, e ▸ ab⟩
          exact ih.tail ab ⟨rb, bh1⟩
      have c_s : Can G (onSet (fun t => R0 t ∧ t ≠ ctx.s) ⊞ single ctx.s 2) (single ctx.d₁ 1) :=
        ctx.send_from_s (lift jt) td₁ (fun h => (sub _ h.1).2.1 rfl)
      have c_a1 : Can G (single ctx.a₁ 2 ⊞ single ctx.h₁ 1) (single ctx.d₁ 1) :=
        LeafFiveProof.can_half_door ctx.a₁h₁ ctx.hd₁
      have w2 : Can G (onSet (fun t => R0 t ∧ t ≠ ctx.s) ⊞ single ctx.h₁ 1 ⊞ single ctx.s 2 ⊞ single ctx.a₁ 2) (single r 1) :=
        (LeafFiveProof.can_join_door ctx.d₁r c_s c_a1).more fun w => by simp only [addBoard]; omega
      refine ctx.wins_of_split (fun w => ?_) w1 w2
      have hle := ctx.le_E_parts (P₁ := fun t => O_out t ∨ t = ctx.h₂) (P₂ := fun t => R t ∧ t ≠ ctx.s)
        (fun t ht => ht.elim (fun h => h.1) (fun e => e ▸ ctx.h₂_od))
        (fun t ht => ⟨(sub t ht.1).1, (sub t ht.1).2.1, (sub t ht.1).2.2.1, ht.2⟩)
        (fun t ht hr' => ht.elim (fun h => h.2.1 hr'.1) (fun e => (sub t hr'.1).2.2.2 e)) w
      have hon1 : onSet O_out w + single ctx.h₂ 1 w ≤ onSet (fun t => O_out t ∨ t = ctx.h₂) w := by
        by_cases ow : O_out w
        · simp [onSet, single, ow, ow.2.2]
        · by_cases eh : w = ctx.h₂
          · subst w; simp [onSet, single, ow]
          · simp [onSet, single, ow, eh]
      have hon2 : onSet (fun t => R0 t ∧ t ≠ ctx.s) w + single ctx.h₁ 1 w ≤ onSet (fun t => R t ∧ t ≠ ctx.s) w := by
        by_cases eh : w = ctx.h₁
        · subst w; simp [onSet, single, R0, hh₁, ctx.sh₁.symm]
        · by_cases r0 : R0 w ∧ w ≠ ctx.s
          · simp [onSet, single, R0, eh, r0, r0.1.1, r0.2]
          · simp [onSet, single, eh, r0]
      simp only [addBoard] at *; omega
  · -- `h₂` does NOT reach `r` via `O_out`! Route `{a₁ (1), b₁ (1), s (1)}` in `R` (`Pass = R \ {s}`) to `{d₁ (2), h₂ (1)}` (`k = 3`)!
    let sup1 : V → Nat := fun v => (if v = ctx.a₁ then 1 else 0) + (if v = ctx.b₁ then 1 else 0) + (if v = ctx.s then 1 else 0)
    let Pass1 : V → Prop := fun v => R v ∧ v ≠ ctx.s
    let Sink1 : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.h₂
    have hsup10 : ∀ v, Sink1 v → sup1 v = 0 := by
      rintro v (rfl | rfl)
      · simp [sup1, ctx.a₁_ne.2.1.symm, ctx.b₁_ne.2.1.symm, ctx.sd₁.symm]
      · simp [sup1, ctx.a₁_ne.2.2.2.2.symm, ctx.b₁_ne.2.2.2.2.symm, ctx.sh₂.symm]
    rcases menger_cap (G := G) sup1 (fun w => if w = ctx.d₁ then 2 else 1) Pass1 Sink1 3 hsup10 with
        ⟨m, madj, mstop, mhit, mcap, mbal⟩ | ⟨X, nX, sm⟩
    · have hcan := can_of_menger_cap (B := onSet Pass1 ⊞ (fun v => 2 * sup1 v)) madj mstop mbal fun v hv => by
        by_cases pv : Pass1 v
        · simp only [if_pos pv, addBoard, onSet]; omega
        · simp only [if_neg pv, addBoard, onSet]; omega
      have hit : into G m ctx.d₁ + into G m ctx.h₂ = 3 := by
        have eq := total_add G.verts (fun v => if v = ctx.d₁ then into G m ctx.d₁ else 0)
          (fun v => if v = ctx.h₂ then into G m ctx.h₂ else 0)
        rw [total_ite_eq G.nodup (G.complete ctx.d₁), total_ite_eq G.nodup (G.complete ctx.h₂)] at eq
        have eq2 : total G.verts (fun v => if Sink1 v then into G m v else 0) = into G m ctx.d₁ + into G m ctx.h₂ := by
          rw [← eq]; refine total_congr fun v _ => ?_
          by_cases e1 : v = ctx.d₁
          · subst v; simp [Sink1, ctx.h₂d₁.symm]
          · by_cases e2 : v = ctx.h₂
            · subst v; simp [Sink1, ctx.h₂d₁]
            · simp [Sink1, e1, e2]
        rw [← eq2]; exact (total_congr fun v _ => by by_cases e : Sink1 v <;> simp [e]).trans mhit
      have cd1 : into G m ctx.d₁ ≤ 2 := by have := mcap ctx.d₁ (.inl rfl); simp at this; exact this
      have ch2 : into G m ctx.h₂ ≤ 1 := by have := mcap ctx.h₂ (.inr rfl); simp [ctx.h₂d₁] at this; exact this
      have hd1_2 : into G m ctx.d₁ = 2 := by omega
      have hh2_1 : into G m ctx.h₂ = 1 := by omega
      have w_d1 : Can G (single ctx.d₁ 2) (single r 1) := Can.move ctx.d₁r
      have w_h2 : Can G (single ctx.h₂ 2 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2) (single r 1) := by
        have c1 : Can G (single ctx.h₂ 2 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2) (single ctx.h₂ 4) :=
          (((Can.refl (single ctx.h₂ 2)).add (Can.move ctx.a₂h₂)).add (Can.move ctx.b₂h₂)).less fun v => by
            by_cases e : v = ctx.h₂ <;> simp [addBoard, single, e]
        exact c1.trans (Can.deliver.2 (hub_four_delivers ctx.hd₂ ctx.d₂r))
      have c_end : Can G (single ctx.h₂ 1 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2 ⊞
          (fun v => if Sink1 v then (onSet Pass1 ⊞ (fun u => 2 * sup1 u)) v + into G m v else 0)) (single r 2) := by
        refine ((w_d1.add w_h2).more fun v => ?_).less fun v => by by_cases vr : v = r <;> simp [addBoard, single, vr]
        by_cases e1 : v = ctx.d₁
        · subst v; simp [addBoard, single, Sink1, ctx.h₂d₁.symm, hd1_2]; omega
        · by_cases e2 : v = ctx.h₂
          · subst v; simp [addBoard, single, Sink1, ctx.h₂d₁, hh2_1]; omega
          · simp [addBoard, single, Sink1, e1, e2]
      refine Can.deliver.1 (((hcan.left (single ctx.h₂ 1 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2)).trans
        (c_end.more fun v => by by_cases sv : Sink1 v <;> simp only [addBoard, sv, if_pos, if_neg] <;> omega)).more fun v => ?_)
      have hle := ctx.le_E_parts (P₁ := Pass1) (P₂ := fun t => t = ctx.h₂)
        (fun t ht => ⟨(sub t ht.1).1, (sub t ht.1).2.1, (sub t ht.1).2.2.1, ht.2⟩)
        (fun _ e => e ▸ ctx.h₂_od) (fun t ht e => (sub t ht.1).2.2.2 e) v
      have hon : onSet (fun t => t = ctx.h₂) v = single ctx.h₂ 1 v := by by_cases e : v = ctx.h₂ <;> simp [onSet, single, e]
      have h2s : 2 * sup1 v = single ctx.a₁ 2 v + single ctx.b₁ 2 v + single ctx.s 2 v := by
        unfold sup1 single
        have f : ∀ (p : Prop) [Decidable p], 2 * (if p then 1 else 0) = if p then 2 else 0 := fun p _ => by split <;> rfl
        rw [Nat.mul_add, Nat.mul_add, f, f, f]
      simp only [addBoard] at *; omega
    · exfalso
      have nXd1 : ¬ X ctx.d₁ := fun h => nX ctx.d₁ h (.inl rfl)
      have nXh2 : ¬ X ctx.h₂ := fun h => nX ctx.h₂ h (.inr rfl)
      let X' : V → Prop := fun v => R v ∧ X v
      have hsup1_eq : total G.verts (fun v => if ¬ X v then sup1 v else 0) =
          (if ¬ X ctx.a₁ then 1 else 0) + (if ¬ X ctx.b₁ then 1 else 0) + (if ¬ X ctx.s then 1 else 0) := by
        have eq1 : total G.verts (fun v => if ¬ X v then sup1 v else 0) =
            total G.verts (fun v =>
              (if v = ctx.a₁ then (if ¬ X ctx.a₁ then 1 else 0) else 0) +
              (if v = ctx.b₁ then (if ¬ X ctx.b₁ then 1 else 0) else 0) +
              (if v = ctx.s then (if ¬ X ctx.s then 1 else 0) else 0)) := by
          refine total_congr fun v _ => ?_
          unfold sup1
          by_cases xv : X v
          · rw [if_neg (fun h => h xv)]
            have h : ∀ y, (if v = y then if ¬ X y then 1 else 0 else 0) = 0 := fun y => by
              by_cases e : v = y
              · subst e; simp [xv]
              · simp [e]
            rw [h, h, h]
          · rw [if_pos xv]
            have h : ∀ y, (if v = y then if ¬ X y then 1 else 0 else 0) = if v = y then 1 else 0 := fun y => by
              by_cases e : v = y
              · subst e; simp [xv]
              · simp [e]
            rw [h, h, h]
        rw [eq1, total_add, total_add, total_ite_eq G.nodup (G.complete ctx.a₁),
          total_ite_eq G.nodup (G.complete ctx.b₁), total_ite_eq G.nodup (G.complete ctx.s)]
      let CostX : V → Nat := fun w => if ¬ X w ∧ ∃ u, X u ∧ G.adj u w then
        (if Sink1 w then (if w = ctx.d₁ then 2 else 1) else if Pass1 w then 1 else 0) else 0
      have hsm : total G.verts (fun v => if ¬ X v then sup1 v else 0) + total G.verts CostX ≤ 2 :=
        add_lt_of_eq_ep
          (total_congr fun v _ => by by_cases c : ¬ X v <;> simp [c])
          (total_congr fun w _ => by
            dsimp only [CostX]
            by_cases c1 : ¬ X w ∧ ∃ u, X u ∧ G.adj u w
            · rw [if_pos c1, if_pos c1]
              by_cases c2 : Sink1 w
              · rw [if_pos c2, if_pos c2]
              · rw [if_neg c2, if_neg c2]
                by_cases c3 : Pass1 w <;> simp [c3]
            · rw [if_neg c1, if_neg c1]) sm
      let Sx : V → Prop := fun w => ¬ X w ∧ Pass1 w ∧ ∃ u, X u ∧ G.adj u w
      have hSx_le : sites G Sx + (if ∃ u, X u ∧ G.adj u ctx.d₁ then 2 else 0) +
          (if ∃ u, X u ∧ G.adj u ctx.h₂ then 1 else 0) ≤ total G.verts CostX := by
        have := total_le_total (xs := G.verts)
          (f := fun w => (if Sx w then 1 else 0) +
            (if w = ctx.d₁ then (if ∃ u, X u ∧ G.adj u ctx.d₁ then 2 else 0) else 0) +
            (if w = ctx.h₂ then (if ∃ u, X u ∧ G.adj u ctx.h₂ then 1 else 0) else 0))
          (g := CostX) fun w _ => by
            by_cases e1 : w = ctx.d₁
            · subst w
              have ns : ¬ Sx ctx.d₁ := fun h => (sub _ h.2.1.1).2.1 rfl
              rw [if_neg ns, if_pos rfl, if_neg ctx.h₂d₁.symm]
              by_cases hex : ∃ u, X u ∧ G.adj u ctx.d₁
              · rw [if_pos hex]; dsimp only [CostX]
                rw [if_pos ⟨nXd1, hex⟩, if_pos (Or.inl rfl : Sink1 ctx.d₁), if_pos rfl]; omega
              · rw [if_neg hex]; omega
            · by_cases e2 : w = ctx.h₂
              · subst w
                have ns : ¬ Sx ctx.h₂ := fun h => (sub _ h.2.1.1).2.2.2 rfl
                rw [if_neg ns, if_neg e1, if_pos rfl]
                by_cases hex : ∃ u, X u ∧ G.adj u ctx.h₂
                · rw [if_pos hex]; dsimp only [CostX]
                  rw [if_pos ⟨nXh2, hex⟩, if_pos (Or.inr rfl : Sink1 ctx.h₂), if_neg ctx.h₂d₁]; omega
                · rw [if_neg hex]; omega
              · simp only [if_neg e1, if_neg e2, Nat.add_zero]
                by_cases hsx : Sx w
                · rw [if_pos hsx]; dsimp only [CostX]
                  have nSw : ¬ Sink1 w := by rintro (rfl | rfl); exact e1 rfl; exact e2 rfl
                  rw [if_pos ⟨hsx.1, hsx.2.2⟩, if_neg nSw, if_pos hsx.2.1]; omega
                · rw [if_neg hsx]; omega
        rw [total_add, total_add, ← sites_eq_total_ep, total_ite_eq G.nodup (G.complete ctx.d₁),
          total_ite_eq G.nodup (G.complete ctx.h₂)] at this
        exact this
      have hhas : X' ctx.a₁ ∨ X' ctx.b₁ ∨ X' ctx.s := by
        by_cases h1 : X ctx.a₁; · exact .inl ⟨ha₁, h1⟩
        by_cases h2 : X ctx.b₁; · exact .inr (.inl ⟨hb₁, h2⟩)
        by_cases h3 : X ctx.s; · exact .inr (.inr ⟨hs, h3⟩)
        rw [if_pos h1, if_pos h2, if_pos h3] at hsup1_eq; omega
      obtain ⟨x₀, hx₀⟩ : ∃ x₀, X' x₀ := by rcases hhas with h | h | h <;> exact ⟨_, h⟩
      have nd1X : ¬ ∃ u, X u ∧ G.adj u ctx.d₁ := fun hd1 => by
        rw [if_pos hd1] at hSx_le
        have hsX : X ctx.s := Classical.byContradiction fun h => by rw [if_pos h] at hsup1_eq; omega
        have nh2X : ¬ ∃ u, X u ∧ G.adj u ctx.h₂ := fun h => by rw [if_pos h] at hSx_le; omega
        have hS0 : sites G Sx = 0 := by omega
        refine ctx.no_one_exit (W := X') (x₀ := x₀) (u := ctx.d₁) hx₀ (fun h => nRr h.1) ctx.d₁_ne_r fun a b ha ab nb => ?_
        by_cases rb : R b
        · exfalso
          have bs : b ≠ ctx.s := fun e => nb ⟨rb, e ▸ hsX⟩
          have := sites_drop (G := G) (p := Sx) (a := b) ⟨fun xb => nb ⟨rb, xb⟩, ⟨rb, bs⟩, a, ha.2, ab⟩; omega
        · exact (ex a b ha.1 ab rb).resolve_right fun e => nh2X ⟨a, ha.2, e ▸ ab⟩
      rw [if_neg nd1X] at hSx_le
      let B : V → Prop := fun w => Sx w ∨ (¬ X ctx.s ∧ w = ctx.s)
      have hB_le : sites G B ≤ 2 := by
        dsimp only [B]
        have s1 := sites_or (G := G) Sx (fun w => ¬ X ctx.s ∧ w = ctx.s)
        by_cases hxs : X ctx.s
        · have z : sites G (fun w => ¬ X ctx.s ∧ w = ctx.s) = 0 :=
            total_zero_of_all_zero fun w _ => by simp [hxs]
          omega
        · rw [if_pos hxs] at hsup1_eq
          have s2 : sites G (fun w => ¬ X ctx.s ∧ w = ctx.s) ≤ 1 := by
            have := sites_mono (G := G) (p := fun w => ¬ X ctx.s ∧ w = ctx.s) (q := fun w => w = ctx.s) (fun _ h => h.2)
            rw [sites_eq] at this; exact this
          omega
      let Z : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₂ ∨ B v
      have hZr : ¬ Z r := by
        rintro (e | e | e | hb)
        · exact ctx.d₁_ne_r e.symm
        · exact ctx.d₂_ne_r e.symm
        · exact ctx.h₂r e.symm
        · rcases hb with hsx | ⟨_, e⟩
          · exact nRr hsx.2.1.1
          · exact ctx.sr e.symm
      have hZ5 : sites G Z ≤ 5 := by
        change sites G (fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₂ ∨ B v) ≤ 5
        have s1 := sites_or (G := G) (fun v => v = ctx.d₁) (fun v => v = ctx.d₂ ∨ v = ctx.h₂ ∨ B v)
        have s2 := sites_or (G := G) (fun v => v = ctx.d₂) (fun v => v = ctx.h₂ ∨ B v)
        have s3 := sites_or (G := G) (fun v => v = ctx.h₂) B
        simp only [sites_eq] at s1 s2 s3; omega
      have hX'sub : ∀ v, X' v → v ≠ r ∧ ¬ Z v := fun v hv => by
        refine ⟨(sub v hv.1).1, ?_⟩
        rintro (rfl | rfl | rfl | hb)
        · exact (sub _ hv.1).2.1 rfl
        · exact (sub _ hv.1).2.2.1 rfl
        · exact (sub _ hv.1).2.2.2 rfl
        · rcases hb with hsx | ⟨nxs, rfl⟩
          · exact hsx.1 hv.2
          · exact nxs hv.2
      obtain ⟨z, hz, ⟨u, hu, uz⟩, hzr | ⟨v, ov, zv, ⟨w, jw, wr⟩⟩⟩ :=
        escape_of_three_pairs ctx.up hZr hZ5 hX'sub hx₀ fun a b ha ab nb => by
          by_cases rb : R b
          · by_cases bs : b = ctx.s
            · subst b; exact .inr (.inr (.inr (.inr ⟨fun xs => nb ⟨rb, xs⟩, rfl⟩)))
            · exact .inr (.inr (.inr (.inl ⟨fun xb => nb ⟨rb, xb⟩, ⟨rb, bs⟩, a, ha.2, ab⟩)))
          · rcases ex a b ha.1 ab rb with rfl | rfl
            · exact absurd ⟨a, ha.2, ab⟩ nd1X
            · exact .inr (.inr (.inl rfl))
      · by_cases rz : R z
        · exact hR_no_r z rz hzr
        · rcases ex u z hu.1 uz rz with rfl | rfl
          · exact nd1X ⟨u, hu.2, uz⟩
          · exact ctx.h₂_nr hzr
      · by_cases rv : R v
        · have rw' : R w := jw.stay rv fun a b ha ab ob => Classical.byContradiction fun nb => by
            rcases ex a b ha ab nb with rfl | rfl
            · exact ob.2 (.inl rfl)
            · exact ob.2 (.inr (.inr (.inl rfl)))
          exact hR_no_r w rw' wr
        · have nRz : ¬ R z := fun rz => by
            rcases ex z v rz zv rv with rfl | rfl
            · exact ov.2 (.inl rfl)
            · exact ov.2 (.inr (.inr (.inl rfl)))
          have zh2 : z = ctx.h₂ := (ex u z hu.1 uz nRz).resolve_left fun e => nd1X ⟨u, hu.2, e ▸ uz⟩
          rw [zh2] at zv
          have nRw : ¬ R w := fun rw' => hR_no_r w rw' wr
          rcases jw.suffix_out (P := R) nRw with ⟨_, j'⟩ | ⟨p, c, _, rp, pc, jc⟩
          · refine h2_esc ⟨v, ⟨?_, rv, fun e => ov.2 (.inr (.inr (.inl e)))⟩, zv, ⟨w, j'.mono fun t ht => ?_, wr⟩⟩
            · refine ⟨ov.1, fun e => ov.2 (.inl e), fun e => ov.2 (.inr (.inl e)), fun e => rv (e ▸ hs)⟩
            · exact ⟨⟨ht.1.1, fun e => ht.1.2 (.inl e), fun e => ht.1.2 (.inr (.inl e)), fun e => ht.2 (e ▸ hs)⟩,
                ht.2, fun e => ht.1.2 (.inr (.inr (.inl e)))⟩
          · rcases ex p c rp pc jc.first.2 with rfl | rfl
            · exact jc.first.1.2 (.inl rfl)
            · exact jc.first.1.2 (.inr (.inr (.inl rfl)))

/-- **Helper 3a (`cross_s_out`):** If `R` is disjoint from `{r, d₁, d₂, h₁, h₂, s}` with `a₁, b₁, a₂, b₂ ∈ R`,
    `N(R) ⊆ {h₁, h₂, s}`, and `p₂ ∈ {a₂, b₂}` reaches `h₁` inside `R`, then `Delivers G E r 2`. -/
theorem cross_s_out {R : V → Prop}
    (sub : ∀ v, R v → ctx.Od v ∧ v ≠ ctx.h₁ ∧ v ≠ ctx.h₂)
    (ex : ∀ a b, R a → G.adj a b → ¬ R b → b = ctx.h₁ ∨ b = ctx.h₂ ∨ b = ctx.s)
    (ha₁ : R ctx.a₁) (hb₁ : R ctx.b₁) (ha₂ : R ctx.a₂) (hb₂ : R ctx.b₂)
    {p₂ q₂ : V} (hperm : ∀ v, single p₂ 2 v + single q₂ 2 v = single ctx.a₂ 2 v + single ctx.b₂ 2 v)
    (q₂h₂ : G.adj q₂ ctx.h₂) (hcross : ∃ t, Join G R p₂ t ∧ G.adj t ctx.h₁) :
    Delivers G E r 2 := by
  classical
  have nRr : ¬ R r := fun h => (sub r h).1.1 rfl
  obtain ⟨t2, jt2, t2h1⟩ := hcross
  let Sink : V → Prop := fun v => v = r ∨ v = ctx.d₁ ∨ v = ctx.d₂ ∨ (G.adj v r ∧ 1 ≤ E v)
  let Pass : V → Prop := fun v => ctx.Od v ∧ ¬ R v ∧ v ≠ ctx.h₁ ∧ v ≠ ctx.h₂ ∧ ¬ Sink v
  let supO : V → Nat := fun v => (if v = ctx.h₁ then 2 else 0) + (if v = ctx.h₂ then 1 else 0) + (if v = ctx.s then 1 else 0)
  have hsupO0 : ∀ v, Sink v → supO v = 0 := by
    rintro v (rfl | rfl | rfl | ⟨vr, _⟩)
    · simp [supO, ctx.h₁r.symm, ctx.h₂r.symm, ctx.sr.symm]
    · simp [supO, ctx.h₁_ne_d₁.symm, ctx.h₂d₁.symm, ctx.sd₁.symm]
    · simp [supO, ctx.h₁d₂.symm, ctx.h₂_ne_d₂.symm, ctx.sd₂.symm]
    · have n1 : v ≠ ctx.h₁ := fun e => ctx.h₁_nr (e ▸ vr)
      have n2 : v ≠ ctx.h₂ := fun e => ctx.h₂_nr (e ▸ vr)
      have n3 : v ≠ ctx.s := fun e => ctx.s_nr (e ▸ vr)
      simp [supO, n1, n2, n3]
  let B_out : Board V := onSet (fun v => ctx.Od v ∧ ¬ R v ∧ v ≠ ctx.h₁ ∧ v ≠ ctx.h₂) ⊞
    single ctx.h₁ 4 ⊞ single ctx.h₂ 2 ⊞ single ctx.s 2
  have h_make : Can G E B_out := by
    have c_h1 : Can G (onSet R ⊞ single ctx.h₁ 1 ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2 ⊞ single p₂ 2) (single ctx.h₁ 4) := by
      have c1 := Can.move ctx.a₁h₁
      have c2 := Can.move ctx.b₁h₁
      have c3 : Can G (onSet R ⊞ single p₂ 2) (single ctx.h₁ 1) :=
        (go jt2 t2h1 (fun h => (sub _ h).2.1 rfl)).more fun v => by have := Tri.single_two p₂ v; simp only [addBoard]; omega
      have c0 : Can G (single ctx.h₁ 1) (single ctx.h₁ 1) := Can.refl _
      exact ((((c3.add c0).add c1).add c2).more fun v => by simp only [addBoard]; omega).less fun v => by
        by_cases e : v = ctx.h₁ <;> simp [addBoard, single, e]
    have c_h2 : Can G (single ctx.h₂ 1 ⊞ single q₂ 2) (single ctx.h₂ 2) :=
      ((Can.refl (single ctx.h₂ 1)).add (Can.move q₂h₂)).less fun v => by
        by_cases e : v = ctx.h₂ <;> simp [addBoard, single, e]
    have c_id : Can G (onSet (fun v => ctx.Od v ∧ ¬ R v ∧ v ≠ ctx.h₁ ∧ v ≠ ctx.h₂) ⊞ single ctx.s 2)
        (onSet (fun v => ctx.Od v ∧ ¬ R v ∧ v ≠ ctx.h₁ ∧ v ≠ ctx.h₂) ⊞ single ctx.s 2) := Can.refl _
    refine ((c_id.add (c_h1.add c_h2)).more fun v => ?_).less fun v => by
      simp only [B_out, addBoard]; omega
    have hle := ctx.le_E_parts
      (P₁ := fun t => ctx.Od t ∧ ¬ R t ∧ t ≠ ctx.h₁ ∧ t ≠ ctx.h₂)
      (P₂ := fun t => R t ∨ t = ctx.h₁ ∨ t = ctx.h₂)
      (fun _ h => h.1)
      (fun t ht => ht.elim (fun h => (sub t h).1) (fun h => h.elim (fun e => e ▸ ctx.h₁_od) (fun e => e ▸ ctx.h₂_od)))
      (fun t ht h2 => h2.elim ht.2.1 (fun h => h.elim ht.2.2.1 ht.2.2.2)) v
    have hon : onSet R v + single ctx.h₁ 1 v + single ctx.h₂ 1 v ≤ onSet (fun t => R t ∨ t = ctx.h₁ ∨ t = ctx.h₂) v := by
      by_cases rv : R v
      · simp [onSet, single, rv, (sub v rv).2.1, (sub v rv).2.2]
      · by_cases e1 : v = ctx.h₁
        · subst v; simp [onSet, single, rv, ctx.h₁₂]
        · by_cases e2 : v = ctx.h₂
          · subst v; simp [onSet, single, rv, ctx.h₁₂.symm]
          · simp [onSet, single, rv, e1, e2]
    have hpv := hperm v
    simp only [addBoard] at *; omega
  have hSinkB : ∀ v, Sink v ↔ v = r ∨ v = ctx.d₁ ∨ v = ctx.d₂ ∨ (G.adj v r ∧ 1 ≤ B_out v) := fun v => by
    constructor
    · rintro (rfl | rfl | rfl | ⟨vr, ev⟩)
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · refine .inr (.inr (.inr ⟨vr, ?_⟩))
        have h1 : v ≠ r := fun e => G.irrefl _ (e ▸ vr)
        have h2 : v ≠ ctx.d₁ := fun e => by rw [e, ctx.Ed₁] at ev; omega
        have h3 : v ≠ ctx.d₂ := fun e => by rw [e, ctx.Ed₂] at ev; omega
        have h4 : v ≠ ctx.s := fun e => ctx.s_nr (e ▸ vr)
        have h5 : ¬ R v := fun rv => by
          rcases ex v r rv vr nRr with e | e | e
          · exact ctx.h₁r e.symm
          · exact ctx.h₂r e.symm
          · exact ctx.sr e.symm
        have h6 : v ≠ ctx.h₁ := fun e => ctx.h₁_nr (e ▸ vr)
        have h7 : v ≠ ctx.h₂ := fun e => ctx.h₂_nr (e ▸ vr)
        have ho : ctx.Od v ∧ ¬ R v ∧ v ≠ ctx.h₁ ∧ v ≠ ctx.h₂ := ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩
        simp only [B_out, addBoard, onSet, if_pos ho]; omega
    · rintro (rfl | rfl | rfl | ⟨vr, bv⟩)
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · refine .inr (.inr (.inr ⟨vr, ?_⟩))
        have h4 : v ≠ ctx.s := fun e => ctx.s_nr (e ▸ vr)
        have h6 : v ≠ ctx.h₁ := fun e => ctx.h₁_nr (e ▸ vr)
        have h7 : v ≠ ctx.h₂ := fun e => ctx.h₂_nr (e ▸ vr)
        simp only [B_out, addBoard, single, if_neg h6, if_neg h7, if_neg h4, Nat.add_zero] at bv
        by_cases ho : ctx.Od v ∧ ¬ R v ∧ v ≠ ctx.h₁ ∧ v ≠ ctx.h₂
        · exact ctx.odd_pos ho.1
        · simp only [onSet, if_neg ho] at bv; omega
  let D2 : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂
  have hD2_2 : sites G D2 = 2 := by
    have eq1 : total G.verts (fun v => if D2 v then 1 else 0) =
        total G.verts (fun v => (if v = ctx.d₁ then 1 else 0) + (if v = ctx.d₂ then 1 else 0)) :=
      total_congr fun v _ => by
        by_cases e1 : v = ctx.d₁
        · subst v; simp [D2, ctx.d₁₂]
        · by_cases e2 : v = ctx.d₂
          · subst v; simp [D2, ctx.d₁₂.symm]
          · simp [D2, e1, e2]
    rw [sites_eq_total_ep, eq1, total_add, total_ite_eq G.nodup (G.complete ctx.d₁), total_ite_eq G.nodup (G.complete ctx.d₂)]
  rcases menger_doors (B := B_out) (sup := supO) (Pass := Pass) (D := D2)
      (fun v hv => hv.elim (fun e => e ▸ ctx.d₁r) (fun e => e ▸ ctx.d₂r))
      (fun v hv => by
        rcases hv with rfl | rfl
        · simp [B_out, addBoard, onSet, single, Od, ctx.h₁_ne_d₁.symm, ctx.h₂d₁.symm, ctx.sd₁.symm]
        · simp [B_out, addBoard, onSet, single, Od, ctx.h₁d₂.symm, ctx.h₂_ne_d₂.symm, ctx.sd₂.symm])
      Sink (fun v => by rw [hSinkB v]; simp [D2, or_assoc]) hsupO0
      (fun v hv => by
        have hs : 2 * supO v = single ctx.h₁ 4 v + single ctx.h₂ 2 v + single ctx.s 2 v := by
          unfold supO single
          have f2 : ∀ (p : Prop) [Decidable p], 2 * (if p then 2 else 0) = if p then 4 else 0 := fun p _ => by split <;> rfl
          have f1 : ∀ (p : Prop) [Decidable p], 2 * (if p then 1 else 0) = if p then 2 else 0 := fun p _ => by split <;> rfl
          rw [Nat.mul_add, Nat.mul_add, f2, f1, f1]
        rw [hs]
        by_cases pv : Pass v
        · rw [if_pos pv]
          have ho : ctx.Od v ∧ ¬ R v ∧ v ≠ ctx.h₁ ∧ v ≠ ctx.h₂ := ⟨pv.1, pv.2.1, pv.2.2.1, pv.2.2.2.1⟩
          simp only [B_out, addBoard, onSet, if_pos ho]; omega
        · rw [if_neg pv]; simp only [B_out, addBoard]; omega) with win | ⟨K, nK, small⟩
  · exact Can.deliver.1 (h_make.trans (Can.deliver.2 win))
  · rw [hD2_2] at small
    have nKr : ¬ K r := fun h => nK r h (.inl rfl)
    have nKd1 : ¬ K ctx.d₁ := fun h => nK ctx.d₁ h (.inr (.inl rfl))
    have nKd2 : ¬ K ctx.d₂ := fun h => nK ctx.d₂ h (.inr (.inr (.inl rfl)))
    let CostK : V → Nat := fun w => if ¬ K w ∧ ∃ u, K u ∧ G.adj u w then
      (if Sink w then (if w = r ∨ D2 w then 2 else 1) else if Pass w then 1 else 0) else 0
    have hsm : total G.verts (fun v => if ¬ K v then supO v else 0) + total G.verts CostK ≤ 3 :=
      add_lt_of_eq_ep
        (total_congr fun v _ => by by_cases c : ¬ K v <;> simp [c])
        (total_congr fun w _ => by
          dsimp only [CostK]
          by_cases c1 : ¬ K w ∧ ∃ u, K u ∧ G.adj u w
          · rw [if_pos c1, if_pos c1]
            by_cases c2 : Sink w
            · rw [if_pos c2, if_pos c2]
              by_cases c3 : w = r ∨ D2 w <;> simp [c3]
            · rw [if_neg c2, if_neg c2]
              by_cases c3 : Pass w <;> simp [c3]
          · rw [if_neg c1, if_neg c1]) small
    have hsupO_eq : total G.verts (fun v => if ¬ K v then supO v else 0) =
        (if ¬ K ctx.h₁ then 2 else 0) + (if ¬ K ctx.h₂ then 1 else 0) + (if ¬ K ctx.s then 1 else 0) := by
      have eq1 : total G.verts (fun v => if ¬ K v then supO v else 0) =
          total G.verts (fun v =>
            (if v = ctx.h₁ then (if ¬ K ctx.h₁ then 2 else 0) else 0) +
            (if v = ctx.h₂ then (if ¬ K ctx.h₂ then 1 else 0) else 0) +
            (if v = ctx.s then (if ¬ K ctx.s then 1 else 0) else 0)) := by
        refine total_congr fun v _ => ?_
        unfold supO
        by_cases kv : K v
        · rw [if_neg (fun h => h kv)]
          have h2 : (if v = ctx.h₁ then if ¬ K ctx.h₁ then 2 else 0 else 0) = 0 := by
            by_cases e : v = ctx.h₁
            · subst e; simp [kv]
            · simp [e]
          have h1 : ∀ y, (if v = y then if ¬ K y then 1 else 0 else 0) = 0 := fun y => by
            by_cases e : v = y
            · subst e; simp [kv]
            · simp [e]
          rw [h2, h1, h1]
        · rw [if_pos kv]
          have h2 : (if v = ctx.h₁ then if ¬ K ctx.h₁ then 2 else 0 else 0) = if v = ctx.h₁ then 2 else 0 := by
            by_cases e : v = ctx.h₁
            · subst e; simp [kv]
            · simp [e]
          have h1 : ∀ y, (if v = y then if ¬ K y then 1 else 0 else 0) = if v = y then 1 else 0 := fun y => by
            by_cases e : v = y
            · subst e; simp [kv]
            · simp [e]
          rw [h2, h1, h1]
      rw [eq1, total_add, total_add, total_ite_eq G.nodup (G.complete ctx.h₁),
        total_ite_eq G.nodup (G.complete ctx.h₂), total_ite_eq G.nodup (G.complete ctx.s)]
    have hCost_pos : ∀ w, ¬ K w → (∃ u, K u ∧ G.adj u w) →
        (w = r ∨ w = ctx.d₁ ∨ w = ctx.d₂ → 2 ≤ CostK w) ∧
        (ctx.Od w ∧ ¬ R w ∧ w ≠ ctx.h₁ ∧ w ≠ ctx.h₂ → 1 ≤ CostK w) := fun w nw hex => by
      refine ⟨fun hd => ?_, fun ho => ?_⟩
      · dsimp only [CostK]
        have sw : Sink w := by rcases hd with rfl | rfl | rfl; exact .inl rfl; exact .inr (.inl rfl); exact .inr (.inr (.inl rfl))
        have hw2 : w = r ∨ D2 w := by rcases hd with rfl | rfl | rfl; exact .inl rfl; exact .inr (.inl rfl); exact .inr (.inr rfl)
        rw [if_pos ⟨nw, hex⟩, if_pos sw, if_pos hw2]; omega
      · dsimp only [CostK]; rw [if_pos ⟨nw, hex⟩]
        by_cases sw : Sink w
        · rw [if_pos sw]; split <;> omega
        · rw [if_neg sw, if_pos ⟨ho.1, ho.2.1, ho.2.2.1, ho.2.2.2, sw⟩]; omega
    by_cases kh1 : K ctx.h₁
    · have cd1 : 2 ≤ CostK ctx.d₁ := (hCost_pos ctx.d₁ nKd1 ⟨ctx.h₁, kh1, ctx.hd₁⟩).1 (.inr (.inl rfl))
      have hd1_le := le_total_of_mem (f := CostK) (G.complete ctx.d₁)
      have nKh2 : ¬ K ctx.h₂ := fun kh2 => by
        have cd2 : 2 ≤ CostK ctx.d₂ := (hCost_pos ctx.d₂ nKd2 ⟨ctx.h₂, kh2, ctx.hd₂⟩).1 (.inr (.inr rfl))
        have hsum : CostK ctx.d₁ + CostK ctx.d₂ ≤ total G.verts CostK := by
          have := total_le_total (xs := G.verts)
            (f := fun w => (if w = ctx.d₁ then CostK ctx.d₁ else 0) + (if w = ctx.d₂ then CostK ctx.d₂ else 0))
            (g := CostK) fun w _ => by
              by_cases e1 : w = ctx.d₁
              · subst w; simp [ctx.d₁₂]
              · by_cases e2 : w = ctx.d₂
                · subst w; simp [e1]
                · simp [e1, e2]
          rw [total_add, total_ite_eq G.nodup (G.complete ctx.d₁), total_ite_eq G.nodup (G.complete ctx.d₂)] at this
          exact this
        omega
      rw [if_pos nKh2] at hsupO_eq
      have ks : K ctx.s := Classical.byContradiction fun ns => by rw [if_pos ns] at hsupO_eq; omega
      have zero_other : ∀ w, w ≠ ctx.d₁ → CostK w = 0 := fun w wd1 => by
        have hsum : CostK ctx.d₁ + CostK w ≤ total G.verts CostK := by
          have := total_le_total (xs := G.verts)
            (f := fun u => (if u = ctx.d₁ then CostK ctx.d₁ else 0) + (if u = w then CostK w else 0))
            (g := CostK) fun u _ => by
              by_cases e1 : u = ctx.d₁
              · subst u; simp [wd1.symm]
              · by_cases e2 : u = w
                · subst u; simp [e1]
                · simp [e1, e2]
          rw [total_add, total_ite_eq G.nodup (G.complete ctx.d₁), total_ite_eq G.nodup (G.complete w)] at this
          exact this
        omega
      let R' : V → Prop := fun v => R v ∨ K v
      refine ctx.case_d₁_h₂ (R := R') (fun v hv => hv.elim
          (fun rv => ⟨(sub v rv).1.1, (sub v rv).1.2.1, (sub v rv).1.2.2.1, (sub v rv).2.2⟩)
          (fun kv => ⟨fun e => nKr (e ▸ kv), fun e => nKd1 (e ▸ kv), fun e => nKd2 (e ▸ kv), fun e => nKh2 (e ▸ kv)⟩))
          (fun a b ha ab nb => ?_) (.inl ha₁) (.inl hb₁) (.inl ha₂) (.inl hb₂) (.inr ks) (.inr kh1)
      rcases ha with ra | ka
      · rcases ex a b ra ab (fun rb => nb (.inl rb)) with rfl | rfl | rfl
        · exact absurd (.inr kh1) nb
        · exact .inr rfl
        · exact absurd (.inr ks) nb
      · by_cases bd1 : b = ctx.d₁; · exact .inl bd1
        by_cases bh2 : b = ctx.h₂; · exact .inr bh2
        exfalso
        have nKb : ¬ K b := fun kb => nb (.inr kb)
        have nRb : ¬ R b := fun rb => nb (.inl rb)
        have z := zero_other b bd1
        by_cases br : b = r
        · have := (hCost_pos b nKb ⟨a, ka, ab⟩).1 (.inl br); omega
        by_cases bd2 : b = ctx.d₂
        · have := (hCost_pos b nKb ⟨a, ka, ab⟩).1 (.inr (.inr bd2)); omega
        have bs : b ≠ ctx.s := fun e => nKb (e ▸ ks)
        have bh1 : b ≠ ctx.h₁ := fun e => nKb (e ▸ kh1)
        have := (hCost_pos b nKb ⟨a, ka, ab⟩).2 ⟨⟨br, bd1, bd2, bs⟩, nRb, bh1, bh2⟩; omega
    · rw [if_pos kh1] at hsupO_eq
      have nKh2 : ¬ K ctx.h₂ := fun kh2 => by
        have cd2 : 2 ≤ CostK ctx.d₂ := (hCost_pos ctx.d₂ nKd2 ⟨ctx.h₂, kh2, ctx.hd₂⟩).1 (.inr (.inr rfl))
        have := le_total_of_mem (f := CostK) (G.complete ctx.d₂); omega
      rw [if_pos nKh2] at hsupO_eq
      have ks : K ctx.s := Classical.byContradiction fun ns => by rw [if_pos ns] at hsupO_eq; omega
      have zero_all : ∀ w, CostK w = 0 := fun w => by
        have := le_total_of_mem (f := CostK) (G.complete w); omega
      let R' : V → Prop := fun v => R v ∨ K v
      refine ctx.closed_two_hubs_no_s (R := R') (fun v hv => hv.elim
          (fun rv => ⟨(sub v rv).1.1, (sub v rv).1.2.1, (sub v rv).1.2.2.1, (sub v rv).2.1, (sub v rv).2.2⟩)
          (fun kv => ⟨fun e => nKr (e ▸ kv), fun e => nKd1 (e ▸ kv), fun e => nKd2 (e ▸ kv),
            fun e => kh1 (e ▸ kv), fun e => nKh2 (e ▸ kv)⟩)) (.inr ks) fun a b ha ab nb => ?_
      rcases ha with ra | ka
      · rcases ex a b ra ab (fun rb => nb (.inl rb)) with rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
        · exact absurd (.inr ks) nb
      · by_cases bh1 : b = ctx.h₁; · exact .inl bh1
        by_cases bh2 : b = ctx.h₂; · exact .inr bh2
        exfalso
        have nKb : ¬ K b := fun kb => nb (.inr kb)
        have nRb : ¬ R b := fun rb => nb (.inl rb)
        have z := zero_all b
        by_cases br : b = r
        · have := (hCost_pos b nKb ⟨a, ka, ab⟩).1 (.inl br); omega
        by_cases bd1 : b = ctx.d₁
        · have := (hCost_pos b nKb ⟨a, ka, ab⟩).1 (.inr (.inl bd1)); omega
        by_cases bd2 : b = ctx.d₂
        · have := (hCost_pos b nKb ⟨a, ka, ab⟩).1 (.inr (.inr bd2)); omega
        have bs : b ≠ ctx.s := fun e => nKb (e ▸ ks)
        have := (hCost_pos b nKb ⟨a, ka, ab⟩).2 ⟨⟨br, bd1, bd2, bs⟩, nRb, bh1, bh2⟩; omega

/-- **Helper 3 (`case_h₁_h₂_s_out` — Cut A-out):**
    `R` disjoint from `{r, d₁, d₂, h₁, h₂, s}` holding `a₁, b₁, a₂, b₂` with `N(R) ⊆ {h₁, h₂, s}` delivers `2` to `r`! -/
theorem case_h₁_h₂_s_out {R : V → Prop}
    (sub : ∀ v, R v → ctx.Od v ∧ v ≠ ctx.h₁ ∧ v ≠ ctx.h₂)
    (ex : ∀ a b, R a → G.adj a b → ¬ R b → b = ctx.h₁ ∨ b = ctx.h₂ ∨ b = ctx.s)
    (ha₁ : R ctx.a₁) (hb₁ : R ctx.b₁) (ha₂ : R ctx.a₂) (hb₂ : R ctx.b₂) :
    Delivers G E r 2 := by
  classical
  have nRr : ¬ R r := fun h => (sub r h).1.1 rfl
  have nRs : ¬ R ctx.s := fun h => (sub _ h).1.2.2.2 rfl
  by_cases c1 : ∃ t, Join G R ctx.a₂ t ∧ G.adj t ctx.h₁
  · exact ctx.cross_s_out sub ex ha₁ hb₁ ha₂ hb₂ (fun _ => rfl) ctx.b₂h₂ c1
  by_cases c2 : ∃ t, Join G R ctx.b₂ t ∧ G.adj t ctx.h₁
  · exact ctx.cross_s_out sub ex ha₁ hb₁ ha₂ hb₂ (fun _ => by omega) ctx.a₂h₂ c2
  by_cases c3 : ∃ t, Join G R ctx.a₁ t ∧ G.adj t ctx.h₂
  · exact ctx.swap.cross_s_out
      (fun v hv => ⟨⟨(sub v hv).1.1, (sub v hv).1.2.2.1, (sub v hv).1.2.1, (sub v hv).1.2.2.2⟩, (sub v hv).2.2, (sub v hv).2.1⟩)
      (fun a b ha ab nb => by rcases ex a b ha ab nb with h | h | h; exact .inr (.inl h); exact .inl h; exact .inr (.inr h))
      ha₂ hb₂ ha₁ hb₁ (fun _ => rfl) ctx.b₁h₁ c3
  by_cases c4 : ∃ t, Join G R ctx.b₁ t ∧ G.adj t ctx.h₂
  · exact ctx.swap.cross_s_out
      (fun v hv => ⟨⟨(sub v hv).1.1, (sub v hv).1.2.2.1, (sub v hv).1.2.1, (sub v hv).1.2.2.2⟩, (sub v hv).2.2, (sub v hv).2.1⟩)
      (fun a b ha ab nb => by rcases ex a b ha ab nb with h | h | h; exact .inr (.inl h); exact .inl h; exact .inr (.inr h))
      ha₂ hb₂ ha₁ hb₁ (fun _ => by dsimp [swap]; omega) ctx.a₁h₁ c4
  -- Neither group reaches the other's hub in `R`! So `R₁` (`N ⊆ {h₁, s}`) and `R₂` (`N ⊆ {h₂, s}`) are disjoint!
  let R₁ : V → Prop := fun v => Join G R ctx.a₁ v ∨ Join G R ctx.b₁ v
  let R₂ : V → Prop := fun v => Join G R ctx.a₂ v ∨ Join G R ctx.b₂ v
  have R₁_sub : ∀ v, R₁ v → R v := fun v hv => hv.elim (fun j => j.last) (fun j => j.last)
  have R₂_sub : ∀ v, R₂ v → R v := fun v hv => hv.elim (fun j => j.last) (fun j => j.last)
  have R₁_ex : ∀ a b, R₁ a → G.adj a b → ¬ R₁ b → b = ctx.h₁ ∨ b = ctx.s := fun a b ha ab nb => by
    have nRb : ¬ R b := fun rb => nb (ha.imp (fun j => j.tail ab rb) (fun j => j.tail ab rb))
    rcases ex a b (R₁_sub a ha) ab nRb with rfl | rfl | rfl
    · exact .inl rfl
    · exact absurd (ha.elim (fun j => Or.inl ⟨a, j, ab⟩) (fun j => Or.inr ⟨a, j, ab⟩)) (not_or.2 ⟨c3, c4⟩)
    · exact .inr rfl
  have R₂_ex : ∀ a b, R₂ a → G.adj a b → ¬ R₂ b → b = ctx.h₂ ∨ b = ctx.s := fun a b ha ab nb => by
    have nRb : ¬ R b := fun rb => nb (ha.imp (fun j => j.tail ab rb) (fun j => j.tail ab rb))
    rcases ex a b (R₂_sub a ha) ab nRb with rfl | rfl | rfl
    · exact absurd (ha.elim (fun j => Or.inl ⟨a, j, ab⟩) (fun j => Or.inr ⟨a, j, ab⟩)) (not_or.2 ⟨c1, c2⟩)
    · exact .inl rfl
    · exact .inr rfl
  have disj12 : ∀ v, R₁ v → ¬ R₂ v := fun v h1 h2 => by
    rcases h1 with j1 | j1 <;> rcases h2 with j2 | j2
    · exact c1 ⟨ctx.a₁, j2.trans j1.symm, ctx.a₁h₁⟩
    · exact c2 ⟨ctx.a₁, j2.trans j1.symm, ctx.a₁h₁⟩
    · exact c1 ⟨ctx.b₁, j2.trans j1.symm, ctx.b₁h₁⟩
    · exact c2 ⟨ctx.b₁, j2.trans j1.symm, ctx.b₁h₁⟩
  -- Both `R₁ ∪ {s, h₁}` and `R₂ ∪ {s, h₂}` win using `s(2)`!
  obtain ⟨ts2, jts2, ts2_s⟩ := cut_two_reach ctx.conn (.inl (.refl ha₂)) (fun h => nRr (R₂_sub r h)) ctx.h₂r
    (fun a b ha ab nb => (R₂_ex a b ha ab nb).symm)
  obtain ⟨th2, jth2, th2_h2⟩ := cut_two_reach ctx.conn jts2.last (fun h => nRr (R₂_sub r h)) ctx.sr R₂_ex
  have win_R2_s : Can G (onSet R₂ ⊞ single ctx.h₂ 1 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2 ⊞ single ctx.s 2) (single r 1) := by
    have j_s_h2 : Join G (fun v => R₂ v ∨ v = ctx.s) ctx.s th2 :=
      ((Join.refl (G := G) (P := fun v => R₂ v ∨ v = ctx.s) (Or.inr rfl)).tail (G.symm ts2_s) (Or.inl jts2.last)).trans
        (jth2.mono fun _ h => .inl h)
    have c_s := ctx.send_from_s j_s_h2 th2_h2 (by rintro (h | e); exact (sub _ (R₂_sub _ h)).2.2 rfl; exact ctx.sh₂ e.symm)
    have h4 : Can G (single ctx.h₂ 4) (single r 1) := Can.deliver.2 (hub_four_delivers ctx.hd₂ ctx.d₂r)
    refine ((((c_s.add (Can.refl (single ctx.h₂ 1))).add (Can.move ctx.a₂h₂)).add (Can.move ctx.b₂h₂)).more fun v => ?_).trans
      (h4.more fun v => by by_cases e : v = ctx.h₂ <;> simp [addBoard, single, e])
    have hsub : onSet (fun v => (R₂ v ∨ v = ctx.s) ∧ v ≠ ctx.s) v ≤ onSet R₂ v := by
      by_cases h : R₂ v <;> simp [onSet, h] <;> split <;> omega
    simp only [addBoard]; omega
  obtain ⟨ts1, jts1, ts1_s⟩ := cut_two_reach ctx.conn (.inl (.refl ha₁)) (fun h => nRr (R₁_sub r h)) ctx.h₁r
    (fun a b ha ab nb => (R₁_ex a b ha ab nb).symm)
  obtain ⟨th1, jth1, th1_h1⟩ := cut_two_reach ctx.conn jts1.last (fun h => nRr (R₁_sub r h)) ctx.sr R₁_ex
  have win_R1_s : Can G (onSet R₁ ⊞ single ctx.h₁ 1 ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2 ⊞ single ctx.s 2) (single r 1) := by
    have j_s_h1 : Join G (fun v => R₁ v ∨ v = ctx.s) ctx.s th1 :=
      ((Join.refl (G := G) (P := fun v => R₁ v ∨ v = ctx.s) (Or.inr rfl)).tail (G.symm ts1_s) (Or.inl jts1.last)).trans
        (jth1.mono fun _ h => .inl h)
    have c_s := ctx.send_from_s j_s_h1 th1_h1 (by rintro (h | e); exact (sub _ (R₁_sub _ h)).2.1 rfl; exact ctx.sh₁ e.symm)
    have h4 : Can G (single ctx.h₁ 4) (single r 1) := Can.deliver.2 (hub_four_delivers ctx.hd₁ ctx.d₁r)
    refine ((((c_s.add (Can.refl (single ctx.h₁ 1))).add (Can.move ctx.a₁h₁)).add (Can.move ctx.b₁h₁)).more fun v => ?_).trans
      (h4.more fun v => by by_cases e : v = ctx.h₁ <;> simp [addBoard, single, e])
    have hsub : onSet (fun v => (R₁ v ∨ v = ctx.s) ∧ v ≠ ctx.s) v ≤ onSet R₁ v := by
      by_cases h : R₁ v <;> simp [onSet, h] <;> split <;> omega
    simp only [addBoard]; omega
  let O_out : V → Prop := fun v => ctx.Od v ∧ ¬ R₁ v ∧ ¬ R₂ v ∧ v ≠ ctx.h₁ ∧ v ≠ ctx.h₂
  -- Check `h₁` reaching `r` via `O_out`:
  by_cases h1_esc : ∃ v, O_out v ∧ G.adj ctx.h₁ v ∧ ReachR G r O_out v
  · obtain ⟨v, ov, hv, hreach⟩ := h1_esc
    have w1 := ctx.win_h₁_path ctx.a₁h₁ hv hreach (fun h => h.1.1 rfl)
    refine ctx.wins_of_split (fun w => ?_) w1 win_R2_s
    have hle := ctx.le_E_parts (P₁ := fun t => O_out t ∨ t = ctx.h₁) (P₂ := fun t => R₂ t ∨ t = ctx.h₂)
      (fun t ht => ht.elim (fun h => h.1) (fun e => e ▸ ctx.h₁_od))
      (fun t ht => ht.elim (fun h => (sub t (R₂_sub t h)).1) (fun e => e ▸ ctx.h₂_od))
      (fun t ht h2 => ht.elim
        (fun h => h2.elim h.2.2.1 h.2.2.2.2)
        (fun e => h2.elim (fun r2 => (sub t (R₂_sub t r2)).2.1 e) (fun e2 => ctx.h₁₂ (e.symm.trans e2)))) w
    have hon1 : onSet O_out w + single ctx.h₁ 1 w ≤ onSet (fun t => O_out t ∨ t = ctx.h₁) w := by
      by_cases ow : O_out w
      · simp [onSet, single, ow, ow.2.2.2.1]
      · by_cases eh : w = ctx.h₁
        · subst w; simp [onSet, single, ow]
        · simp [onSet, single, ow, eh]
    have hon2 : onSet R₂ w + single ctx.h₂ 1 w ≤ onSet (fun t => R₂ t ∨ t = ctx.h₂) w := by
      by_cases rw' : R₂ w
      · simp [onSet, single, rw', (sub w (R₂_sub w rw')).2.2]
      · by_cases eh : w = ctx.h₂
        · subst w; simp [onSet, single, rw']
        · simp [onSet, single, rw', eh]
    simp only [addBoard] at *; omega
  -- Check `h₂` reaching `r` via `O_out`:
  by_cases h2_esc : ∃ v, O_out v ∧ G.adj ctx.h₂ v ∧ ReachR G r O_out v
  · obtain ⟨v, ov, hv, hreach⟩ := h2_esc
    have w1 := ctx.win_h₂_path ctx.a₂h₂ hv hreach (fun h => h.1.1 rfl)
    refine ctx.wins_of_split (fun w => ?_) w1 win_R1_s
    have hle := ctx.le_E_parts (P₁ := fun t => O_out t ∨ t = ctx.h₂) (P₂ := fun t => R₁ t ∨ t = ctx.h₁)
      (fun t ht => ht.elim (fun h => h.1) (fun e => e ▸ ctx.h₂_od))
      (fun t ht => ht.elim (fun h => (sub t (R₁_sub t h)).1) (fun e => e ▸ ctx.h₁_od))
      (fun t ht h2 => ht.elim
        (fun h => h2.elim h.2.1 h.2.2.2.1)
        (fun e => h2.elim (fun r1 => (sub t (R₁_sub t r1)).2.2 e) (fun e1 => ctx.h₁₂ (e1.symm.trans e)))) w
    have hon1 : onSet O_out w + single ctx.h₂ 1 w ≤ onSet (fun t => O_out t ∨ t = ctx.h₂) w := by
      by_cases ow : O_out w
      · simp [onSet, single, ow, ow.2.2.2.2]
      · by_cases eh : w = ctx.h₂
        · subst w; simp [onSet, single, ow]
        · simp [onSet, single, ow, eh]
    have hon2 : onSet R₁ w + single ctx.h₁ 1 w ≤ onSet (fun t => R₁ t ∨ t = ctx.h₁) w := by
      by_cases rw' : R₁ w
      · simp [onSet, single, rw', (sub w (R₁_sub w rw')).2.1]
      · by_cases eh : w = ctx.h₁
        · subst w; simp [onSet, single, rw']
        · simp [onSet, single, rw', eh]
    simp only [addBoard] at *; omega
  -- Neither `h₁` nor `h₂` reaches `r` via `O_out`!
  -- Helper: any `X ⊆ R₁` with `N(X) ⊆ Z` (`|Z| ≤ 5`, `d₁, d₂, h₁, s ∈ Z`, `s ∉ N(X)`) dies!
  have kill_R1 : ∀ (X Z : V → Prop) (x₀ : V), X x₀ → (∀ v, X v → R₁ v) → ¬ Z r → sites G Z ≤ 5 →
      Z ctx.d₁ → Z ctx.d₂ → Z ctx.h₁ → Z ctx.s → (∀ v, X v → ¬ Z v) →
      (∀ a b, X a → G.adj a b → ¬ X b → Z b) → (∀ a, X a → ¬ G.adj a ctx.s) → False := by
    intro X Z x₀ hx₀ hXR hZr hZ5 zd₁ zd₂ zh₁ zs hXnZ hXex hXns
    obtain ⟨z, hz, ⟨u, hu, uz⟩, hzr | ⟨v0, ov0, zv0, ⟨w0, jw0, w0r⟩⟩⟩ :=
      escape_of_three_pairs ctx.up hZr hZ5 (fun v hv => ⟨(sub v (R₁_sub v (hXR v hv))).1.1, hXnZ v hv⟩) hx₀ hXex
    · by_cases r1z : R₁ z
      · rcases R₁_ex z r r1z hzr (fun h => nRr (R₁_sub r h)) with e | e
        · exact ctx.h₁r e.symm
        · exact ctx.sr e.symm
      · rcases R₁_ex u z (hXR u hu) uz r1z with rfl | rfl
        · exact ctx.h₁_nr hzr
        · exact hXns u hu uz
    · have nR1v0 : ¬ R₁ v0 := fun r1v => by
        have r1w : R₁ w0 := jw0.stay r1v fun a b ha ab ob => Classical.byContradiction fun nb => by
          rcases R₁_ex a b ha ab nb with rfl | rfl
          · exact ob.2 zh₁
          · exact ob.2 zs
        rcases R₁_ex w0 r r1w w0r (fun h => nRr (R₁_sub r h)) with e | e
        · exact ctx.h₁r e.symm
        · exact ctx.sr e.symm
      have nR1z : ¬ R₁ z := fun r1z => by
        rcases R₁_ex z v0 r1z zv0 nR1v0 with rfl | rfl
        · exact ov0.2 zh₁
        · exact ov0.2 zs
      have zh1 : z = ctx.h₁ := (R₁_ex u z (hXR u hu) uz nR1z).resolve_right fun e => hXns u hu (e ▸ uz)
      rw [zh1] at zv0
      have nR1w0 : ¬ R₁ w0 := fun h => by
        rcases R₁_ex w0 r h w0r (fun k => nRr (R₁_sub r k)) with e | e
        · exact ctx.h₁r e.symm
        · exact ctx.sr e.symm
      have nR2w0 : ¬ R₂ w0 := fun h => by
        rcases R₂_ex w0 r h w0r (fun k => nRr (R₂_sub r k)) with e | e
        · exact ctx.h₂r e.symm
        · exact ctx.sr e.symm
      have nh2w0 : w0 ≠ ctx.h₂ := fun e => ctx.h₂_nr (e ▸ w0r)
      have oz_od : ∀ t, (t ≠ r ∧ ¬ Z t) → ctx.Od t ∧ t ≠ ctx.h₁ := fun t ⟨tr, nzt⟩ =>
        ⟨⟨tr, fun e => nzt (e ▸ zd₁), fun e => nzt (e ▸ zd₂), fun e => nzt (e ▸ zs)⟩, fun e => nzt (e ▸ zh₁)⟩
      rcases jw0.suffix_out (P := fun t => R₁ t ∨ R₂ t ∨ t = ctx.h₂)
          (not_or.2 ⟨nR1w0, not_or.2 ⟨nR2w0, nh2w0⟩⟩) with ⟨nrv, j'⟩ | ⟨p, c, _, hp, pc, jc⟩
      · exact h1_esc ⟨v0, ⟨(oz_od v0 ov0).1, fun h => nrv (.inl h), fun h => nrv (.inr (.inl h)),
          (oz_od v0 ov0).2, fun e => nrv (.inr (.inr e))⟩, zv0,
          ⟨w0, j'.mono fun t ht => ⟨(oz_od t ht.1).1, fun h => ht.2 (.inl h), fun h => ht.2 (.inr (.inl h)),
            (oz_od t ht.1).2, fun e => ht.2 (.inr (.inr e))⟩, w0r⟩⟩
      · have ph2 : p = ctx.h₂ := by
          rcases hp with r1p | r2p | rfl
          · rcases R₁_ex p c r1p pc (fun h => jc.first.2 (.inl h)) with rfl | rfl
            · exact absurd zh₁ jc.first.1.2
            · exact absurd zs jc.first.1.2
          · rcases R₂_ex p c r2p pc (fun h => jc.first.2 (.inr (.inl h))) with rfl | rfl
            · exact absurd (.inr (.inr rfl) : R₁ ctx.h₂ ∨ R₂ ctx.h₂ ∨ ctx.h₂ = ctx.h₂) jc.first.2
            · exact absurd zs jc.first.1.2
          · rfl
        rw [ph2] at pc
        exact h2_esc ⟨c, ⟨(oz_od c jc.first.1).1, fun h => jc.first.2 (.inl h), fun h => jc.first.2 (.inr (.inl h)),
          (oz_od c jc.first.1).2, fun e => jc.first.2 (.inr (.inr e))⟩, pc,
          ⟨w0, jc.mono fun t ht => ⟨(oz_od t ht.1).1, fun h => ht.2 (.inl h), fun h => ht.2 (.inr (.inl h)),
            (oz_od t ht.1).2, fun e => ht.2 (.inr (.inr e))⟩, w0r⟩⟩
  -- Now `s` MUST reach `r` via `O_out` (by `escape_of_three_pairs` on `R₁` with `Z = {d₁, d₂, h₁, s}`)!
  have s_esc : ∃ v, O_out v ∧ G.adj ctx.s v ∧ ReachR G r O_out v := by
    let Z : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.s
    have hZr : ¬ Z r := by rintro (e | e | e | e); exact ctx.d₁_ne_r e.symm; exact ctx.d₂_ne_r e.symm; exact ctx.h₁r e.symm; exact ctx.sr e.symm
    have hZ5 : sites G Z ≤ 5 := by
      change sites G (fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.s) ≤ 5
      have s1 := sites_or (G := G) (fun v => v = ctx.d₁) (fun v => v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.s)
      have s2 := sites_or (G := G) (fun v => v = ctx.d₂) (fun v => v = ctx.h₁ ∨ v = ctx.s)
      have s3 := sites_or (G := G) (fun v => v = ctx.h₁) (fun v => v = ctx.s)
      simp only [sites_eq] at s1 s2 s3; omega
    obtain ⟨z, hz, ⟨u, hu, uz⟩, hzr | ⟨v0, ov0, zv0, ⟨w0, jw0, w0r⟩⟩⟩ :=
      escape_of_three_pairs ctx.up hZr hZ5 (fun v hv => ⟨(sub v (R₁_sub v hv)).1.1, by
        rintro (rfl | rfl | rfl | rfl)
        · exact (sub _ (R₁_sub _ hv)).1.2.1 rfl
        · exact (sub _ (R₁_sub _ hv)).1.2.2.1 rfl
        · exact (sub _ (R₁_sub _ hv)).2.1 rfl
        · exact (sub _ (R₁_sub _ hv)).1.2.2.2 rfl⟩) (.inl (.refl ha₁)) fun a b ha ab nb =>
          (R₁_ex a b ha ab nb).elim (fun e => .inr (.inr (.inl e))) (fun e => .inr (.inr (.inr e)))
    · exfalso
      have nR1z : ¬ R₁ z := fun r1z => by
        rcases hz with rfl | rfl | rfl | rfl
        · exact (sub _ (R₁_sub _ r1z)).1.2.1 rfl
        · exact (sub _ (R₁_sub _ r1z)).1.2.2.1 rfl
        · exact (sub _ (R₁_sub _ r1z)).2.1 rfl
        · exact (sub _ (R₁_sub _ r1z)).1.2.2.2 rfl
      rcases R₁_ex u z hu uz nR1z with rfl | rfl
      · exact ctx.h₁_nr hzr
      · exact ctx.s_nr hzr
    · have nR1z : ¬ R₁ z := fun r1z => by
        rcases hz with rfl | rfl | rfl | rfl
        · exact (sub _ (R₁_sub _ r1z)).1.2.1 rfl
        · exact (sub _ (R₁_sub _ r1z)).1.2.2.1 rfl
        · exact (sub _ (R₁_sub _ r1z)).2.1 rfl
        · exact (sub _ (R₁_sub _ r1z)).1.2.2.2 rfl
      have nR1w0 : ¬ R₁ w0 := fun h => by
        rcases R₁_ex w0 r h w0r (fun k => nRr (R₁_sub r k)) with e | e
        · exact ctx.h₁r e.symm
        · exact ctx.sr e.symm
      have nR2w0 : ¬ R₂ w0 := fun h => by
        rcases R₂_ex w0 r h w0r (fun k => nRr (R₂_sub r k)) with e | e
        · exact ctx.h₂r e.symm
        · exact ctx.sr e.symm
      have nh2w0 : w0 ≠ ctx.h₂ := fun e => ctx.h₂_nr (e ▸ w0r)
      have oz_od : ∀ t, (t ≠ r ∧ ¬ Z t) → ctx.Od t ∧ t ≠ ctx.h₁ := fun t ⟨tr, nzt⟩ =>
        ⟨⟨tr, fun e => nzt (.inl e), fun e => nzt (.inr (.inl e)), fun e => nzt (.inr (.inr (.inr e)))⟩,
          fun e => nzt (.inr (.inr (.inl e)))⟩
      rcases jw0.suffix_out (P := fun t => R₁ t ∨ R₂ t ∨ t = ctx.h₂)
          (not_or.2 ⟨nR1w0, not_or.2 ⟨nR2w0, nh2w0⟩⟩) with ⟨nrv, j'⟩ | ⟨p, c, _, hp, pc, jc⟩
      · have hreach_v0 : ReachR G r O_out v0 :=
          ⟨w0, j'.mono fun t ht => ⟨(oz_od t ht.1).1, fun h => ht.2 (.inl h), fun h => ht.2 (.inr (.inl h)),
            (oz_od t ht.1).2, fun e => ht.2 (.inr (.inr e))⟩, w0r⟩
        have ov0_out : O_out v0 := ⟨(oz_od v0 ov0).1, fun h => nrv (.inl h), fun h => nrv (.inr (.inl h)),
          (oz_od v0 ov0).2, fun e => nrv (.inr (.inr e))⟩
        rcases R₁_ex u z hu uz nR1z with rfl | rfl
        · exact absurd ⟨v0, ov0_out, zv0, hreach_v0⟩ h1_esc
        · exact ⟨v0, ov0_out, zv0, hreach_v0⟩
      · exfalso
        have ph2 : p = ctx.h₂ := by
          rcases hp with r1p | r2p | rfl
          · rcases R₁_ex p c r1p pc (fun h => jc.first.2 (.inl h)) with rfl | rfl
            · exact absurd (.inr (.inr (.inl rfl)) : Z ctx.h₁) jc.first.1.2
            · exact absurd (.inr (.inr (.inr rfl)) : Z ctx.s) jc.first.1.2
          · rcases R₂_ex p c r2p pc (fun h => jc.first.2 (.inr (.inl h))) with rfl | rfl
            · exact absurd (.inr (.inr rfl) : R₁ ctx.h₂ ∨ R₂ ctx.h₂ ∨ ctx.h₂ = ctx.h₂) jc.first.2
            · exact absurd (.inr (.inr (.inr rfl)) : Z ctx.s) jc.first.1.2
          · rfl
        rw [ph2] at pc
        exact h2_esc ⟨c, ⟨(oz_od c jc.first.1).1, fun h => jc.first.2 (.inl h), fun h => jc.first.2 (.inr (.inl h)),
          (oz_od c jc.first.1).2, fun e => jc.first.2 (.inr (.inr e))⟩, pc,
          ⟨w0, jc.mono fun t ht => ⟨(oz_od t ht.1).1, fun h => ht.2 (.inl h), fun h => ht.2 (.inr (.inl h)),
            (oz_od t ht.1).2, fun e => ht.2 (.inr (.inr e))⟩, w0r⟩⟩
  obtain ⟨v, ov, sv, hreach⟩ := s_esc
  rcases reach_two_or_cut (R := R₁) (a := ctx.a₁) (b := ctx.b₁) (t := ctx.s)
      (.inl (.refl ha₁)) (.inr (.refl hb₁)) (fun h => nRs (R₁_sub _ h)) with send2 | ⟨X1, hX1R, hX1ns, hX1cases⟩
  · have w1 : Can G (onSet O_out ⊞ onSet R₁ ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2) (single r 1) := by
      have c1' : Can G (onSet R₁ ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2) (single v 1) := send2.trans (Can.move sv)
      exact ((c1'.left (onSet O_out)).more fun w => by simp only [addBoard]; omega).trans
        ((hreach.can (fun h => h.1.1 rfl)).more fun w => by simp only [addBoard]; omega)
    refine ctx.wins_of_split (fun w => ?_) w1 win_R2_s
    have hle := ctx.le_E_parts (P₁ := fun t => O_out t ∨ R₁ t) (P₂ := fun t => R₂ t ∨ t = ctx.h₂)
      (fun t ht => ht.elim (fun h => h.1) (fun h => (sub t (R₁_sub t h)).1))
      (fun t ht => ht.elim (fun h => (sub t (R₂_sub t h)).1) (fun e => e ▸ ctx.h₂_od))
      (fun t ht h2 => ht.elim
        (fun h => h2.elim h.2.2.1 h.2.2.2.2)
        (fun r1 => h2.elim (disj12 t r1) (fun e => (sub t (R₁_sub t r1)).2.2 e))) w
    have hon1 : onSet O_out w + onSet R₁ w ≤ onSet (fun t => O_out t ∨ R₁ t) w := by
      by_cases ow : O_out w
      · simp [onSet, ow, ow.2.1]
      · by_cases r1w : R₁ w <;> simp [onSet, ow, r1w]
    have hon2 : onSet R₂ w + single ctx.h₂ 1 w ≤ onSet (fun t => R₂ t ∨ t = ctx.h₂) w := by
      by_cases rw' : R₂ w
      · simp [onSet, single, rw', (sub w (R₂_sub w rw')).2.2]
      · by_cases eh : w = ctx.h₂
        · subst w; simp [onSet, single, rw']
        · simp [onSet, single, rw', eh]
    simp only [addBoard] at *; omega
  · exfalso
    have hS1 : sites G (Shell G R₁ X1) ≤ 1 := by rcases hX1cases with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, X1 x₀ := by rcases hX1cases with ⟨ha, _, _⟩ | ⟨ha | hb, _⟩ <;> exact ⟨_, by assumption⟩
    let Z : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.s ∨ Shell G R₁ X1 v
    have hZr : ¬ Z r := by
      rintro (e | e | e | e | hs')
      · exact ctx.d₁_ne_r e.symm
      · exact ctx.d₂_ne_r e.symm
      · exact ctx.h₁r e.symm
      · exact ctx.sr e.symm
      · exact nRr (R₁_sub r hs'.2.1)
    have hZ5 : sites G Z ≤ 5 := by
      change sites G (fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.s ∨ Shell G R₁ X1 v) ≤ 5
      have s1 := sites_or (G := G) (fun v => v = ctx.d₁) (fun v => v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.s ∨ Shell G R₁ X1 v)
      have s2 := sites_or (G := G) (fun v => v = ctx.d₂) (fun v => v = ctx.h₁ ∨ v = ctx.s ∨ Shell G R₁ X1 v)
      have s3 := sites_or (G := G) (fun v => v = ctx.h₁) (fun v => v = ctx.s ∨ Shell G R₁ X1 v)
      have s4 := sites_or (G := G) (fun v => v = ctx.s) (Shell G R₁ X1)
      simp only [sites_eq] at s1 s2 s3 s4; omega
    refine kill_R1 X1 Z x₀ hx₀ hX1R hZr hZ5 (.inl rfl) (.inr (.inl rfl)) (.inr (.inr (.inl rfl))) (.inr (.inr (.inr (.inl rfl))))
      (fun v hv => ?_) (fun a b ha ab nb => ?_) (fun a ha as' => hX1ns a ctx.s ha as' rfl)
    · rintro (rfl | rfl | rfl | rfl | hs')
      · exact (sub _ (R₁_sub _ (hX1R _ hv))).1.2.1 rfl
      · exact (sub _ (R₁_sub _ (hX1R _ hv))).1.2.2.1 rfl
      · exact (sub _ (R₁_sub _ (hX1R _ hv))).2.1 rfl
      · exact (sub _ (R₁_sub _ (hX1R _ hv))).1.2.2.2 rfl
      · exact hs'.1 hv
    · by_cases r1b : R₁ b
      · exact .inr (.inr (.inr (.inr ⟨nb, r1b, a, ha, ab⟩)))
      · rcases R₁_ex a b (hX1R a ha) ab r1b with rfl | rfl
        · exact .inr (.inr (.inl rfl))
        · exact absurd ab (fun h => hX1ns a ctx.s ha h rfl)

/-- **Helper 4a (`emit_h₁_h₂_q`):** Given `R` with `s ∈ R`, `N(R) ⊆ {h₁, h₂, q}`, and a routing of `{a₂, b₂, s}`
    inside `R` (`Pass = R \ {s}`) to `{h₁ (1), h₂ (1), q (1)}`, `Delivers G E r 2`! -/
theorem emit_h₁_h₂_q {R : V → Prop} {q : V}
    (sub : ∀ v, R v → v ≠ r ∧ v ≠ ctx.d₁ ∧ v ≠ ctx.d₂ ∧ v ≠ ctx.h₁ ∧ v ≠ ctx.h₂)
    (q_od : ctx.Od q) (q_nh₁ : q ≠ ctx.h₁) (q_nh₂ : q ≠ ctx.h₂) (nRq : ¬ R q)
    (ex : ∀ a b, R a → G.adj a b → ¬ R b → b = ctx.h₁ ∨ b = ctx.h₂ ∨ b = q)
    (ha₁ : R ctx.a₁) (hb₁ : R ctx.b₁) (ha₂ : R ctx.a₂) (hb₂ : R ctx.b₂) (hs : R ctx.s)
    (hroute : Can G (onSet (fun v => R v ∧ v ≠ ctx.s) ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2 ⊞ single ctx.s 2)
      (single ctx.h₁ 1 ⊞ single ctx.h₂ 1 ⊞ single q 1)) :
    Delivers G E r 2 := by
  classical
  have nRr : ¬ R r := fun h => (sub r h).1 rfl
  let O_out : V → Prop := fun v => ctx.Od v ∧ ¬ R v ∧ v ≠ ctx.h₁ ∧ v ≠ ctx.h₂ ∧ v ≠ q
  let B_out : Board V := onSet O_out ⊞ single ctx.h₁ 4 ⊞ single ctx.h₂ 2 ⊞ single q 2
  have h_make : Can G E B_out := by
    have c1 := Can.move ctx.a₁h₁
    have c2 := Can.move ctx.b₁h₁
    have c_id : Can G (onSet O_out ⊞ single ctx.h₁ 1 ⊞ single ctx.h₂ 1 ⊞ single q 1)
        (onSet O_out ⊞ single ctx.h₁ 1 ⊞ single ctx.h₂ 1 ⊞ single q 1) := Can.refl _
    refine ((c_id.add (hroute.add (c1.add c2))).more fun v => ?_).less fun v => ?_
    · have hle := ctx.le_E_parts (P₁ := O_out)
        (P₂ := fun t => (R t ∧ t ≠ ctx.s) ∨ t = ctx.h₁ ∨ t = ctx.h₂ ∨ t = q)
        (fun _ h => h.1)
        (fun t ht => ht.elim (fun h => ⟨(sub t h.1).1, (sub t h.1).2.1, (sub t h.1).2.2.1, h.2⟩)
          (fun h => h.elim (fun e => e ▸ ctx.h₁_od) (fun h => h.elim (fun e => e ▸ ctx.h₂_od) (fun e => e ▸ q_od))))
        (fun t ht h2 => h2.elim (fun r' => ht.2.1 r'.1)
          (fun h => h.elim ht.2.2.1 (fun h => h.elim ht.2.2.2.1 ht.2.2.2.2))) v
      have hon : onSet (fun t => R t ∧ t ≠ ctx.s) v + single ctx.h₁ 1 v + single ctx.h₂ 1 v + single q 1 v ≤
          onSet (fun t => (R t ∧ t ≠ ctx.s) ∨ t = ctx.h₁ ∨ t = ctx.h₂ ∨ t = q) v := by
        by_cases rv : R v ∧ v ≠ ctx.s
        · have nq : v ≠ q := fun e => nRq (e ▸ rv.1)
          simp [onSet, single, rv, (sub v rv.1).2.2.2.1, (sub v rv.1).2.2.2.2, nq]
        · by_cases e1 : v = ctx.h₁
          · subst v; simp [onSet, single, rv, ctx.h₁₂, q_nh₁.symm]
          · by_cases e2 : v = ctx.h₂
            · subst v; simp [onSet, single, rv, ctx.h₁₂.symm, q_nh₂.symm]
            · by_cases e3 : v = q
              · subst v; simp [onSet, single, rv, q_nh₁, q_nh₂]
              · simp [onSet, single, rv, e1, e2, e3]
      simp only [addBoard] at *; omega
    · simp only [B_out, addBoard]
      by_cases e1 : v = ctx.h₁
      · subst v; simp [single, ctx.h₁₂, q_nh₁.symm]
      · by_cases e2 : v = ctx.h₂
        · subst v; simp [single, ctx.h₁₂.symm, q_nh₂.symm]
        · by_cases e3 : v = q
          · subst v; simp [single, q_nh₁, q_nh₂]
          · simp [single, e1, e2, e3]
  -- If `q ~ r`, `q(2) → r(1)` AND `h₁(4) → d₁(2) → r(1)` wins IMMEDIATELY!
  by_cases hqr : G.adj q r
  · have w1 : Can G (single ctx.h₁ 4) (single r 1) := Can.deliver.2 (hub_four_delivers ctx.hd₁ ctx.d₁r)
    have w2 : Can G (single q 2) (single r 1) := Can.move hqr
    exact Can.deliver.1 (h_make.trans (((w1.add w2).more fun v => by
      simp only [B_out, addBoard]; omega).less fun v => by by_cases vr : v = r <;> simp [addBoard, single, vr]))
  -- Run `menger_doors(d₁, d₂)` (`k = 4`) on `B_out` with `supO := {h₁ (2), h₂ (1), q (1)}`!
  let Sink : V → Prop := fun v => v = r ∨ v = ctx.d₁ ∨ v = ctx.d₂ ∨ (G.adj v r ∧ 1 ≤ B_out v)
  let Pass : V → Prop := fun v => O_out v ∧ ¬ Sink v
  let supO : V → Nat := fun v => (if v = ctx.h₁ then 2 else 0) + (if v = ctx.h₂ then 1 else 0) + (if v = q then 1 else 0)
  have hsupO0 : ∀ v, Sink v → supO v = 0 := by
    rintro v (rfl | rfl | rfl | ⟨vr, _⟩)
    · simp [supO, ctx.h₁r.symm, ctx.h₂r.symm, q_od.1.symm]
    · simp [supO, ctx.h₁_ne_d₁.symm, ctx.h₂d₁.symm, q_od.2.1.symm]
    · simp [supO, ctx.h₁d₂.symm, ctx.h₂_ne_d₂.symm, q_od.2.2.1.symm]
    · have n1 : v ≠ ctx.h₁ := fun e => ctx.h₁_nr (e ▸ vr)
      have n2 : v ≠ ctx.h₂ := fun e => ctx.h₂_nr (e ▸ vr)
      have n3 : v ≠ q := fun e => hqr (e ▸ vr)
      simp [supO, n1, n2, n3]
  let D2 : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂
  have hD2_2 : sites G D2 = 2 := by
    have eq1 : total G.verts (fun v => if D2 v then 1 else 0) =
        total G.verts (fun v => (if v = ctx.d₁ then 1 else 0) + (if v = ctx.d₂ then 1 else 0)) :=
      total_congr fun v _ => by
        by_cases e1 : v = ctx.d₁
        · subst v; simp [D2, ctx.d₁₂]
        · by_cases e2 : v = ctx.d₂
          · subst v; simp [D2, ctx.d₁₂.symm]
          · simp [D2, e1, e2]
    rw [sites_eq_total_ep, eq1, total_add, total_ite_eq G.nodup (G.complete ctx.d₁), total_ite_eq G.nodup (G.complete ctx.d₂)]
  rcases menger_doors (B := B_out) (sup := supO) (Pass := Pass) (D := D2)
      (fun v hv => hv.elim (fun e => e ▸ ctx.d₁r) (fun e => e ▸ ctx.d₂r))
      (fun v hv => by
        rcases hv with rfl | rfl
        · simp [B_out, addBoard, onSet, single, O_out, Od, ctx.h₁_ne_d₁.symm, ctx.h₂d₁.symm, q_od.2.1.symm]
        · simp [B_out, addBoard, onSet, single, O_out, Od, ctx.h₁d₂.symm, ctx.h₂_ne_d₂.symm, q_od.2.2.1.symm])
      Sink (fun v => by simp [Sink, D2, or_assoc]) hsupO0
      (fun v hv => by
        have hs : 2 * supO v = single ctx.h₁ 4 v + single ctx.h₂ 2 v + single q 2 v := by
          unfold supO single
          have f2 : ∀ (p : Prop) [Decidable p], 2 * (if p then 2 else 0) = if p then 4 else 0 := fun p _ => by split <;> rfl
          have f1 : ∀ (p : Prop) [Decidable p], 2 * (if p then 1 else 0) = if p then 2 else 0 := fun p _ => by split <;> rfl
          rw [Nat.mul_add, Nat.mul_add, f2, f1, f1]
        rw [hs]
        by_cases pv : Pass v
        · rw [if_pos pv]; simp only [B_out, addBoard, onSet, if_pos pv.1]; omega
        · rw [if_neg pv]; simp only [B_out, addBoard]; omega) with win | ⟨K, nK, small⟩
  · exact Can.deliver.1 (h_make.trans (Can.deliver.2 win))
  · rw [hD2_2] at small
    have nKr : ¬ K r := fun h => nK r h (.inl rfl)
    have nKd1 : ¬ K ctx.d₁ := fun h => nK ctx.d₁ h (.inr (.inl rfl))
    have nKd2 : ¬ K ctx.d₂ := fun h => nK ctx.d₂ h (.inr (.inr (.inl rfl)))
    let CostK : V → Nat := fun w => if ¬ K w ∧ ∃ u, K u ∧ G.adj u w then
      (if Sink w then (if w = r ∨ D2 w then 2 else 1) else if Pass w then 1 else 0) else 0
    have hsm : total G.verts (fun v => if ¬ K v then supO v else 0) + total G.verts CostK ≤ 3 :=
      add_lt_of_eq_ep
        (total_congr fun v _ => by by_cases c : ¬ K v <;> simp [c])
        (total_congr fun w _ => by
          dsimp only [CostK]
          by_cases c1 : ¬ K w ∧ ∃ u, K u ∧ G.adj u w
          · rw [if_pos c1, if_pos c1]
            by_cases c2 : Sink w
            · rw [if_pos c2, if_pos c2]
              by_cases c3 : w = r ∨ D2 w <;> simp [c3]
            · rw [if_neg c2, if_neg c2]
              by_cases c3 : Pass w <;> simp [c3]
          · rw [if_neg c1, if_neg c1]) small
    have hsupO_eq : total G.verts (fun v => if ¬ K v then supO v else 0) =
        (if ¬ K ctx.h₁ then 2 else 0) + (if ¬ K ctx.h₂ then 1 else 0) + (if ¬ K q then 1 else 0) := by
      have eq1 : total G.verts (fun v => if ¬ K v then supO v else 0) =
          total G.verts (fun v =>
            (if v = ctx.h₁ then (if ¬ K ctx.h₁ then 2 else 0) else 0) +
            (if v = ctx.h₂ then (if ¬ K ctx.h₂ then 1 else 0) else 0) +
            (if v = q then (if ¬ K q then 1 else 0) else 0)) := by
        refine total_congr fun v _ => ?_
        unfold supO
        by_cases kv : K v
        · rw [if_neg (fun h => h kv)]
          have h2 : (if v = ctx.h₁ then if ¬ K ctx.h₁ then 2 else 0 else 0) = 0 := by
            by_cases e : v = ctx.h₁
            · subst e; simp [kv]
            · simp [e]
          have h1 : ∀ y, (if v = y then if ¬ K y then 1 else 0 else 0) = 0 := fun y => by
            by_cases e : v = y
            · subst e; simp [kv]
            · simp [e]
          rw [h2, h1, h1]
        · rw [if_pos kv]
          have h2 : (if v = ctx.h₁ then if ¬ K ctx.h₁ then 2 else 0 else 0) = if v = ctx.h₁ then 2 else 0 := by
            by_cases e : v = ctx.h₁
            · subst e; simp [kv]
            · simp [e]
          have h1 : ∀ y, (if v = y then if ¬ K y then 1 else 0 else 0) = if v = y then 1 else 0 := fun y => by
            by_cases e : v = y
            · subst e; simp [kv]
            · simp [e]
          rw [h2, h1, h1]
      rw [eq1, total_add, total_add, total_ite_eq G.nodup (G.complete ctx.h₁),
        total_ite_eq G.nodup (G.complete ctx.h₂), total_ite_eq G.nodup (G.complete q)]
    have hCost_pos : ∀ w, ¬ K w → (∃ u, K u ∧ G.adj u w) →
        (w = r ∨ w = ctx.d₁ ∨ w = ctx.d₂ → 2 ≤ CostK w) ∧
        (O_out w → 1 ≤ CostK w) := fun w nw hex => by
      refine ⟨fun hd => ?_, fun ho => ?_⟩
      · dsimp only [CostK]
        have sw : Sink w := by rcases hd with rfl | rfl | rfl; exact .inl rfl; exact .inr (.inl rfl); exact .inr (.inr (.inl rfl))
        have hw2 : w = r ∨ D2 w := by rcases hd with rfl | rfl | rfl; exact .inl rfl; exact .inr (.inl rfl); exact .inr (.inr rfl)
        rw [if_pos ⟨nw, hex⟩, if_pos sw, if_pos hw2]; omega
      · dsimp only [CostK]; rw [if_pos ⟨nw, hex⟩]
        by_cases sw : Sink w
        · rw [if_pos sw]; split <;> omega
        · rw [if_neg sw, if_pos ⟨ho, sw⟩]; omega
    by_cases kh1 : K ctx.h₁
    · have cd1 : 2 ≤ CostK ctx.d₁ := (hCost_pos ctx.d₁ nKd1 ⟨ctx.h₁, kh1, ctx.hd₁⟩).1 (.inr (.inl rfl))
      have hd1_le := le_total_of_mem (f := CostK) (G.complete ctx.d₁)
      have nKh2 : ¬ K ctx.h₂ := fun kh2 => by
        have cd2 : 2 ≤ CostK ctx.d₂ := (hCost_pos ctx.d₂ nKd2 ⟨ctx.h₂, kh2, ctx.hd₂⟩).1 (.inr (.inr rfl))
        have hsum : CostK ctx.d₁ + CostK ctx.d₂ ≤ total G.verts CostK := by
          have := total_le_total (xs := G.verts)
            (f := fun w => (if w = ctx.d₁ then CostK ctx.d₁ else 0) + (if w = ctx.d₂ then CostK ctx.d₂ else 0))
            (g := CostK) fun w _ => by
              by_cases e1 : w = ctx.d₁
              · subst w; simp [ctx.d₁₂]
              · by_cases e2 : w = ctx.d₂
                · subst w; simp [e1]
                · simp [e1, e2]
          rw [total_add, total_ite_eq G.nodup (G.complete ctx.d₁), total_ite_eq G.nodup (G.complete ctx.d₂)] at this
          exact this
        omega
      rw [if_pos nKh2] at hsupO_eq
      have kq : K q := Classical.byContradiction fun nq => by rw [if_pos nq] at hsupO_eq; omega
      have zero_other : ∀ w, w ≠ ctx.d₁ → CostK w = 0 := fun w wd1 => by
        have hsum : CostK ctx.d₁ + CostK w ≤ total G.verts CostK := by
          have := total_le_total (xs := G.verts)
            (f := fun u => (if u = ctx.d₁ then CostK ctx.d₁ else 0) + (if u = w then CostK w else 0))
            (g := CostK) fun u _ => by
              by_cases e1 : u = ctx.d₁
              · subst u; simp [wd1.symm]
              · by_cases e2 : u = w
                · subst u; simp [e1]
                · simp [e1, e2]
          rw [total_add, total_ite_eq G.nodup (G.complete ctx.d₁), total_ite_eq G.nodup (G.complete w)] at this
          exact this
        omega
      let R' : V → Prop := fun v => R v ∨ K v
      refine ctx.case_d₁_h₂ (R := R') (fun v hv => hv.elim
          (fun rv => ⟨(sub v rv).1, (sub v rv).2.1, (sub v rv).2.2.1, (sub v rv).2.2.2.2⟩)
          (fun kv => ⟨fun e => nKr (e ▸ kv), fun e => nKd1 (e ▸ kv), fun e => nKd2 (e ▸ kv), fun e => nKh2 (e ▸ kv)⟩))
          (fun a b ha ab nb => ?_) (.inl ha₁) (.inl hb₁) (.inl ha₂) (.inl hb₂) (.inl hs) (.inr kh1)
      rcases ha with ra | ka
      · rcases ex a b ra ab (fun rb => nb (.inl rb)) with eb | eb | eb
        · exact absurd (.inr (eb ▸ kh1)) nb
        · exact .inr eb
        · exact absurd (.inr (eb ▸ kq)) nb
      · by_cases bd1 : b = ctx.d₁; · exact .inl bd1
        by_cases bh2 : b = ctx.h₂; · exact .inr bh2
        exfalso
        have nKb : ¬ K b := fun kb => nb (.inr kb)
        have nRb : ¬ R b := fun rb => nb (.inl rb)
        have z := zero_other b bd1
        by_cases br : b = r
        · have := (hCost_pos b nKb ⟨a, ka, ab⟩).1 (.inl br); omega
        by_cases bd2 : b = ctx.d₂
        · have := (hCost_pos b nKb ⟨a, ka, ab⟩).1 (.inr (.inr bd2)); omega
        have bs : b ≠ ctx.s := fun e => nRb (e ▸ hs)
        have bh1 : b ≠ ctx.h₁ := fun e => nKb (e ▸ kh1)
        have bq : b ≠ q := fun e => nKb (e ▸ kq)
        have := (hCost_pos b nKb ⟨a, ka, ab⟩).2 ⟨⟨br, bd1, bd2, bs⟩, nRb, bh1, bh2, bq⟩; omega
    · rw [if_pos kh1] at hsupO_eq
      have nKh2 : ¬ K ctx.h₂ := fun kh2 => by
        have cd2 : 2 ≤ CostK ctx.d₂ := (hCost_pos ctx.d₂ nKd2 ⟨ctx.h₂, kh2, ctx.hd₂⟩).1 (.inr (.inr rfl))
        have := le_total_of_mem (f := CostK) (G.complete ctx.d₂); omega
      rw [if_pos nKh2] at hsupO_eq
      have kq : K q := Classical.byContradiction fun nq => by rw [if_pos nq] at hsupO_eq; omega
      have zero_all : ∀ w, CostK w = 0 := fun w => by
        have := le_total_of_mem (f := CostK) (G.complete w); omega
      let R' : V → Prop := fun v => R v ∨ K v
      refine ctx.closed_two_hubs_no_s (R := R') (fun v hv => hv.elim
          (fun rv => sub v rv)
          (fun kv => ⟨fun e => nKr (e ▸ kv), fun e => nKd1 (e ▸ kv), fun e => nKd2 (e ▸ kv),
            fun e => kh1 (e ▸ kv), fun e => nKh2 (e ▸ kv)⟩)) (.inl hs) fun a b ha ab nb => ?_
      rcases ha with ra | ka
      · rcases ex a b ra ab (fun rb => nb (.inl rb)) with eb | eb | eb
        · exact .inl eb
        · exact .inr eb
        · exact absurd (.inr (eb ▸ kq)) nb
      · by_cases bh1 : b = ctx.h₁; · exact .inl bh1
        by_cases bh2 : b = ctx.h₂; · exact .inr bh2
        exfalso
        have nKb : ¬ K b := fun kb => nb (.inr kb)
        have nRb : ¬ R b := fun rb => nb (.inl rb)
        have z := zero_all b
        by_cases br : b = r
        · have := (hCost_pos b nKb ⟨a, ka, ab⟩).1 (.inl br); omega
        by_cases bd1 : b = ctx.d₁
        · have := (hCost_pos b nKb ⟨a, ka, ab⟩).1 (.inr (.inl bd1)); omega
        by_cases bd2 : b = ctx.d₂
        · have := (hCost_pos b nKb ⟨a, ka, ab⟩).1 (.inr (.inr bd2)); omega
        have bs : b ≠ ctx.s := fun e => nRb (e ▸ hs)
        have bq : b ≠ q := fun e => nKb (e ▸ kq)
        have := (hCost_pos b nKb ⟨a, ka, ab⟩).2 ⟨⟨br, bd1, bd2, bs⟩, nRb, bh1, bh2, bq⟩; omega

/-- **Helper 4b (`case_h₁_h₂_q_split_s`):** Subcase of Cut B where `X₁ ⊆ R \ {s}` has `a₂, b₂ ∈ X₁`,
    `N(X₁) ⊆ {h₂, s}`, and `X₂ ⊆ R` has `a₁, b₁ ∈ X₂`, `|N(X₂)| = 2`, `h₁ ∈ N(X₂)`! -/
theorem case_h₁_h₂_q_split_s {R X₁ X₂ : V → Prop} {q u₂ : V}
    (sub : ∀ v, R v → v ≠ r ∧ v ≠ ctx.d₁ ∧ v ≠ ctx.d₂ ∧ v ≠ ctx.h₁ ∧ v ≠ ctx.h₂)
    (q_od : ctx.Od q) (q_nh₁ : q ≠ ctx.h₁) (q_nh₂ : q ≠ ctx.h₂) (nRq : ¬ R q)
    (ex : ∀ a b, R a → G.adj a b → ¬ R b → b = ctx.h₁ ∨ b = ctx.h₂ ∨ b = q)
    (ha₁ : R ctx.a₁) (hb₁ : R ctx.b₁) (ha₂ : R ctx.a₂) (hb₂ : R ctx.b₂) (hs : R ctx.s)
    (hX₁R : ∀ v, X₁ v → R v ∧ v ≠ ctx.s) (ha₂X : X₁ ctx.a₂) (hb₂X : X₁ ctx.b₂)
    (exX₁ : ∀ a b, X₁ a → G.adj a b → ¬ X₁ b → b = ctx.h₂ ∨ b = ctx.s)
    (hX₂R : ∀ v, X₂ v → R v) (ha₁X₂ : X₂ ctx.a₁) (hb₁X₂ : X₂ ctx.b₁) (u₂r : u₂ ≠ r)
    (exX₂ : ∀ a b, X₂ a → G.adj a b → ¬ X₂ b → b = ctx.h₁ ∨ b = u₂) :
    Delivers G E r 2 := by
  classical
  have nRr : ¬ R r := fun h => (sub r h).1 rfl
  have hR_no_r : ∀ v, R v → ¬ G.adj v r := fun v hv vr => by
    rcases ex v r hv vr nRr with e | e | e
    · exact ctx.h₁r e.symm
    · exact ctx.h₂r e.symm
    · exact q_od.1 e.symm
  let O_ext : V → Prop := fun v => ctx.Od v ∧ ¬ R v ∧ v ≠ ctx.h₁ ∧ v ≠ ctx.h₂
  let O_out : V → Prop := fun v => O_ext v ∧ v ≠ q
  -- First, `s` touches `X₁` and `X₁ ∪ {s, h₂}` delivers `1` to `r` via `h₂(4)`!
  obtain ⟨ts1, jts1, ts1_s⟩ := cut_two_reach ctx.conn ha₂X (fun h => nRr (hX₁R r h).1) ctx.h₂r
    (fun a b ha ab nb => (exX₁ a b ha ab nb).symm)
  obtain ⟨th2, jth2, th2_h2⟩ := cut_two_reach ctx.conn jts1.last (fun h => nRr (hX₁R r h).1) ctx.sr exX₁
  have j_s_h2_X1 : Join G (fun v => X₁ v ∨ v = ctx.s) ctx.s th2 :=
    ((Join.refl (G := G) (P := fun v => X₁ v ∨ v = ctx.s) (Or.inr rfl)).tail (G.symm ts1_s) (Or.inl jts1.last)).trans
      (jth2.mono fun _ h => .inl h)
  have win_X1_s : Can G (onSet X₁ ⊞ single ctx.h₂ 1 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2 ⊞ single ctx.s 2) (single r 1) := by
    have c_s := ctx.send_from_s j_s_h2_X1 th2_h2 (by rintro (h | e); exact (sub _ (hX₁R _ h).1).2.2.2.2 rfl; exact ctx.sh₂ e.symm)
    have h4 : Can G (single ctx.h₂ 4) (single r 1) := Can.deliver.2 (hub_four_delivers ctx.hd₂ ctx.d₂r)
    refine ((((c_s.add (Can.refl (single ctx.h₂ 1))).add (Can.move ctx.a₂h₂)).add (Can.move ctx.b₂h₂)).more fun v => ?_).trans
      (h4.more fun v => by by_cases e : v = ctx.h₂ <;> simp [addBoard, single, e])
    have hsub : onSet (fun v => (X₁ v ∨ v = ctx.s) ∧ v ≠ ctx.s) v ≤ onSet X₁ v := by
      by_cases h : X₁ v <;> simp [onSet, h] <;> split <;> omega
    simp only [addBoard]; omega
  -- Branch 1: `h₁` reaches `r` via `O_ext` (`O_out ∪ {q}`) → `a₁ + h₁ → O_ext → r` + `win_X1_s`!
  by_cases h1_ext : ∃ v, O_ext v ∧ G.adj ctx.h₁ v ∧ ReachR G r O_ext v
  · obtain ⟨v, ov, hv, hreach⟩ := h1_ext
    have w1 := ctx.win_h₁_path ctx.a₁h₁ hv hreach (fun h => h.1.1 rfl)
    refine ctx.wins_of_split (fun w => ?_) w1 win_X1_s
    have hle := ctx.le_E_parts (P₁ := fun t => O_ext t ∨ t = ctx.h₁) (P₂ := fun t => X₁ t ∨ t = ctx.h₂)
      (fun t ht => ht.elim (fun h => h.1) (fun e => e ▸ ctx.h₁_od))
      (fun t ht => ht.elim (fun h => ⟨(sub t (hX₁R t h).1).1, (sub t (hX₁R t h).1).2.1, (sub t (hX₁R t h).1).2.2.1, (hX₁R t h).2⟩)
        (fun e => e ▸ ctx.h₂_od))
      (fun t ht h2 => ht.elim
        (fun h => h2.elim (fun x1 => h.2.1 (hX₁R t x1).1) h.2.2.2)
        (fun e => h2.elim (fun x1 => (sub t (hX₁R t x1).1).2.2.2.1 e) (fun e2 => ctx.h₁₂ (e.symm.trans e2)))) w
    have hon1 : onSet O_ext w + single ctx.h₁ 1 w ≤ onSet (fun t => O_ext t ∨ t = ctx.h₁) w := by
      by_cases ow : O_ext w
      · simp [onSet, single, ow, ow.2.2.1]
      · by_cases eh : w = ctx.h₁
        · subst w; simp [onSet, single, ow]
        · simp [onSet, single, ow, eh]
    have hon2 : onSet X₁ w + single ctx.h₂ 1 w ≤ onSet (fun t => X₁ t ∨ t = ctx.h₂) w := by
      by_cases xw : X₁ w
      · simp [onSet, single, xw, (sub w (hX₁R w xw).1).2.2.2.2]
      · by_cases eh : w = ctx.h₂
        · subst w; simp [onSet, single, xw]
        · simp [onSet, single, xw, eh]
    simp only [addBoard] at *; omega
  -- Branch 2: `h₂` reaches `r` via `O_ext`!
  by_cases h2_ext : ∃ v, O_ext v ∧ G.adj ctx.h₂ v ∧ ReachR G r O_ext v
  · obtain ⟨v, ov, hv, hreach⟩ := h2_ext
    have w1 := ctx.win_h₂_path ctx.a₂h₂ hv hreach (fun h => h.1.1 rfl)
    -- If `s` reaches `h₁` inside `R`, `win_h₁_three` (disjoint from `O_ext ∪ {h₂}`) wins!
    by_cases s_h1 : ∃ t, Join G R ctx.s t ∧ G.adj t ctx.h₁
    · obtain ⟨t, jt, th1⟩ := s_h1
      have w2 := ctx.win_h₁_three jt th1 (fun h => (sub _ h).2.2.2.1 rfl)
      refine ctx.wins_of_split (fun w => ?_) w1 w2
      have hle := ctx.le_E_parts (P₁ := fun t => O_ext t ∨ t = ctx.h₂)
        (P₂ := fun t => (R t ∧ t ≠ ctx.s) ∨ t = ctx.h₁)
        (fun t ht => ht.elim (fun h => h.1) (fun e => e ▸ ctx.h₂_od))
        (fun t ht => ht.elim (fun h => ⟨(sub t h.1).1, (sub t h.1).2.1, (sub t h.1).2.2.1, h.2⟩) (fun e => e ▸ ctx.h₁_od))
        (fun t ht h2 => ht.elim
          (fun h => h2.elim (fun r' => h.2.1 r'.1) h.2.2.1)
          (fun e => h2.elim (fun r' => (sub t r'.1).2.2.2.2 e) (fun e1 => ctx.h₁₂ (e1.symm.trans e)))) w
      have hon1 : onSet O_ext w + single ctx.h₂ 1 w ≤ onSet (fun t => O_ext t ∨ t = ctx.h₂) w := by
        by_cases ow : O_ext w
        · simp [onSet, single, ow, ow.2.2.2]
        · by_cases eh : w = ctx.h₂
          · subst w; simp [onSet, single, ow]
          · simp [onSet, single, ow, eh]
      have hon2 : onSet (fun t => R t ∧ t ≠ ctx.s) w + single ctx.h₁ 1 w ≤
          onSet (fun t => (R t ∧ t ≠ ctx.s) ∨ t = ctx.h₁) w := by
        by_cases rw' : R w ∧ w ≠ ctx.s
        · simp [onSet, single, rw', (sub w rw'.1).2.2.2.1]
        · by_cases eh : w = ctx.h₁
          · subst w; simp [onSet, single, rw']
          · simp [onSet, single, rw', eh]
      simp only [addBoard] at *; omega
    · -- `s` does NOT reach `h₁` inside `R`!
      -- Let `W := comp_R(s)`. Note `X₁ ⊆ W` (since `s ~ ts1 ∈ X₁` and `X₁ ⊆ R`) and `X₂` is DISJOINT from `W`!
      let W : V → Prop := fun t => Join G R ctx.s t
      have W_sub : ∀ t, W t → R t := fun t ht => ht.last
      have W_ex : ∀ a b, W a → G.adj a b → ¬ W b → b = ctx.h₂ ∨ b = q := fun a b ha ab nb => by
        have nRb : ¬ R b := fun rb => nb (ha.tail ab rb)
        rcases ex a b ha.last ab nRb with eb | eb | eb
        · exact absurd ⟨a, ha, eb ▸ ab⟩ s_h1
        · exact .inl eb
        · exact .inr eb
      have disj_WX2 : ∀ t, W t → ¬ X₂ t := fun t wt xt => by
        obtain ⟨u, ju, uh1⟩ := cut_two_reach ctx.conn xt (fun h => nRr (hX₂R r h)) u₂r exX₂
        exact s_h1 ⟨u, wt.trans (ju.mono hX₂R), uh1⟩
      have nu2_W : ¬ W u₂ := fun wu2 => by
        obtain ⟨u, ju, uu2⟩ := cut_two_reach ctx.conn ha₁X₂ (fun h => nRr (hX₂R r h)) ctx.h₁r
          (fun a b ha ab nb => (exX₂ a b ha ab nb).symm)
        have ju1 : Join G R u ctx.a₁ := (ju.mono hX₂R).symm
        exact s_h1 ⟨ctx.a₁, (wu2.tail (G.symm uu2) (hX₂R u ju.last)).trans ju1, ctx.a₁h₁⟩
      have hX1_W : ∀ t, X₁ t → W t := fun t xt => by
        obtain ⟨u, ju, us⟩ := cut_two_reach ctx.conn xt (fun h => nRr (hX₁R r h).1) ctx.h₂r
          (fun a b ha ab nb => (exX₁ a b ha ab nb).symm)
        exact ((Join.refl hs).tail (G.symm us) (hX₁R u ju.last).1).trans (ju.mono fun _ h => (hX₁R _ h).1).symm
      have disj_X1X2 : ∀ t, X₁ t → ¬ X₂ t := fun t x1 x2 => disj_WX2 t (hX1_W t x1) x2
      let O_noW : V → Prop := fun t => ctx.Od t ∧ ¬ W t ∧ t ≠ ctx.h₁ ∧ t ≠ ctx.h₂
      by_cases h1_noW : ∃ v0, O_noW v0 ∧ G.adj ctx.h₁ v0 ∧ ReachR G r O_noW v0
      · obtain ⟨v0, ov0, hv0, hr0⟩ := h1_noW
        have w1' := ctx.win_h₁_path ctx.a₁h₁ hv0 hr0 (fun h => h.1.1 rfl)
        refine ctx.wins_of_split (fun w => ?_) w1' win_X1_s
        have hle := ctx.le_E_parts (P₁ := fun t => O_noW t ∨ t = ctx.h₁) (P₂ := fun t => X₁ t ∨ t = ctx.h₂)
          (fun t ht => ht.elim (fun h => h.1) (fun e => e ▸ ctx.h₁_od))
          (fun t ht => ht.elim (fun h => ⟨(sub t (hX₁R t h).1).1, (sub t (hX₁R t h).1).2.1,
            (sub t (hX₁R t h).1).2.2.1, (hX₁R t h).2⟩) (fun e => e ▸ ctx.h₂_od))
          (fun t ht h2 => ht.elim
            (fun h => h2.elim (fun x1 => h.2.1 (hX1_W t x1)) h.2.2.2)
            (fun e => h2.elim (fun x1 => (sub t (hX₁R t x1).1).2.2.2.1 e) (fun e2 => ctx.h₁₂ (e.symm.trans e2)))) w
        have hon1 : onSet O_noW w + single ctx.h₁ 1 w ≤ onSet (fun t => O_noW t ∨ t = ctx.h₁) w := by
          by_cases ow : O_noW w
          · simp [onSet, single, ow, ow.2.2.1]
          · by_cases eh : w = ctx.h₁
            · subst w; simp [onSet, single, ow]
            · simp [onSet, single, ow, eh]
        have hon2 : onSet X₁ w + single ctx.h₂ 1 w ≤ onSet (fun t => X₁ t ∨ t = ctx.h₂) w := by
          by_cases xw : X₁ w
          · simp [onSet, single, xw, (sub w (hX₁R w xw).1).2.2.2.2]
          · by_cases eh : w = ctx.h₂
            · subst w; simp [onSet, single, xw]
            · simp [onSet, single, xw, eh]
        simp only [addBoard] at *; omega
      have shortcut_h1 : ∀ {P : V → Prop} {v0 w0 : V},
          (∀ t, P t → t ≠ r ∧ t ≠ ctx.d₁ ∧ t ≠ ctx.d₂ ∧ t ≠ ctx.h₁ ∧ t ≠ ctx.h₂) →
          P v0 → ¬ W v0 → G.adj ctx.h₁ v0 → Join G P v0 w0 → G.adj w0 r → False := by
        intro P v0 w0 hP pv0 nWv0 hv0 jw0 w0r
        have nWw0 : ¬ W w0 := fun ww => hR_no_r w0 ww.last w0r
        have P_to_noW : ∀ t, P t → ¬ W t → O_noW t := fun t pt nwt =>
          ⟨⟨(hP t pt).1, (hP t pt).2.1, (hP t pt).2.2.1, fun e => nwt (e ▸ .refl hs)⟩,
            nwt, (hP t pt).2.2.2.1, (hP t pt).2.2.2.2⟩
        rcases jw0.suffix_out (P := W) nWw0 with ⟨_, j'⟩ | ⟨p1, c1, _, wp1, p1c1, jc1⟩
        · exact h1_noW ⟨v0, P_to_noW v0 pv0 nWv0, hv0, ⟨w0, j'.mono fun t ht => P_to_noW t ht.1 ht.2, w0r⟩⟩
        · have c1q : c1 = q := (W_ex p1 c1 wp1 p1c1 jc1.first.2).resolve_left fun e => (hP c1 jc1.first.1).2.2.2.2 e
          subst c1
          have split_W : ∀ {b}, (jb : Join G P v0 b) →
              Join G (fun t => P t ∧ ¬ W t) v0 q ∨ (¬ W b ∧ Join G (fun t => P t ∧ ¬ W t) v0 b) := by
            intro b jb
            induction jb with
            | refl h => exact .inr ⟨nWv0, .refl ⟨h, nWv0⟩⟩
            | @tail x y j' xy py ih =>
              rcases ih with jq | ⟨nwx, jx⟩
              · exact .inl jq
              · by_cases wy : W y
                · have xq : x = q := (W_ex y x wy (G.symm xy) nwx).resolve_left fun e => (hP x j'.last).2.2.2.2 e
                  exact .inl (xq ▸ jx)
                · exact .inr ⟨wy, jx.tail xy ⟨py, wy⟩⟩
          rcases split_W jw0 with jq | ⟨_, j'⟩
          · exact h1_noW ⟨v0, P_to_noW v0 pv0 nWv0, hv0,
              ⟨w0, (jq.trans jc1).mono fun t ht => P_to_noW t ht.1 ht.2, w0r⟩⟩
          · exact h1_noW ⟨v0, P_to_noW v0 pv0 nWv0, hv0,
              ⟨w0, j'.mono fun t ht => P_to_noW t ht.1 ht.2, w0r⟩⟩
      by_cases hu2_h2 : u₂ = ctx.h₂
      · subst u₂
        rcases reach_two_or_cut (R := X₂) (a := ctx.a₁) (b := ctx.b₁) (t := ctx.h₂)
            ha₁X₂ hb₁X₂ (fun h => (sub _ (hX₂R _ h)).2.2.2.2 rfl) with send2 | ⟨Y2, hY2X, hY2nh2, hY2cases⟩
        · have w1' : Can G (onSet O_ext ⊞ onSet X₂ ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2) (single r 1) := by
            have c1 := send2.trans (Can.move hv)
            exact ((c1.left (onSet O_ext)).more fun w => by simp only [addBoard]; omega).trans
              ((hreach.can (fun h => h.1.1 rfl)).more fun w => by simp only [addBoard]; omega)
          refine ctx.wins_of_split (fun w => ?_) w1' win_X1_s
          have hle := ctx.le_E_parts (P₁ := fun t => O_ext t ∨ X₂ t) (P₂ := fun t => X₁ t ∨ t = ctx.h₂)
            (fun t ht => ht.elim (fun h => h.1) (fun x2 => ⟨(sub t (hX₂R t x2)).1, (sub t (hX₂R t x2)).2.1,
              (sub t (hX₂R t x2)).2.2.1, fun e => disj_WX2 ctx.s (.refl hs) (e ▸ x2)⟩))
            (fun t ht => ht.elim (fun h => ⟨(sub t (hX₁R t h).1).1, (sub t (hX₁R t h).1).2.1,
              (sub t (hX₁R t h).1).2.2.1, (hX₁R t h).2⟩) (fun e => e ▸ ctx.h₂_od))
            (fun t ht h2 => ht.elim
              (fun h => h2.elim (fun x1 => h.2.1 (hX₁R t x1).1) h.2.2.2)
              (fun x2 => h2.elim (fun x1 => disj_X1X2 t x1 x2) (fun e => (sub t (hX₂R t x2)).2.2.2.2 e))) w
          have hon1 : onSet O_ext w + onSet X₂ w ≤ onSet (fun t => O_ext t ∨ X₂ t) w := by
            by_cases ow : O_ext w
            · have nx2 : ¬ X₂ w := fun x2 => ow.2.1 (hX₂R w x2)
              simp [onSet, ow, nx2]
            · by_cases x2w : X₂ w <;> simp [onSet, ow, x2w]
          have hon2 : onSet X₁ w + single ctx.h₂ 1 w ≤ onSet (fun t => X₁ t ∨ t = ctx.h₂) w := by
            by_cases x1w : X₁ w
            · simp [onSet, single, x1w, (sub w (hX₁R w x1w).1).2.2.2.2]
            · by_cases eh : w = ctx.h₂
              · subst w; simp [onSet, single, x1w]
              · simp [onSet, single, x1w, eh]
          simp only [addBoard] at *; omega
        · exfalso
          have hS1 : sites G (Shell G X₂ Y2) ≤ 1 := by rcases hY2cases with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
          obtain ⟨x₀, hx₀⟩ : ∃ x₀, Y2 x₀ := by rcases hY2cases with ⟨ha, _, _⟩ | ⟨ha | hb, _⟩ <;> exact ⟨_, by assumption⟩
          let Z : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ Shell G X₂ Y2 v
          have hZr : ¬ Z r := by
            rintro (e | e | e | e | hs')
            · exact ctx.d₁_ne_r e.symm
            · exact ctx.d₂_ne_r e.symm
            · exact ctx.h₁r e.symm
            · exact ctx.h₂r e.symm
            · exact nRr (hX₂R r hs'.2.1)
          have hZ5 : sites G Z ≤ 5 := by
            change sites G (fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ Shell G X₂ Y2 v) ≤ 5
            have s1 := sites_or (G := G) (fun v => v = ctx.d₁) (fun v => v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ Shell G X₂ Y2 v)
            have s2 := sites_or (G := G) (fun v => v = ctx.d₂) (fun v => v = ctx.h₁ ∨ v = ctx.h₂ ∨ Shell G X₂ Y2 v)
            have s3 := sites_or (G := G) (fun v => v = ctx.h₁) (fun v => v = ctx.h₂ ∨ Shell G X₂ Y2 v)
            have s4 := sites_or (G := G) (fun v => v = ctx.h₂) (Shell G X₂ Y2)
            simp only [sites_eq] at s1 s2 s3 s4; omega
          obtain ⟨z, hz, ⟨u, hu, uz⟩, hzr | ⟨v0, ov0, zv0, ⟨w0, jw0, w0r⟩⟩⟩ :=
            escape_of_three_pairs ctx.up hZr hZ5 (fun v hv => ⟨(sub v (hX₂R v (hY2X v hv))).1, by
              rintro (rfl | rfl | rfl | rfl | hs')
              · exact (sub _ (hX₂R _ (hY2X _ hv))).2.1 rfl
              · exact (sub _ (hX₂R _ (hY2X _ hv))).2.2.1 rfl
              · exact (sub _ (hX₂R _ (hY2X _ hv))).2.2.2.1 rfl
              · exact (sub _ (hX₂R _ (hY2X _ hv))).2.2.2.2 rfl
              · exact hs'.1 hv⟩) hx₀ fun a b ha ab nb => by
                by_cases x2b : X₂ b
                · exact .inr (.inr (.inr (.inr ⟨nb, x2b, a, ha, ab⟩)))
                · rcases exX₂ a b (hY2X a ha) ab x2b with rfl | rfl
                  · exact .inr (.inr (.inl rfl))
                  · exact absurd ab (fun h => hY2nh2 a ctx.h₂ ha h rfl)
          · by_cases x2z : X₂ z
            · exact hR_no_r z (hX₂R z x2z) hzr
            · rcases exX₂ u z (hY2X u hu) uz x2z with rfl | rfl
              · exact ctx.h₁_nr hzr
              · exact hY2nh2 u ctx.h₂ hu uz rfl
          · have nX2v0 : ¬ X₂ v0 := fun x2v => by
              have x2w : X₂ w0 := jw0.stay x2v fun a b ha ab ob => Classical.byContradiction fun nb => by
                rcases exX₂ a b ha ab nb with rfl | rfl
                · exact ob.2 (.inr (.inr (.inl rfl)))
                · exact ob.2 (.inr (.inr (.inr (.inl rfl))))
              exact hR_no_r w0 (hX₂R w0 x2w) w0r
            have nX2z : ¬ X₂ z := fun x2z => by
              rcases exX₂ z v0 x2z zv0 nX2v0 with rfl | rfl
              · exact ov0.2 (.inr (.inr (.inl rfl)))
              · exact ov0.2 (.inr (.inr (.inr (.inl rfl))))
            have zh1 : z = ctx.h₁ := (exX₂ u z (hY2X u hu) uz nX2z).resolve_right fun e => hY2nh2 u ctx.h₂ hu (e ▸ uz) rfl
            rw [zh1] at zv0
            exact shortcut_h1 (P := fun t => t ≠ r ∧ ¬ Z t)
              (fun t ⟨tr, nzt⟩ => ⟨tr, fun e => nzt (.inl e), fun e => nzt (.inr (.inl e)),
                fun e => nzt (.inr (.inr (.inl e))), fun e => nzt (.inr (.inr (.inr (.inl e))))⟩)
              ov0 (fun wv0 => s_h1 ⟨v0, wv0, G.symm zv0⟩) zv0 jw0 w0r
      by_cases hu2_q : u₂ = q
      · subst u₂
        by_cases hq_noW : G.adj q r ∨ ∃ v0, O_noW v0 ∧ G.adj q v0 ∧ ReachR G r O_noW v0
        · have wq_disj : Can G (onSet (fun t => O_noW t ∧ ¬ X₂ t ∧ t ≠ q) ⊞ single q 2) (single r 1) := by
            by_cases hqr : G.adj q r
            · exact (Can.move hqr).more fun w => by simp only [addBoard]; omega
            · rcases hq_noW with qr | ⟨v0, ov0, qv0, ⟨w0, jw0, w0r⟩⟩
              · exact absurd qr hqr
              · have nX2w0 : ¬ X₂ w0 := fun x2w => hR_no_r w0 (hX₂R w0 x2w) w0r
                have nqw0' : w0 ≠ q := fun e => hqr (e ▸ w0r)
                rcases jw0.suffix_out (P := fun t => X₂ t ∨ t = q) (not_or.2 ⟨nX2w0, nqw0'⟩) with ⟨nrv, j'⟩ | ⟨p, c, _, hp, pc, jc⟩
                · have hr' : ReachR G r (fun t => O_noW t ∧ ¬ X₂ t ∧ t ≠ q) v0 :=
                    ⟨w0, j'.mono fun t ht => ⟨ht.1, fun x => ht.2 (.inl x), fun e => ht.2 (.inr e)⟩, w0r⟩
                  exact (((Can.move qv0).left (onSet (fun t => O_noW t ∧ ¬ X₂ t ∧ t ≠ q))).more fun w => by simp only [addBoard]; omega).trans
                    ((hr'.can (fun h => h.1.1.1 rfl)).more fun w => by simp only [addBoard]; omega)
                · have pq : p = q := by
                    rcases hp with x2p | hpq
                    · rcases exX₂ p c x2p pc (fun x => jc.first.2 (.inl x)) with ec | ec
                      · exact absurd ec (fun e => jc.first.1.2.2.1 e)
                      · exact absurd (ec ▸ (.inr rfl : X₂ q ∨ q = q)) jc.first.2
                    · exact hpq
                  rw [pq] at pc
                  have hr' : ReachR G r (fun t => O_noW t ∧ ¬ X₂ t ∧ t ≠ q) c :=
                    ⟨w0, jc.mono fun t ht => ⟨ht.1, fun x => ht.2 (.inl x), fun e => ht.2 (.inr e)⟩, w0r⟩
                  exact (((Can.move pc).left (onSet (fun t => O_noW t ∧ ¬ X₂ t ∧ t ≠ q))).more fun w => by simp only [addBoard]; omega).trans
                    ((hr'.can (fun h => h.1.1.1 rfl)).more fun w => by simp only [addBoard]; omega)
          obtain ⟨tq, jtq, tqq⟩ := cut_two_reach ctx.conn ha₁X₂ (fun h => nRr (hX₂R r h)) ctx.h₁r
            (fun a b ha ab nb => (exX₂ a b ha ab nb).symm)
          have c_a1_q : Can G (onSet X₂ ⊞ single ctx.a₁ 2 ⊞ single q 1) (single q 2) :=
            (((go jtq tqq (fun h => nRq (hX₂R q h))).more fun w => by
              have := Tri.single_two ctx.a₁ w; simp only [addBoard]; omega).add (Can.refl (single q 1))).less fun w => by
              by_cases e : w = q <;> simp [addBoard, single, e]
          have w1' : Can G (onSet (fun t => O_noW t ∧ ¬ X₂ t ∧ t ≠ q) ⊞ onSet X₂ ⊞ single q 1 ⊞ single ctx.a₁ 2) (single r 1) :=
            ((c_a1_q.left (onSet (fun t => O_noW t ∧ ¬ X₂ t ∧ t ≠ q))).more fun w => by
              simp only [addBoard]; omega).trans (wq_disj.more fun w => by simp only [addBoard]; omega)
          refine ctx.wins_of_split (fun w => ?_) w1' win_X1_s
          have hle := ctx.le_E_parts (P₁ := O_noW) (P₂ := fun t => X₁ t ∨ t = ctx.h₂)
            (fun _ h => h.1)
            (fun t ht => ht.elim (fun h => ⟨(sub t (hX₁R t h).1).1, (sub t (hX₁R t h).1).2.1,
              (sub t (hX₁R t h).1).2.2.1, (hX₁R t h).2⟩) (fun e => e ▸ ctx.h₂_od))
            (fun t ht h2 => h2.elim (fun x1 => ht.2.1 (hX1_W t x1)) ht.2.2.2) w
          have hX2_noW : ∀ t, X₂ t → O_noW t := fun t xt =>
            ⟨⟨(sub t (hX₂R t xt)).1, (sub t (hX₂R t xt)).2.1, (sub t (hX₂R t xt)).2.2.1,
              fun e => disj_WX2 ctx.s (.refl hs) (e ▸ xt)⟩,
             fun wt => disj_WX2 t wt xt, (sub t (hX₂R t xt)).2.2.2.1, (sub t (hX₂R t xt)).2.2.2.2⟩
          have hq_noW_mem : O_noW q := ⟨q_od, fun wq => nRq wq.last, q_nh₁, q_nh₂⟩
          have hon1 : onSet (fun t => O_noW t ∧ ¬ X₂ t ∧ t ≠ q) w + onSet X₂ w + single q 1 w ≤ onSet O_noW w := by
            by_cases x2w : X₂ w
            · have nqw : w ≠ q := fun e => nRq (hX₂R q (e ▸ x2w))
              simp [onSet, single, x2w, nqw, hX2_noW w x2w]
            · by_cases eqw : w = q
              · subst w; simp [onSet, single, x2w, hq_noW_mem]
              · by_cases ow : O_noW w <;> simp [onSet, single, x2w, eqw, ow]
          have hon2 : onSet X₁ w + single ctx.h₂ 1 w ≤ onSet (fun t => X₁ t ∨ t = ctx.h₂) w := by
            by_cases x1w : X₁ w
            · simp [onSet, single, x1w, (sub w (hX₁R w x1w).1).2.2.2.2]
            · by_cases eh : w = ctx.h₂
              · subst w; simp [onSet, single, x1w]
              · simp [onSet, single, x1w, eh]
          simp only [addBoard] at *; omega
        · exfalso
          let Z : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ v = q
          have hZr : ¬ Z r := by
            rintro (e | e | e | e | e); exact ctx.d₁_ne_r e.symm; exact ctx.d₂_ne_r e.symm
            exact ctx.h₁r e.symm; exact ctx.h₂r e.symm; exact q_od.1 e.symm
          have hZ5 : sites G Z ≤ 5 := by
            change sites G (fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ v = q) ≤ 5
            have s1 := sites_or (G := G) (fun v => v = ctx.d₁) (fun v => v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ v = q)
            have s2 := sites_or (G := G) (fun v => v = ctx.d₂) (fun v => v = ctx.h₁ ∨ v = ctx.h₂ ∨ v = q)
            have s3 := sites_or (G := G) (fun v => v = ctx.h₁) (fun v => v = ctx.h₂ ∨ v = q)
            have s4 := sites_or (G := G) (fun v => v = ctx.h₂) (fun v => v = q)
            simp only [sites_eq] at s1 s2 s3 s4; omega
          obtain ⟨z, hz, ⟨u, hu, uz⟩, hzr | ⟨v0, ov0, zv0, ⟨w0, jw0, w0r⟩⟩⟩ :=
            escape_of_three_pairs ctx.up hZr hZ5 (fun v hv => ⟨(sub v (hX₂R v hv)).1, by
              rintro (rfl | rfl | rfl | rfl | rfl)
              · exact (sub _ (hX₂R _ hv)).2.1 rfl
              · exact (sub _ (hX₂R _ hv)).2.2.1 rfl
              · exact (sub _ (hX₂R _ hv)).2.2.2.1 rfl
              · exact (sub _ (hX₂R _ hv)).2.2.2.2 rfl
              · exact nRq (hX₂R _ hv)⟩) ha₁X₂ fun a b ha ab nb =>
                (exX₂ a b ha ab nb).elim (fun e => .inr (.inr (.inl e))) (fun e => .inr (.inr (.inr (.inr e))))
          · have nX2z : ¬ X₂ z := fun x2z => by
              rcases hz with rfl | rfl | rfl | rfl | rfl
              · exact (sub _ (hX₂R _ x2z)).2.1 rfl
              · exact (sub _ (hX₂R _ x2z)).2.2.1 rfl
              · exact (sub _ (hX₂R _ x2z)).2.2.2.1 rfl
              · exact (sub _ (hX₂R _ x2z)).2.2.2.2 rfl
              · exact nRq (hX₂R _ x2z)
            rcases exX₂ u z hu uz nX2z with ez | ez
            · exact ctx.h₁_nr (ez ▸ hzr)
            · exact hq_noW (.inl (ez ▸ hzr))
          · have nX2z : ¬ X₂ z := fun x2z => by
              rcases hz with rfl | rfl | rfl | rfl | rfl
              · exact (sub _ (hX₂R _ x2z)).2.1 rfl
              · exact (sub _ (hX₂R _ x2z)).2.2.1 rfl
              · exact (sub _ (hX₂R _ x2z)).2.2.2.1 rfl
              · exact (sub _ (hX₂R _ x2z)).2.2.2.2 rfl
              · exact nRq (hX₂R _ x2z)
            have nWv0 : ¬ W v0 := fun wv0 => by
              have ww0 : W w0 := jw0.stay wv0 fun a b ha ab ob => Classical.byContradiction fun nb => by
                rcases W_ex a b ha ab nb with eb | eb
                · exact ob.2 (.inr (.inr (.inr (.inl eb))))
                · exact ob.2 (.inr (.inr (.inr (.inr eb))))
              exact hR_no_r w0 ww0.last w0r
            have oz_to_noW : ∀ t, (t ≠ r ∧ ¬ Z t) → ¬ W t → O_noW t := fun t ⟨tr, nzt⟩ nwt =>
              ⟨⟨tr, fun e => nzt (.inl e), fun e => nzt (.inr (.inl e)), fun e => nwt (e ▸ .refl hs)⟩,
                nwt, fun e => nzt (.inr (.inr (.inl e))), fun e => nzt (.inr (.inr (.inr (.inl e))))⟩
            have stay_nW : ∀ t, Join G (fun a => a ≠ r ∧ ¬ Z a) v0 t → ¬ W t := fun t jt wt => by
              have ww0 : W w0 := (jt.symm.trans jw0).stay wt fun a b ha ab ob => Classical.byContradiction fun nb => by
                rcases W_ex a b ha ab nb with eb | eb
                · exact ob.2 (.inr (.inr (.inr (.inl eb))))
                · exact ob.2 (.inr (.inr (.inr (.inr eb))))
              exact hR_no_r w0 ww0.last w0r
            have lift_noW : ∀ {t}, (jt : Join G (fun a => a ≠ r ∧ ¬ Z a) v0 t) → Join G O_noW v0 t := by
              intro t jt
              induction jt with
              | refl _ => exact .refl (oz_to_noW v0 ov0 nWv0)
              | @tail a b j' ab ob ih => exact ih.tail ab (oz_to_noW b ob (stay_nW b (j'.tail ab ob)))
            have hr_v0 : ReachR G r O_noW v0 := ⟨w0, lift_noW jw0, w0r⟩
            rcases exX₂ u z hu uz nX2z with ez | ez
            · exact h1_noW ⟨v0, oz_to_noW v0 ov0 nWv0, ez ▸ zv0, hr_v0⟩
            · exact hq_noW (.inr ⟨v0, oz_to_noW v0 ov0 nWv0, ez ▸ zv0, hr_v0⟩)
      have hu2_R : R u₂ := by
        obtain ⟨u, ju, uu2⟩ := cut_two_reach ctx.conn ha₁X₂ (fun h => nRr (hX₂R r h)) ctx.h₁r
          (fun a b ha ab nb => (exX₂ a b ha ab nb).symm)
        by_cases ru2 : R u₂
        · exact ru2
        · exfalso
          rcases ex u u₂ (hX₂R u ju.last) uu2 ru2 with e | e | e
          · exact ctx.no_one_exit (W := X₂) (x₀ := ctx.a₁) (u := ctx.h₁) ha₁X₂ (fun h => nRr (hX₂R r h))
              ctx.h₁r fun a b ha ab nb => (exX₂ a b ha ab nb).elim id (fun eb => eb.trans e)
          · exact hu2_h2 e
          · exact hu2_q e
      let O_nq : V → Prop := fun t => O_noW t ∧ t ≠ q
      by_cases h1_d2 : G.adj ctx.h₁ ctx.d₂ ∨ ∃ v0 w0, O_nq v0 ∧ G.adj ctx.h₁ v0 ∧ Join G O_nq v0 w0 ∧ G.adj w0 ctx.d₂
      · let P_h1_d2 : V → Prop := fun t => O_nq t ∧ ¬ ReachR G r O_noW t
        have c_h1_d2 : Can G (onSet P_h1_d2 ⊞ single ctx.h₁ 1 ⊞ single ctx.a₁ 2) (single ctx.d₂ 1) := by
          have c2 : Can G (single ctx.h₁ 1 ⊞ single ctx.a₁ 2) (single ctx.h₁ 2) :=
            ((Can.refl (single ctx.h₁ 1)).add (Can.move ctx.a₁h₁)).less fun u => by by_cases e : u = ctx.h₁ <;> simp [addBoard, single, e]
          rcases h1_d2 with hd | ⟨v0, w0, ov0, hv0, jw0, wd2⟩
          · exact ((c2.trans (Can.move hd)).more fun u => by simp only [addBoard]; omega)
          · have stay : ∀ t, Join G O_nq v0 t → ¬ ReachR G r O_noW t := fun t jt hr =>
              h1_noW ⟨v0, ov0.1, hv0, ⟨hr.choose, (jt.mono fun _ h => h.1).trans hr.choose_spec.1, hr.choose_spec.2⟩⟩
            have lift : ∀ {t}, (jt : Join G O_nq v0 t) → Join G P_h1_d2 v0 t := by
              intro t jt
              induction jt with
              | refl _ => exact .refl ⟨ov0, stay v0 (.refl ov0)⟩
              | @tail a b j' ab ob ih => exact ih.tail ab ⟨ob, stay b (j'.tail ab ob)⟩
            have c_walk : Can G (onSet P_h1_d2 ⊞ single v0 1) (single ctx.d₂ 1) :=
              go (lift jw0) wd2 (fun h => h.1.1.1.2.2.1 rfl)
            exact (((c2.trans (Can.move hv0)).left (onSet P_h1_d2)).more fun u => by simp only [addBoard]; omega).trans
              (c_walk.more fun u => by simp only [addBoard]; omega)
        have hreach_pos : ReachR G r (fun t => O_ext t ∧ ReachR G r O_noW t) v := by
          obtain ⟨w0, jw0, w0r⟩ := hreach
          have hsub_o : ∀ t, O_ext t → O_noW t := fun t ht => ⟨ht.1, fun wt => ht.2.1 wt.last, ht.2.2.1, ht.2.2.2⟩
          have hreach_all : ∀ t, Join G O_ext v t → ReachR G r O_noW t := fun t jt =>
            ⟨w0, (jt.symm.trans jw0).mono hsub_o, w0r⟩
          have lift2 : ∀ {t}, (jt : Join G O_ext v t) → Join G (fun a => O_ext a ∧ ReachR G r O_noW a) v t := by
            intro t jt
            induction jt with
            | refl h => exact .refl ⟨h, hreach_all v (.refl h)⟩
            | @tail a b j' ab ob ih => exact ih.tail ab ⟨ob, hreach_all b (j'.tail ab ob)⟩
          exact ⟨w0, lift2 jw0, w0r⟩
        have w1' := ctx.win_h₂_path ctx.a₂h₂ hv hreach_pos (fun h => h.1.1.1 rfl)
        have c_h2_d2 : Can G (onSet X₁ ⊞ single ctx.b₂ 2 ⊞ single ctx.s 2) (single ctx.d₂ 1) := by
          have c_s := ctx.send_from_s j_s_h2_X1 th2_h2 (by rintro (h | e); exact (sub _ (hX₁R _ h).1).2.2.2.2 rfl; exact ctx.sh₂ e.symm)
          have c_2 : Can G (onSet X₁ ⊞ single ctx.b₂ 2 ⊞ single ctx.s 2) (single ctx.h₂ 2) :=
            ((c_s.add (Can.move ctx.b₂h₂)).more fun u => by
              have hsub : onSet (fun v => (X₁ v ∨ v = ctx.s) ∧ v ≠ ctx.s) u ≤ onSet X₁ u := by
                by_cases h : X₁ u <;> simp [onSet, h] <;> split <;> omega
              simp only [addBoard]; omega).less fun u => by by_cases e : u = ctx.h₂ <;> simp [addBoard, single, e]
          exact c_2.trans (Can.move ctx.hd₂)
        have w2' : Can G (onSet P_h1_d2 ⊞ onSet X₁ ⊞ single ctx.h₁ 1 ⊞ single ctx.a₁ 2 ⊞ single ctx.b₂ 2 ⊞ single ctx.s 2) (single r 1) :=
          (LeafFiveProof.can_join_door ctx.d₂r c_h1_d2 c_h2_d2).more fun u => by simp only [addBoard]; omega
        refine ctx.wins_of_split (fun w => ?_) w1' w2'
        have hle := ctx.le_E_parts
          (P₁ := fun t => (O_ext t ∧ ReachR G r O_noW t) ∨ t = ctx.h₂)
          (P₂ := fun t => P_h1_d2 t ∨ X₁ t ∨ t = ctx.h₁)
          (fun t ht => ht.elim (fun h => h.1.1) (fun e => e ▸ ctx.h₂_od))
          (fun t ht => ht.elim (fun h => h.1.1.1) (fun h => h.elim
            (fun x1 => ⟨(sub t (hX₁R t x1).1).1, (sub t (hX₁R t x1).1).2.1, (sub t (hX₁R t x1).1).2.2.1, (hX₁R t x1).2⟩)
            (fun e => e ▸ ctx.h₁_od)))
          (fun t ht h2 => ht.elim
            (fun h => h2.elim (fun p => p.2 h.2) (fun h' => h'.elim (fun x1 => h.1.2.1 (hX₁R t x1).1) h.1.2.2.1))
            (fun e => h2.elim (fun p => p.1.1.2.2.2 e) (fun h' => h'.elim
              (fun x1 => (sub t (hX₁R t x1).1).2.2.2.2 e) (fun e1 => ctx.h₁₂ (e1.symm.trans e))))) w
        have hon1 : onSet (fun t => O_ext t ∧ ReachR G r O_noW t) w + single ctx.h₂ 1 w ≤
            onSet (fun t => (O_ext t ∧ ReachR G r O_noW t) ∨ t = ctx.h₂) w := by
          by_cases ow : O_ext w ∧ ReachR G r O_noW w
          · simp [onSet, single, ow, ow.1.2.2.2]
          · by_cases eh : w = ctx.h₂
            · subst w; simp [onSet, single, ow]
            · simp [onSet, single, ow, eh]
        have hon2 : onSet P_h1_d2 w + onSet X₁ w + single ctx.h₁ 1 w ≤
            onSet (fun t => P_h1_d2 t ∨ X₁ t ∨ t = ctx.h₁) w := by
          by_cases pw : P_h1_d2 w
          · have nx1 : ¬ X₁ w := fun x1 => pw.1.1.2.1 (hX1_W w x1)
            simp [onSet, single, pw, nx1, pw.1.1.2.2.1]
          · by_cases x1w : X₁ w
            · simp [onSet, single, pw, x1w, (sub w (hX₁R w x1w).1).2.2.2.1]
            · by_cases eh : w = ctx.h₁
              · subst w; simp [onSet, single, pw, x1w]
              · simp [onSet, single, pw, x1w, eh]
        simp only [addBoard] at *; omega
      · exfalso
        let K_h1 : V → Prop := fun t => O_nq t ∧ ∃ v0, O_nq v0 ∧ G.adj ctx.h₁ v0 ∧ Join G O_nq v0 t
        let L₁ : V → Prop := fun v => v = ctx.h₁ ∨ v = u₂
        let M₃ : V → Prop := fun v => (R v ∧ ¬ W v) ∨ K_h1 v
        let L₂ : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.h₂ ∨ v = q
        let kl : V → Nat := fun v => if X₂ v then 1 else if L₁ v then 2 else if M₃ v then 3 else if L₂ v then 4 else 0
        have hkr : kl r = 0 := by
          have h1 : ¬ X₂ r := fun h => nRr (hX₂R r h)
          have h2 : ¬ L₁ r := by rintro (e | e); exact ctx.h₁r e.symm; exact u₂r e.symm
          have h3 : ¬ M₃ r := by rintro (⟨h, _⟩ | h); exact nRr h; exact h.1.1.1.1 rfl
          have h4 : ¬ L₂ r := by rintro (e | e | e); exact ctx.d₁_ne_r e.symm; exact ctx.h₂r e.symm; exact q_od.1 e.symm
          simp [kl, h1, h2, h3, h4]
        have hka1 : kl ctx.a₁ = 1 := by simp [kl, ha₁X₂]
        have hstep_M : ∀ a b, (L₁ a ∨ M₃ a) → G.adj a b → X₂ b ∨ L₁ b ∨ M₃ b ∨ L₂ b := by
          intro a b ha ab
          by_cases bX : X₂ b; · exact .inl bX
          by_cases bL1 : L₁ b; · exact .inr (.inl bL1)
          by_cases bM : M₃ b; · exact .inr (.inr (.inl bM))
          right; right; right
          by_cases bd1 : b = ctx.d₁; · exact .inl bd1
          by_cases bh2 : b = ctx.h₂; · exact .inr (.inl bh2)
          by_cases bq : b = q; · exact .inr (.inr bq)
          exfalso
          have bh1 : b ≠ ctx.h₁ := fun e => bL1 (.inl e)
          rcases ha with (rfl | hau2) | (⟨ra, nwa⟩ | ⟨oa, v0, ov0, hv0, jv0⟩)
          · have br : b ≠ r := fun e => ctx.h₁_nr (e ▸ ab)
            have bd2 : b ≠ ctx.d₂ := fun e => h1_d2 (.inl (e ▸ ab))
            have nWb : ¬ W b := fun wb => s_h1 ⟨b, wb, G.symm ab⟩
            have bs : b ≠ ctx.s := fun e => nWb (e ▸ .refl hs)
            have ob : O_nq b := ⟨⟨⟨br, bd1, bd2, bs⟩, nWb, bh1, bh2⟩, bq⟩
            exact bM (.inr ⟨ob, b, ob, ab, .refl ob⟩)
          · subst a
            by_cases rb : R b
            · have nWb : ¬ W b := fun wb => nu2_W (wb.tail (G.symm ab) hu2_R)
              exact bM (.inl ⟨rb, nWb⟩)
            · rcases ex u₂ b hu2_R ab rb with eb | eb | eb
              · exact bh1 eb
              · exact bh2 eb
              · exact bq eb
          · by_cases rb : R b
            · have nWb : ¬ W b := fun wb => nwa (wb.tail (G.symm ab) ra)
              exact bM (.inl ⟨rb, nWb⟩)
            · rcases ex a b ra ab rb with eb | eb | eb
              · exact bh1 eb
              · exact bh2 eb
              · exact bq eb
          · have br : b ≠ r := fun e => h1_noW ⟨v0, ov0.1, hv0, ⟨a, jv0.mono fun _ h => h.1, e ▸ ab⟩⟩
            have bd2 : b ≠ ctx.d₂ := fun e => h1_d2 (.inr ⟨v0, a, ov0, hv0, jv0, e ▸ ab⟩)
            have nWb : ¬ W b := fun wb => by
              rcases W_ex b a wb (G.symm ab) oa.1.2.1 with e | e
              · exact oa.1.2.2.2 e
              · exact oa.2 e
            have bs : b ≠ ctx.s := fun e => nWb (e ▸ .refl hs)
            have ob : O_nq b := ⟨⟨⟨br, bd1, bd2, bs⟩, nWb, bh1, bh2⟩, bq⟩
            exact bM (.inr ⟨ob, v0, ov0, hv0, jv0.tail ab ob⟩)
        have hbig := upN_two_layers ctx.up kl hkr hka1
          (fun a b ab ha => by
            have ax : X₂ a := by
              by_cases h : X₂ a
              · exact h
              · simp only [kl, if_neg h] at ha
                split at ha; · omega
                split at ha; · omega
                split at ha <;> omega
            by_cases bx : X₂ b
            · left; simp [kl, bx]
            · right; have bl1 : L₁ b := exX₂ a b ax ab bx; simp [kl, bx, bl1])
          (fun a b ab ha => by
            have aLM : L₁ a ∨ M₃ a := by
              by_cases h1 : X₂ a; · simp [kl, h1] at ha
              by_cases h2 : L₁ a; · exact .inl h2
              by_cases h3 : M₃ a; · exact .inr h3
              simp only [kl, if_neg h1, if_neg h2, if_neg h3] at ha; split at ha <;> omega
            rcases hstep_M a b aLM ab with h | h | h | h
            · simp [kl, h]
            · by_cases hx : X₂ b
              · simp [kl, hx]
              · simp [kl, hx, h]
            · by_cases hx : X₂ b; · simp [kl, hx]
              by_cases hl : L₁ b; · simp [kl, hx, hl]
              simp [kl, hx, hl, h]
            · by_cases hx : X₂ b; · simp [kl, hx]
              by_cases hl : L₁ b; · simp [kl, hx, hl]
              by_cases hm : M₃ b; · simp [kl, hx, hl, hm]
              simp [kl, hx, hl, hm, h])
          (fun v => by simp only [kl]; split; omega; split; omega; split; omega; split <;> omega)
        have hsmall : sites G (fun v => kl v = 2 ∨ kl v = 4) ≤ sites G (fun v => L₁ v ∨ L₂ v) :=
          sites_mono fun v hv => by
            by_cases h1 : X₂ v; · simp [kl, h1] at hv
            by_cases h2 : L₁ v; · exact .inl h2
            by_cases h3 : M₃ v; · simp [kl, h1, h2, h3] at hv
            by_cases h4 : L₂ v; · exact .inr h4
            simp [kl, h1, h2, h3, h4] at hv
        have hL12 : sites G (fun v => L₁ v ∨ L₂ v) ≤ 5 := by
          have s0 := sites_or (G := G) L₁ L₂
          have s1 : sites G L₁ ≤ 2 := by
            change sites G (fun v => v = ctx.h₁ ∨ v = u₂) ≤ 2
            have := sites_or (G := G) (fun v => v = ctx.h₁) (fun v => v = u₂)
            simp only [sites_eq] at this; omega
          have s2 : sites G L₂ ≤ 3 := by
            change sites G (fun v => v = ctx.d₁ ∨ v = ctx.h₂ ∨ v = q) ≤ 3
            have a := sites_or (G := G) (fun v => v = ctx.d₁) (fun v => v = ctx.h₂ ∨ v = q)
            have b := sites_or (G := G) (fun v => v = ctx.h₂) (fun v => v = q)
            simp only [sites_eq] at a b; omega
          omega
        omega
  -- Branch 3: NEITHER `h₁` NOR `h₂` reaches `r` via `O_ext`!
  have q_esc : G.adj q r ∨ ∃ v, O_out v ∧ G.adj q v ∧ ReachR G r O_out v := by
    let Z : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ v = q
    have hZr : ¬ Z r := by
      rintro (e | e | e | e | e); exact ctx.d₁_ne_r e.symm; exact ctx.d₂_ne_r e.symm
      exact ctx.h₁r e.symm; exact ctx.h₂r e.symm; exact q_od.1 e.symm
    have hZ5 : sites G Z ≤ 5 := by
      change sites G (fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ v = q) ≤ 5
      have s1 := sites_or (G := G) (fun v => v = ctx.d₁) (fun v => v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ v = q)
      have s2 := sites_or (G := G) (fun v => v = ctx.d₂) (fun v => v = ctx.h₁ ∨ v = ctx.h₂ ∨ v = q)
      have s3 := sites_or (G := G) (fun v => v = ctx.h₁) (fun v => v = ctx.h₂ ∨ v = q)
      have s4 := sites_or (G := G) (fun v => v = ctx.h₂) (fun v => v = q)
      simp only [sites_eq] at s1 s2 s3 s4; omega
    obtain ⟨z, hz, ⟨u, hu, uz⟩, hzr | ⟨v0, ov0, zv0, ⟨w0, jw0, w0r⟩⟩⟩ :=
      escape_of_three_pairs ctx.up hZr hZ5 (fun v hv => ⟨(sub v hv).1, by
        rintro (rfl | rfl | rfl | rfl | rfl)
        · exact (sub _ hv).2.1 rfl
        · exact (sub _ hv).2.2.1 rfl
        · exact (sub _ hv).2.2.2.1 rfl
        · exact (sub _ hv).2.2.2.2 rfl
        · exact nRq hv⟩) hs fun a b ha ab nb =>
          (ex a b ha ab nb).elim (fun e => .inr (.inr (.inl e)))
            (fun h => h.elim (fun e => .inr (.inr (.inr (.inl e)))) (fun e => .inr (.inr (.inr (.inr e)))))
    · have nRz : ¬ R z := fun rz => by
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · exact (sub _ rz).2.1 rfl
        · exact (sub _ rz).2.2.1 rfl
        · exact (sub _ rz).2.2.2.1 rfl
        · exact (sub _ rz).2.2.2.2 rfl
        · exact nRq rz
      rcases ex u z hu uz nRz with ez | ez | ez
      · exact absurd (ez ▸ hzr) ctx.h₁_nr
      · exact absurd (ez ▸ hzr) ctx.h₂_nr
      · exact .inl (ez ▸ hzr)
    · have nRz : ¬ R z := fun rz => by
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · exact (sub _ rz).2.1 rfl
        · exact (sub _ rz).2.2.1 rfl
        · exact (sub _ rz).2.2.2.1 rfl
        · exact (sub _ rz).2.2.2.2 rfl
        · exact nRq rz
      have nRv0 : ¬ R v0 := fun rv0 => by
        have rw0 : R w0 := jw0.stay rv0 fun a b ha ab ob => Classical.byContradiction fun nb => by
          rcases ex a b ha ab nb with eb | eb | eb
          · exact ob.2 (.inr (.inr (.inl eb)))
          · exact ob.2 (.inr (.inr (.inr (.inl eb))))
          · exact ob.2 (.inr (.inr (.inr (.inr eb))))
        exact hR_no_r w0 rw0 w0r
      have oz_out : ∀ t, (t ≠ r ∧ ¬ Z t) → ¬ R t → O_out t := fun t ⟨tr, nzt⟩ nrt =>
        ⟨⟨⟨tr, fun e => nzt (.inl e), fun e => nzt (.inr (.inl e)), fun e => nrt (e ▸ hs)⟩,
          nrt, fun e => nzt (.inr (.inr (.inl e))), fun e => nzt (.inr (.inr (.inr (.inl e))))⟩,
          fun e => nzt (.inr (.inr (.inr (.inr e))))⟩
      have stay_nR : ∀ t, Join G (fun a => a ≠ r ∧ ¬ Z a) v0 t → ¬ R t := fun t jt rt => by
        have rw0 : R w0 := (jt.symm.trans jw0).stay rt fun a b ha ab ob => Classical.byContradiction fun nb => by
          rcases ex a b ha ab nb with eb | eb | eb
          · exact ob.2 (.inr (.inr (.inl eb)))
          · exact ob.2 (.inr (.inr (.inr (.inl eb))))
          · exact ob.2 (.inr (.inr (.inr (.inr eb))))
        exact hR_no_r w0 rw0 w0r
      have lift : ∀ {t}, (jt : Join G (fun a => a ≠ r ∧ ¬ Z a) v0 t) → Join G O_out v0 t := by
        intro t jt
        induction jt with
        | refl _ => exact .refl (oz_out v0 ov0 nRv0)
        | @tail a b j' ab ob ih => exact ih.tail ab (oz_out b ob (stay_nR b (j'.tail ab ob)))
      have hr_out : ReachR G r O_out v0 := ⟨w0, lift jw0, w0r⟩
      have hr_ext : ReachR G r O_ext v0 := ⟨w0, (lift jw0).mono fun _ h => h.1, w0r⟩
      rcases ex u z hu uz nRz with ez | ez | ez
      · exact absurd ⟨v0, (oz_out v0 ov0 nRv0).1, ez ▸ zv0, hr_ext⟩ h1_ext
      · exact absurd ⟨v0, (oz_out v0 ov0 nRv0).1, ez ▸ zv0, hr_ext⟩ h2_ext
      · exact .inr ⟨v0, oz_out v0 ov0 nRv0, ez ▸ zv0, hr_out⟩
  have win_q : Can G (onSet O_out ⊞ single q 2) (single r 1) := by
    rcases q_esc with qr | ⟨v, ov, qv, hr⟩
    · exact (Can.move qr).more fun w => by simp only [addBoard]; omega
    · exact (((Can.move qv).left (onSet O_out)).more fun w => by simp only [addBoard]; omega).trans
        ((hr.can (fun h => h.1.1.1 rfl)).more fun w => by simp only [addBoard]; omega)
  -- Check if `h₂` reaches `h₁` via `O_out` (or `h₂ ~ h₁`): if so, `h₂ → (O_out \ ReachR) → h₁` + `a₁, b₁, h₁` wins, and `s → R → q → Q_q → r` wins!
  by_cases h2_to_h1 : G.adj ctx.h₂ ctx.h₁ ∨ ∃ v0 w0, O_out v0 ∧ G.adj ctx.h₂ v0 ∧ Join G O_out v0 w0 ∧ G.adj w0 ctx.h₁
  · by_cases s_q : ∃ t, Join G R ctx.s t ∧ G.adj t q
    · obtain ⟨ts, jts, tsq⟩ := s_q
      let O_dead : V → Prop := fun t => O_out t ∧ ¬ ReachR G r O_out t
      let O_live : V → Prop := fun t => O_out t ∧ ReachR G r O_out t
      have w1_h1 : Can G (onSet O_dead ⊞ single ctx.h₁ 1 ⊞ single ctx.h₂ 1 ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2 ⊞ single ctx.a₂ 2) (single r 1) := by
        have c_h2_h1 : Can G (onSet O_dead ⊞ single ctx.h₂ 1 ⊞ single ctx.a₂ 2) (single ctx.h₁ 1) := by
          have c2 : Can G (single ctx.h₂ 1 ⊞ single ctx.a₂ 2) (single ctx.h₂ 2) :=
            ((Can.refl (single ctx.h₂ 1)).add (Can.move ctx.a₂h₂)).less fun u => by by_cases e : u = ctx.h₂ <;> simp [addBoard, single, e]
          rcases h2_to_h1 with hh | ⟨v0, w0, ov0, hv0, jw0, wh1⟩
          · exact (c2.trans (Can.move hh)).more fun u => by simp only [addBoard]; omega
          · have stay : ∀ t, Join G O_out v0 t → ¬ ReachR G r O_out t := fun t jt hr =>
              h2_ext ⟨v0, ov0.1, hv0, ⟨hr.choose, (jt.trans hr.choose_spec.1).mono fun _ h => h.1, hr.choose_spec.2⟩⟩
            have lift : ∀ {t}, (jt : Join G O_out v0 t) → Join G O_dead v0 t := by
              intro t jt
              induction jt with
              | refl _ => exact .refl ⟨ov0, stay v0 (.refl ov0)⟩
              | @tail a b j' ab ob ih => exact ih.tail ab ⟨ob, stay b (j'.tail ab ob)⟩
            exact (((c2.trans (Can.move hv0)).left (onSet O_dead)).more fun u => by simp only [addBoard]; omega).trans
              ((go (lift jw0) wh1 (fun h => h.1.1.2.2.1 rfl)).more fun u => by simp only [addBoard]; omega)
        have c4 : Can G (onSet O_dead ⊞ single ctx.h₁ 1 ⊞ single ctx.h₂ 1 ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2 ⊞ single ctx.a₂ 2) (single ctx.h₁ 4) :=
          ((((c_h2_h1.add (Can.refl (single ctx.h₁ 1))).add (Can.move ctx.a₁h₁)).add (Can.move ctx.b₁h₁)).more fun u => by
            simp only [addBoard]; omega).less fun u => by by_cases e : u = ctx.h₁ <;> simp [addBoard, single, e]
        exact c4.trans (Can.deliver.2 (hub_four_delivers ctx.hd₁ ctx.d₁r))
      have win_q_live : Can G (onSet O_live ⊞ single q 2) (single r 1) := by
        rcases q_esc with qr | ⟨v, ov, qv, ⟨w0, jw0, w0r⟩⟩
        · exact (Can.move qr).more fun u => by simp only [addBoard]; omega
        · have all_live : ∀ t, Join G O_out v t → ReachR G r O_out t := fun t jt => ⟨w0, jt.symm.trans jw0, w0r⟩
          have lift : ∀ {t}, (jt : Join G O_out v t) → Join G O_live v t := by
            intro t jt
            induction jt with
            | refl _ => exact .refl ⟨ov, all_live v (.refl ov)⟩
            | @tail a b j' ab ob ih => exact ih.tail ab ⟨ob, all_live b (j'.tail ab ob)⟩
          have hrl : ReachR G r O_live v := ⟨w0, lift jw0, w0r⟩
          exact (((Can.move qv).left (onSet O_live)).more fun u => by simp only [addBoard]; omega).trans
            ((hrl.can (fun h => h.1.1.1.1 rfl)).more fun u => by simp only [addBoard]; omega)
      have w2_q : Can G (onSet O_live ⊞ onSet (fun v => R v ∧ v ≠ ctx.s) ⊞ single q 1 ⊞ single ctx.s 2) (single r 1) := by
        have cq : Can G (onSet (fun v => R v ∧ v ≠ ctx.s) ⊞ single ctx.s 2 ⊞ single q 1) (single q 2) :=
          ((ctx.send_from_s jts tsq nRq).add (Can.refl (single q 1))).less fun u => by by_cases e : u = q <;> simp [addBoard, single, e]
        exact ((cq.left (onSet O_live)).more fun u => by simp only [addBoard]; omega).trans
          (win_q_live.more fun u => by simp only [addBoard]; omega)
      refine ctx.wins_of_split (fun w => ?_) w1_h1 w2_q
      have hle := ctx.le_E_parts
        (P₁ := fun t => O_dead t ∨ t = ctx.h₁ ∨ t = ctx.h₂)
        (P₂ := fun t => O_live t ∨ (R t ∧ t ≠ ctx.s) ∨ t = q)
        (fun t ht => ht.elim (fun h => h.1.1.1) (fun h => h.elim (fun e => e ▸ ctx.h₁_od) (fun e => e ▸ ctx.h₂_od)))
        (fun t ht => ht.elim (fun h => h.1.1.1) (fun h => h.elim
          (fun r' => ⟨(sub t r'.1).1, (sub t r'.1).2.1, (sub t r'.1).2.2.1, r'.2⟩) (fun e => e ▸ q_od)))
        (fun t ht h2 => ht.elim
          (fun d => h2.elim (fun l => d.2 l.2) (fun h => h.elim (fun r' => d.1.1.2.1 r'.1) d.1.2))
          (fun h => h.elim
            (fun e => h2.elim (fun l => l.1.1.2.2.1 e) (fun h' => h'.elim (fun r' => (sub t r'.1).2.2.2.1 e) (fun eq' => q_nh₁ (eq'.symm.trans e))))
            (fun e => h2.elim (fun l => l.1.1.2.2.2 e) (fun h' => h'.elim (fun r' => (sub t r'.1).2.2.2.2 e) (fun eq' => q_nh₂ (eq'.symm.trans e)))))) w
      have hon1 : onSet O_dead w + single ctx.h₁ 1 w + single ctx.h₂ 1 w ≤
          onSet (fun t => O_dead t ∨ t = ctx.h₁ ∨ t = ctx.h₂) w := by
        by_cases dw : O_dead w
        · simp [onSet, single, dw, dw.1.1.2.2.1, dw.1.1.2.2.2]
        · by_cases e1 : w = ctx.h₁
          · subst w; simp [onSet, single, dw, ctx.h₁₂]
          · by_cases e2 : w = ctx.h₂
            · subst w; simp [onSet, single, dw, ctx.h₁₂.symm]
            · simp [onSet, single, dw, e1, e2]
      have hon2 : onSet O_live w + onSet (fun t => R t ∧ t ≠ ctx.s) w + single q 1 w ≤
          onSet (fun t => O_live t ∨ (R t ∧ t ≠ ctx.s) ∨ t = q) w := by
        by_cases lw : O_live w
        · have nrw : ¬ (R w ∧ w ≠ ctx.s) := fun r' => lw.1.1.2.1 r'.1
          simp [onSet, single, lw, nrw, lw.1.2]
        · by_cases rw' : R w ∧ w ≠ ctx.s
          · have nqw : w ≠ q := fun e => nRq (e ▸ rw'.1)
            simp [onSet, single, lw, rw', nqw]
          · by_cases eqw : w = q
            · subst w; simp [onSet, single, lw, rw']
            · simp [onSet, single, lw, rw', eqw]
      simp only [addBoard] at *; omega
    · -- `s` does NOT reach `q` inside `R` → `comp_R(s)` has `N ⊆ {h₁, h₂}` → `closed_two_hubs_no_s`!
      refine ctx.closed_two_hubs_no_s (R := Join G R ctx.s) (fun v hv => sub v hv.last) (.refl hs) fun a b ha ab nb => ?_
      have nRb : ¬ R b := fun rb => nb (ha.tail ab rb)
      rcases ex a b ha.last ab nRb with eb | eb | eb
      · exact .inl eb
      · exact .inr eb
      · exact absurd ⟨a, ha, eb ▸ ab⟩ s_q
  -- Shared closure for ANY `W ⊆ R` with `a₂, b₂, s ∈ W`, `h₁ ∉ N(W)`, `a₁, b₁ ∉ W`, and `N(W) ⊆ {h₂, q}` or `{h₂, c}`:
  have close_W_q : ∀ (W : V → Prop), (∀ v, W v → R v) → W ctx.a₂ → W ctx.b₂ → W ctx.s →
      ¬ W ctx.a₁ → ¬ W ctx.b₁ → (∀ a, W a → ¬ G.adj a ctx.h₁) →
      ((∀ a b, W a → G.adj a b → ¬ W b → b = ctx.h₂ ∨ b = q) ∨
       ∃ c, R c ∧ ¬ W c ∧ ∀ a b, W a → G.adj a b → ¬ W b → b = ctx.h₂ ∨ b = c) →
      Delivers G E r 2 := by
    intro W hWR ha2W hb2W hsW na1W nb1W nWh1 hWex
    let R'' : V → Prop := fun v => R v ∧ ¬ W v
    obtain ⟨tw, jtw, twh2⟩ : ∃ t, Join G W ctx.s t ∧ G.adj t ctx.h₂ := by
      rcases hWex with exq | ⟨c, rc, _, exc⟩
      · exact cut_two_reach ctx.conn hsW (fun h => nRr (hWR r h)) q_od.1 exq
      · exact cut_two_reach ctx.conn hsW (fun h => nRr (hWR r h)) (sub c rc).1 exc
    have win_W : Can G (onSet (fun v => W v ∧ v ≠ ctx.s) ⊞ single ctx.h₂ 1 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2 ⊞ single ctx.s 2) (single r 1) :=
      ctx.win_h₂_three jtw twh2 (fun h => (sub _ (hWR _ h)).2.2.2.2 rfl)
    -- Check `h₁` reaching `r` avoiding `W ∪ {d₁, d₂, h₁, h₂}` first!
    let O_noW : V → Prop := fun t => ctx.Od t ∧ ¬ W t ∧ t ≠ ctx.h₁ ∧ t ≠ ctx.h₂
    by_cases h1_noW : ∃ v0, O_noW v0 ∧ G.adj ctx.h₁ v0 ∧ ReachR G r O_noW v0
    · obtain ⟨v0, ov0, hv0, hr0⟩ := h1_noW
      have w1' := ctx.win_h₁_path ctx.a₁h₁ hv0 hr0 (fun h => h.1.1 rfl)
      refine ctx.wins_of_split (fun w => ?_) w1' win_W
      have hle := ctx.le_E_parts (P₁ := fun t => O_noW t ∨ t = ctx.h₁)
        (P₂ := fun t => (W t ∧ t ≠ ctx.s) ∨ t = ctx.h₂)
        (fun t ht => ht.elim (fun h => h.1) (fun e => e ▸ ctx.h₁_od))
        (fun t ht => ht.elim (fun h => ⟨(sub t (hWR t h.1)).1, (sub t (hWR t h.1)).2.1, (sub t (hWR t h.1)).2.2.1, h.2⟩) (fun e => e ▸ ctx.h₂_od))
        (fun t ht h2 => ht.elim
          (fun h => h2.elim (fun w' => h.2.1 w'.1) h.2.2.2)
          (fun e => h2.elim (fun w' => (sub t (hWR t w'.1)).2.2.2.1 e) (fun e2 => ctx.h₁₂ (e.symm.trans e2)))) w
      have hon1 : onSet O_noW w + single ctx.h₁ 1 w ≤ onSet (fun t => O_noW t ∨ t = ctx.h₁) w := by
        by_cases ow : O_noW w
        · simp [onSet, single, ow, ow.2.2.1]
        · by_cases eh : w = ctx.h₁
          · subst w; simp [onSet, single, ow]
          · simp [onSet, single, ow, eh]
      have hon2 : onSet (fun t => W t ∧ t ≠ ctx.s) w + single ctx.h₂ 1 w ≤
          onSet (fun t => (W t ∧ t ≠ ctx.s) ∨ t = ctx.h₂) w := by
        by_cases ww : W w ∧ w ≠ ctx.s
        · simp [onSet, single, ww, (sub w (hWR w ww.1)).2.2.2.2]
        · by_cases eh : w = ctx.h₂
          · subst w; simp [onSet, single, ww]
          · simp [onSet, single, ww, eh]
      simp only [addBoard] at *; omega
    have win_R''_q : ∀ p, (p = ctx.a₁ ∨ p = ctx.b₁) → (∃ t, Join G R'' p t ∧ G.adj t q) → Delivers G E r 2 := by
      rintro p hp ⟨t, jt, tq⟩
      have cp : Can G (onSet R'' ⊞ single p 2 ⊞ single q 1) (single q 2) :=
        (((go jt tq (fun h => nRq h.1)).more fun w => by have := Tri.single_two p w; simp only [addBoard]; omega).add
          (Can.refl (single q 1))).less fun w => by by_cases e : w = q <;> simp [addBoard, single, e]
      have w1' : Can G (onSet O_out ⊞ onSet R'' ⊞ single q 1 ⊞ single p 2) (single r 1) :=
        ((cp.left (onSet O_out)).more fun w => by simp only [addBoard]; omega).trans
          (win_q.more fun w => by simp only [addBoard]; omega)
      refine ctx.wins_of_split (fun w => ?_) w1' win_W
      have hle := ctx.le_E_parts (P₁ := fun t => O_out t ∨ R'' t ∨ t = q)
        (P₂ := fun t => (W t ∧ t ≠ ctx.s) ∨ t = ctx.h₂)
        (fun t ht => ht.elim (fun h => h.1.1) (fun h => h.elim
          (fun r'' => ⟨(sub t r''.1).1, (sub t r''.1).2.1, (sub t r''.1).2.2.1, fun e => r''.2 (e ▸ hsW)⟩) (fun e => e ▸ q_od)))
        (fun t ht => ht.elim (fun h => ⟨(sub t (hWR t h.1)).1, (sub t (hWR t h.1)).2.1, (sub t (hWR t h.1)).2.2.1, h.2⟩)
          (fun e => e ▸ ctx.h₂_od))
        (fun t ht h2 => ht.elim
          (fun h => h2.elim (fun w' => h.1.2.1 (hWR t w'.1)) h.1.2.2.2)
          (fun h => h.elim
            (fun r'' => h2.elim (fun w' => r''.2 w'.1) (fun e => (sub t r''.1).2.2.2.2 e))
            (fun e => h2.elim (fun w' => nRq (e ▸ hWR t w'.1)) (fun e2 => q_nh₂ (e.symm.trans e2))))) w
      have hon1 : onSet O_out w + onSet R'' w + single q 1 w ≤ onSet (fun t => O_out t ∨ R'' t ∨ t = q) w := by
        by_cases ow : O_out w
        · have nr'' : ¬ R'' w := fun r'' => ow.1.2.1 r''.1
          simp [onSet, single, ow, nr'', ow.2]
        · by_cases r''w : R'' w
          · have nqw : w ≠ q := fun e => nRq (e ▸ r''w.1)
            simp [onSet, single, ow, r''w, nqw]
          · by_cases eqw : w = q
            · subst w; simp [onSet, single, ow, r''w]
            · simp [onSet, single, ow, r''w, eqw]
      have hon2 : onSet (fun t => W t ∧ t ≠ ctx.s) w + single ctx.h₂ 1 w ≤
          onSet (fun t => (W t ∧ t ≠ ctx.s) ∨ t = ctx.h₂) w := by
        by_cases ww : W w ∧ w ≠ ctx.s
        · simp [onSet, single, ww, (sub w (hWR w ww.1)).2.2.2.2]
        · by_cases eh : w = ctx.h₂
          · subst w; simp [onSet, single, ww]
          · simp [onSet, single, ww, eh]
      have hp_le : single p 2 w ≤ single ctx.a₁ 2 w + single ctx.b₁ 2 w := by rcases hp with rfl | rfl <;> omega
      simp only [addBoard] at *; omega
    by_cases a1_q : ∃ t, Join G R'' ctx.a₁ t ∧ G.adj t q
    · exact win_R''_q ctx.a₁ (.inl rfl) a1_q
    by_cases b1_q : ∃ t, Join G R'' ctx.b₁ t ∧ G.adj t q
    · exact win_R''_q ctx.b₁ (.inr rfl) b1_q
    let U₁ : V → Prop := fun v => Join G R'' ctx.a₁ v ∨ Join G R'' ctx.b₁ v
    have U₁_sub : ∀ v, U₁ v → R'' v := fun v hv => hv.elim (fun j => j.last) (fun j => j.last)
    -- If `hWex` is the `c`-case AND `U₁ c`, then `U₁ ∪ W` has `N ⊆ {h₁, h₂}`!
    by_cases hmerge : ∃ c, R c ∧ ¬ W c ∧ U₁ c ∧ ∀ a b, W a → G.adj a b → ¬ W b → b = ctx.h₂ ∨ b = c
    · obtain ⟨c, rc, ncW, uc, exc⟩ := hmerge
      refine ctx.closed_two_hubs_no_s (R := fun v => U₁ v ∨ W v)
        (fun v hv => hv.elim (fun u1 => sub v (U₁_sub v u1).1) (fun w => sub v (hWR v w))) (.inr hsW) fun a b ha ab nb => ?_
      rcases ha with u1a | wa
      · have nRb : ¬ R b := fun rb => nb (by
          by_cases wb : W b
          · exact .inr wb
          · exact .inl (u1a.imp (fun j => j.tail ab ⟨rb, wb⟩) (fun j => j.tail ab ⟨rb, wb⟩)))
        rcases ex a b (U₁_sub a u1a).1 ab nRb with eb | eb | eb
        · exact .inl eb
        · exact .inr eb
        · exact absurd (u1a.elim (fun j => Or.inl ⟨a, j, eb ▸ ab⟩) (fun j => Or.inr ⟨a, j, eb ▸ ab⟩))
            (not_or.2 ⟨a1_q, b1_q⟩)
      · rcases exc a b wa ab (fun wb => nb (.inr wb)) with eb | eb
        · exact .inr eb
        · exact absurd (.inl (eb ▸ uc)) nb
    · -- Otherwise `U₁` does NOT touch `W` at all! So `N(U₁) ⊆ {h₁, h₂}`!
      have U₁_ex : ∀ a b, U₁ a → G.adj a b → ¬ U₁ b → b = ctx.h₁ ∨ b = ctx.h₂ := fun a b ha ab nb => by
        have nWb : ¬ W b := fun wb => by
          rcases hWex with exq | ⟨c, rc, ncW, exc⟩
          · rcases exq b a wb (G.symm ab) (U₁_sub a ha).2 with e | e
            · exact (sub _ (U₁_sub a ha).1).2.2.2.2 e
            · exact nRq (e ▸ (U₁_sub a ha).1)
          · rcases exc b a wb (G.symm ab) (U₁_sub a ha).2 with e | e
            · exact (sub _ (U₁_sub a ha).1).2.2.2.2 e
            · exact hmerge ⟨c, rc, ncW, e ▸ ha, exc⟩
        have nRb : ¬ R b := fun rb => nb (ha.imp (fun j => j.tail ab ⟨rb, nWb⟩) (fun j => j.tail ab ⟨rb, nWb⟩))
        rcases ex a b (U₁_sub a ha).1 ab nRb with eb | eb | eb
        · exact .inl eb
        · exact .inr eb
        · exact absurd (ha.elim (fun j => Or.inl ⟨a, j, eb ▸ ab⟩) (fun j => Or.inr ⟨a, j, eb ▸ ab⟩))
            (not_or.2 ⟨a1_q, b1_q⟩)
      --EVEN SIMPLER. `U₁` has `N(U₁) ⊆ {h₁, h₂}`, and `Z = {d₁, d₂, h₁, h₂}` (`|Z| = 4 ≤ 5`)!
      --SO if `U₁` sends `2` to `h₂`, check `hWex`!
      --In `exq` (`N(W) ⊆ {h₂, q}`): `s → W → q → O_out → r` + `U₁ → h₂(2) + a₂, b₂ → h₂(2) → d₂(2) → r`!
      --And if `c` does NOT reach `q` in `R'' \ U₁`, then `W ∪ comp_{R'' \ U₁}(c)` has `q ∉ N`, so `N(U₁ ∪ W ∪ comp(c)) ⊆ {h₁, h₂}` → `closed_two_hubs_no_s`!
      have W_to_q_or_closed : (∃ t, Join G (fun v => R v ∧ ¬ U₁ v) ctx.s t ∧ G.adj t q) ∨ Delivers G E r 2 := by
        by_cases sq : ∃ t, Join G (fun v => R v ∧ ¬ U₁ v) ctx.s t ∧ G.adj t q
        · exact .inl sq
        · right
          let M : V → Prop := fun v => Join G (fun t => R t ∧ ¬ U₁ t) ctx.s v
          refine ctx.closed_two_hubs_no_s (R := fun v => M v ∨ U₁ v)
            (fun v hv => hv.elim (fun m => sub v m.last.1) (fun u1 => sub v (U₁_sub v u1).1))
            (.inl (.refl ⟨hs, fun hu => (U₁_sub ctx.s hu).2 hsW⟩)) fun a b ha ab nb => ?_
          rcases ha with ma | u1a
          · have nRb : ¬ R b := fun rb => nb (by
              by_cases u1b : U₁ b
              · exact .inr u1b
              · exact .inl (ma.tail ab ⟨rb, u1b⟩))
            rcases ex a b ma.last.1 ab nRb with eb | eb | eb
            · exact .inl eb
            · exact .inr eb
            · exact absurd ⟨a, ma, eb ▸ ab⟩ sq
          · exact U₁_ex a b u1a ab (fun u1b => nb (.inr u1b))
      rcases W_to_q_or_closed with ⟨tq, jtq, tqq⟩ | win
      · rcases reach_two_or_cut (R := U₁) (a := ctx.a₁) (b := ctx.b₁) (t := ctx.h₂)
            (.inl (.refl ⟨ha₁, na1W⟩)) (.inr (.refl ⟨hb₁, nb1W⟩)) (fun h => (sub _ (U₁_sub _ h).1).2.2.2.2 rfl) with
            send2 | ⟨Y1, hY1U, hY1nh2, hY1cases⟩
        · have c_s_q : Can G (onSet (fun v => (R v ∧ ¬ U₁ v) ∧ v ≠ ctx.s) ⊞ single ctx.s 2 ⊞ single q 1) (single q 2) :=
            ((ctx.send_from_s jtq tqq (fun h => nRq h.1)).add (Can.refl (single q 1))).less fun w => by
              by_cases e : w = q <;> simp [addBoard, single, e]
          have w1' : Can G (onSet O_out ⊞ onSet (fun v => (R v ∧ ¬ U₁ v) ∧ v ≠ ctx.s) ⊞ single q 1 ⊞ single ctx.s 2) (single r 1) :=
            ((c_s_q.left (onSet O_out)).more fun w => by simp only [addBoard]; omega).trans
              (win_q.more fun w => by simp only [addBoard]; omega)
          have w2' : Can G (onSet U₁ ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2) (single r 1) := by
            have c4 : Can G (onSet U₁ ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2) (single ctx.h₂ 4) :=
              (((send2.add (Can.move ctx.a₂h₂)).add (Can.move ctx.b₂h₂)).more fun w => by simp only [addBoard]; omega).less fun w => by
                by_cases e : w = ctx.h₂ <;> simp [addBoard, single, e]
            exact c4.trans (Can.deliver.2 (hub_four_delivers ctx.hd₂ ctx.d₂r))
          refine ctx.wins_of_split (fun w => ?_) w1' w2'
          have hle := ctx.le_E_parts (P₁ := fun t => O_out t ∨ ((R t ∧ ¬ U₁ t) ∧ t ≠ ctx.s) ∨ t = q) (P₂ := U₁)
            (fun t ht => ht.elim (fun h => h.1.1) (fun h => h.elim
              (fun r' => ⟨(sub t r'.1.1).1, (sub t r'.1.1).2.1, (sub t r'.1.1).2.2.1, r'.2⟩) (fun e => e ▸ q_od)))
            (fun t ht => ⟨(sub t (U₁_sub t ht).1).1, (sub t (U₁_sub t ht).1).2.1, (sub t (U₁_sub t ht).1).2.2.1,
              fun e => (U₁_sub t ht).2 (e ▸ hsW)⟩)
            (fun t ht u1 => ht.elim (fun h => h.1.2.1 (U₁_sub t u1).1) (fun h => h.elim
              (fun r' => r'.1.2 u1) (fun e => nRq (e ▸ (U₁_sub t u1).1)))) w
          have hon1 : onSet O_out w + onSet (fun t => (R t ∧ ¬ U₁ t) ∧ t ≠ ctx.s) w + single q 1 w ≤
              onSet (fun t => O_out t ∨ ((R t ∧ ¬ U₁ t) ∧ t ≠ ctx.s) ∨ t = q) w := by
            by_cases ow : O_out w
            · have nrw : ¬ ((R w ∧ ¬ U₁ w) ∧ w ≠ ctx.s) := fun r' => ow.1.2.1 r'.1.1
              simp [onSet, single, ow, nrw, ow.2]
            · by_cases rw' : (R w ∧ ¬ U₁ w) ∧ w ≠ ctx.s
              · have nqw : w ≠ q := fun e => nRq (e ▸ rw'.1.1)
                simp [onSet, single, ow, rw', nqw]
              · by_cases eqw : w = q
                · subst w; simp [onSet, single, ow, rw']
                · simp [onSet, single, ow, rw', eqw]
          simp only [addBoard] at *; omega
        · -- `Y1 ⊆ U₁`, `h₂ ∉ N(Y1)`, `|Shell U₁ Y1| ≤ 1`: `Z = {d₁, d₂, h₁, h₂} ∪ Shell U₁ Y1` (`|Z| ≤ 5`) contradicts `¬ h1_noW`!
          exfalso
          have hS1 : sites G (Shell G U₁ Y1) ≤ 1 := by rcases hY1cases with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
          obtain ⟨x₀, hx₀⟩ : ∃ x₀, Y1 x₀ := by rcases hY1cases with ⟨ha, _, _⟩ | ⟨ha | hb, _⟩ <;> exact ⟨_, by assumption⟩
          let Z : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ Shell G U₁ Y1 v
          have hZr : ¬ Z r := by
            rintro (e | e | e | e | hs'); exact ctx.d₁_ne_r e.symm; exact ctx.d₂_ne_r e.symm; exact ctx.h₁r e.symm
            exact ctx.h₂r e.symm; exact nRr (U₁_sub r hs'.2.1).1
          have hZ5 : sites G Z ≤ 5 := by
            change sites G (fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ Shell G U₁ Y1 v) ≤ 5
            have s1 := sites_or (G := G) (fun v => v = ctx.d₁) (fun v => v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ Shell G U₁ Y1 v)
            have s2 := sites_or (G := G) (fun v => v = ctx.d₂) (fun v => v = ctx.h₁ ∨ v = ctx.h₂ ∨ Shell G U₁ Y1 v)
            have s3 := sites_or (G := G) (fun v => v = ctx.h₁) (fun v => v = ctx.h₂ ∨ Shell G U₁ Y1 v)
            have s4 := sites_or (G := G) (fun v => v = ctx.h₂) (Shell G U₁ Y1)
            simp only [sites_eq] at s1 s2 s3 s4; omega
          obtain ⟨z, hz, ⟨u, hu, uz⟩, hzr | ⟨v0, ov0, zv0, ⟨w0, jw0, w0r⟩⟩⟩ :=
            escape_of_three_pairs ctx.up hZr hZ5 (fun v hv => ⟨(sub v (U₁_sub v (hY1U v hv)).1).1, by
              rintro (rfl | rfl | rfl | rfl | hs')
              · exact (sub _ (U₁_sub _ (hY1U _ hv)).1).2.1 rfl
              · exact (sub _ (U₁_sub _ (hY1U _ hv)).1).2.2.1 rfl
              · exact (sub _ (U₁_sub _ (hY1U _ hv)).1).2.2.2.1 rfl
              · exact (sub _ (U₁_sub _ (hY1U _ hv)).1).2.2.2.2 rfl
              · exact hs'.1 hv⟩) hx₀ fun a b ha ab nb => by
                by_cases u1b : U₁ b
                · exact .inr (.inr (.inr (.inr ⟨nb, u1b, a, ha, ab⟩)))
                · rcases U₁_ex a b (hY1U a ha) ab u1b with rfl | rfl
                  · exact .inr (.inr (.inl rfl))
                  · exact absurd ab (fun h => hY1nh2 a ctx.h₂ ha h rfl)
          · by_cases u1z : U₁ z
            · exact hR_no_r z (U₁_sub z u1z).1 hzr
            · rcases U₁_ex u z (hY1U u hu) uz u1z with rfl | rfl
              · exact ctx.h₁_nr hzr
              · exact hY1nh2 u ctx.h₂ hu uz rfl
          · have nU1v0 : ¬ U₁ v0 := fun u1v => by
              have u1w : U₁ w0 := jw0.stay u1v fun a b ha ab ob => Classical.byContradiction fun nb => by
                rcases U₁_ex a b ha ab nb with rfl | rfl
                · exact ob.2 (.inr (.inr (.inl rfl)))
                · exact ob.2 (.inr (.inr (.inr (.inl rfl))))
              exact hR_no_r w0 (U₁_sub w0 u1w).1 w0r
            have nU1z : ¬ U₁ z := fun u1z => by
              rcases U₁_ex z v0 u1z zv0 nU1v0 with rfl | rfl
              · exact ov0.2 (.inr (.inr (.inl rfl)))
              · exact ov0.2 (.inr (.inr (.inr (.inl rfl))))
            have zh1 : z = ctx.h₁ := (U₁_ex u z (hY1U u hu) uz nU1z).resolve_right fun e => hY1nh2 u ctx.h₂ hu (e ▸ uz) rfl
            rw [zh1] at zv0
            -- Shortcut `jw0` to avoid `W` (since `h₂ ∈ Z`, `W` has at most ONE exit `e_W ∈ {q, c}` outside `Z`!)
            have nWv0 : ¬ W v0 := fun wv0 => nWh1 v0 wv0 (G.symm zv0)
            have nWw0 : ¬ W w0 := fun ww0 => hR_no_r w0 (hWR w0 ww0) w0r
            have oz_noW : ∀ t, (t ≠ r ∧ ¬ Z t) → ¬ W t → O_noW t := fun t ⟨tr, nzt⟩ nwt =>
              ⟨⟨tr, fun e => nzt (.inl e), fun e => nzt (.inr (.inl e)), fun e => nwt (e ▸ hsW)⟩,
                nwt, fun e => nzt (.inr (.inr (.inl e))), fun e => nzt (.inr (.inr (.inr (.inl e))))⟩
            rcases jw0.suffix_out (P := W) nWw0 with ⟨_, j'⟩ | ⟨p1, c1, _, wp1, p1c1, jc1⟩
            · exact h1_noW ⟨v0, oz_noW v0 ov0 nWv0, zv0, ⟨w0, j'.mono fun t ht => oz_noW t ht.1 ht.2, w0r⟩⟩
            · obtain ⟨eW, heW⟩ : ∃ eW, ∀ a b, W a → G.adj a b → ¬ W b → b = ctx.h₂ ∨ b = eW :=
                hWex.elim (fun h => ⟨q, h⟩) (fun ⟨c, _, _, h⟩ => ⟨c, h⟩)
              have c1e : c1 = eW := (heW p1 c1 wp1 p1c1 jc1.first.2).resolve_left fun e =>
                jc1.first.1.2 (.inr (.inr (.inr (.inl e))))
              subst c1
              have split_W : ∀ {b}, (jb : Join G (fun t => t ≠ r ∧ ¬ Z t) v0 b) →
                  Join G (fun t => (t ≠ r ∧ ¬ Z t) ∧ ¬ W t) v0 eW ∨
                  (¬ W b ∧ Join G (fun t => (t ≠ r ∧ ¬ Z t) ∧ ¬ W t) v0 b) := by
                intro b jb
                induction jb with
                | refl h => exact .inr ⟨nWv0, .refl ⟨h, nWv0⟩⟩
                | @tail x y j' xy oy ih =>
                  rcases ih with je | ⟨nwx, jx⟩
                  · exact .inl je
                  · by_cases wy : W y
                    · have xe : x = eW := (heW y x wy (G.symm xy) nwx).resolve_left fun e =>
                        j'.last.2 (.inr (.inr (.inr (.inl e))))
                      exact .inl (xe ▸ jx)
                    · exact .inr ⟨wy, jx.tail xy ⟨oy, wy⟩⟩
              rcases split_W jw0 with je | ⟨_, j'⟩
              · exact h1_noW ⟨v0, oz_noW v0 ov0 nWv0, zv0,
                  ⟨w0, (je.trans jc1).mono fun t ht => oz_noW t ht.1 ht.2, w0r⟩⟩
              · exact h1_noW ⟨v0, oz_noW v0 ov0 nWv0, zv0,
                  ⟨w0, j'.mono fun t ht => oz_noW t ht.1 ht.2, w0r⟩⟩
      · exact win
  -- Now in Branch 3 (`q_esc`, `¬ h1_ext`, `¬ h2_ext`, `¬ h2_to_h1`):
  let R' : V → Prop := fun v => R v ∧ ¬ X₁ v
  have ha₁' : R' ctx.a₁ := ⟨ha₁, fun h => by
    rcases exX₁ ctx.a₁ ctx.h₁ h ctx.a₁h₁ (fun hh => (sub _ (hX₁R _ hh).1).2.2.2.1 rfl) with e | e
    · exact ctx.h₁₂ e
    · exact ctx.sh₁ e.symm⟩
  have hb₁' : R' ctx.b₁ := ⟨hb₁, fun h => by
    rcases exX₁ ctx.b₁ ctx.h₁ h ctx.b₁h₁ (fun hh => (sub _ (hX₁R _ hh).1).2.2.2.1 rfl) with e | e
    · exact ctx.h₁₂ e
    · exact ctx.sh₁ e.symm⟩
  have hs' : R' ctx.s := ⟨hs, fun h => (hX₁R _ h).2 rfl⟩
  rcases reach_two_or_cut (R := X₁) (a := ctx.a₂) (b := ctx.b₂) (t := ctx.s)
      ha₂X hb₂X (fun h => (hX₁R _ h).2 rfl) with send2 | ⟨Y1, hY1X, hY1ns, hY1cases⟩
  · let Pass' : V → Prop := fun v => R' v ∧ v ≠ ctx.s
    let Sink' : V → Prop := fun v => v = ctx.h₁ ∨ v = q
    let sup' : V → Nat := fun v => (if v = ctx.a₁ then 1 else 0) + (if v = ctx.b₁ then 1 else 0) + (if v = ctx.s then 2 else 0)
    have hsup'0 : ∀ v, Sink' v → sup' v = 0 := by
      rintro v (rfl | ev)
      · simp [sup', ctx.a₁_ne.2.2.2.1.symm, ctx.b₁_ne.2.2.2.1.symm, ctx.sh₁.symm]
      · subst v
        have n1 : q ≠ ctx.a₁ := fun e => nRq (e ▸ ha₁)
        have n2 : q ≠ ctx.b₁ := fun e => nRq (e ▸ hb₁)
        simp [sup', n1, n2, q_od.2.2.2]
    rcases menger_cap (G := G) sup' (fun w => if w = ctx.h₁ then 3 else 1) Pass' Sink' 4 hsup'0 with
        ⟨m, madj, mstop, mhit, mcap, mbal⟩ | ⟨K', nK', sm'⟩
    · have hcan := can_of_menger_cap (B := onSet Pass' ⊞ (fun v => 2 * sup' v)) madj mstop mbal fun v hv => by
        by_cases pv : Pass' v
        · simp only [if_pos pv, addBoard, onSet]; omega
        · simp only [if_neg pv, addBoard, onSet]; omega
      have hit : into G m ctx.h₁ + into G m q = 4 := by
        have eq := total_add G.verts (fun v => if v = ctx.h₁ then into G m ctx.h₁ else 0)
          (fun v => if v = q then into G m q else 0)
        rw [total_ite_eq G.nodup (G.complete ctx.h₁), total_ite_eq G.nodup (G.complete q)] at eq
        have eq2 : total G.verts (fun v => if Sink' v then into G m v else 0) = into G m ctx.h₁ + into G m q := by
          rw [← eq]; refine total_congr fun v _ => ?_
          by_cases e1 : v = ctx.h₁
          · subst v; simp [Sink', q_nh₁.symm]
          · by_cases e2 : v = q
            · subst v; simp [Sink', q_nh₁]
            · simp [Sink', e1, e2]
        rw [← eq2]; exact (total_congr fun v _ => by by_cases e : Sink' v <;> simp [e]).trans mhit
      have ch1 : into G m ctx.h₁ ≤ 3 := by have := mcap ctx.h₁ (.inl rfl); simp at this; exact this
      have cq1 : into G m q ≤ 1 := by have := mcap q (.inr rfl); simp [q_nh₁] at this; exact this
      have hh1_3 : into G m ctx.h₁ = 3 := by omega
      have hq_1 : into G m q = 1 := by omega
      have c_prep : Can G (onSet Pass' ⊞ onSet X₁ ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2 ⊞ single ctx.s 2)
          (onSet Pass' ⊞ (fun v => 2 * sup' v)) := by
        refine ((send2.left (onSet Pass' ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2 ⊞ single ctx.s 2)).more fun v => by
          simp only [addBoard]; omega).less fun v => ?_
        have h2s : 2 * sup' v = single ctx.a₁ 2 v + single ctx.b₁ 2 v + single ctx.s 4 v := by
          unfold sup' single
          have f2 : ∀ (p : Prop) [Decidable p], 2 * (if p then 2 else 0) = if p then 4 else 0 := fun p _ => by split <;> rfl
          have f1 : ∀ (p : Prop) [Decidable p], 2 * (if p then 1 else 0) = if p then 2 else 0 := fun p _ => by split <;> rfl
          rw [Nat.mul_add, Nat.mul_add, f1, f1, f2]
        simp only [addBoard]
        rw [h2s]
        by_cases vs : v = ctx.s <;> simp [single, vs] <;> omega
      have c_end : Can G (onSet O_out ⊞ single ctx.h₁ 1 ⊞ single q 1 ⊞
          (fun v => if Sink' v then (onSet Pass' ⊞ (fun u => 2 * sup' u)) v + into G m v else 0)) (single r 2) := by
        have wh1 : Can G (single ctx.h₁ 4) (single r 1) := Can.deliver.2 (hub_four_delivers ctx.hd₁ ctx.d₁r)
        refine ((wh1.add win_q).more fun v => ?_).less fun v => by by_cases vr : v = r <;> simp [addBoard, single, vr]
        by_cases e1 : v = ctx.h₁
        · subst v; simp [addBoard, single, Sink', q_nh₁.symm, hh1_3]; omega
        · by_cases e2 : v = q
          · subst v; simp [addBoard, single, Sink', q_nh₁, hq_1]; omega
          · simp [addBoard, single, Sink', e1, e2]
      refine Can.deliver.1 ((((c_prep.trans hcan).left (onSet O_out ⊞ single ctx.h₁ 1 ⊞ single q 1)).trans
        (c_end.more fun v => by by_cases sv : Sink' v <;> simp only [addBoard, sv, if_pos, if_neg] <;> omega)).more fun v => ?_)
      have hle := ctx.le_E_parts (P₁ := O_out)
        (P₂ := fun t => (R t ∧ t ≠ ctx.s) ∨ t = ctx.h₁ ∨ t = q)
        (fun _ h => h.1.1)
        (fun t ht => ht.elim (fun h => ⟨(sub t h.1).1, (sub t h.1).2.1, (sub t h.1).2.2.1, h.2⟩)
          (fun h => h.elim (fun e => e ▸ ctx.h₁_od) (fun e => e ▸ q_od)))
        (fun t ht h2 => h2.elim (fun r' => ht.1.2.1 r'.1) (fun h => h.elim ht.1.2.2.1 ht.2)) v
      have hon : onSet Pass' v + onSet X₁ v + single ctx.h₁ 1 v + single q 1 v ≤
          onSet (fun t => (R t ∧ t ≠ ctx.s) ∨ t = ctx.h₁ ∨ t = q) v := by
        by_cases pv : Pass' v
        · have nx1 : ¬ X₁ v := pv.1.2
          have nqv : v ≠ q := fun e => nRq (e ▸ pv.1.1)
          simp [onSet, single, pv, nx1, pv.1.1, pv.2, (sub v pv.1.1).2.2.2.1, nqv]
        · by_cases x1v : X₁ v
          · have nqv : v ≠ q := fun e => nRq (e ▸ (hX₁R v x1v).1)
            simp [onSet, single, pv, x1v, (hX₁R v x1v).1, (hX₁R v x1v).2, (sub v (hX₁R v x1v).1).2.2.2.1, nqv]
          · by_cases e1 : v = ctx.h₁
            · subst v; simp [onSet, single, pv, x1v, q_nh₁.symm]
            · by_cases e2 : v = q
              · subst v; simp [onSet, single, pv, x1v, q_nh₁]
              · simp [onSet, single, pv, x1v, e1, e2]
      simp only [addBoard] at *; omega
    · have nK'h1 : ¬ K' ctx.h₁ := fun h => nK' ctx.h₁ h (.inl rfl)
      have nK'q : ¬ K' q := fun h => nK' q h (.inr rfl)
      have hsup'_eq : total G.verts (fun v => if ¬ K' v then sup' v else 0) =
          (if ¬ K' ctx.a₁ then 1 else 0) + (if ¬ K' ctx.b₁ then 1 else 0) + (if ¬ K' ctx.s then 2 else 0) := by
        have eq1 : total G.verts (fun v => if ¬ K' v then sup' v else 0) =
            total G.verts (fun v =>
              (if v = ctx.a₁ then (if ¬ K' ctx.a₁ then 1 else 0) else 0) +
              (if v = ctx.b₁ then (if ¬ K' ctx.b₁ then 1 else 0) else 0) +
              (if v = ctx.s then (if ¬ K' ctx.s then 2 else 0) else 0)) := by
          refine total_congr fun v _ => ?_
          unfold sup'
          by_cases kv : K' v
          · rw [if_neg (fun h => h kv)]
            have h1 : ∀ y, (if v = y then if ¬ K' y then 1 else 0 else 0) = 0 := fun y => by
              by_cases e : v = y
              · subst e; simp [kv]
              · simp [e]
            have h2 : (if v = ctx.s then if ¬ K' ctx.s then 2 else 0 else 0) = 0 := by
              by_cases e : v = ctx.s
              · subst e; simp [kv]
              · simp [e]
            rw [h1, h1, h2]
          · rw [if_pos kv]
            have h1 : ∀ y, (if v = y then if ¬ K' y then 1 else 0 else 0) = if v = y then 1 else 0 := fun y => by
              by_cases e : v = y
              · subst e; simp [kv]
              · simp [e]
            have h2 : (if v = ctx.s then if ¬ K' ctx.s then 2 else 0 else 0) = if v = ctx.s then 2 else 0 := by
              by_cases e : v = ctx.s
              · subst e; simp [kv]
              · simp [e]
            rw [h1, h1, h2]
        rw [eq1, total_add, total_add, total_ite_eq G.nodup (G.complete ctx.a₁),
          total_ite_eq G.nodup (G.complete ctx.b₁), total_ite_eq G.nodup (G.complete ctx.s)]
      let Cost' : V → Nat := fun w => if ¬ K' w ∧ ∃ u, K' u ∧ G.adj u w then
        (if Sink' w then (if w = ctx.h₁ then 3 else 1) else if Pass' w then 1 else 0) else 0
      have hsm' : total G.verts (fun v => if ¬ K' v then sup' v else 0) + total G.verts Cost' ≤ 3 :=
        add_lt_of_eq_ep
          (total_congr fun v _ => by by_cases c : ¬ K' v <;> simp [c])
          (total_congr fun w _ => by
            dsimp only [Cost']
            by_cases c1 : ¬ K' w ∧ ∃ u, K' u ∧ G.adj u w
            · rw [if_pos c1, if_pos c1]
              by_cases c2 : Sink' w
              · rw [if_pos c2, if_pos c2]
              · rw [if_neg c2, if_neg c2]
                by_cases c3 : Pass' w <;> simp [c3]
            · rw [if_neg c1, if_neg c1]) sm'
      let S' : V → Prop := fun w => ¬ K' w ∧ Pass' w ∧ ∃ u, K' u ∧ G.adj u w
      have hS'_le : sites G S' + (if ∃ u, K' u ∧ G.adj u ctx.h₁ then 3 else 0) +
          (if ∃ u, K' u ∧ G.adj u q then 1 else 0) ≤ total G.verts Cost' := by
        have := total_le_total (xs := G.verts)
          (f := fun w => (if S' w then 1 else 0) +
            (if w = ctx.h₁ then (if ∃ u, K' u ∧ G.adj u ctx.h₁ then 3 else 0) else 0) +
            (if w = q then (if ∃ u, K' u ∧ G.adj u q then 1 else 0) else 0))
          (g := Cost') fun w _ => by
            by_cases e1 : w = ctx.h₁
            · subst w
              have ns : ¬ S' ctx.h₁ := fun h => (sub _ h.2.1.1.1).2.2.2.1 rfl
              rw [if_neg ns, if_pos rfl, if_neg q_nh₁.symm]
              by_cases hex : ∃ u, K' u ∧ G.adj u ctx.h₁
              · rw [if_pos hex]; dsimp only [Cost']
                rw [if_pos ⟨nK'h1, hex⟩, if_pos (Or.inl rfl : Sink' ctx.h₁), if_pos rfl]; omega
              · rw [if_neg hex]; omega
            · by_cases e2 : w = q
              · subst w
                have ns : ¬ S' q := fun h => nRq h.2.1.1.1
                rw [if_neg ns, if_neg e1, if_pos rfl]
                by_cases hex : ∃ u, K' u ∧ G.adj u q
                · rw [if_pos hex]; dsimp only [Cost']
                  rw [if_pos ⟨nK'q, hex⟩, if_pos (Or.inr rfl : Sink' q), if_neg q_nh₁]; omega
                · rw [if_neg hex]; omega
              · simp only [if_neg e1, if_neg e2, Nat.add_zero]
                by_cases hs' : S' w
                · rw [if_pos hs']; dsimp only [Cost']
                  have nSw : ¬ Sink' w := by rintro (rfl | rfl); exact e1 rfl; exact e2 rfl
                  rw [if_pos ⟨hs'.1, hs'.2.2⟩, if_neg nSw, if_pos hs'.2.1]; omega
                · rw [if_neg hs']; omega
        rw [total_add, total_add, ← sites_eq_total_ep, total_ite_eq G.nodup (G.complete ctx.h₁),
          total_ite_eq G.nodup (G.complete q)] at this
        exact this
      by_cases hh1N : ∃ u, K' u ∧ G.adj u ctx.h₁
      · rw [if_pos hh1N] at hS'_le
        have hks : K' ctx.s := Classical.byContradiction fun h => by rw [if_pos h] at hsup'_eq; omega
        have nqN : ¬ ∃ u, K' u ∧ G.adj u q := fun h => by rw [if_pos h] at hS'_le; omega
        have hS0 : sites G S' = 0 := by omega
        let W' : V → Prop := fun v => (R' v ∧ K' v) ∨ X₁ v
        refine ctx.closed_two_hubs_no_s (R := W') (fun v hv => hv.elim (fun h => sub v h.1.1) (fun h => sub v (hX₁R v h).1))
          (.inl ⟨hs', hks⟩) fun a b ha ab nb => ?_
        rcases ha with ⟨⟨ra, nxa⟩, ka⟩ | xa
        · by_cases rb : R b
          · exfalso
            by_cases xb : X₁ b
            · exact nb (.inr xb)
            · have bs : b ≠ ctx.s := fun e => nb (.inl ⟨⟨rb, xb⟩, e ▸ hks⟩)
              have := sites_drop (G := G) (p := S') (a := b) ⟨fun kb => nb (.inl ⟨⟨rb, xb⟩, kb⟩), ⟨⟨rb, xb⟩, bs⟩, a, ka, ab⟩
              omega
          · rcases ex a b ra ab rb with eb | eb | eb
            · exact .inl eb
            · exact .inr eb
            · exact absurd ⟨a, ka, eb ▸ ab⟩ nqN
        · rcases exX₁ a b xa ab (fun xb => nb (.inr xb)) with eb | eb
          · exact .inr eb
          · exact absurd (.inl ⟨hs', hks⟩) (eb ▸ nb)
      · have na1K : ¬ K' ctx.a₁ := fun h => hh1N ⟨ctx.a₁, h, ctx.a₁h₁⟩
        have nb1K : ¬ K' ctx.b₁ := fun h => hh1N ⟨ctx.b₁, h, ctx.b₁h₁⟩
        rw [if_pos na1K, if_pos nb1K] at hsup'_eq
        rw [if_neg hh1N] at hS'_le
        have hks : K' ctx.s := Classical.byContradiction fun h => by rw [if_pos h] at hsup'_eq; omega
        let W' : V → Prop := fun v => (R' v ∧ K' v) ∨ X₁ v
        have hW'R : ∀ v, W' v → R v := fun v hv => hv.elim (fun h => h.1.1) (fun h => (hX₁R v h).1)
        have na1W' : ¬ W' ctx.a₁ := fun h => h.elim (fun k => na1K k.2) (fun x => ha₁'.2 x)
        have nb1W' : ¬ W' ctx.b₁ := fun h => h.elim (fun k => nb1K k.2) (fun x => hb₁'.2 x)
        have nW'h1 : ∀ a, W' a → ¬ G.adj a ctx.h₁ := fun a ha ah1 => ha.elim (fun k => hh1N ⟨a, k.2, ah1⟩)
          (fun x => by
            rcases exX₁ a ctx.h₁ x ah1 (fun hx => (sub _ (hX₁R _ hx).1).2.2.2.1 rfl) with e | e
            · exact ctx.h₁₂ e
            · exact ctx.sh₁ e.symm)
        by_cases hqN : ∃ u, K' u ∧ G.adj u q
        · rw [if_pos hqN] at hS'_le
          have hS0 : sites G S' = 0 := by omega
          refine close_W_q W' hW'R (.inr ha₂X) (.inr hb₂X) (.inl ⟨hs', hks⟩) na1W' nb1W' nW'h1 (.inl fun a b ha ab nb => ?_)
          rcases ha with ⟨⟨ra, nxa⟩, ka⟩ | xa
          · by_cases rb : R b
            · exfalso
              by_cases xb : X₁ b
              · exact nb (.inr xb)
              · have bs : b ≠ ctx.s := fun e => nb (.inl ⟨⟨rb, xb⟩, e ▸ hks⟩)
                have := sites_drop (G := G) (p := S') (a := b) ⟨fun kb => nb (.inl ⟨⟨rb, xb⟩, kb⟩), ⟨⟨rb, xb⟩, bs⟩, a, ka, ab⟩
                omega
            · rcases ex a b ra ab rb with eb | eb | eb
              · exact absurd (eb ▸ ab) (nW'h1 a (.inl ⟨⟨ra, nxa⟩, ka⟩))
              · exact .inl eb
              · exact .inr eb
          · rcases exX₁ a b xa ab (fun xb => nb (.inr xb)) with eb | eb
            · exact .inl eb
            · exact absurd (.inl ⟨hs', hks⟩) (eb ▸ nb)
        · rw [if_neg hqN] at hS'_le
          have hS1 : sites G S' ≤ 1 := by omega
          by_cases hne : ∃ c, S' c
          · obtain ⟨c, hc⟩ := hne
            refine close_W_q W' hW'R (.inr ha₂X) (.inr hb₂X) (.inl ⟨hs', hks⟩) na1W' nb1W' nW'h1
              (.inr ⟨c, hc.2.1.1.1, fun hw => hw.elim (fun k => hc.1 k.2) (fun x => hc.2.1.1.2 x), fun a b ha ab nb => ?_⟩)
            rcases ha with ⟨⟨ra, nxa⟩, ka⟩ | xa
            · by_cases rb : R b
              · by_cases xb : X₁ b
                · exact absurd (.inr xb) nb
                · have bs : b ≠ ctx.s := fun e => nb (.inl ⟨⟨rb, xb⟩, e ▸ hks⟩)
                  have sb : S' b := ⟨fun kb => nb (.inl ⟨⟨rb, xb⟩, kb⟩), ⟨⟨rb, xb⟩, bs⟩, a, ka, ab⟩
                  right
                  exact Classical.byContradiction fun bc => by
                    have h1 := sites_drop (G := G) (p := S') hc
                    have h2 := sites_drop (G := G) (p := fun t => S' t ∧ t ≠ c) (a := b) ⟨sb, bc⟩; omega
              · rcases ex a b ra ab rb with eb | eb | eb
                · exact absurd (eb ▸ ab) (nW'h1 a (.inl ⟨⟨ra, nxa⟩, ka⟩))
                · exact .inl eb
                · exact absurd ⟨a, ka, eb ▸ ab⟩ hqN
            · rcases exX₁ a b xa ab (fun xb => nb (.inr xb)) with eb | eb
              · exact .inl eb
              · exact absurd (.inl ⟨hs', hks⟩) (eb ▸ nb)
          · exfalso
            refine ctx.no_one_exit (W := W') (x₀ := ctx.s) (u := ctx.h₂) (.inl ⟨hs', hks⟩) (fun h => nRr (hW'R r h))
              ctx.h₂r fun a b ha ab nb => ?_
            rcases ha with ⟨⟨ra, nxa⟩, ka⟩ | xa
            · by_cases rb : R b
              · exfalso
                by_cases xb : X₁ b
                · exact nb (.inr xb)
                · have bs : b ≠ ctx.s := fun e => nb (.inl ⟨⟨rb, xb⟩, e ▸ hks⟩)
                  exact hne ⟨b, fun kb => nb (.inl ⟨⟨rb, xb⟩, kb⟩), ⟨⟨rb, xb⟩, bs⟩, a, ka, ab⟩
              · rcases ex a b ra ab rb with eb | eb | eb
                · exact absurd (eb ▸ ab) (nW'h1 a (.inl ⟨⟨ra, nxa⟩, ka⟩))
                · exact eb
                · exact absurd ⟨a, ka, eb ▸ ab⟩ hqN
            · rcases exX₁ a b xa ab (fun xb => nb (.inr xb)) with eb | eb
              · exact eb
              · exact absurd (.inl ⟨hs', hks⟩) (eb ▸ nb)
  · let Pass' : V → Prop := fun v => R' v ∧ v ≠ ctx.s
    let Sink' : V → Prop := fun v => v = ctx.h₁ ∨ v = q
    let sup' : V → Nat := fun v => (if v = ctx.a₁ then 1 else 0) + (if v = ctx.b₁ then 1 else 0) +
      (if v = ctx.s then 1 else 0) + (if v = ctx.h₂ then 1 else 0)
    have hsup'0 : ∀ v, Sink' v → sup' v = 0 := by
      rintro v (rfl | ev)
      · simp [sup', ctx.a₁_ne.2.2.2.1.symm, ctx.b₁_ne.2.2.2.1.symm, ctx.sh₁.symm, ctx.h₁₂]
      · subst v
        have n1 : q ≠ ctx.a₁ := fun e => nRq (e ▸ ha₁)
        have n2 : q ≠ ctx.b₁ := fun e => nRq (e ▸ hb₁)
        simp [sup', n1, n2, q_od.2.2.2, q_nh₂]
    rcases menger_cap (G := G) sup' (fun w => if w = ctx.h₁ then 3 else 1) Pass' Sink' 4 hsup'0 with
        ⟨m, madj, mstop, mhit, mcap, mbal⟩ | ⟨K', nK', sm'⟩
    · have hcan := can_of_menger_cap (B := onSet Pass' ⊞ (fun v => 2 * sup' v)) madj mstop mbal fun v hv => by
        by_cases pv : Pass' v
        · simp only [if_pos pv, addBoard, onSet]; omega
        · simp only [if_neg pv, addBoard, onSet]; omega
      have hit : into G m ctx.h₁ + into G m q = 4 := by
        have eq := total_add G.verts (fun v => if v = ctx.h₁ then into G m ctx.h₁ else 0)
          (fun v => if v = q then into G m q else 0)
        rw [total_ite_eq G.nodup (G.complete ctx.h₁), total_ite_eq G.nodup (G.complete q)] at eq
        have eq2 : total G.verts (fun v => if Sink' v then into G m v else 0) = into G m ctx.h₁ + into G m q := by
          rw [← eq]; refine total_congr fun v _ => ?_
          by_cases e1 : v = ctx.h₁
          · subst v; simp [Sink', q_nh₁.symm]
          · by_cases e2 : v = q
            · subst v; simp [Sink', q_nh₁]
            · simp [Sink', e1, e2]
        rw [← eq2]; exact (total_congr fun v _ => by by_cases e : Sink' v <;> simp [e]).trans mhit
      have ch1 : into G m ctx.h₁ ≤ 3 := by have := mcap ctx.h₁ (.inl rfl); simp at this; exact this
      have cq1 : into G m q ≤ 1 := by have := mcap q (.inr rfl); simp [q_nh₁] at this; exact this
      have hh1_3 : into G m ctx.h₁ = 3 := by omega
      have hq_1 : into G m q = 1 := by omega
      have c_h2 : Can G (single ctx.h₂ 1 ⊞ single ctx.a₂ 2) (single ctx.h₂ 2) :=
        ((Can.refl (single ctx.h₂ 1)).add (Can.move ctx.a₂h₂)).less fun v => by by_cases e : v = ctx.h₂ <;> simp [addBoard, single, e]
      have c_prep : Can G (onSet Pass' ⊞ single ctx.h₂ 1 ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2 ⊞ single ctx.a₂ 2 ⊞ single ctx.s 2)
          (onSet Pass' ⊞ (fun v => 2 * sup' v)) := by
        refine ((c_h2.left (onSet Pass' ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2 ⊞ single ctx.s 2)).more fun v => by
          simp only [addBoard]; omega).less fun v => ?_
        have h2s : 2 * sup' v = single ctx.a₁ 2 v + single ctx.b₁ 2 v + single ctx.s 2 v + single ctx.h₂ 2 v := by
          unfold sup' single
          have f1 : ∀ (p : Prop) [Decidable p], 2 * (if p then 1 else 0) = if p then 2 else 0 := fun p _ => by split <;> rfl
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, f1, f1, f1, f1]
        simp only [addBoard]; rw [h2s]; omega
      have c_end : Can G (onSet O_out ⊞ single ctx.h₁ 1 ⊞ single q 1 ⊞
          (fun v => if Sink' v then (onSet Pass' ⊞ (fun u => 2 * sup' u)) v + into G m v else 0)) (single r 2) := by
        have wh1 : Can G (single ctx.h₁ 4) (single r 1) := Can.deliver.2 (hub_four_delivers ctx.hd₁ ctx.d₁r)
        refine ((wh1.add win_q).more fun v => ?_).less fun v => by by_cases vr : v = r <;> simp [addBoard, single, vr]
        by_cases e1 : v = ctx.h₁
        · subst v; simp [addBoard, single, Sink', q_nh₁.symm, hh1_3]; omega
        · by_cases e2 : v = q
          · subst v; simp [addBoard, single, Sink', q_nh₁, hq_1]; omega
          · simp [addBoard, single, Sink', e1, e2]
      refine Can.deliver.1 ((((c_prep.trans hcan).left (onSet O_out ⊞ single ctx.h₁ 1 ⊞ single q 1)).trans
        (c_end.more fun v => by by_cases sv : Sink' v <;> simp only [addBoard, sv, if_pos, if_neg] <;> omega)).more fun v => ?_)
      have hle := ctx.le_E_parts (P₁ := O_out)
        (P₂ := fun t => (R t ∧ t ≠ ctx.s) ∨ t = ctx.h₁ ∨ t = ctx.h₂ ∨ t = q)
        (fun _ h => h.1.1)
        (fun t ht => ht.elim (fun h => ⟨(sub t h.1).1, (sub t h.1).2.1, (sub t h.1).2.2.1, h.2⟩)
          (fun h => h.elim (fun e => e ▸ ctx.h₁_od) (fun h => h.elim (fun e => e ▸ ctx.h₂_od) (fun e => e ▸ q_od))))
        (fun t ht h2 => h2.elim (fun r' => ht.1.2.1 r'.1) (fun h => h.elim ht.1.2.2.1 (fun h => h.elim ht.1.2.2.2 ht.2))) v
      have hon : onSet Pass' v + single ctx.h₂ 1 v + single ctx.h₁ 1 v + single q 1 v ≤
          onSet (fun t => (R t ∧ t ≠ ctx.s) ∨ t = ctx.h₁ ∨ t = ctx.h₂ ∨ t = q) v := by
        by_cases pv : Pass' v
        · have nqv : v ≠ q := fun e => nRq (e ▸ pv.1.1)
          simp [onSet, single, pv, pv.1.1, pv.2, (sub v pv.1.1).2.2.2.1, (sub v pv.1.1).2.2.2.2, nqv]
        · by_cases e1 : v = ctx.h₁
          · subst v; simp [onSet, single, pv, ctx.h₁₂, q_nh₁.symm]
          · by_cases e2 : v = ctx.h₂
            · subst v; simp [onSet, single, pv, ctx.h₁₂.symm, q_nh₂.symm]
            · by_cases e3 : v = q
              · subst v; simp [onSet, single, pv, q_nh₁, q_nh₂]
              · simp [onSet, single, pv, e1, e2, e3]
      simp only [addBoard] at *; omega
    · have nK'h1 : ¬ K' ctx.h₁ := fun h => nK' ctx.h₁ h (.inl rfl)
      have nK'q : ¬ K' q := fun h => nK' q h (.inr rfl)
      have hsup'_eq : total G.verts (fun v => if ¬ K' v then sup' v else 0) =
          (if ¬ K' ctx.a₁ then 1 else 0) + (if ¬ K' ctx.b₁ then 1 else 0) +
          (if ¬ K' ctx.s then 1 else 0) + (if ¬ K' ctx.h₂ then 1 else 0) := by
        have eq1 : total G.verts (fun v => if ¬ K' v then sup' v else 0) =
            total G.verts (fun v =>
              (if v = ctx.a₁ then (if ¬ K' ctx.a₁ then 1 else 0) else 0) +
              (if v = ctx.b₁ then (if ¬ K' ctx.b₁ then 1 else 0) else 0) +
              (if v = ctx.s then (if ¬ K' ctx.s then 1 else 0) else 0) +
              (if v = ctx.h₂ then (if ¬ K' ctx.h₂ then 1 else 0) else 0)) := by
          refine total_congr fun v _ => ?_
          unfold sup'
          by_cases kv : K' v
          · rw [if_neg (fun h => h kv)]
            have h1 : ∀ y, (if v = y then if ¬ K' y then 1 else 0 else 0) = 0 := fun y => by
              by_cases e : v = y
              · subst e; simp [kv]
              · simp [e]
            rw [h1, h1, h1, h1]
          · rw [if_pos kv]
            have h1 : ∀ y, (if v = y then if ¬ K' y then 1 else 0 else 0) = if v = y then 1 else 0 := fun y => by
              by_cases e : v = y
              · subst e; simp [kv]
              · simp [e]
            rw [h1, h1, h1, h1]
        rw [eq1, total_add, total_add, total_add, total_ite_eq G.nodup (G.complete ctx.a₁),
          total_ite_eq G.nodup (G.complete ctx.b₁), total_ite_eq G.nodup (G.complete ctx.s),
          total_ite_eq G.nodup (G.complete ctx.h₂)]
      let Cost' : V → Nat := fun w => if ¬ K' w ∧ ∃ u, K' u ∧ G.adj u w then
        (if Sink' w then (if w = ctx.h₁ then 3 else 1) else if Pass' w then 1 else 0) else 0
      have hsm' : total G.verts (fun v => if ¬ K' v then sup' v else 0) + total G.verts Cost' ≤ 3 :=
        add_lt_of_eq_ep
          (total_congr fun v _ => by by_cases c : ¬ K' v <;> simp [c])
          (total_congr fun w _ => by
            dsimp only [Cost']
            by_cases c1 : ¬ K' w ∧ ∃ u, K' u ∧ G.adj u w
            · rw [if_pos c1, if_pos c1]
              by_cases c2 : Sink' w
              · rw [if_pos c2, if_pos c2]
              · rw [if_neg c2, if_neg c2]
                by_cases c3 : Pass' w <;> simp [c3]
            · rw [if_neg c1, if_neg c1]) sm'
      let S' : V → Prop := fun w => ¬ K' w ∧ Pass' w ∧ ∃ u, K' u ∧ G.adj u w
      have hS'_le : sites G S' + (if ∃ u, K' u ∧ G.adj u ctx.h₁ then 3 else 0) +
          (if ∃ u, K' u ∧ G.adj u q then 1 else 0) ≤ total G.verts Cost' := by
        have := total_le_total (xs := G.verts)
          (f := fun w => (if S' w then 1 else 0) +
            (if w = ctx.h₁ then (if ∃ u, K' u ∧ G.adj u ctx.h₁ then 3 else 0) else 0) +
            (if w = q then (if ∃ u, K' u ∧ G.adj u q then 1 else 0) else 0))
          (g := Cost') fun w _ => by
            by_cases e1 : w = ctx.h₁
            · subst w
              have ns : ¬ S' ctx.h₁ := fun h => (sub _ h.2.1.1.1).2.2.2.1 rfl
              rw [if_neg ns, if_pos rfl, if_neg q_nh₁.symm]
              by_cases hex : ∃ u, K' u ∧ G.adj u ctx.h₁
              · rw [if_pos hex]; dsimp only [Cost']
                rw [if_pos ⟨nK'h1, hex⟩, if_pos (Or.inl rfl : Sink' ctx.h₁), if_pos rfl]; omega
              · rw [if_neg hex]; omega
            · by_cases e2 : w = q
              · subst w
                have ns : ¬ S' q := fun h => nRq h.2.1.1.1
                rw [if_neg ns, if_neg e1, if_pos rfl]
                by_cases hex : ∃ u, K' u ∧ G.adj u q
                · rw [if_pos hex]; dsimp only [Cost']
                  rw [if_pos ⟨nK'q, hex⟩, if_pos (Or.inr rfl : Sink' q), if_neg q_nh₁]; omega
                · rw [if_neg hex]; omega
              · simp only [if_neg e1, if_neg e2, Nat.add_zero]
                by_cases hs' : S' w
                · rw [if_pos hs']; dsimp only [Cost']
                  have nSw : ¬ Sink' w := by rintro (rfl | rfl); exact e1 rfl; exact e2 rfl
                  rw [if_pos ⟨hs'.1, hs'.2.2⟩, if_neg nSw, if_pos hs'.2.1]; omega
                · rw [if_neg hs']; omega
        rw [total_add, total_add, ← sites_eq_total_ep, total_ite_eq G.nodup (G.complete ctx.h₁),
          total_ite_eq G.nodup (G.complete q)] at this
        exact this
      by_cases hh1N : ∃ u, K' u ∧ G.adj u ctx.h₁
      · rw [if_pos hh1N] at hS'_le
        have hks : K' ctx.s := Classical.byContradiction fun h => by rw [if_pos h] at hsup'_eq; omega
        have nqN : ¬ ∃ u, K' u ∧ G.adj u q := fun h => by rw [if_pos h] at hS'_le; omega
        have hS0 : sites G S' = 0 := by omega
        let W' : V → Prop := fun v => (R' v ∧ K' v) ∨ X₁ v
        refine ctx.closed_two_hubs_no_s (R := W') (fun v hv => hv.elim (fun h => sub v h.1.1) (fun h => sub v (hX₁R v h).1))
          (.inl ⟨hs', hks⟩) fun a b ha ab nb => ?_
        rcases ha with ⟨⟨ra, nxa⟩, ka⟩ | xa
        · by_cases rb : R b
          · exfalso
            by_cases xb : X₁ b
            · exact nb (.inr xb)
            · have bs : b ≠ ctx.s := fun e => nb (.inl ⟨⟨rb, xb⟩, e ▸ hks⟩)
              have := sites_drop (G := G) (p := S') (a := b) ⟨fun kb => nb (.inl ⟨⟨rb, xb⟩, kb⟩), ⟨⟨rb, xb⟩, bs⟩, a, ka, ab⟩
              omega
          · rcases ex a b ra ab rb with eb | eb | eb
            · exact .inl eb
            · exact .inr eb
            · exact absurd ⟨a, ka, eb ▸ ab⟩ nqN
        · rcases exX₁ a b xa ab (fun xb => nb (.inr xb)) with eb | eb
          · exact .inr eb
          · exact absurd (.inl ⟨hs', hks⟩) (eb ▸ nb)
      · have na1K : ¬ K' ctx.a₁ := fun h => hh1N ⟨ctx.a₁, h, ctx.a₁h₁⟩
        have nb1K : ¬ K' ctx.b₁ := fun h => hh1N ⟨ctx.b₁, h, ctx.b₁h₁⟩
        rw [if_pos na1K, if_pos nb1K] at hsup'_eq
        rw [if_neg hh1N] at hS'_le
        by_cases hks : K' ctx.s
        · by_cases hkh2 : K' ctx.h₂
          · let W' : V → Prop := fun v => (R' v ∧ K' v) ∨ X₁ v
            have hW'R : ∀ v, W' v → R v := fun v hv => hv.elim (fun h => h.1.1) (fun h => (hX₁R v h).1)
            have na1W' : ¬ W' ctx.a₁ := fun h => h.elim (fun k => na1K k.2) (fun x => ha₁'.2 x)
            have nb1W' : ¬ W' ctx.b₁ := fun h => h.elim (fun k => nb1K k.2) (fun x => hb₁'.2 x)
            have nW'h1 : ∀ a, W' a → ¬ G.adj a ctx.h₁ := fun a ha ah1 => ha.elim (fun k => hh1N ⟨a, k.2, ah1⟩)
              (fun x => by
                rcases exX₁ a ctx.h₁ x ah1 (fun hx => (sub _ (hX₁R _ hx).1).2.2.2.1 rfl) with e | e
                · exact ctx.h₁₂ e
                · exact ctx.sh₁ e.symm)
            by_cases hqN : ∃ u, K' u ∧ G.adj u q
            · rw [if_pos hqN] at hS'_le
              have hS0 : sites G S' = 0 := by omega
              refine close_W_q W' hW'R (.inr ha₂X) (.inr hb₂X) (.inl ⟨hs', hks⟩) na1W' nb1W' nW'h1 (.inl fun a b ha ab nb => ?_)
              rcases ha with ⟨⟨ra, nxa⟩, ka⟩ | xa
              · by_cases rb : R b
                · exfalso
                  by_cases xb : X₁ b
                  · exact nb (.inr xb)
                  · have bs : b ≠ ctx.s := fun e => nb (.inl ⟨⟨rb, xb⟩, e ▸ hks⟩)
                    have := sites_drop (G := G) (p := S') (a := b) ⟨fun kb => nb (.inl ⟨⟨rb, xb⟩, kb⟩), ⟨⟨rb, xb⟩, bs⟩, a, ka, ab⟩
                    omega
                · rcases ex a b ra ab rb with eb | eb | eb
                  · exact absurd (eb ▸ ab) (nW'h1 a (.inl ⟨⟨ra, nxa⟩, ka⟩))
                  · exact .inl eb
                  · exact .inr eb
              · rcases exX₁ a b xa ab (fun xb => nb (.inr xb)) with eb | eb
                · exact .inl eb
                · exact absurd (.inl ⟨hs', hks⟩) (eb ▸ nb)
            · rw [if_neg hqN] at hS'_le
              have hS1 : sites G S' ≤ 1 := by omega
              by_cases hne : ∃ c, S' c
              · obtain ⟨c, hc⟩ := hne
                refine close_W_q W' hW'R (.inr ha₂X) (.inr hb₂X) (.inl ⟨hs', hks⟩) na1W' nb1W' nW'h1
                  (.inr ⟨c, hc.2.1.1.1, fun hw => hw.elim (fun k => hc.1 k.2) (fun x => hc.2.1.1.2 x), fun a b ha ab nb => ?_⟩)
                rcases ha with ⟨⟨ra, nxa⟩, ka⟩ | xa
                · by_cases rb : R b
                  · by_cases xb : X₁ b
                    · exact absurd (.inr xb) nb
                    · have bs : b ≠ ctx.s := fun e => nb (.inl ⟨⟨rb, xb⟩, e ▸ hks⟩)
                      have sb : S' b := ⟨fun kb => nb (.inl ⟨⟨rb, xb⟩, kb⟩), ⟨⟨rb, xb⟩, bs⟩, a, ka, ab⟩
                      right
                      exact Classical.byContradiction fun bc => by
                        have h1 := sites_drop (G := G) (p := S') hc
                        have h2 := sites_drop (G := G) (p := fun t => S' t ∧ t ≠ c) (a := b) ⟨sb, bc⟩; omega
                  · rcases ex a b ra ab rb with eb | eb | eb
                    · exact absurd (eb ▸ ab) (nW'h1 a (.inl ⟨⟨ra, nxa⟩, ka⟩))
                    · exact .inl eb
                    · exact absurd ⟨a, ka, eb ▸ ab⟩ hqN
                · rcases exX₁ a b xa ab (fun xb => nb (.inr xb)) with eb | eb
                  · exact .inl eb
                  · exact absurd (.inl ⟨hs', hks⟩) (eb ▸ nb)
              · exfalso
                refine ctx.no_one_exit (W := W') (x₀ := ctx.s) (u := ctx.h₂) (.inl ⟨hs', hks⟩) (fun h => nRr (hW'R r h))
                  ctx.h₂r fun a b ha ab nb => ?_
                rcases ha with ⟨⟨ra, nxa⟩, ka⟩ | xa
                · by_cases rb : R b
                  · exfalso
                    by_cases xb : X₁ b
                    · exact nb (.inr xb)
                    · have bs : b ≠ ctx.s := fun e => nb (.inl ⟨⟨rb, xb⟩, e ▸ hks⟩)
                      exact hne ⟨b, fun kb => nb (.inl ⟨⟨rb, xb⟩, kb⟩), ⟨⟨rb, xb⟩, bs⟩, a, ka, ab⟩
                  · rcases ex a b ra ab rb with eb | eb | eb
                    · exact absurd (eb ▸ ab) (nW'h1 a (.inl ⟨⟨ra, nxa⟩, ka⟩))
                    · exact eb
                    · exact absurd ⟨a, ka, eb ▸ ab⟩ hqN
                · rcases exX₁ a b xa ab (fun xb => nb (.inr xb)) with eb | eb
                  · exact eb
                  · exact absurd (.inl ⟨hs', hks⟩) (eb ▸ nb)
          · exfalso
            rw [if_pos hkh2] at hsup'_eq
            have nqN : ¬ ∃ u, K' u ∧ G.adj u q := fun h => by rw [if_pos h] at hS'_le; omega
            have hS0 : sites G S' = 0 := by omega
            let W' : V → Prop := fun v => (R' v ∧ K' v) ∨ X₁ v
            refine ctx.no_one_exit (W := W') (x₀ := ctx.s) (u := ctx.h₂) (.inl ⟨hs', hks⟩)
              (fun h => h.elim (fun k => nRr k.1.1) (fun x => nRr (hX₁R r x).1)) ctx.h₂r fun a b ha ab nb => ?_
            rcases ha with ⟨⟨ra, nxa⟩, ka⟩ | xa
            · by_cases rb : R b
              · exfalso
                by_cases xb : X₁ b
                · exact nb (.inr xb)
                · have bs : b ≠ ctx.s := fun e => nb (.inl ⟨⟨rb, xb⟩, e ▸ hks⟩)
                  have := sites_drop (G := G) (p := S') (a := b) ⟨fun kb => nb (.inl ⟨⟨rb, xb⟩, kb⟩), ⟨⟨rb, xb⟩, bs⟩, a, ka, ab⟩
                  omega
              · rcases ex a b ra ab rb with eb | eb | eb
                · exact absurd ⟨a, ka, eb ▸ ab⟩ hh1N
                · exact eb
                · exact absurd ⟨a, ka, eb ▸ ab⟩ nqN
            · rcases exX₁ a b xa ab (fun xb => nb (.inr xb)) with eb | eb
              · exact eb
              · exact absurd (.inl ⟨hs', hks⟩) (eb ▸ nb)
        · exfalso
          rw [if_pos hks] at hsup'_eq
          have hkh2 : K' ctx.h₂ := Classical.byContradiction fun h => by rw [if_pos h] at hsup'_eq; omega
          have nqN : ¬ ∃ u, K' u ∧ G.adj u q := fun h => by rw [if_pos h] at hS'_le; omega
          have hS0 : sites G S' = 0 := by omega
          have hS1 : sites G (Shell G X₁ Y1) ≤ 1 := by rcases hY1cases with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
          obtain ⟨x₀, hx₀⟩ : ∃ x₀, Y1 x₀ := by rcases hY1cases with ⟨ha, _, _⟩ | ⟨ha | hb, _⟩ <;> exact ⟨_, by assumption⟩
          let Z : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₂ ∨ v = ctx.s ∨ Shell G X₁ Y1 v
          have hZr : ¬ Z r := by
            rintro (e | e | e | e | hs'); exact ctx.d₁_ne_r e.symm; exact ctx.d₂_ne_r e.symm; exact ctx.h₂r e.symm
            exact ctx.sr e.symm; exact nRr (hX₁R r hs'.2.1).1
          have hZ5 : sites G Z ≤ 5 := by
            change sites G (fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₂ ∨ v = ctx.s ∨ Shell G X₁ Y1 v) ≤ 5
            have s1 := sites_or (G := G) (fun v => v = ctx.d₁) (fun v => v = ctx.d₂ ∨ v = ctx.h₂ ∨ v = ctx.s ∨ Shell G X₁ Y1 v)
            have s2 := sites_or (G := G) (fun v => v = ctx.d₂) (fun v => v = ctx.h₂ ∨ v = ctx.s ∨ Shell G X₁ Y1 v)
            have s3 := sites_or (G := G) (fun v => v = ctx.h₂) (fun v => v = ctx.s ∨ Shell G X₁ Y1 v)
            have s4 := sites_or (G := G) (fun v => v = ctx.s) (Shell G X₁ Y1)
            simp only [sites_eq] at s1 s2 s3 s4; omega
          obtain ⟨z, hz, ⟨u, hu, uz⟩, hzr | ⟨v0, ov0, zv0, ⟨w0, jw0, w0r⟩⟩⟩ :=
            escape_of_three_pairs ctx.up hZr hZ5 (fun v hv => ⟨(sub v (hX₁R v (hY1X v hv)).1).1, by
              rintro (rfl | rfl | rfl | rfl | hs')
              · exact (sub _ (hX₁R _ (hY1X _ hv)).1).2.1 rfl
              · exact (sub _ (hX₁R _ (hY1X _ hv)).1).2.2.1 rfl
              · exact (sub _ (hX₁R _ (hY1X _ hv)).1).2.2.2.2 rfl
              · exact (hX₁R _ (hY1X _ hv)).2 rfl
              · exact hs'.1 hv⟩) hx₀ fun a b ha ab nb => by
                by_cases x1b : X₁ b
                · exact .inr (.inr (.inr (.inr ⟨nb, x1b, a, ha, ab⟩)))
                · rcases exX₁ a b (hY1X a ha) ab x1b with rfl | rfl
                  · exact .inr (.inr (.inl rfl))
                  · exact absurd ab (fun h => hY1ns a ctx.s ha h rfl)
          · by_cases x1z : X₁ z
            · exact hR_no_r z (hX₁R z x1z).1 hzr
            · rcases exX₁ u z (hY1X u hu) uz x1z with rfl | rfl
              · exact ctx.h₂_nr hzr
              · exact hY1ns u ctx.s hu uz rfl
          · have nX1v0 : ¬ X₁ v0 := fun x1v => by
              have x1w : X₁ w0 := jw0.stay x1v fun a b ha ab ob => Classical.byContradiction fun nb => by
                rcases exX₁ a b ha ab nb with rfl | rfl
                · exact ob.2 (.inr (.inr (.inl rfl)))
                · exact ob.2 (.inr (.inr (.inr (.inl rfl))))
              exact hR_no_r w0 (hX₁R w0 x1w).1 w0r
            have nX1z : ¬ X₁ z := fun x1z => by
              rcases exX₁ z v0 x1z zv0 nX1v0 with rfl | rfl
              · exact ov0.2 (.inr (.inr (.inl rfl)))
              · exact ov0.2 (.inr (.inr (.inr (.inl rfl))))
            have zh2 : z = ctx.h₂ := (exX₁ u z (hY1X u hu) uz nX1z).resolve_right fun e => hY1ns u ctx.s hu (e ▸ uz) rfl
            rw [zh2] at zv0
            have hK'_closed : ∀ a b, (R' a ∧ K' a) → G.adj a b → (b ≠ r ∧ ¬ Z b) → R' b ∧ K' b := fun a b ⟨ra, ka⟩ ab ob => by
              by_cases rb : R b
              · by_cases xb : X₁ b
                · exfalso
                  rcases exX₁ b a xb (G.symm ab) ra.2 with e | e
                  · exact (sub _ ra.1).2.2.2.2 e
                  · exact hks (e ▸ ka)
                · have bs : b ≠ ctx.s := fun e => ob.2 (.inr (.inr (.inr (.inl e))))
                  have kb : K' b := Classical.byContradiction fun nkb => by
                    have := sites_drop (G := G) (p := S') (a := b) ⟨nkb, ⟨⟨rb, xb⟩, bs⟩, a, ka, ab⟩; omega
                  exact ⟨⟨rb, xb⟩, kb⟩
              · exfalso
                rcases ex a b ra.1 ab rb with eb | eb | eb
                · exact hh1N ⟨a, ka, eb ▸ ab⟩
                · exact ob.2 (.inr (.inr (.inl eb)))
                · exact nqN ⟨a, ka, eb ▸ ab⟩
            by_cases rv0 : R v0
            · have kv0 : K' v0 := Classical.byContradiction fun nkv => by
                have bs : v0 ≠ ctx.s := fun e => ov0.2 (.inr (.inr (.inr (.inl e))))
                have := sites_drop (G := G) (p := S') (a := v0) ⟨nkv, ⟨⟨rv0, nX1v0⟩, bs⟩, ctx.h₂, hkh2, zv0⟩; omega
              have hkw0 := jw0.stay (X := fun t => R' t ∧ K' t) ⟨⟨rv0, nX1v0⟩, kv0⟩ hK'_closed
              exact hR_no_r w0 hkw0.1.1 w0r
            · have vh1 : v0 ≠ ctx.h₁ := fun e => hh1N ⟨ctx.h₂, hkh2, e ▸ zv0⟩
              have oz_out : ∀ t, (t ≠ r ∧ ¬ Z t) → ¬ R t → t ≠ ctx.h₁ → t ≠ q → O_out t := fun t ⟨tr, nzt⟩ nrt th1 tq =>
                ⟨⟨⟨tr, fun e => nzt (.inl e), fun e => nzt (.inr (.inl e)), fun e => nzt (.inr (.inr (.inr (.inl e))))⟩,
                  nrt, th1, fun e => nzt (.inr (.inr (.inl e)))⟩, tq⟩
              -- Walk from `v0` along `jw0` in `O_out`: CANNOT hit `h₁` (`¬ h2_to_h1`), CANNOT hit `q` (`¬ h2_ext` via `q_esc`), CANNOT enter `R` except via `q` or `h₁`, CANNOT reach `r` (`¬ h2_ext`)!
              have stay_out : ∀ {b}, (jb : Join G (fun a => a ≠ r ∧ ¬ Z a) v0 b) → Join G O_out v0 b := by
                intro b jb
                induction jb with
                | refl _ =>
                  by_cases vq : v0 = q
                  · exfalso
                    rcases q_esc with qr | ⟨v1, ov1, qv1, hr1⟩
                    · exact h2_ext ⟨q, ⟨q_od, nRq, q_nh₁, q_nh₂⟩, vq ▸ zv0, ⟨q, .refl ⟨q_od, nRq, q_nh₁, q_nh₂⟩, qr⟩⟩
                    · exact h2_ext ⟨q, ⟨q_od, nRq, q_nh₁, q_nh₂⟩, vq ▸ zv0,
                        ⟨hr1.choose, ((Join.refl ⟨q_od, nRq, q_nh₁, q_nh₂⟩).tail qv1 ov1.1).trans
                          (hr1.choose_spec.1.mono fun _ h => h.1), hr1.choose_spec.2⟩⟩
                  · exact .refl (oz_out v0 ov0 rv0 vh1 vq)
                | @tail x y j' xy oy ih =>
                  have yh1 : y ≠ ctx.h₁ := fun e => h2_to_h1 (.inr ⟨v0, x, ih.first, zv0, ih, e ▸ xy⟩)
                  have yq : y ≠ q := fun e => by
                    rcases q_esc with qr | ⟨v1, ov1, qv1, hr1⟩
                    · exact h2_ext ⟨v0, ih.first.1, zv0,
                        ⟨q, (ih.mono fun _ h => h.1).tail (e ▸ xy) ⟨q_od, nRq, q_nh₁, q_nh₂⟩, qr⟩⟩
                    · exact h2_ext ⟨v0, ih.first.1, zv0,
                        ⟨hr1.choose, (((ih.mono fun _ h => h.1).tail (e ▸ xy) ⟨q_od, nRq, q_nh₁, q_nh₂⟩).tail qv1 ov1.1).trans
                          (hr1.choose_spec.1.mono fun _ h => h.1), hr1.choose_spec.2⟩⟩
                  have nRy : ¬ R y := fun ry => by
                    rcases ex y x ry (G.symm xy) ih.last.1.2.1 with ex' | ex' | ex'
                    · exact ih.last.1.2.2.1 ex'
                    · exact ih.last.1.2.2.2 ex'
                    · exact ih.last.2 ex'
                  exact ih.tail xy (oz_out y oy nRy yh1 yq)
              have jo := stay_out jw0
              exact h2_ext ⟨v0, jo.first.1, zv0, ⟨w0, jo.mono fun _ h => h.1, w0r⟩⟩

/-- **Helper 4 (`case_h₁_h₂_q` — Cut B):**
    `R` disjoint from `{r, d₁, d₂, h₁, h₂, q}` holding `a₁, b₁, a₂, b₂, s` with `N(R) ⊆ {h₁, h₂, q}` delivers `2` to `r`! -/
theorem case_h₁_h₂_q {R : V → Prop} {q : V}
    (sub : ∀ v, R v → v ≠ r ∧ v ≠ ctx.d₁ ∧ v ≠ ctx.d₂ ∧ v ≠ ctx.h₁ ∧ v ≠ ctx.h₂)
    (q_od : ctx.Od q) (q_nh₁ : q ≠ ctx.h₁) (q_nh₂ : q ≠ ctx.h₂) (nRq : ¬ R q)
    (ex : ∀ a b, R a → G.adj a b → ¬ R b → b = ctx.h₁ ∨ b = ctx.h₂ ∨ b = q)
    (ha₁ : R ctx.a₁) (hb₁ : R ctx.b₁) (ha₂ : R ctx.a₂) (hb₂ : R ctx.b₂) (hs : R ctx.s) :
    Delivers G E r 2 := by
  classical
  have nRr : ¬ R r := fun h => (sub r h).1 rfl
  have hR_no_r : ∀ v, R v → ¬ G.adj v r := fun v hv vr => by
    rcases ex v r hv vr nRr with e | e | e
    · exact ctx.h₁r e.symm
    · exact ctx.h₂r e.symm
    · exact q_od.1 e.symm
  let PassR : V → Prop := fun v => R v ∧ v ≠ ctx.s
  let SinkR : V → Prop := fun v => v = ctx.h₁ ∨ v = ctx.h₂ ∨ v = q
  -- Try routing `{a₂ (1), b₂ (1), s (1)}` to `{h₁ (1), h₂ (1), q (1)}` in `R` (`Pass = R \ {s}`):
  let sup2 : V → Nat := fun v => (if v = ctx.a₂ then 1 else 0) + (if v = ctx.b₂ then 1 else 0) + (if v = ctx.s then 1 else 0)
  have hsup20 : ∀ v, SinkR v → sup2 v = 0 := by
    rintro v (rfl | rfl | ev)
    · simp [sup2, ctx.a₂_ne.2.2.2.1.symm, ctx.b₂_ne.2.2.2.1.symm, ctx.sh₁.symm]
    · simp [sup2, ctx.a₂_ne.2.2.2.2.symm, ctx.b₂_ne.2.2.2.2.symm, ctx.sh₂.symm]
    · subst v
      have n1 : q ≠ ctx.a₂ := fun e => nRq (e ▸ ha₂)
      have n2 : q ≠ ctx.b₂ := fun e => nRq (e ▸ hb₂)
      simp [sup2, n1, n2, q_od.2.2.2]
  -- Helper: extract 2-exit cut `X ⊆ R` from a failed `k = 3` routing of `{a, b, s}` to `SinkR`:
  have cut_of_fail : ∀ (a b h : V) (sup_ab : V → Nat) {decS : DecidablePred SinkR} {decP : DecidablePred PassR},
      (∀ v, sup_ab v = (if v = a then 1 else 0) + (if v = b then 1 else 0) + (if v = ctx.s then 1 else 0)) →
      R a → R b → G.adj a h → G.adj b h → SinkR h → (h = ctx.h₁ ∨ h = ctx.h₂) →
      ∀ (X : V → Prop), (∀ v, X v → ¬ SinkR v) →
      (total G.verts (fun v => if ¬ X v then sup_ab v else 0) +
       total G.verts (fun w => if ¬ X w ∧ ∃ u, X u ∧ G.adj u w then
         (@ite _ (SinkR w) (decS w) 1 (@ite _ (PassR w) (decP w) 1 0)) else 0) < 3) →
      ∃ X' : V → Prop, (∀ v, X' v → R v) ∧ X' a ∧ X' b ∧
        ((X' ctx.s ∧ ∃ u, u ≠ r ∧ u ≠ h ∧ ∀ x y, X' x → G.adj x y → ¬ X' y → y = h ∨ y = u) ∨
         (¬ X' ctx.s ∧ ∀ x y, X' x → G.adj x y → ¬ X' y → y = h ∨ y = ctx.s)) := by
    intro a b h sup_ab decS decP hsup ha hb ah bh hSk hh X nX sm
    have hsup_eq : total G.verts (fun v => if ¬ X v then sup_ab v else 0) =
        (if ¬ X a then 1 else 0) + (if ¬ X b then 1 else 0) + (if ¬ X ctx.s then 1 else 0) := by
      have eq1 : total G.verts (fun v => if ¬ X v then sup_ab v else 0) =
          total G.verts (fun v =>
            (if v = a then (if ¬ X a then 1 else 0) else 0) +
            (if v = b then (if ¬ X b then 1 else 0) else 0) +
            (if v = ctx.s then (if ¬ X ctx.s then 1 else 0) else 0)) := by
        refine total_congr fun v _ => ?_
        rw [hsup v]
        by_cases xv : X v
        · rw [if_neg (fun h' => h' xv)]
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
      rw [eq1, total_add, total_add, total_ite_eq G.nodup (G.complete a),
        total_ite_eq G.nodup (G.complete b), total_ite_eq G.nodup (G.complete ctx.s)]
    let CostX : V → Nat := fun w => if ¬ X w ∧ ∃ u, X u ∧ G.adj u w then
      (if SinkR w then 1 else if PassR w then 1 else 0) else 0
    have hsm : total G.verts (fun v => if ¬ X v then sup_ab v else 0) + total G.verts CostX ≤ 2 :=
      add_lt_of_eq_ep rfl rfl sm
    let X' : V → Prop := fun v => R v ∧ X v
    let NX : V → Prop := fun w => ¬ X' w ∧ ∃ u, X' u ∧ G.adj u w
    have hNX_le : sites G NX ≤ total G.verts CostX + (if ¬ X ctx.s then 1 else 0) := by
      have h1 : total G.verts (fun w => if NX w then 1 else 0) ≤
          total G.verts (fun w => CostX w + if w = ctx.s then (if ¬ X ctx.s then 1 else 0) else 0) :=
        total_le_total fun w _ => by
          by_cases nw : NX w
          · rw [if_pos nw]
            obtain ⟨nw', u, ⟨ru, xu⟩, uw⟩ := nw
            by_cases ws : w = ctx.s
            · subst w
              have nxs : ¬ X ctx.s := fun xs => nw' ⟨hs, xs⟩
              simp [nxs]
            · have nXw : ¬ X w := by
                by_cases rw' : R w
                · exact fun xw => nw' ⟨rw', xw⟩
                · have sw : SinkR w := ex u w ru uw rw'
                  exact fun xw => nX w xw sw
              dsimp only [CostX]
              rw [if_pos ⟨nXw, u, xu, uw⟩]
              by_cases sw : SinkR w
              · rw [if_pos sw]; omega
              · rw [if_neg sw]
                have rw' : R w := Classical.byContradiction fun nrw => sw (ex u w ru uw nrw)
                rw [if_pos ⟨rw', ws⟩]; omega
          · rw [if_neg nw]; omega
      rw [← sites_eq_total_ep, total_add, total_ite_eq G.nodup (G.complete ctx.s)] at h1
      exact h1
    have hhas : X' a ∨ X' b ∨ X' ctx.s := by
      by_cases h1 : X a; · exact .inl ⟨ha, h1⟩
      by_cases h2 : X b; · exact .inr (.inl ⟨hb, h2⟩)
      by_cases h3 : X ctx.s; · exact .inr (.inr ⟨hs, h3⟩)
      rw [if_pos h1, if_pos h2, if_pos h3] at hsup_eq; omega
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, X' x₀ := by rcases hhas with h' | h' | h' <;> exact ⟨_, h'⟩
    have nX'r : ¬ X' r := fun h' => nRr h'.1
    have hNX_no_r : ¬ NX r := fun ⟨_, u, hu, ur⟩ => hR_no_r u hu.1 ur
    have hNX_ge2 : 2 ≤ sites G NX := Classical.byContradiction fun hlt => by
      by_cases hne : ∃ u, NX u
      · obtain ⟨u, hu⟩ := hne
        have ur : u ≠ r := fun e => hNX_no_r (e ▸ hu)
        refine ctx.no_one_exit (W := X') (x₀ := x₀) (u := u) hx₀ nX'r ur fun x y hx xy ny =>
          Classical.byContradiction fun yu => by
            have d1 := sites_drop (G := G) (p := NX) hu
            have d2 := sites_drop (G := G) (p := fun t => NX t ∧ t ≠ u) (a := y) ⟨⟨ny, x, hx, xy⟩, yu⟩
            omega
      · refine ctx.no_one_exit (W := X') (x₀ := x₀) (u := ctx.h₁) hx₀ nX'r ctx.h₁r fun x y hx xy ny =>
          absurd ⟨y, ny, x, hx, xy⟩ hne
    have hXa : X a := Classical.byContradiction fun na => by rw [if_pos na] at hsup_eq; omega
    have hXb : X b := Classical.byContradiction fun nb => by rw [if_pos nb] at hsup_eq; omega
    have hNX_eq2 : sites G NX = 2 := by omega
    have hNX_h : NX h := ⟨fun hh' => nX h hh'.2 hSk, a, ⟨ha, hXa⟩, ah⟩
    refine ⟨X', fun _ hv => hv.1, ⟨ha, hXa⟩, ⟨hb, hXb⟩, ?_⟩
    by_cases hxs : X ctx.s
    · left
      refine ⟨⟨hs, hxs⟩, ?_⟩
      have hdrop := sites_drop (G := G) (p := NX) hNX_h
      have hpos : 1 ≤ sites G (fun t => NX t ∧ t ≠ h) := by omega
      obtain ⟨u, hu⟩ := some_site (G := G) (U := fun t => if NX t ∧ t ≠ h then 1 else 0) (by
        change 1 ≤ total G.verts (fun t => if NX t ∧ t ≠ h then 1 else 0)
        rw [← sites_eq_total_ep]; exact hpos)
      have hu' : NX u ∧ u ≠ h := by
        by_cases c : NX u ∧ u ≠ h
        · exact c
        · simp [c] at hu
      refine ⟨u, fun e => hNX_no_r (e ▸ hu'.1), hu'.2, fun x y hx xy ny => ?_⟩
      by_cases yh : y = h; · exact .inl yh
      right
      exact Classical.byContradiction fun yu => by
        have d2 := sites_drop (G := G) (p := fun t => NX t ∧ t ≠ h) hu'
        have d3 := sites_drop (G := G) (p := fun t => (NX t ∧ t ≠ h) ∧ t ≠ u) (a := y) ⟨⟨⟨ny, x, hx, xy⟩, yh⟩, yu⟩
        omega
    · right
      refine ⟨fun h' => hxs h'.2, fun x y hx xy ny => ?_⟩
      by_cases yh : y = h; · exact .inl yh
      right
      exact Classical.byContradiction fun ys => by
        rw [if_pos hxs] at hsup_eq
        have hC1 : total G.verts CostX ≤ 1 := by omega
        have c_h : 1 ≤ CostX h := by
          dsimp only [CostX]; rw [if_pos ⟨fun hh' => nX h hh' hSk, a, hXa, ah⟩, if_pos hSk]; omega
        have c_y : 1 ≤ CostX y := by
          have nXy : ¬ X y := by
            by_cases ry : R y
            · exact fun xy' => ny ⟨ry, xy'⟩
            · exact fun xy' => nX y xy' (ex x y hx.1 xy ry)
          dsimp only [CostX]; rw [if_pos ⟨nXy, x, hx.2, xy⟩]
          by_cases sy : SinkR y
          · rw [if_pos sy]; omega
          · rw [if_neg sy]
            have ry : R y := Classical.byContradiction fun nry => sy (ex x y hx.1 xy nry)
            rw [if_pos ⟨ry, ys⟩]; omega
        have hsum : CostX h + CostX y ≤ total G.verts CostX := by
          have := total_le_total (xs := G.verts)
            (f := fun w => (if w = h then CostX h else 0) + (if w = y then CostX y else 0))
            (g := CostX) fun w _ => by
              by_cases e1 : w = h
              · subst w; simp [Ne.symm yh]
              · by_cases e2 : w = y
                · subst w; simp [e1]
                · simp [e1, e2]
          rw [total_add, total_ite_eq G.nodup (G.complete h), total_ite_eq G.nodup (G.complete y)] at this
          exact this
        omega
  -- Helper: convert a `menger_cap` flow `m` of value 3 into `Can ... (single h₁ 1 ⊞ single h₂ 1 ⊞ single q 1)`
  have route_of_flow : ∀ (a b : V) (sup_ab : V → Nat) {decS : DecidablePred SinkR},
      (∀ v, sup_ab v = (if v = a then 1 else 0) + (if v = b then 1 else 0) + (if v = ctx.s then 1 else 0)) →
      ∀ (m : Arcs V), (∀ x y, 0 < m x y → G.adj x y) → (∀ u, SinkR u → ∀ w, m u w = 0) →
      total G.verts (fun v => @ite _ (SinkR v) (decS v) (into G m v) 0) = 3 →
      (∀ v, SinkR v → into G m v ≤ 1) →
      (∀ v, ¬ SinkR v → outOf G m v ≤ sup_ab v + into G m v ∧ (PassR v → into G m v ≤ 1) ∧ (¬ PassR v → into G m v = 0)) →
      Can G (onSet PassR ⊞ single a 2 ⊞ single b 2 ⊞ single ctx.s 2) (single ctx.h₁ 1 ⊞ single ctx.h₂ 1 ⊞ single q 1) := by
    intro a b sup_ab decS hsup m madj mstop mhit mcap mbal
    have h2s : ∀ v, 2 * sup_ab v = single a 2 v + single b 2 v + single ctx.s 2 v := fun v => by
      rw [hsup v]; unfold single
      have f : ∀ (p : Prop) [Decidable p], 2 * (if p then 1 else 0) = if p then 2 else 0 := fun p _ => by split <;> rfl
      rw [Nat.mul_add, Nat.mul_add, f, f, f]
    have hcan := can_of_menger_cap (B := onSet PassR ⊞ single a 2 ⊞ single b 2 ⊞ single ctx.s 2) madj mstop mbal fun v hv => by
      rw [h2s v]
      by_cases pv : PassR v
      · simp only [if_pos pv, addBoard, onSet]; omega
      · simp only [if_neg pv, addBoard, onSet]; omega
    have hsum : into G m ctx.h₁ + into G m ctx.h₂ + into G m q = 3 := by
      have eq2 : total G.verts (fun v => if SinkR v then into G m v else 0) =
          into G m ctx.h₁ + into G m ctx.h₂ + into G m q := by
        have hcongr : total G.verts (fun v => if SinkR v then into G m v else 0) =
            total G.verts (fun v => (if v = ctx.h₁ then into G m ctx.h₁ else 0) +
              (if v = ctx.h₂ then into G m ctx.h₂ else 0) + (if v = q then into G m q else 0)) := by
          refine total_congr fun v _ => ?_
          by_cases e1 : v = ctx.h₁
          · subst v; simp [SinkR, ctx.h₁₂, q_nh₁.symm]
          · by_cases e2 : v = ctx.h₂
            · subst v; simp [SinkR, ctx.h₁₂.symm, q_nh₂.symm]
            · by_cases e3 : v = q
              · subst v; simp [SinkR, q_nh₁, q_nh₂]
              · simp [SinkR, e1, e2, e3]
        rw [hcongr, total_add, total_add, total_ite_eq G.nodup (G.complete ctx.h₁),
          total_ite_eq G.nodup (G.complete ctx.h₂), total_ite_eq G.nodup (G.complete q)]
      rw [← eq2]; exact (total_congr fun v _ => by by_cases e : SinkR v <;> simp [e]).trans mhit
    have c1 := mcap ctx.h₁ (.inl rfl)
    have c2 := mcap ctx.h₂ (.inr (.inl rfl))
    have c3 := mcap q (.inr (.inr rfl))
    refine hcan.less fun v => ?_
    by_cases e1 : v = ctx.h₁
    · subst v; simp [SinkR, addBoard, single, ctx.h₁₂, q_nh₁.symm]; omega
    · by_cases e2 : v = ctx.h₂
      · subst v; simp [SinkR, addBoard, single, ctx.h₁₂.symm, q_nh₂.symm]; omega
      · by_cases e3 : v = q
        · subst v; simp [SinkR, addBoard, single, q_nh₁, q_nh₂]; omega
        · simp [SinkR, addBoard, single, e1, e2, e3]
  rcases menger_cap (G := G) sup2 (fun _ => 1) PassR SinkR 3 hsup20 with
      ⟨m2, m2adj, m2stop, m2hit, m2cap, m2bal⟩ | ⟨X₁raw, nX1, sm1⟩
  · exact ctx.emit_h₁_h₂_q sub q_od q_nh₁ q_nh₂ nRq ex ha₁ hb₁ ha₂ hb₂ hs
      (route_of_flow ctx.a₂ ctx.b₂ sup2 (fun _ => rfl) m2 m2adj m2stop m2hit m2cap m2bal)
  · obtain ⟨X₁, hX1R, ha2X1, hb2X1, hX1case⟩ := cut_of_fail ctx.a₂ ctx.b₂ ctx.h₂ sup2 (fun _ => rfl)
      ha₂ hb₂ ctx.a₂h₂ ctx.b₂h₂ (.inr (.inl rfl)) (.inr rfl) X₁raw nX1 sm1
    -- Now try routing `{a₁ (1), b₁ (1), s (1)}` to `SinkR`!
    let sup1 : V → Nat := fun v => (if v = ctx.a₁ then 1 else 0) + (if v = ctx.b₁ then 1 else 0) + (if v = ctx.s then 1 else 0)
    have hsup10 : ∀ v, SinkR v → sup1 v = 0 := by
      rintro v (rfl | rfl | ev)
      · simp [sup1, ctx.a₁_ne.2.2.2.1.symm, ctx.b₁_ne.2.2.2.1.symm, ctx.sh₁.symm]
      · simp [sup1, ctx.a₁_ne.2.2.2.2.symm, ctx.b₁_ne.2.2.2.2.symm, ctx.sh₂.symm]
      · subst v
        have n1 : q ≠ ctx.a₁ := fun e => nRq (e ▸ ha₁)
        have n2 : q ≠ ctx.b₁ := fun e => nRq (e ▸ hb₁)
        simp [sup1, n1, n2, q_od.2.2.2]
    rcases menger_cap (G := G) sup1 (fun _ => 1) PassR SinkR 3 hsup10 with
        ⟨m1, m1adj, m1stop, m1hit, m1cap, m1bal⟩ | ⟨X₂raw, nX2, sm2⟩
    · have hr1 := route_of_flow ctx.a₁ ctx.b₁ sup1 (fun _ => rfl) m1 m1adj m1stop m1hit m1cap m1bal
      exact ctx.swap.emit_h₁_h₂_q
        (fun v hv => ⟨(sub v hv).1, (sub v hv).2.2.1, (sub v hv).2.1, (sub v hv).2.2.2.2, (sub v hv).2.2.2.1⟩)
        ⟨q_od.1, q_od.2.2.1, q_od.2.1, q_od.2.2.2⟩ q_nh₂ q_nh₁ nRq
        (fun a b ha ab nb => by rcases ex a b ha ab nb with h | h | h; exact .inr (.inl h); exact .inl h; exact .inr (.inr h))
        ha₂ hb₂ ha₁ hb₁ hs (hr1.less fun v => by dsimp [swap]; simp only [addBoard]; omega)
    · obtain ⟨X₂, hX2R, ha1X2, hb1X2, hX2case⟩ := cut_of_fail ctx.a₁ ctx.b₁ ctx.h₁ sup1 (fun _ => rfl)
        ha₁ hb₁ ctx.a₁h₁ ctx.b₁h₁ (.inl rfl) (.inl rfl) X₂raw nX2 sm2
      rcases hX1case with ⟨hsX1, u₁, u₁r, u₁nh2, exX1⟩ | ⟨nhsX1, exX1⟩
      · rcases hX2case with ⟨hsX2, u₂, u₂r, u₂nh1, exX2⟩ | ⟨nhsX2, exX2⟩
        · -- BOTH `X₁` and `X₂` contain `s`! Submodularity on `X₁ ∩ X₂` and `X₁ ∪ X₂` gives `N(X₁ ∪ X₂) ⊆ {h₁, h₂}`!
          let U : V → Prop := fun v => X₁ v ∨ X₂ v
          let I : V → Prop := fun v => X₁ v ∧ X₂ v
          let NU : V → Prop := fun w => ¬ U w ∧ ∃ a, U a ∧ G.adj a w
          let NI : V → Prop := fun w => ¬ I w ∧ ∃ a, I a ∧ G.adj a w
          let N1 : V → Prop := fun w => ¬ X₁ w ∧ ∃ a, X₁ a ∧ G.adj a w
          let N2 : V → Prop := fun w => ¬ X₂ w ∧ ∃ a, X₂ a ∧ G.adj a w
          have hsubmod : sites G NU + sites G NI ≤ sites G N1 + sites G N2 := by
            rw [sites_eq_total_ep, sites_eq_total_ep, sites_eq_total_ep, sites_eq_total_ep, ← total_add, ← total_add]
            refine total_le_total fun w _ => ?_
            by_cases hu : NU w <;> by_cases hi : NI w <;> simp only [if_pos, if_neg, hu, hi]
            · obtain ⟨nUw, a, ha, aw⟩ := hu
              obtain ⟨_, b, ⟨hb1, hb2⟩, bw⟩ := hi
              have n1 : ¬ X₁ w := fun h => nUw (.inl h)
              have n2 : ¬ X₂ w := fun h => nUw (.inr h)
              have m1 : N1 w := ⟨n1, b, hb1, bw⟩
              have m2 : N2 w := ⟨n2, b, hb2, bw⟩
              simp [m1, m2]
            · obtain ⟨nUw, a, ha, aw⟩ := hu
              have n1 : ¬ X₁ w := fun h => nUw (.inl h)
              have n2 : ¬ X₂ w := fun h => nUw (.inr h)
              rcases ha with h1 | h2
              · have m1 : N1 w := ⟨n1, a, h1, aw⟩; simp [m1]
              · have m2 : N2 w := ⟨n2, a, h2, aw⟩; simp [m2]
            · obtain ⟨nIw, b, ⟨hb1, hb2⟩, bw⟩ := hi
              by_cases x1 : X₁ w
              · have n2 : ¬ X₂ w := fun x2 => nIw ⟨x1, x2⟩
                have m2 : N2 w := ⟨n2, b, hb2, bw⟩; simp [m2]
              · have m1 : N1 w := ⟨x1, b, hb1, bw⟩; simp [m1]
            · simp
          have hN1_le : sites G N1 ≤ 2 := by
            have := sites_mono (G := G) (p := N1) (q := fun w => w = ctx.h₂ ∨ w = u₁)
              fun w ⟨nw, a, ha, aw⟩ => exX1 a w ha aw nw
            have s1 := sites_or (G := G) (fun w => w = ctx.h₂) (fun w => w = u₁)
            simp only [sites_eq] at s1; omega
          have hN2_le : sites G N2 ≤ 2 := by
            have := sites_mono (G := G) (p := N2) (q := fun w => w = ctx.h₁ ∨ w = u₂)
              fun w ⟨nw, a, ha, aw⟩ => exX2 a w ha aw nw
            have s1 := sites_or (G := G) (fun w => w = ctx.h₁) (fun w => w = u₂)
            simp only [sites_eq] at s1; omega
          have hNI_ge2 : 2 ≤ sites G NI := Classical.byContradiction fun hlt => by
            have nIr : ¬ I r := fun h => nRr (hX1R r h.1)
            have nNIr : ¬ NI r := fun ⟨_, a, ha, ar⟩ => hR_no_r a (hX1R a ha.1) ar
            by_cases hne : ∃ w, NI w
            · obtain ⟨w, hw⟩ := hne
              refine ctx.no_one_exit (W := I) (x₀ := ctx.s) (u := w) ⟨hsX1, hsX2⟩ nIr (fun e => nNIr (e ▸ hw)) fun a b ha ab nb =>
                Classical.byContradiction fun bw => by
                  have d1 := sites_drop (G := G) (p := NI) hw
                  have d2 := sites_drop (G := G) (p := fun t => NI t ∧ t ≠ w) (a := b) ⟨⟨nb, a, ha, ab⟩, bw⟩; omega
            · exact ctx.no_one_exit (W := I) (x₀ := ctx.s) (u := ctx.h₁) ⟨hsX1, hsX2⟩ nIr ctx.h₁r fun a b ha ab nb =>
                absurd ⟨b, nb, a, ha, ab⟩ hne
          have hNU_le2 : sites G NU ≤ 2 := by omega
          have hNU_h1 : NU ctx.h₁ := ⟨fun h => h.elim (fun x => (sub _ (hX1R _ x)).2.2.2.1 rfl)
            (fun x => (sub _ (hX2R _ x)).2.2.2.1 rfl), ctx.a₁, .inr ha1X2, ctx.a₁h₁⟩
          have hNU_h2 : NU ctx.h₂ := ⟨fun h => h.elim (fun x => (sub _ (hX1R _ x)).2.2.2.2 rfl)
            (fun x => (sub _ (hX2R _ x)).2.2.2.2 rfl), ctx.a₂, .inl ha2X1, ctx.a₂h₂⟩
          refine ctx.closed_two_hubs_no_s (R := U)
            (fun v hv => hv.elim (fun h => sub v (hX1R v h)) (fun h => sub v (hX2R v h))) (.inl hsX1) fun a b ha ab nb => ?_
          by_cases e1 : b = ctx.h₁; · exact .inl e1
          by_cases e2 : b = ctx.h₂; · exact .inr e2
          exfalso
          have d1 := sites_drop (G := G) (p := NU) hNU_h1
          have d2 := sites_drop (G := G) (p := fun t => NU t ∧ t ≠ ctx.h₁) ⟨hNU_h2, ctx.h₁₂.symm⟩
          have d3 := sites_drop (G := G) (p := fun t => (NU t ∧ t ≠ ctx.h₁) ∧ t ≠ ctx.h₂) (a := b) ⟨⟨⟨nb, a, ha, ab⟩, e1⟩, e2⟩
          omega
        · -- `s ∉ X₂`, `s ∈ X₁`: symmetric via `ctx.swap.case_h₁_h₂_q_split_s`!
          exact ctx.swap.case_h₁_h₂_q_split_s (R := R) (X₁ := X₂) (X₂ := X₁) (q := q) (u₂ := u₁)
            (fun v hv => ⟨(sub v hv).1, (sub v hv).2.2.1, (sub v hv).2.1, (sub v hv).2.2.2.2, (sub v hv).2.2.2.1⟩)
            ⟨q_od.1, q_od.2.2.1, q_od.2.1, q_od.2.2.2⟩ q_nh₂ q_nh₁ nRq
            (fun a b ha ab nb => by rcases ex a b ha ab nb with h | h | h; exact .inr (.inl h); exact .inl h; exact .inr (.inr h))
            ha₂ hb₂ ha₁ hb₁ hs (fun v hv => ⟨hX2R v hv, fun e => nhsX2 (e ▸ hv)⟩) ha1X2 hb1X2 exX2 hX1R ha2X1 hb2X1 u₁r exX1
      · -- `s ∉ X₁`: directly apply `case_h₁_h₂_q_split_s`!
        obtain ⟨u₂, u₂r, exX2⟩ : ∃ u₂, u₂ ≠ r ∧ ∀ a b, X₂ a → G.adj a b → ¬ X₂ b → b = ctx.h₁ ∨ b = u₂ := by
          rcases hX2case with ⟨_, u₂, u₂r, _, exX2⟩ | ⟨_, exX2⟩
          · exact ⟨u₂, u₂r, exX2⟩
          · exact ⟨ctx.s, ctx.sr, exX2⟩
        exact ctx.case_h₁_h₂_q_split_s sub q_od q_nh₁ q_nh₂ nRq ex ha₁ hb₁ ha₂ hb₂ hs
          (fun v hv => ⟨hX1R v hv, fun e => nhsX1 (e ▸ hv)⟩) ha2X1 hb2X1 exX1 hX2R ha1X2 hb1X2 u₂r exX2

/-- **Main theorem for Case B1 (`EvenPileFiveCtx`):** Every `EvenPileFiveCtx` delivers `2` pebbles to `r`! -/
theorem delivers_two (ctx : EvenPileFiveCtx G r E) : Delivers G E r 2 := by
  classical
  let D2 : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂
  let Sink : V → Prop := fun v => v = r ∨ D2 v ∨ (G.adj v r ∧ 1 ≤ E v)
  let Pass : V → Prop := fun v => ctx.Od v ∧ ¬ Sink v
  have hsup0 : ∀ v, Sink v → ctx.sup v = 0 := by
    rintro v (rfl | (rfl | rfl) | ⟨vr, _⟩)
    · exact Classical.byContradiction fun h => (ctx.pair_ne_zeros (by omega)).1 rfl
    · exact Classical.byContradiction fun h => (ctx.pair_ne_zeros (by omega)).2.1 rfl
    · exact Classical.byContradiction fun h => (ctx.pair_ne_zeros (by omega)).2.2.1 rfl
    · exact ctx.sup_zero_of_adj_r vr
  have hD2_2 : sites G D2 = 2 := by
    have eq1 : total G.verts (fun v => if D2 v then 1 else 0) =
        total G.verts (fun v => (if v = ctx.d₁ then 1 else 0) + (if v = ctx.d₂ then 1 else 0)) :=
      total_congr fun v _ => by
        by_cases e1 : v = ctx.d₁
        · subst v; simp [D2, ctx.d₁₂]
        · by_cases e2 : v = ctx.d₂
          · subst v; simp [D2, ctx.d₁₂.symm]
          · simp [D2, e1, e2]
    rw [sites_eq_total_ep, eq1, total_add, total_ite_eq G.nodup (G.complete ctx.d₁), total_ite_eq G.nodup (G.complete ctx.d₂)]
  rcases menger_doors (B := E) (sup := ctx.sup) (Pass := Pass) (D := D2)
      (fun v hv => hv.elim (fun e => e ▸ ctx.d₁r) (fun e => e ▸ ctx.d₂r))
      (fun v hv => hv.elim (fun e => e ▸ ctx.Ed₁) (fun e => e ▸ ctx.Ed₂))
      Sink (fun _ => Iff.rfl) hsup0
      (fun v hv => by
        by_cases pv : Pass v
        · rw [if_pos pv]; exact ctx.le_E_of_od pv.1
        · rw [if_neg pv]; have := ctx.pairs_le v; rw [ctx.two_sup]; omega) with win | ⟨R, nR, small⟩
  · exact win
  · rw [hD2_2] at small
    have nRr : ¬ R r := fun h => nR r h (.inl rfl)
    have nRd1 : ¬ R ctx.d₁ := fun h => nR ctx.d₁ h (.inr (.inl (.inl rfl)))
    have nRd2 : ¬ R ctx.d₂ := fun h => nR ctx.d₂ h (.inr (.inl (.inr rfl)))
    have hsup_eq := ctx.sup_out_eq R
    let Cost : V → Nat := fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then
      (if Sink w then (if w = r ∨ D2 w then 2 else 1) else if Pass w then 1 else 0) else 0
    have hsmall : total G.verts (fun v => if ¬ R v then ctx.sup v else 0) + total G.verts Cost ≤ 3 :=
      add_lt_of_eq_ep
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
        (w = r ∨ w = ctx.d₁ ∨ w = ctx.d₂ → 2 ≤ Cost w) ∧ (ctx.Od w → 1 ≤ Cost w) := fun w nw hex => by
      refine ⟨fun hd => ?_, fun ho => ?_⟩
      · dsimp only [Cost]
        have sw : Sink w := by rcases hd with rfl | rfl | rfl; exact .inl rfl; exact .inr (.inl (.inl rfl)); exact .inr (.inl (.inr rfl))
        have hw2 : w = r ∨ D2 w := by rcases hd with rfl | rfl | rfl; exact .inl rfl; exact .inr (.inl rfl); exact .inr (.inr rfl)
        rw [if_pos ⟨nw, hex⟩, if_pos sw, if_pos hw2]; omega
      · dsimp only [Cost]; rw [if_pos ⟨nw, hex⟩]
        by_cases sw : Sink w
        · rw [if_pos sw]; split <;> omega
        · rw [if_neg sw, if_pos ⟨ho, sw⟩]; omega
    -- Split `Cost` into `d₁ (2) + d₂ (2) + h₁ (if ¬ R h₁, 1) + h₂ (if ¬ R h₂, 1) + Other_od`!
    let Other : V → Prop := fun w => ¬ R w ∧ (∃ u, R u ∧ G.adj u w) ∧ ctx.Od w ∧ w ≠ ctx.h₁ ∧ w ≠ ctx.h₂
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
                have no : ¬ Other ctx.d₂ := fun h => h.2.2.1.2.2.1 rfl
                rw [if_neg e0, if_neg e1, if_pos rfl, if_neg ctx.h₁d₂.symm, if_neg ctx.h₂_ne_d₂.symm, if_neg no]
                by_cases hex : ∃ u, R u ∧ G.adj u ctx.d₂
                · rw [if_pos hex]; have := (hCost_d ctx.d₂ nRd2 hex).1 (.inr (.inr rfl)); omega
                · rw [if_neg hex]; omega
              · by_cases e3 : w = ctx.h₁
                · subst w
                  have no : ¬ Other ctx.h₁ := fun h => h.2.2.2.1 rfl
                  rw [if_neg e0, if_neg e1, if_neg e2, if_pos rfl, if_neg ctx.h₁₂, if_neg no]
                  by_cases hex : ¬ R ctx.h₁ ∧ ∃ u, R u ∧ G.adj u ctx.h₁
                  · rw [if_pos hex]; have := (hCost_d ctx.h₁ hex.1 hex.2).2 ctx.h₁_od; omega
                  · rw [if_neg hex]; omega
                · by_cases e4 : w = ctx.h₂
                  · subst w
                    have no : ¬ Other ctx.h₂ := fun h => h.2.2.2.2 rfl
                    rw [if_neg e0, if_neg e1, if_neg e2, if_neg e3, if_pos rfl, if_neg no]
                    by_cases hex : ¬ R ctx.h₂ ∧ ∃ u, R u ∧ G.adj u ctx.h₂
                    · rw [if_pos hex]; have := (hCost_d ctx.h₂ hex.1 hex.2).2 ctx.h₂_od; omega
                    · rw [if_neg hex]; omega
                  · simp only [if_neg e0, if_neg e1, if_neg e2, if_neg e3, if_neg e4, Nat.add_zero, Nat.zero_add]
                    by_cases ho : Other w
                    · rw [if_pos ho]; have := (hCost_d w ho.1 ho.2.1).2 ho.2.2.1; omega
                    · rw [if_neg ho]; omega
      rw [total_add, total_add, total_add, total_add, total_add, ← sites_eq_total_ep,
        total_ite_eq G.nodup (G.complete r), total_ite_eq G.nodup (G.complete ctx.d₁),
        total_ite_eq G.nodup (G.complete ctx.d₂), total_ite_eq G.nodup (G.complete ctx.h₁),
        total_ite_eq G.nodup (G.complete ctx.h₂)] at this
      exact this
    -- Group 1 cost `c1 ≥ 1` whenever `a₁ ∈ R ∨ b₁ ∈ R`; Group 2 cost `c2 ≥ 1` whenever `a₂ ∈ R ∨ b₂ ∈ R`!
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
    -- First, BOTH groups must have a pair in `R` (else one group outside costs `2`, leaving `≤ 1` for the other group + `s`, forcing `|N(R)| ≤ 1`!)
    have h1_in : R ctx.a₁ ∨ R ctx.b₁ := Classical.byContradiction fun no1 => by
      have na1 : ¬ R ctx.a₁ := fun h => no1 (.inl h)
      have nb1 : ¬ R ctx.b₁ := fun h => no1 (.inr h)
      rw [if_pos na1, if_pos nb1] at hsup_eq
      have h2 : R ctx.a₂ ∨ R ctx.b₂ := Classical.byContradiction fun no2 => by
        have na2 : ¬ R ctx.a₂ := fun h => no2 (.inl h)
        have nb2 : ¬ R ctx.b₂ := fun h => no2 (.inr h)
        rw [if_pos na2, if_pos nb2] at hsup_eq; omega
      have c2 := hgrp2 h2
      have hs : R ctx.s := Classical.byContradiction fun ns => by rw [if_pos ns] at hsup_eq; omega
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
      refine ctx.no_one_exit (W := R) (x₀ := ctx.s) (u := ctx.h₂) hs nRr ctx.h₂r fun a b ha ab nb => ?_
      by_cases e : b = ctx.h₂; · exact e
      exfalso
      have br : b ≠ r := fun er => nrN ⟨a, ha, er ▸ ab⟩
      have bd1 : b ≠ ctx.d₁ := fun er => nd1N ⟨a, ha, er ▸ ab⟩
      have bd2 : b ≠ ctx.d₂ := fun er => nd2N ⟨a, ha, er ▸ ab⟩
      have bs : b ≠ ctx.s := fun er => nb (er ▸ hs)
      have bh1 : b ≠ ctx.h₁ := fun er => nh1N ⟨nRh1, a, ha, er ▸ ab⟩
      have := sites_drop (G := G) (p := Other) (a := b) ⟨nb, ⟨a, ha, ab⟩, ⟨br, bd1, bd2, bs⟩, bh1, e⟩; omega
    have h2_in : R ctx.a₂ ∨ R ctx.b₂ := Classical.byContradiction fun no2 => by
      have na2 : ¬ R ctx.a₂ := fun h => no2 (.inl h)
      have nb2 : ¬ R ctx.b₂ := fun h => no2 (.inr h)
      rw [if_pos na2, if_pos nb2] at hsup_eq
      have c1 := hgrp1 h1_in
      have hs : R ctx.s := Classical.byContradiction fun ns => by rw [if_pos ns] at hsup_eq; omega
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
      refine ctx.no_one_exit (W := R) (x₀ := ctx.s) (u := ctx.h₁) hs nRr ctx.h₁r fun a b ha ab nb => ?_
      by_cases e : b = ctx.h₁; · exact e
      exfalso
      have br : b ≠ r := fun er => nrN ⟨a, ha, er ▸ ab⟩
      have bd1 : b ≠ ctx.d₁ := fun er => nd1N ⟨a, ha, er ▸ ab⟩
      have bd2 : b ≠ ctx.d₂ := fun er => nd2N ⟨a, ha, er ▸ ab⟩
      have bs : b ≠ ctx.s := fun er => nb (er ▸ hs)
      have bh2 : b ≠ ctx.h₂ := fun er => nh2N ⟨nRh2, a, ha, er ▸ ab⟩
      have := sites_drop (G := G) (p := Other) (a := b) ⟨nb, ⟨a, ha, ab⟩, ⟨br, bd1, bd2, bs⟩, e, bh2⟩; omega
    have c1 := hgrp1 h1_in
    have c2 := hgrp2 h2_in
    have nrN : ¬ ∃ u, R u ∧ G.adj u r := fun h => by rw [if_pos h] at hCost_split; omega
    rw [if_neg nrN] at hCost_split
    -- Case split on `s ∈ R` vs `s ∉ R`!
    by_cases hsR : R ctx.s
    · -- `s ∈ R`: ZERO free exits! Check `d₁ ∈ N(R)`, `d₂ ∈ N(R)`, `Other` nonempty, or `N(R) ⊆ {h₁, h₂}`!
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
        refine ctx.case_d₁_h₂ (R := R) (fun v hv => ⟨fun e => nRr (e ▸ hv), fun e => nRd1 (e ▸ hv),
            fun e => nRd2 (e ▸ hv), fun e => nRh2 (e ▸ hv)⟩) (fun a b ha ab nb => ?_) ha1 hb1 ha2 hb2 hsR hh1
        by_cases e1 : b = ctx.d₁; · exact .inl e1
        by_cases e2 : b = ctx.h₂; · exact .inr e2
        exfalso
        have br : b ≠ r := fun er => nrN ⟨a, ha, er ▸ ab⟩
        have bd2 : b ≠ ctx.d₂ := fun er => nd2N ⟨a, ha, er ▸ ab⟩
        have bs : b ≠ ctx.s := fun er => nb (er ▸ hsR)
        have bh1 : b ≠ ctx.h₁ := fun er => nb (er ▸ hh1)
        have := sites_drop (G := G) (p := Other) (a := b) ⟨nb, ⟨a, ha, ab⟩, ⟨br, e1, bd2, bs⟩, bh1, e2⟩; omega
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
          refine ctx.swap.case_d₁_h₂ (R := R) (fun v hv => ⟨fun e => nRr (e ▸ hv), fun e => by dsimp [swap] at e; exact nRd2 (e ▸ hv),
              fun e => by dsimp [swap] at e; exact nRd1 (e ▸ hv), fun e => by dsimp [swap] at e; exact nRh1 (e ▸ hv)⟩) (fun a b ha ab nb => ?_) ha2 hb2 ha1 hb1 hsR hh2
          by_cases e1 : b = ctx.d₂; · exact .inl e1
          by_cases e2 : b = ctx.h₁; · exact .inr e2
          exfalso
          have br : b ≠ r := fun er => nrN ⟨a, ha, er ▸ ab⟩
          have bd1 : b ≠ ctx.d₁ := fun er => hd1N ⟨a, ha, er ▸ ab⟩
          have bs : b ≠ ctx.s := fun er => nb (er ▸ hsR)
          have bh2 : b ≠ ctx.h₂ := fun er => nb (er ▸ hh2)
          have := sites_drop (G := G) (p := Other) (a := b) ⟨nb, ⟨a, ha, ab⟩, ⟨br, bd1, e1, bs⟩, e2, bh2⟩; omega
        · -- Neither `d₁` nor `d₂` in `N(R)`, so `h₁, h₂ ∉ R`!
          rw [if_neg hd1N, if_neg hd2N] at hCost_split
          have nRh1 : ¬ R ctx.h₁ := fun h => hd1N ⟨ctx.h₁, h, ctx.hd₁⟩
          have nRh2 : ¬ R ctx.h₂ := fun h => hd2N ⟨ctx.h₂, h, ctx.hd₂⟩
          have hh1N : ¬ R ctx.h₁ ∧ ∃ u, R u ∧ G.adj u ctx.h₁ :=
            ⟨nRh1, h1_in.elim (fun ha => ⟨ctx.a₁, ha, ctx.a₁h₁⟩) (fun hb => ⟨ctx.b₁, hb, ctx.b₁h₁⟩)⟩
          have hh2N : ¬ R ctx.h₂ ∧ ∃ u, R u ∧ G.adj u ctx.h₂ :=
            ⟨nRh2, h2_in.elim (fun ha => ⟨ctx.a₂, ha, ctx.a₂h₂⟩) (fun hb => ⟨ctx.b₂, hb, ctx.b₂h₂⟩)⟩
          rw [if_pos hh1N, if_pos hh2N] at hCost_split
          by_cases hO : ∃ q, Other q
          · obtain ⟨q, hq⟩ := hO
            have hO1 : sites G Other ≤ 1 := by omega
            have hO_pos := sites_drop (G := G) (p := Other) hq
            have ha1 : R ctx.a₁ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
            have hb1 : R ctx.b₁ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
            have ha2 : R ctx.a₂ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
            have hb2 : R ctx.b₂ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
            refine ctx.case_h₁_h₂_q (R := R) (q := q)
              (fun v hv => ⟨fun e => nRr (e ▸ hv), fun e => nRd1 (e ▸ hv), fun e => nRd2 (e ▸ hv),
                fun e => nRh1 (e ▸ hv), fun e => nRh2 (e ▸ hv)⟩)
              hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2 hq.1 (fun a b ha ab nb => ?_) ha1 hb1 ha2 hb2 hsR
            by_cases e1 : b = ctx.h₁; · exact .inl e1
            by_cases e2 : b = ctx.h₂; · exact .inr (.inl e2)
            right; right
            exact Classical.byContradiction fun bq => by
              have br : b ≠ r := fun er => nrN ⟨a, ha, er ▸ ab⟩
              have bd1 : b ≠ ctx.d₁ := fun er => hd1N ⟨a, ha, er ▸ ab⟩
              have bd2 : b ≠ ctx.d₂ := fun er => hd2N ⟨a, ha, er ▸ ab⟩
              have bs : b ≠ ctx.s := fun er => nb (er ▸ hsR)
              have d2 := sites_drop (G := G) (p := fun t => Other t ∧ t ≠ q) (a := b)
                ⟨⟨nb, ⟨a, ha, ab⟩, ⟨br, bd1, bd2, bs⟩, e1, e2⟩, bq⟩
              omega
          · refine ctx.closed_two_hubs_no_s (R := R)
              (fun v hv => ⟨fun e => nRr (e ▸ hv), fun e => nRd1 (e ▸ hv), fun e => nRd2 (e ▸ hv),
                fun e => nRh1 (e ▸ hv), fun e => nRh2 (e ▸ hv)⟩) hsR fun a b ha ab nb => ?_
            by_cases e1 : b = ctx.h₁; · exact .inl e1
            by_cases e2 : b = ctx.h₂; · exact .inr e2
            exfalso
            have br : b ≠ r := fun er => nrN ⟨a, ha, er ▸ ab⟩
            have bd1 : b ≠ ctx.d₁ := fun er => hd1N ⟨a, ha, er ▸ ab⟩
            have bd2 : b ≠ ctx.d₂ := fun er => hd2N ⟨a, ha, er ▸ ab⟩
            have bs : b ≠ ctx.s := fun er => nb (er ▸ hsR)
            exact hO ⟨b, nb, ⟨a, ha, ab⟩, ⟨br, bd1, bd2, bs⟩, e1, e2⟩
    · -- `s ∉ R` (costs 1 in `sup_out`!) → `a₁, b₁, a₂, b₂ ∈ R`, `N(R) ⊆ {h₁, h₂, s}` → `case_h₁_h₂_s_out`!
      rw [if_pos hsR] at hsup_eq
      have ha1 : R ctx.a₁ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
      have hb1 : R ctx.b₁ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
      have ha2 : R ctx.a₂ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
      have hb2 : R ctx.b₂ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
      have nd1N : ¬ ∃ u, R u ∧ G.adj u ctx.d₁ := fun h => by rw [if_pos h] at hCost_split; omega
      have nd2N : ¬ ∃ u, R u ∧ G.adj u ctx.d₂ := fun h => by rw [if_pos h] at hCost_split; omega
      have nRh1 : ¬ R ctx.h₁ := fun h => nd1N ⟨ctx.h₁, h, ctx.hd₁⟩
      have nRh2 : ¬ R ctx.h₂ := fun h => nd2N ⟨ctx.h₂, h, ctx.hd₂⟩
      rw [if_neg nd1N, if_neg nd2N,
        if_pos (⟨nRh1, ctx.a₁, ha1, ctx.a₁h₁⟩ : ¬ R ctx.h₁ ∧ ∃ u, R u ∧ G.adj u ctx.h₁),
        if_pos (⟨nRh2, ctx.a₂, ha2, ctx.a₂h₂⟩ : ¬ R ctx.h₂ ∧ ∃ u, R u ∧ G.adj u ctx.h₂)] at hCost_split
      have hO0 : sites G Other = 0 := by omega
      refine ctx.case_h₁_h₂_s_out (R := R)
        (fun v hv => ⟨⟨fun e => nRr (e ▸ hv), fun e => nRd1 (e ▸ hv), fun e => nRd2 (e ▸ hv), fun e => hsR (e ▸ hv)⟩,
          fun e => nRh1 (e ▸ hv), fun e => nRh2 (e ▸ hv)⟩)
        (fun a b ha ab nb => ?_) ha1 hb1 ha2 hb2
      by_cases e1 : b = ctx.h₁; · exact .inl e1
      by_cases e2 : b = ctx.h₂; · exact .inr (.inl e2)
      by_cases e3 : b = ctx.s; · exact .inr (.inr e3)
      exfalso
      have br : b ≠ r := fun er => nrN ⟨a, ha, er ▸ ab⟩
      have bd1 : b ≠ ctx.d₁ := fun er => nd1N ⟨a, ha, er ▸ ab⟩
      have bd2 : b ≠ ctx.d₂ := fun er => nd2N ⟨a, ha, er ▸ ab⟩
      have := sites_drop (G := G) (p := Other) (a := b) ⟨nb, ⟨a, ha, ab⟩, ⟨br, bd1, bd2, e3⟩, e1, e2⟩; omega

end EvenPileFiveCtx
end Seven

#print axioms Seven.EvenPileFiveCtx.delivers_two





