import SevenLeafSixTools

/-! # Closure of Case B3 (`five_empty_hub`) in `LeafSix` (`m = 5`, empty hub `h₁`)

    Board `E`: `E r = E d₁ = E d₂ = E h₁ = 0`, `E h₂ = 1`, all other sites odd;
    3 pairs `a₁, b₁, x` adjacent to `h₁ ~ d₁ ~ r`; 2 pairs `a₂, b₂` adjacent to `h₂ ~ d₂ ~ r`;
    `UpN G r` (`π(G, r) = n`), `IsKConnected G 2`, no pair adjacent to `r`, `h₁ ≁ r`, `h₂ ≁ r`.
    Main theorem: `EmptyHubCtx.delivers_two : Delivers G E r 2`. -/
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

structure EmptyHubCtx (G : Graph V) (r : V) (E : Board V) where
  up : UpN G r
  conn : IsKConnected G 2
  d₁ : V
  d₂ : V
  h₁ : V
  h₂ : V
  a₁ : V
  b₁ : V
  x : V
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
  Er : E r = 0
  Ed₁ : E d₁ = 0
  Ed₂ : E d₂ = 0
  Eh₁ : E h₁ = 0
  Eh₂ : E h₂ = 1
  odd : ∀ v, v ≠ r → v ≠ d₁ → v ≠ d₂ → v ≠ h₁ → E v % 2 = 1
  a₁h₁ : G.adj a₁ h₁
  b₁h₁ : G.adj b₁ h₁
  xh₁ : G.adj x h₁
  a₂h₂ : G.adj a₂ h₂
  b₂h₂ : G.adj b₂ h₂
  pairs_le : ∀ v, single a₁ 2 v + single b₁ 2 v + single x 2 v + single a₂ 2 v + single b₂ 2 v ≤ 2 * (E v / 2)
  a₁_nr : ¬ G.adj a₁ r
  b₁_nr : ¬ G.adj b₁ r
  x_nr : ¬ G.adj x r
  a₂_nr : ¬ G.adj a₂ r
  b₂_nr : ¬ G.adj b₂ r

namespace EmptyHubCtx
variable {E : Board V} (ctx : EmptyHubCtx G r E)

def sup (v : V) : Nat :=
  (if v = ctx.a₁ then 1 else 0) + (if v = ctx.b₁ then 1 else 0) +
  (if v = ctx.x then 1 else 0) + (if v = ctx.a₂ then 1 else 0) + (if v = ctx.b₂ then 1 else 0)

def Od (v : V) : Prop := v ≠ r ∧ v ≠ ctx.d₁ ∧ v ≠ ctx.d₂ ∧ v ≠ ctx.h₁

theorem d₁_ne_r : ctx.d₁ ≠ r := fun e => G.irrefl _ (e ▸ ctx.d₁r)
theorem d₂_ne_r : ctx.d₂ ≠ r := fun e => G.irrefl _ (e ▸ ctx.d₂r)
theorem h₁_ne_d₁ : ctx.h₁ ≠ ctx.d₁ := fun e => G.irrefl _ (e ▸ ctx.hd₁)
theorem h₂_ne_d₂ : ctx.h₂ ≠ ctx.d₂ := fun e => G.irrefl _ (e ▸ ctx.hd₂)
theorem h₂_od : ctx.Od ctx.h₂ := ⟨ctx.h₂r, ctx.h₂d₁, ctx.h₂_ne_d₂, ctx.h₁₂.symm⟩

theorem odd_pos {v : V} (hv : ctx.Od v) : 1 ≤ E v := by
  have := ctx.odd v hv.1 hv.2.1 hv.2.2.1 hv.2.2.2; omega

theorem two_sup (v : V) : 2 * ctx.sup v =
    single ctx.a₁ 2 v + single ctx.b₁ 2 v + single ctx.x 2 v + single ctx.a₂ 2 v + single ctx.b₂ 2 v := by
  unfold sup single
  have f : ∀ (p : Prop) [Decidable p], 2 * (if p then 1 else 0) = if p then 2 else 0 := fun p _ => by split <;> rfl
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, f, f, f, f, f]

theorem sup_total : total G.verts ctx.sup = 5 := by
  unfold sup
  rw [total_add, total_add, total_add, total_add,
    total_ite_eq G.nodup (G.complete ctx.a₁), total_ite_eq G.nodup (G.complete ctx.b₁),
    total_ite_eq G.nodup (G.complete ctx.x), total_ite_eq G.nodup (G.complete ctx.a₂),
    total_ite_eq G.nodup (G.complete ctx.b₂)]

theorem le_E_of_od {v : V} (hv : ctx.Od v) : 1 + 2 * ctx.sup v ≤ E v := by
  have h1 := ctx.odd v hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
  have h2 := ctx.pairs_le v
  rw [ctx.two_sup]; omega

theorem pair_od {v : V} (h : 1 ≤ ctx.sup v) : ctx.Od v ∧ v ≠ ctx.h₂ := by
  have hle := ctx.pairs_le v
  rw [← ctx.two_sup] at hle
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> intro e <;> subst v
  · rw [ctx.Er] at hle; omega
  · rw [ctx.Ed₁] at hle; omega
  · rw [ctx.Ed₂] at hle; omega
  · rw [ctx.Eh₁] at hle; omega
  · rw [ctx.Eh₂] at hle; omega

theorem a₁_od : ctx.Od ctx.a₁ ∧ ctx.a₁ ≠ ctx.h₂ := ctx.pair_od (by unfold sup; rw [if_pos rfl]; omega)
theorem b₁_od : ctx.Od ctx.b₁ ∧ ctx.b₁ ≠ ctx.h₂ := ctx.pair_od (by unfold sup; rw [if_pos rfl]; omega)
theorem x_od : ctx.Od ctx.x ∧ ctx.x ≠ ctx.h₂ := ctx.pair_od (by unfold sup; rw [if_pos rfl]; omega)
theorem a₂_od : ctx.Od ctx.a₂ ∧ ctx.a₂ ≠ ctx.h₂ := ctx.pair_od (by unfold sup; rw [if_pos rfl]; omega)
theorem b₂_od : ctx.Od ctx.b₂ ∧ ctx.b₂ ≠ ctx.h₂ := ctx.pair_od (by unfold sup; rw [if_pos rfl]; omega)

theorem sup_zero_of_adj_r {v : V} (vr : G.adj v r) : ctx.sup v = 0 := by
  unfold sup
  have n1 : v ≠ ctx.a₁ := fun e => ctx.a₁_nr (e ▸ vr)
  have n2 : v ≠ ctx.b₁ := fun e => ctx.b₁_nr (e ▸ vr)
  have n3 : v ≠ ctx.x := fun e => ctx.x_nr (e ▸ vr)
  have n4 : v ≠ ctx.a₂ := fun e => ctx.a₂_nr (e ▸ vr)
  have n5 : v ≠ ctx.b₂ := fun e => ctx.b₂_nr (e ▸ vr)
  simp [n1, n2, n3, n4, n5]

theorem sup_out_eq (P : V → Prop) [DecidablePred P] :
    total G.verts (fun v => if ¬ P v then ctx.sup v else 0) =
      (if ¬ P ctx.a₁ then 1 else 0) + (if ¬ P ctx.b₁ then 1 else 0) +
      (if ¬ P ctx.x then 1 else 0) + (if ¬ P ctx.a₂ then 1 else 0) + (if ¬ P ctx.b₂ then 1 else 0) := by
  have eq1 : total G.verts (fun v => if ¬ P v then ctx.sup v else 0) =
      total G.verts (fun v =>
        (if v = ctx.a₁ then (if ¬ P ctx.a₁ then 1 else 0) else 0) +
        (if v = ctx.b₁ then (if ¬ P ctx.b₁ then 1 else 0) else 0) +
        (if v = ctx.x then (if ¬ P ctx.x then 1 else 0) else 0) +
        (if v = ctx.a₂ then (if ¬ P ctx.a₂ then 1 else 0) else 0) +
        (if v = ctx.b₂ then (if ¬ P ctx.b₂ then 1 else 0) else 0)) := by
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
    total_ite_eq G.nodup (G.complete ctx.x), total_ite_eq G.nodup (G.complete ctx.a₂),
    total_ite_eq G.nodup (G.complete ctx.b₂)]

private theorem sites_eq_total (p : V → Prop) [DecidablePred p] :
    sites G p = total G.verts (fun v => if p v then 1 else 0) :=
  total_congr fun v _ => by by_cases h : p v <;> simp [h]

private theorem add_lt_of_eq {a b c d k : Nat} (h1 : a = c) (h2 : b = d) (h : a + b < k) :
    c + d ≤ k - 1 := by omega

theorem wins_of_split (ctx : EmptyHubCtx G r E) {A B : Board V} (le : ∀ v, A v + B v ≤ E v)
    (wA : Can G A (single r 1)) (wB : Can G B (single r 1)) : Delivers G E r 2 :=
  Can.deliver.1 (((wA.add wB).more le).less fun v => by
    by_cases vr : v = r <;> simp [addBoard, single, vr])

theorem le_E_parts {P₁ P₂ : V → Prop} (sub₁ : ∀ v, P₁ v → ctx.Od v) (sub₂ : ∀ v, P₂ v → ctx.Od v)
    (disj : ∀ v, P₁ v → ¬ P₂ v) (v : V) :
    onSet P₁ v + onSet P₂ v +
    (single ctx.a₁ 2 v + single ctx.b₁ 2 v + single ctx.x 2 v + single ctx.a₂ 2 v + single ctx.b₂ 2 v) ≤ E v := by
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

theorem win_h₁_four {P : V → Prop} {p t : V} (hp : Join G P p t) (th : G.adj t ctx.h₁) (nh : ¬ P ctx.h₁) :
    Can G (onSet P ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2 ⊞ single ctx.x 2 ⊞ single p 2) (single r 1) := by
  have c1 : Can G (single ctx.a₁ 2) (single ctx.h₁ 1) := Can.move ctx.a₁h₁
  have c2 : Can G (single ctx.b₁ 2) (single ctx.h₁ 1) := Can.move ctx.b₁h₁
  have c3 : Can G (single ctx.x 2) (single ctx.h₁ 1) := Can.move ctx.xh₁
  have c4 : Can G (onSet P ⊞ single p 2) (single ctx.h₁ 1) :=
    (go hp th nh).more fun v => by have := Tri.single_two p v; simp only [addBoard]; omega
  have h4 : Can G (single ctx.h₁ 4) (single r 1) := Can.deliver.2 (hub_four_delivers ctx.hd₁ ctx.d₁r)
  refine ((((c4.add c1).add c2).add c3).more fun v => ?_).trans (h4.more fun v => ?_)
  · simp only [addBoard]; omega
  · by_cases e : v = ctx.h₁ <;> simp [addBoard, single, e]

theorem win_h₂_three {P : V → Prop} {p t : V} (hp : Join G P p t) (th : G.adj t ctx.h₂) (nh : ¬ P ctx.h₂) :
    Can G (onSet P ⊞ single ctx.h₂ 1 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2 ⊞ single p 2) (single r 1) := by
  have c1 : Can G (single ctx.a₂ 2) (single ctx.h₂ 1) := Can.move ctx.a₂h₂
  have c2 : Can G (single ctx.b₂ 2) (single ctx.h₂ 1) := Can.move ctx.b₂h₂
  have c3 : Can G (onSet P ⊞ single p 2) (single ctx.h₂ 1) :=
    (go hp th nh).more fun v => by have := Tri.single_two p v; simp only [addBoard]; omega
  have c0 : Can G (single ctx.h₂ 1) (single ctx.h₂ 1) := Can.refl _
  have h4 : Can G (single ctx.h₂ 4) (single r 1) := Can.deliver.2 (hub_four_delivers ctx.hd₂ ctx.d₂r)
  refine ((((c3.add c0).add c1).add c2).more fun v => ?_).trans (h4.more fun v => ?_)
  · simp only [addBoard]; omega
  · by_cases e : v = ctx.h₂ <;> simp [addBoard, single, e]

theorem win_h₁_path {Q : V → Prop} {p q v : V} (ph : G.adj p ctx.h₁) (qh : G.adj q ctx.h₁)
    (hv : G.adj ctx.h₁ v) (hr : ReachR G r Q v) (nr : ¬ Q r) :
    Can G (onSet Q ⊞ single p 2 ⊞ single q 2) (single r 1) := by
  have c2 : Can G (single p 2 ⊞ single q 2) (single ctx.h₁ 2) :=
    ((Can.move ph).add (Can.move qh)).less fun u => by by_cases e : u = ctx.h₁ <;> simp [addBoard, single, e]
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

theorem no_one_exit (ctx : EmptyHubCtx G r E) {W : V → Prop} {x₀ u : V} (hx₀ : W x₀) (nr : ¬ W r) (ur : u ≠ r)
    (ex : ∀ a b, W a → G.adj a b → ¬ W b → b = u) : False := by
  obtain ⟨a, b, ha, nb, ab, bu, _⟩ :=
    cutless_of_two (r := r) ctx.conn W u ur ⟨x₀, hx₀⟩ nr (fun _ _ => id)
  exact bu (ex a b ha ab nb)

/-- **Helper A (`closed_h₁_h₂`):** Any region `R ⊆ Od \ {h₂}` with `N(R) ⊆ {h₁, h₂}` holding at least
    one pair of `{a₁, b₁, x}` AND at least one pair of `{a₂, b₂}` delivers `2` to `r`! -/
theorem closed_h₁_h₂ {R : V → Prop} (sub : ∀ v, R v → ctx.Od v ∧ v ≠ ctx.h₂)
    (ex : ∀ a b, R a → G.adj a b → ¬ R b → b = ctx.h₁ ∨ b = ctx.h₂)
    (h1_in : R ctx.a₁ ∨ R ctx.b₁ ∨ R ctx.x) (h2_in : R ctx.a₂ ∨ R ctx.b₂) :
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
    have ⟨ho, nh₂⟩ := sub v hv
    refine ⟨ho.1, ?_⟩
    rintro (rfl | rfl | rfl | rfl)
    · exact ho.2.1 rfl
    · exact ho.2.2.1 rfl
    · exact ho.2.2.2 rfl
    · exact nh₂ rfl
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, R x₀ := h2_in.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
  obtain ⟨z, hz, ⟨u, hu, uz⟩, hzr | ⟨v, ov, zv, hreach⟩⟩ :=
    escape_of_three_pairs ctx.up hZr hZ5 hRsub hx₀ fun a b ha ab nb => by
      rcases ex a b ha ab nb with rfl | rfl
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr rfl))
  · rcases ex u z hu uz fun hzR => (hRsub z hzR).2 hz with ez | ez
    · rw [ez] at hzr; exact absurd hzr ctx.h₁_nr
    · rw [ez] at hzr; exact absurd hzr ctx.h₂_nr
  · let O_Z : V → Prop := fun t => t ≠ r ∧ ¬ Z t
    let O_out : V → Prop := fun t => O_Z t ∧ ¬ R t
    have nR_r : ¬ R r := fun hr => (hRsub r hr).1 rfl
    have hreach_out : ReachR G r O_out v := by
      obtain ⟨w, jw, wr⟩ := hreach
      have nRw : ¬ R w := fun rw' => by
        rcases ex w r rw' wr nR_r with e | e
        · exact ctx.h₁r e.symm
        · exact ctx.h₂r e.symm
      rcases jw.suffix_out nRw with ⟨_, j'⟩ | ⟨p, c, _, hp, pc, jc⟩
      · exact ⟨w, j', wr⟩
      · exfalso
        rcases ex p c hp pc jc.first.2 with rfl | rfl
        · exact jc.first.1.2 (.inr (.inr (.inl rfl)))
        · exact jc.first.1.2 (.inr (.inr (.inr rfl)))
    have sub_out : ∀ t, O_out t → ctx.Od t ∧ t ≠ ctx.h₂ := fun t ⟨⟨tr, nzt⟩, _⟩ =>
      ⟨⟨tr, fun e => nzt (.inl e), fun e => nzt (.inr (.inl e)), fun e => nzt (.inr (.inr (.inl e)))⟩,
        fun e => nzt (.inr (.inr (.inr e)))⟩
    rcases ex u z hu uz fun hzR => (hRsub z hzR).2 hz with ez | ez
    · rw [ez] at zv
      have go_case : ∀ p q₁ q₂, R p → G.adj q₁ ctx.h₁ → G.adj q₂ ctx.h₁ →
          (∀ t, single q₁ 2 t + single q₂ 2 t + single p 2 t = single ctx.a₁ 2 t + single ctx.b₁ 2 t + single ctx.x 2 t) →
          Delivers G E r 2 := fun p q₁ q₂ hp q₁h q₂h hperm => by
        obtain ⟨t, jt, th₂⟩ := cut_two_reach ctx.conn hp nR_r ctx.h₁r
          (fun a b ha ab nb => (ex a b ha ab nb).symm)
        have w1 := ctx.win_h₁_path q₁h q₂h zv hreach_out (fun h => h.1.1 rfl)
        have w2 := ctx.win_h₂_three jt th₂ (fun h => (sub _ h).2 rfl)
        refine ctx.wins_of_split (fun w => ?_) w1 w2
        have hle := ctx.le_E_parts (P₁ := O_out) (P₂ := fun t => R t ∨ t = ctx.h₂)
          (fun t ht => (sub_out t ht).1)
          (fun t ht => ht.elim (fun h => (sub t h).1) (fun e => e ▸ ctx.h₂_od))
          (fun t ht h2 => h2.elim ht.2 (fun e => (sub_out t ht).2 e)) w
        have hp_w := hperm w
        have hon : onSet R w + single ctx.h₂ 1 w ≤ onSet (fun t => R t ∨ t = ctx.h₂) w := by
          by_cases rw' : R w
          · simp [onSet, single, rw', (sub w rw').2]
          · by_cases eh : w = ctx.h₂
            · subst w; simp [onSet, single, rw']
            · simp [onSet, single, rw', eh]
        simp only [addBoard] at *; omega
      rcases h1_in with ha | hb | hx
      · exact go_case ctx.a₁ ctx.b₁ ctx.x ha ctx.b₁h₁ ctx.xh₁ (fun t => by omega)
      · exact go_case ctx.b₁ ctx.a₁ ctx.x hb ctx.a₁h₁ ctx.xh₁ (fun t => by omega)
      · exact go_case ctx.x ctx.a₁ ctx.b₁ hx ctx.a₁h₁ ctx.b₁h₁ (fun t => by omega)
    · rw [ez] at zv
      have go_case : ∀ p q, R p → G.adj q ctx.h₂ →
          (∀ t, single q 2 t + single p 2 t = single ctx.a₂ 2 t + single ctx.b₂ 2 t) →
          Delivers G E r 2 := fun p q hp qh hperm => by
        obtain ⟨t, jt, th₁⟩ := cut_two_reach ctx.conn hp nR_r ctx.h₂r ex
        have w1 := ctx.win_h₂_path qh zv hreach_out (fun h => h.1.1 rfl)
        have w2 := ctx.win_h₁_four jt th₁ (fun h => (sub _ h).1.2.2.2 rfl)
        refine ctx.wins_of_split (fun w => ?_) w1 w2
        have hle := ctx.le_E_parts (P₁ := fun t => O_out t ∨ t = ctx.h₂) (P₂ := R)
          (fun t ht => ht.elim (fun h => (sub_out t h).1) (fun e => e ▸ ctx.h₂_od))
          (fun t ht => (sub t ht).1)
          (fun t ht hr' => ht.elim (fun h => h.2 hr') (fun e => (sub t hr').2 e)) w
        have hp_w := hperm w
        have hon : onSet O_out w + single ctx.h₂ 1 w ≤ onSet (fun t => O_out t ∨ t = ctx.h₂) w := by
          by_cases ow : O_out w
          · simp [onSet, single, ow, (sub_out w ow).2]
          · by_cases eh : w = ctx.h₂
            · subst w; simp [onSet, single, ow]
            · simp [onSet, single, ow, eh]
        simp only [addBoard] at *; omega
      rcases h2_in with ha | hb
      · exact go_case ctx.a₂ ctx.b₂ ha ctx.b₂h₂ (fun t => by omega)
      · exact go_case ctx.b₂ ctx.a₂ hb ctx.a₂h₂ (fun t => by omega)

/-- **Helper C (`case_h₁_d₂`):** `R ⊆ Od` has `a₁, b₁, x, a₂, b₂, h₂ ∈ R` and `N(R) ⊆ {h₁, d₂}`. -/
theorem case_h₁_d₂ {R : V → Prop} (sub : ∀ v, R v → ctx.Od v)
    (ex : ∀ a b, R a → G.adj a b → ¬ R b → b = ctx.h₁ ∨ b = ctx.d₂)
    (ha₁ : R ctx.a₁) (hb₁ : R ctx.b₁) (hx : R ctx.x) (ha₂ : R ctx.a₂) (hb₂ : R ctx.b₂) (hh₂ : R ctx.h₂) :
    Delivers G E r 2 := by
  classical
  let O_out : V → Prop := fun v => ctx.Od v ∧ ¬ R v
  by_cases h1_esc : ∃ v, O_out v ∧ G.adj ctx.h₁ v ∧ ReachR G r O_out v
  · obtain ⟨v, ov, hv, hreach⟩ := h1_esc
    have w1 := ctx.win_h₁_path ctx.a₁h₁ ctx.b₁h₁ hv hreach (fun h => h.1.1 rfl)
    let R0 : V → Prop := fun t => R t ∧ t ≠ ctx.h₂
    have hx0 : R0 ctx.x := ⟨hx, ctx.x_od.2⟩
    by_cases x_to_h2 : ∃ t, Join G R0 ctx.x t ∧ G.adj t ctx.h₂
    · obtain ⟨t, jt, th₂⟩ := x_to_h2
      have w2 := ctx.win_h₂_three jt th₂ (fun h => h.2 rfl)
      refine ctx.wins_of_split (fun w => ?_) w1 w2
      have hle := ctx.le_E_parts (P₁ := O_out) (P₂ := R) (fun t ht => ht.1) sub (fun t ht hr' => ht.2 hr') w
      have hon : onSet R0 w + single ctx.h₂ 1 w ≤ onSet R w := by
        by_cases e : w = ctx.h₂
        · subst w; simp [onSet, single, R0, hh₂]
        · by_cases hr' : R w <;> simp [onSet, single, R0, e, hr']
      simp only [addBoard] at *; omega
    · let Cx : V → Prop := fun t => Join G R0 ctx.x t
      have exCx : ∀ a b, Cx a → G.adj a b → ¬ Cx b → b = ctx.h₁ ∨ b = ctx.d₂ := fun a b ha ab nb => by
        by_cases rb : R b
        · have bh2 : b = ctx.h₂ := Classical.byContradiction fun ne => nb (ha.tail ab ⟨rb, ne⟩)
          exact absurd ⟨a, ha, bh2 ▸ ab⟩ x_to_h2
        · exact ex a b ha.last.1 ab rb
      obtain ⟨t, jt, td₂⟩ := cut_two_reach ctx.conn (Join.refl hx0) (fun j => (sub r j.last.1).1 rfl)
        ctx.h₁r (fun a b ha ab nb => (exCx a b ha ab nb).symm)
      have c_x : Can G (onSet R0 ⊞ single ctx.x 2) (single ctx.d₂ 1) :=
        (go (jt.mono fun _ h => h.last) td₂ (fun h => (sub _ h.1).2.2.1 rfl)).more fun w => by
          have := Tri.single_two ctx.x w; simp only [addBoard]; omega
      have c_a2 : Can G (single ctx.a₂ 2 ⊞ single ctx.h₂ 1) (single ctx.d₂ 1) :=
        LeafFiveProof.can_half_door ctx.a₂h₂ ctx.hd₂
      have w2 : Can G (onSet R0 ⊞ single ctx.h₂ 1 ⊞ single ctx.x 2 ⊞ single ctx.a₂ 2) (single r 1) :=
        (LeafFiveProof.can_join_door ctx.d₂r c_x c_a2).more fun w => by simp only [addBoard]; omega
      refine ctx.wins_of_split (fun w => ?_) w1 w2
      have hle := ctx.le_E_parts (P₁ := O_out) (P₂ := R) (fun t ht => ht.1) sub (fun t ht hr' => ht.2 hr') w
      have hon : onSet R0 w + single ctx.h₂ 1 w ≤ onSet R w := by
        by_cases e : w = ctx.h₂
        · subst w; simp [onSet, single, R0, hh₂]
        · by_cases hr' : R w <;> simp [onSet, single, R0, e, hr']
      simp only [addBoard] at *; omega
  · let Sink : V → Prop := fun v => v = r ∨ v = ctx.h₂ ∨ v = ctx.d₂ ∨ (G.adj v r ∧ 1 ≤ E v)
    let Pass : V → Prop := fun v => ctx.Od v ∧ ¬ Sink v
    have hsup0 : ∀ v, Sink v → ctx.sup v = 0 := by
      rintro v (rfl | rfl | rfl | ⟨vr, _⟩)
      · exact Classical.byContradiction fun h => (ctx.pair_od (by omega)).1.1 rfl
      · exact Classical.byContradiction fun h => (ctx.pair_od (by omega)).2 rfl
      · exact Classical.byContradiction fun h => (ctx.pair_od (by omega)).1.2.2.1 rfl
      · exact ctx.sup_zero_of_adj_r vr
    rcases menger_hub_door_four ctx.hd₂ ctx.d₂r (by rw [ctx.Eh₂]; omega)
        ctx.h₂r ctx.d₂_ne_r ctx.h₂_ne_d₂ Sink (fun _ => Iff.rfl) hsup0
        (fun v hv => by
          by_cases pv : Pass v
          · rw [if_pos pv]; exact ctx.le_E_of_od pv.1
          · rw [if_neg pv]; have := ctx.pairs_le v; rw [ctx.two_sup]; omega) with win | ⟨R', nR', small⟩
    · exact win
    · exfalso
      have nRr : ¬ R r := fun hr => (sub r hr).1 rfl
      have hR_no_r : ∀ v, R v → ¬ G.adj v r := fun v hv vr => by
        rcases ex v r hv vr nRr with e | e
        · exact ctx.h₁r e.symm
        · exact ctx.d₂_ne_r e.symm
      have nRd2 : ¬ R' ctx.d₂ := fun hr' => nR' ctx.d₂ hr' (.inr (.inr (.inl rfl)))
      have nRh2 : ¬ R' ctx.h₂ := fun hr' => nR' ctx.h₂ hr' (.inr (.inl rfl))
      have hsup_eq := ctx.sup_out_eq R'
      let CostN : V → Nat := fun w => if ¬ R' w ∧ ∃ u, R' u ∧ G.adj u w then
        (if Sink w then (if w = r then 2 else if w = ctx.h₂ then 3 else if w = ctx.d₂ then 4 else 1)
         else if Pass w then 1 else 0) else 0
      have hsmall : total G.verts (fun v => if ¬ R' v then ctx.sup v else 0) + total G.verts CostN ≤ 4 :=
        add_lt_of_eq
          (total_congr fun v _ => by by_cases c : ¬ R' v <;> simp [c])
          (total_congr fun w _ => by
            dsimp only [CostN]
            by_cases c1 : ¬ R' w ∧ ∃ u, R' u ∧ G.adj u w
            · rw [if_pos c1, if_pos c1]
              by_cases c2 : Sink w
              · rw [if_pos c2, if_pos c2]
              · rw [if_neg c2, if_neg c2]
                by_cases c3 : Pass w <;> simp [c3]
            · rw [if_neg c1, if_neg c1]) small
      have nd2_N : ¬ ∃ u, R' u ∧ G.adj u ctx.d₂ := fun hex => by
        have cd2 : CostN ctx.d₂ = 4 := by
          dsimp only [CostN]
          have hs : Sink ctx.d₂ := .inr (.inr (.inl rfl))
          rw [if_pos ⟨nRd2, hex⟩, if_pos hs, if_neg ctx.d₂_ne_r, if_neg ctx.h₂_ne_d₂.symm, if_pos rfl]
        have le4 := le_total_of_mem (f := CostN) (G.complete ctx.d₂)
        have ha2' : R' ctx.a₂ := Classical.byContradiction fun na2 => by
          rw [if_pos na2] at hsup_eq; omega
        have ch2 : CostN ctx.h₂ = 3 := by
          dsimp only [CostN]
          have hs : Sink ctx.h₂ := .inr (.inl rfl)
          rw [if_pos ⟨nRh2, ⟨ctx.a₂, ha2', ctx.a₂h₂⟩⟩, if_pos hs, if_neg ctx.h₂r, if_pos rfl]
        have hsum : CostN ctx.h₂ + CostN ctx.d₂ ≤ total G.verts CostN := by
          have := total_le_total (xs := G.verts)
            (f := fun w => (if w = ctx.h₂ then CostN ctx.h₂ else 0) + (if w = ctx.d₂ then CostN ctx.d₂ else 0))
            (g := CostN) fun w _ => by
              by_cases e1 : w = ctx.h₂
              · subst w; simp [ctx.h₂_ne_d₂]
              · by_cases e2 : w = ctx.d₂
                · subst w; simp [e1]
                · simp [e1, e2]
          rw [total_add, total_ite_eq G.nodup (G.complete ctx.h₂), total_ite_eq G.nodup (G.complete ctx.d₂)] at this
          exact this
        omega
      let Scut : V → Prop := fun w => ¬ R' w ∧ R w ∧ (∃ u, R' u ∧ G.adj u w) ∧ w ≠ ctx.h₂
      let R'' : V → Prop := fun v => R v ∧ R' v
      have hScut_le : sites G Scut + (if ∃ u, R' u ∧ G.adj u ctx.h₂ then 3 else 0) ≤ total G.verts CostN := by
        have := total_le_total (xs := G.verts)
          (f := fun w => (if Scut w then 1 else 0) + (if w = ctx.h₂ then (if ∃ u, R' u ∧ G.adj u ctx.h₂ then 3 else 0) else 0))
          (g := CostN) fun w _ => by
            by_cases e : w = ctx.h₂
            · subst w
              have ns : ¬ Scut ctx.h₂ := fun h => h.2.2.2 rfl
              rw [if_neg ns, if_pos rfl]
              by_cases hex : ∃ u, R' u ∧ G.adj u ctx.h₂
              · rw [if_pos hex]; dsimp only [CostN]
                have hs : Sink ctx.h₂ := .inr (.inl rfl)
                rw [if_pos ⟨nRh2, hex⟩, if_pos hs, if_neg ctx.h₂r, if_pos rfl]; omega
              · rw [if_neg hex]; omega
            · rw [if_neg e, Nat.add_zero]
              by_cases hs : Scut w
              · rw [if_pos hs]; dsimp only [CostN]
                have nSw : ¬ Sink w := by
                  rintro (rfl | rfl | rfl | ⟨wr, _⟩)
                  · exact nRr hs.2.1
                  · exact e rfl
                  · exact (sub _ hs.2.1).2.2.1 rfl
                  · exact hR_no_r w hs.2.1 wr
                rw [if_pos ⟨hs.1, hs.2.2.1⟩, if_neg nSw, if_pos ⟨sub w hs.2.1, nSw⟩]; omega
              · rw [if_neg hs]; omega
        rw [total_add, ← sites_eq_total, total_ite_eq G.nodup (G.complete ctx.h₂)] at this
        exact this
      have kill : ∀ (Z : V → Prop) (x₀ : V), R'' x₀ → ¬ Z r → sites G Z ≤ 5 →
          Z ctx.d₁ → Z ctx.d₂ → Z ctx.h₁ →
          (∀ v, R'' v → ¬ Z v) → (∀ a b, R'' a → G.adj a b → ¬ R'' b → Z b) → False := by
        intro Z x₀ hx₀ hZr hZ5 zd₁ zd₂ zh₁ hR''nZ hR''ex
        obtain ⟨z, hz, ⟨u, hu, uz⟩, hzr | ⟨v, ov, zv, ⟨w, jw, wr⟩⟩⟩ :=
          escape_of_three_pairs ctx.up hZr hZ5 (fun v hv => ⟨(sub v hv.1).1, hR''nZ v hv⟩) hx₀ hR''ex
        · by_cases rz : R z
          · exact hR_no_r z rz hzr
          · rcases ex u z hu.1 uz rz with rfl | rfl
            · exact ctx.h₁_nr hzr
            · exact nd2_N ⟨u, hu.2, uz⟩
        · have oz_od : ∀ t, (t ≠ r ∧ ¬ Z t) → ctx.Od t := fun t ⟨tr, nzt⟩ =>
            ⟨tr, fun e => nzt (e ▸ zd₁), fun e => nzt (e ▸ zd₂), fun e => nzt (e ▸ zh₁)⟩
          by_cases rv : R v
          · have rw' : R w := jw.stay rv fun a b ha ab ob => Classical.byContradiction fun nb => by
              rcases ex a b ha ab nb with rfl | rfl
              · exact ob.2 zh₁
              · exact ob.2 zd₂
            exact hR_no_r w rw' wr
          · have nRz : ¬ R z := fun rz => by
              rcases ex z v rz zv rv with rfl | rfl
              · exact ov.2 zh₁
              · exact ov.2 zd₂
            have zh : z = ctx.h₁ := (ex u z hu.1 uz nRz).resolve_right fun e => nd2_N ⟨u, hu.2, e ▸ uz⟩
            rw [zh] at zv
            have stay_out : ∀ t, Join G (fun a => a ≠ r ∧ ¬ Z a) v t → O_out t := fun t jt =>
              ⟨oz_od t jt.last, fun rt => by
                have rw' : R w := (jt.symm.trans jw).stay rt fun a b ha ab ob => Classical.byContradiction fun nb => by
                  rcases ex a b ha ab nb with rfl | rfl
                  · exact ob.2 zh₁
                  · exact ob.2 zd₂
                exact hR_no_r w rw' wr⟩
            have lift : ∀ {t}, (jt : Join G (fun a => a ≠ r ∧ ¬ Z a) v t) → Join G O_out v t := by
              intro t jt
              induction jt with
              | refl _ => exact .refl (stay_out v (.refl ov))
              | @tail a b j' ab ob ih => exact ih.tail ab (stay_out b (j'.tail ab ob))
            exact h1_esc ⟨v, stay_out v (.refl ov), zv, ⟨w, lift jw, wr⟩⟩
      by_cases hh2N : ∃ u, R' u ∧ G.adj u ctx.h₂
      · rw [if_pos hh2N] at hScut_le
        have hS1 : sites G Scut ≤ 1 := by omega
        have hhas : R'' ctx.a₁ ∨ R'' ctx.b₁ := by
          by_cases h1 : R' ctx.a₁
          · exact .inl ⟨ha₁, h1⟩
          · by_cases h2 : R' ctx.b₁
            · exact .inr ⟨hb₁, h2⟩
            · rw [if_pos h1, if_pos h2] at hsup_eq; omega
        let Z : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ Scut v
        have hZr : ¬ Z r := by
          rintro (e | e | e | e | hs)
          · exact ctx.d₁_ne_r e.symm
          · exact ctx.d₂_ne_r e.symm
          · exact ctx.h₁r e.symm
          · exact ctx.h₂r e.symm
          · exact nRr hs.2.1
        have hZ5 : sites G Z ≤ 5 := by
          change sites G (fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ Scut v) ≤ 5
          have s1 := sites_or (G := G) (fun v => v = ctx.d₁) (fun v => v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ Scut v)
          have s2 := sites_or (G := G) (fun v => v = ctx.d₂) (fun v => v = ctx.h₁ ∨ v = ctx.h₂ ∨ Scut v)
          have s3 := sites_or (G := G) (fun v => v = ctx.h₁) (fun v => v = ctx.h₂ ∨ Scut v)
          have s4 := sites_or (G := G) (fun v => v = ctx.h₂) Scut
          simp only [sites_eq] at s1 s2 s3 s4; omega
        obtain ⟨x₀, hx₀⟩ : ∃ x₀, R'' x₀ := hhas.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
        refine kill Z x₀ hx₀ hZr hZ5 (.inl rfl) (.inr (.inl rfl)) (.inr (.inr (.inl rfl))) (fun v hv => ?_) (fun a b ha ab nb => ?_)
        · rintro (rfl | rfl | rfl | rfl | hs)
          · exact (sub _ hv.1).2.1 rfl
          · exact (sub _ hv.1).2.2.1 rfl
          · exact (sub _ hv.1).2.2.2 rfl
          · exact nRh2 hv.2
          · exact hs.1 hv.2
        · by_cases rb : R b
          · have nR'b : ¬ R' b := fun r'b => nb ⟨rb, r'b⟩
            by_cases bh2 : b = ctx.h₂
            · exact .inr (.inr (.inr (.inl bh2)))
            · exact .inr (.inr (.inr (.inr ⟨nR'b, rb, ⟨a, ha.2, ab⟩, bh2⟩)))
          · rcases ex a b ha.1 ab rb with rfl | rfl
            · exact .inr (.inr (.inl rfl))
            · exact .inr (.inl rfl)
      · have na2 : ¬ R' ctx.a₂ := fun h => hh2N ⟨ctx.a₂, h, ctx.a₂h₂⟩
        have nb2 : ¬ R' ctx.b₂ := fun h => hh2N ⟨ctx.b₂, h, ctx.b₂h₂⟩
        rw [if_pos na2, if_pos nb2] at hsup_eq
        rw [if_neg hh2N] at hScut_le
        have hS2 : sites G Scut ≤ 2 := by omega
        have hhas : R'' ctx.a₁ ∨ R'' ctx.b₁ ∨ R'' ctx.x := by
          by_cases h1 : R' ctx.a₁
          · exact .inl ⟨ha₁, h1⟩
          · by_cases h2 : R' ctx.b₁
            · exact .inr (.inl ⟨hb₁, h2⟩)
            · by_cases h3 : R' ctx.x
              · exact .inr (.inr ⟨hx, h3⟩)
              · rw [if_pos h1, if_pos h2, if_pos h3] at hsup_eq; omega
        let Z : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ Scut v
        have hZr : ¬ Z r := by
          rintro (e | e | e | hs)
          · exact ctx.d₁_ne_r e.symm
          · exact ctx.d₂_ne_r e.symm
          · exact ctx.h₁r e.symm
          · exact nRr hs.2.1
        have hZ5 : sites G Z ≤ 5 := by
          change sites G (fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ Scut v) ≤ 5
          have s1 := sites_or (G := G) (fun v => v = ctx.d₁) (fun v => v = ctx.d₂ ∨ v = ctx.h₁ ∨ Scut v)
          have s2 := sites_or (G := G) (fun v => v = ctx.d₂) (fun v => v = ctx.h₁ ∨ Scut v)
          have s3 := sites_or (G := G) (fun v => v = ctx.h₁) Scut
          simp only [sites_eq] at s1 s2 s3; omega
        obtain ⟨x₀, hx₀⟩ : ∃ x₀, R'' x₀ := hhas.elim (fun h => ⟨_, h⟩) (fun h => h.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩))
        refine kill Z x₀ hx₀ hZr hZ5 (.inl rfl) (.inr (.inl rfl)) (.inr (.inr (.inl rfl))) (fun v hv => ?_) (fun a b ha ab nb => ?_)
        · rintro (rfl | rfl | rfl | hs)
          · exact (sub _ hv.1).2.1 rfl
          · exact (sub _ hv.1).2.2.1 rfl
          · exact (sub _ hv.1).2.2.2 rfl
          · exact hs.1 hv.2
        · by_cases rb : R b
          · have nR'b : ¬ R' b := fun r'b => nb ⟨rb, r'b⟩
            have bh2 : b ≠ ctx.h₂ := fun e => hh2N ⟨a, ha.2, e ▸ ab⟩
            exact .inr (.inr (.inr ⟨nR'b, rb, ⟨a, ha.2, ab⟩, bh2⟩))
          · rcases ex a b ha.1 ab rb with rfl | rfl
            · exact .inr (.inr (.inl rfl))
            · exact .inr (.inl rfl)

/-- **Helper B (`case_h₁_h₂_d₁`):** `R ⊆ Od \ {h₂}` has all 5 pairs and `N(R) ⊆ {h₁, h₂, d₁}`. -/
theorem case_h₁_h₂_d₁ {R : V → Prop} (sub : ∀ v, R v → ctx.Od v ∧ v ≠ ctx.h₂)
    (ex : ∀ a b, R a → G.adj a b → ¬ R b → b = ctx.h₁ ∨ b = ctx.h₂ ∨ b = ctx.d₁)
    (ha₁ : R ctx.a₁) (hb₁ : R ctx.b₁) (hx : R ctx.x) (ha₂ : R ctx.a₂) (hb₂ : R ctx.b₂) :
    Delivers G E r 2 := by
  classical
  let O_out : V → Prop := fun v => ctx.Od v ∧ ¬ R v ∧ v ≠ ctx.h₂
  have nRr : ¬ R r := fun hr => (sub r hr).1.1 rfl
  have hR_no_r : ∀ v, R v → ¬ G.adj v r := fun v hv vr => by
    rcases ex v r hv vr nRr with e | e | e
    · exact ctx.h₁r e.symm
    · exact ctx.h₂r e.symm
    · exact ctx.d₁_ne_r e.symm
  -- Branch 1: `h₂` reaches `r` via `O_out`!
  by_cases h2_esc : ∃ v, O_out v ∧ G.adj ctx.h₂ v ∧ ReachR G r O_out v
  · obtain ⟨v, ov, hv, hreach⟩ := h2_esc
    have w1 := ctx.win_h₂_path ctx.a₂h₂ hv hreach (fun h => h.1.1 rfl)
    let Cb : V → Prop := fun t => Join G R ctx.b₂ t
    by_cases b2_h1 : ∃ t, Cb t ∧ G.adj t ctx.h₁
    · obtain ⟨t, jt, th₁⟩ := b2_h1
      have w2 := ctx.win_h₁_four jt th₁ (fun h => (sub _ h).1.2.2.2 rfl)
      refine ctx.wins_of_split (fun w => ?_) w1 w2
      have hle := ctx.le_E_parts (P₁ := fun t => O_out t ∨ t = ctx.h₂) (P₂ := R)
        (fun t ht => ht.elim (fun h => h.1) (fun e => e ▸ ctx.h₂_od))
        (fun t ht => (sub t ht).1)
        (fun t ht hr' => ht.elim (fun h => h.2.1 hr') (fun e => (sub t hr').2 e)) w
      have hon : onSet O_out w + single ctx.h₂ 1 w ≤ onSet (fun t => O_out t ∨ t = ctx.h₂) w := by
        by_cases ow : O_out w
        · simp [onSet, single, ow, ow.2.2]
        · by_cases eh : w = ctx.h₂
          · subst w; simp [onSet, single, ow]
          · simp [onSet, single, ow, eh]
      simp only [addBoard] at *; omega
    · have exCb : ∀ a b, Cb a → G.adj a b → ¬ Cb b → b = ctx.h₂ ∨ b = ctx.d₁ := fun a b ha ab nb => by
        have nRb : ¬ R b := fun rb => nb (ha.tail ab rb)
        rcases ex a b ha.last ab nRb with rfl | rfl | rfl
        · exact absurd ⟨a, ha, ab⟩ b2_h1
        · exact .inl rfl
        · exact .inr rfl
      obtain ⟨t, jt, td₁⟩ := cut_two_reach ctx.conn (Join.refl hb₂) (fun j => nRr j.last) ctx.h₂r
        (fun a b ha ab nb => (exCb a b ha ab nb).symm)
      have c_b2 : Can G (onSet R ⊞ single ctx.b₂ 2) (single ctx.d₁ 1) :=
        (go (jt.mono fun _ h => h.last) td₁ (fun h => (sub _ h).1.2.1 rfl)).more fun w => by
          have := Tri.single_two ctx.b₂ w; simp only [addBoard]; omega
      have c_h1 : Can G (single ctx.a₁ 2 ⊞ single ctx.b₁ 2) (single ctx.d₁ 1) :=
        (((Can.move ctx.a₁h₁).add (Can.move ctx.b₁h₁)).less (U := single ctx.h₁ 2) fun w => by
          by_cases e : w = ctx.h₁ <;> simp [addBoard, single, e]).trans (Can.move ctx.hd₁)
      have w2 : Can G (onSet R ⊞ single ctx.b₂ 2 ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2) (single r 1) :=
        (LeafFiveProof.can_join_door ctx.d₁r c_b2 c_h1).more fun w => by simp only [addBoard]; omega
      refine ctx.wins_of_split (fun w => ?_) w1 w2
      have hle := ctx.le_E_parts (P₁ := fun t => O_out t ∨ t = ctx.h₂) (P₂ := R)
        (fun t ht => ht.elim (fun h => h.1) (fun e => e ▸ ctx.h₂_od))
        (fun t ht => (sub t ht).1)
        (fun t ht hr' => ht.elim (fun h => h.2.1 hr') (fun e => (sub t hr').2 e)) w
      have hon : onSet O_out w + single ctx.h₂ 1 w ≤ onSet (fun t => O_out t ∨ t = ctx.h₂) w := by
        by_cases ow : O_out w
        · simp [onSet, single, ow, ow.2.2]
        · by_cases eh : w = ctx.h₂
          · subst w; simp [onSet, single, ow]
          · simp [onSet, single, ow, eh]
      simp only [addBoard] at *; omega
  -- Helper: any `X ⊆ R` with `N(X) ⊆ Z` (`|Z| ≤ 5`, `d₁, d₂, h₁, h₂ ∈ Z`, `d₁ ∉ N(X)`, `h₁ ∉ N(X)` or `¬ h1_esc`) dies!
  have kill_no_h2 : ∀ (X Z : V → Prop) (x₀ : V), X x₀ → (∀ v, X v → R v) →
      ¬ Z r → sites G Z ≤ 5 → Z ctx.d₁ → Z ctx.d₂ → Z ctx.h₁ → Z ctx.h₂ →
      (∀ v, X v → ¬ Z v) → (∀ a b, X a → G.adj a b → ¬ X b → Z b) →
      (∀ a, X a → ¬ G.adj a ctx.d₁) → (∀ a, X a → ¬ G.adj a ctx.h₁) → False := by
    intro X Z x₀ hx₀ hXR hZr hZ5 zd₁ zd₂ zh₁ zh₂ hXnZ hXex hXd1 hXh1
    obtain ⟨z, hz, ⟨u, hu, uz⟩, hzr | ⟨v, ov, zv, ⟨w, jw, wr⟩⟩⟩ :=
      escape_of_three_pairs ctx.up hZr hZ5 (fun v hv => ⟨(sub v (hXR v hv)).1.1, hXnZ v hv⟩) hx₀ hXex
    · by_cases rz : R z
      · exact hR_no_r z rz hzr
      · rcases ex u z (hXR u hu) uz rz with rfl | rfl | rfl
        · exact hXh1 u hu uz
        · exact ctx.h₂_nr hzr
        · exact hXd1 u hu uz
    · have oz_od : ∀ t, (t ≠ r ∧ ¬ Z t) → ctx.Od t ∧ t ≠ ctx.h₂ := fun t ⟨tr, nzt⟩ =>
        ⟨⟨tr, fun e => nzt (e ▸ zd₁), fun e => nzt (e ▸ zd₂), fun e => nzt (e ▸ zh₁)⟩, fun e => nzt (e ▸ zh₂)⟩
      by_cases rv : R v
      · have rw' : R w := jw.stay rv fun a b ha ab ob => Classical.byContradiction fun nb => by
          rcases ex a b ha ab nb with rfl | rfl | rfl
          · exact ob.2 zh₁
          · exact ob.2 zh₂
          · exact ob.2 zd₁
        exact hR_no_r w rw' wr
      · have nRz : ¬ R z := fun rz => by
          rcases ex z v rz zv rv with rfl | rfl | rfl
          · exact ov.2 zh₁
          · exact ov.2 zh₂
          · exact ov.2 zd₁
        have zh2 : z = ctx.h₂ := by
          rcases ex u z (hXR u hu) uz nRz with rfl | rfl | rfl
          · exact absurd uz (hXh1 u hu)
          · rfl
          · exact absurd uz (hXd1 u hu)
        rw [zh2] at zv
        have stay_out : ∀ t, Join G (fun a => a ≠ r ∧ ¬ Z a) v t → O_out t := fun t jt =>
          ⟨(oz_od t jt.last).1, fun rt => by
            have rw' : R w := (jt.symm.trans jw).stay rt fun a b ha ab ob => Classical.byContradiction fun nb => by
              rcases ex a b ha ab nb with rfl | rfl | rfl
              · exact ob.2 zh₁
              · exact ob.2 zh₂
              · exact ob.2 zd₁
            exact hR_no_r w rw' wr, (oz_od t jt.last).2⟩
        have lift : ∀ {t}, (jt : Join G (fun a => a ≠ r ∧ ¬ Z a) v t) → Join G O_out v t := by
          intro t jt
          induction jt with
          | refl _ => exact .refl (stay_out v (.refl ov))
          | @tail a b j' ab ob ih => exact ih.tail ab (stay_out b (j'.tail ab ob))
        exact h2_esc ⟨v, stay_out v (.refl ov), zv, ⟨w, lift jw, wr⟩⟩
  -- Branch 2: `h₁` reaches `r` via `O_out` (and NOT Branch 1)!
  by_cases h1_esc : ∃ v, O_out v ∧ G.adj ctx.h₁ v ∧ ReachR G r O_out v
  · obtain ⟨v, ov, hv, hreach⟩ := h1_esc
    have w1 := ctx.win_h₁_path ctx.a₁h₁ ctx.b₁h₁ hv hreach (fun h => h.1.1 rfl)
    let Cx : V → Prop := fun t => Join G R ctx.x t
    by_cases x_h2 : ∃ t, Cx t ∧ G.adj t ctx.h₂
    · obtain ⟨t, jt, th₂⟩ := x_h2
      have w2 := ctx.win_h₂_three jt th₂ (fun h => (sub _ h).2 rfl)
      refine ctx.wins_of_split (fun w => ?_) w1 w2
      have hle := ctx.le_E_parts (P₁ := O_out) (P₂ := fun t => R t ∨ t = ctx.h₂)
        (fun t ht => ht.1) (fun t ht => ht.elim (fun h => (sub t h).1) (fun e => e ▸ ctx.h₂_od))
        (fun t ht h2 => h2.elim ht.2.1 (fun e => ht.2.2 e)) w
      have hon : onSet R w + single ctx.h₂ 1 w ≤ onSet (fun t => R t ∨ t = ctx.h₂) w := by
        by_cases rw' : R w
        · simp [onSet, single, rw', (sub w rw').2]
        · by_cases eh : w = ctx.h₂
          · subst w; simp [onSet, single, rw']
          · simp [onSet, single, rw', eh]
      simp only [addBoard] at *; omega
    · have exCx : ∀ a b, Cx a → G.adj a b → ¬ Cx b → b = ctx.h₁ ∨ b = ctx.d₁ := fun a b ha ab nb => by
        have nRb : ¬ R b := fun rb => nb (ha.tail ab rb)
        rcases ex a b ha.last ab nRb with rfl | rfl | rfl
        · exact .inl rfl
        · exact absurd ⟨a, ha, ab⟩ x_h2
        · exact .inr rfl
      obtain ⟨tx, jtx, txd₁⟩ := cut_two_reach ctx.conn (Join.refl hx) (fun j => nRr j.last) ctx.h₁r
        (fun a b ha ab nb => (exCx a b ha ab nb).symm)
      have nCa₂ : ¬ Cx ctx.a₂ := fun h => x_h2 ⟨ctx.a₂, h, ctx.a₂h₂⟩
      have nCb₂ : ¬ Cx ctx.b₂ := fun h => x_h2 ⟨ctx.b₂, h, ctx.b₂h₂⟩
      let R2 : V → Prop := fun t => R t ∧ ¬ Cx t
      have ha2_R2 : R2 ctx.a₂ := ⟨ha₂, nCa₂⟩
      have hb2_R2 : R2 ctx.b₂ := ⟨hb₂, nCb₂⟩
      have exR2 : ∀ a b, R2 a → G.adj a b → ¬ R2 b → b = ctx.h₁ ∨ b = ctx.h₂ ∨ b = ctx.d₁ := fun a b ha ab nb => by
        have nRb : ¬ R b := fun rb => by
          have cb : Cx b := Classical.byContradiction fun ncb => nb ⟨rb, ncb⟩
          exact ha.2 (cb.tail (G.symm ab) ha.1)
        exact ex a b ha.1 ab nRb
      have c_x : Can G (onSet Cx ⊞ single ctx.x 2) (single ctx.d₁ 1) :=
        (go jtx txd₁ (fun h => (sub _ h.last).1.2.1 rfl)).more fun w => by
          have := Tri.single_two ctx.x w
          have hcx : onSet Cx w = onSet (Join G R ctx.x) w := rfl
          simp only [addBoard]; omega
      have win_with_p2 : ∀ p, (p = ctx.a₂ ∨ p = ctx.b₂) → (∃ t, Join G R2 p t ∧ G.adj t ctx.d₁) → Delivers G E r 2 := by
        rintro p hp ⟨t2, jt2, t2d₁⟩
        have c_p2 : Can G (onSet R2 ⊞ single p 2) (single ctx.d₁ 1) :=
          (go jt2 t2d₁ (fun h => (sub _ h.1).1.2.1 rfl)).more fun w => by
            have := Tri.single_two p w; simp only [addBoard]; omega
        have w2 := LeafFiveProof.can_join_door ctx.d₁r c_x c_p2
        refine ctx.wins_of_split (fun w => ?_) w1 w2
        have hle := ctx.le_E_parts (P₁ := O_out) (P₂ := R)
          (fun t ht => ht.1) (fun t ht => (sub t ht).1) (fun t ht hr' => ht.2.1 hr') w
        have hon : onSet Cx w + onSet R2 w ≤ onSet R w := by
          by_cases cw : Cx w
          · have : ¬ R2 w := fun h => h.2 cw
            simp [onSet, cw, this, cw.last]
          · by_cases r2w : R2 w
            · simp [onSet, cw, r2w, r2w.1]
            · simp [onSet, cw, r2w]
        have hp_le : single p 2 w ≤ single ctx.a₂ 2 w + single ctx.b₂ 2 w := by
          rcases hp with rfl | rfl <;> omega
        simp only [addBoard] at *; omega
      by_cases a2_d1 : ∃ t, Join G R2 ctx.a₂ t ∧ G.adj t ctx.d₁
      · exact win_with_p2 ctx.a₂ (.inl rfl) a2_d1
      by_cases b2_d1 : ∃ t, Join G R2 ctx.b₂ t ∧ G.adj t ctx.d₁
      · exact win_with_p2 ctx.b₂ (.inr rfl) b2_d1
      let W2 : V → Prop := fun t => Join G R2 ctx.a₂ t ∨ Join G R2 ctx.b₂ t
      have W2_sub : ∀ t, W2 t → R2 t := fun t ht => ht.elim (fun j => j.last) (fun j => j.last)
      have W2_ex : ∀ a b, W2 a → G.adj a b → ¬ W2 b → b = ctx.h₁ ∨ b = ctx.h₂ := fun a b ha ab nb => by
        have nR2b : ¬ R2 b := fun r2b => nb (ha.imp (fun j => j.tail ab r2b) (fun j => j.tail ab r2b))
        rcases exR2 a b (W2_sub a ha) ab nR2b with rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
        · exact absurd (ha.elim (fun j => Or.inl ⟨a, j, ab⟩) (fun j => Or.inr ⟨a, j, ab⟩))
            (not_or.2 ⟨a2_d1, b2_d1⟩)
      rcases reach_two_or_cut (R := W2) (a := ctx.a₂) (b := ctx.b₂) (t := ctx.h₁)
          (.inl (.refl ha2_R2)) (.inr (.refl hb2_R2)) (fun h => (sub _ (W2_sub _ h).1).1.2.2.2 rfl) with send2 | ⟨X2, hX2W, hX2nh1, hX2cases⟩
      · have c_h1_d1 : Can G (onSet W2 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2) (single ctx.d₁ 1) :=
          send2.trans (Can.move ctx.hd₁)
        have w2 := LeafFiveProof.can_join_door ctx.d₁r c_x c_h1_d1
        refine ctx.wins_of_split (fun w => ?_) w1 w2
        have hle := ctx.le_E_parts (P₁ := O_out) (P₂ := R)
          (fun t ht => ht.1) (fun t ht => (sub t ht).1) (fun t ht hr' => ht.2.1 hr') w
        have hon : onSet Cx w + onSet W2 w ≤ onSet R w := by
          by_cases cw : Cx w
          · have : ¬ W2 w := fun h => (W2_sub w h).2 cw
            simp [onSet, cw, this, cw.last]
          · by_cases w2w : W2 w
            · simp [onSet, cw, w2w, (W2_sub w w2w).1]
            · simp [onSet, cw, w2w]
        simp only [addBoard] at *; omega
      · exfalso
        have hX2R : ∀ v, X2 v → R v := fun v hv => (W2_sub v (hX2W v hv)).1
        have hS1 : sites G (Shell G W2 X2) ≤ 1 := by
          rcases hX2cases with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
        obtain ⟨x₀, hx₀⟩ : ∃ x₀, X2 x₀ := by
          rcases hX2cases with ⟨ha, _, _⟩ | ⟨ha | hb, _⟩
          · exact ⟨_, ha⟩
          · exact ⟨_, ha⟩
          · exact ⟨_, hb⟩
        let Z : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ Shell G W2 X2 v
        have hZr : ¬ Z r := by
          rintro (e | e | e | e | hs)
          · exact ctx.d₁_ne_r e.symm
          · exact ctx.d₂_ne_r e.symm
          · exact ctx.h₁r e.symm
          · exact ctx.h₂r e.symm
          · exact nRr (W2_sub r hs.2.1).1
        have hZ5 : sites G Z ≤ 5 := by
          change sites G (fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ Shell G W2 X2 v) ≤ 5
          have s1 := sites_or (G := G) (fun v => v = ctx.d₁) (fun v => v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ Shell G W2 X2 v)
          have s2 := sites_or (G := G) (fun v => v = ctx.d₂) (fun v => v = ctx.h₁ ∨ v = ctx.h₂ ∨ Shell G W2 X2 v)
          have s3 := sites_or (G := G) (fun v => v = ctx.h₁) (fun v => v = ctx.h₂ ∨ Shell G W2 X2 v)
          have s4 := sites_or (G := G) (fun v => v = ctx.h₂) (Shell G W2 X2)
          simp only [sites_eq] at s1 s2 s3 s4; omega
        refine kill_no_h2 X2 Z x₀ hx₀ hX2R hZr hZ5 (.inl rfl) (.inr (.inl rfl)) (.inr (.inr (.inl rfl)))
          (.inr (.inr (.inr (.inl rfl)))) (fun v hv => ?_) (fun a b ha ab nb => ?_) (fun a ha ad1 => ?_)
          (fun a ha ah1 => hX2nh1 a ctx.h₁ ha ah1 rfl)
        · rintro (rfl | rfl | rfl | rfl | hs)
          · exact (sub _ (hX2R _ hv)).1.2.1 rfl
          · exact (sub _ (hX2R _ hv)).1.2.2.1 rfl
          · exact (sub _ (hX2R _ hv)).1.2.2.2 rfl
          · exact (sub _ (hX2R _ hv)).2 rfl
          · exact hs.1 hv
        · by_cases wb : W2 b
          · exact .inr (.inr (.inr (.inr ⟨nb, wb, a, ha, ab⟩)))
          · rcases W2_ex a b (hX2W a ha) ab wb with rfl | rfl
            · exact .inr (.inr (.inl rfl))
            · exact .inr (.inr (.inr (.inl rfl)))
        · have nd1W : ¬ W2 ctx.d₁ := fun h => (sub _ (W2_sub _ h).1).1.2.1 rfl
          rcases W2_ex a ctx.d₁ (hX2W a ha) ad1 nd1W with e | e
          · exact ctx.h₁_ne_d₁ e.symm
          · exact ctx.h₂d₁ e.symm
  -- Branch 3: NEITHER `h₁` NOR `h₂` reaches `r` via `O_out`!
  -- Run `menger_hub_door_r(d₁, h₂)` (`Sink = {r (2), d₁ (2), h₂ (3), N_O(r) (1)}`, `k = 5`).
  · let Sink : V → Prop := fun v => v = r ∨ v = ctx.d₁ ∨ v = ctx.h₂ ∨ (G.adj v r ∧ 1 ≤ E v)
    let Pass : V → Prop := fun v => ctx.Od v ∧ ¬ Sink v
    have hsup0 : ∀ v, Sink v → ctx.sup v = 0 := by
      rintro v (rfl | rfl | rfl | ⟨vr, _⟩)
      · exact Classical.byContradiction fun h => (ctx.pair_od (by omega)).1.1 rfl
      · exact Classical.byContradiction fun h => (ctx.pair_od (by omega)).1.2.1 rfl
      · exact Classical.byContradiction fun h => (ctx.pair_od (by omega)).2 rfl
      · exact ctx.sup_zero_of_adj_r vr
    rcases menger_hub_door_r ctx.d₁r ctx.hd₂ ctx.d₂r (by rw [ctx.Eh₂]; omega)
        ctx.d₁_ne_r ctx.h₂r ctx.h₂d₁.symm Sink (fun _ => Iff.rfl) hsup0
        (fun v hv => by
          by_cases pv : Pass v
          · rw [if_pos pv]; exact ctx.le_E_of_od pv.1
          · rw [if_neg pv]; have := ctx.pairs_le v; rw [ctx.two_sup]; omega) with win | ⟨R', nR', small⟩
    · exact win
    · have nRd1 : ¬ R' ctx.d₁ := fun hr' => nR' ctx.d₁ hr' (.inr (.inl rfl))
      have nRh2 : ¬ R' ctx.h₂ := fun hr' => nR' ctx.h₂ hr' (.inr (.inr (.inl rfl)))
      have hsup_eq := ctx.sup_out_eq R'
      let CostN : V → Nat := fun w => if ¬ R' w ∧ ∃ u, R' u ∧ G.adj u w then
        (if Sink w then (if w = r ∨ w = ctx.d₁ then 2 else if w = ctx.h₂ then 3 else 1)
         else if Pass w then 1 else 0) else 0
      have hsmall : total G.verts (fun v => if ¬ R' v then ctx.sup v else 0) + total G.verts CostN ≤ 4 :=
        add_lt_of_eq
          (total_congr fun v _ => by by_cases c : ¬ R' v <;> simp [c])
          (total_congr fun w _ => by
            dsimp only [CostN]
            by_cases c1 : ¬ R' w ∧ ∃ u, R' u ∧ G.adj u w
            · rw [if_pos c1, if_pos c1]
              by_cases c2 : Sink w
              · rw [if_pos c2, if_pos c2]
              · rw [if_neg c2, if_neg c2]
                by_cases c3 : Pass w <;> simp [c3]
            · rw [if_neg c1, if_neg c1]) small
      -- Helper: any `X ⊆ R` with `d₁ ∉ N(X)` and `N(X) ⊆ Z` (`|Z| ≤ 5`, `d₁, d₂, h₁ ∈ Z`, and `h₂ ∈ Z` if `h₂ ∈ N(X)`) dies!
      have kill_nod1 : ∀ (X Z : V → Prop) (x₀ : V), X x₀ → (∀ v, X v → R v) →
          ¬ Z r → sites G Z ≤ 5 → Z ctx.d₁ → Z ctx.d₂ → Z ctx.h₁ →
          (∀ v, X v → ¬ Z v) → (∀ a b, X a → G.adj a b → ¬ X b → Z b) →
          (∀ a, X a → ¬ G.adj a ctx.d₁) → False := by
        intro X Z x₀ hx₀ hXR hZr hZ5 zd₁ zd₂ zh₁ hXnZ hXex hXd1
        obtain ⟨z, hz, ⟨u, hu, uz⟩, hzr | ⟨v, ov, zv, ⟨w, jw, wr⟩⟩⟩ :=
          escape_of_three_pairs ctx.up hZr hZ5 (fun v hv => ⟨(sub v (hXR v hv)).1.1, hXnZ v hv⟩) hx₀ hXex
        · by_cases rz : R z
          · exact hR_no_r z rz hzr
          · rcases ex u z (hXR u hu) uz rz with rfl | rfl | rfl
            · exact ctx.h₁_nr hzr
            · exact ctx.h₂_nr hzr
            · exact hXd1 u hu uz
        · have oz_od : ∀ t, (t ≠ r ∧ ¬ Z t) → ctx.Od t := fun t ⟨tr, nzt⟩ =>
            ⟨tr, fun e => nzt (e ▸ zd₁), fun e => nzt (e ▸ zd₂), fun e => nzt (e ▸ zh₁)⟩
          -- Any `O_Z`-walk reaching `r` cannot stay inside `R ∪ {h₂}`!
          by_cases rv : R v
          · -- Even if `h₂ ∉ Z`, `jw` could cross `h₂` into `O_out`! Take the last visit to `R ∪ {h₂}`!
            have nRw : ¬ R w := fun rw' => hR_no_r w rw' wr
            have nh2w : w ≠ ctx.h₂ := fun e => ctx.h₂_nr (e ▸ wr)
            rcases jw.suffix_out (P := fun t => R t ∨ t = ctx.h₂) (not_or.2 ⟨nRw, nh2w⟩) with ⟨nrv, _⟩ | ⟨p, c, _, hp, pc, jc⟩
            · exact nrv (.inl rv)
            · have nRc : ¬ R c := fun rc => jc.first.2 (.inl rc)
              have nh2c : c ≠ ctx.h₂ := fun e => jc.first.2 (.inr e)
              have ph2 : p = ctx.h₂ := by
                rcases hp with rp | rfl
                · rcases ex p c rp pc nRc with rfl | rfl | rfl
                  · exact absurd zh₁ jc.first.1.2
                  · exact absurd rfl nh2c
                  · exact absurd zd₁ jc.first.1.2
                · rfl
              rw [ph2] at pc
              exact h2_esc ⟨c, ⟨oz_od c jc.first.1, nRc, nh2c⟩, pc,
                ⟨w, jc.mono fun t ht => ⟨oz_od t ht.1, fun rt => ht.2 (.inl rt), fun e => ht.2 (.inr e)⟩, wr⟩⟩
          · by_cases vh2 : v = ctx.h₂
            · subst v
              have nRw : ¬ R w := fun rw' => hR_no_r w rw' wr
              have nh2w : w ≠ ctx.h₂ := fun e => ctx.h₂_nr (e ▸ wr)
              rcases jw.suffix_out (P := fun t => R t ∨ t = ctx.h₂) (not_or.2 ⟨nRw, nh2w⟩) with ⟨nh, _⟩ | ⟨p, c, _, hp, pc, jc⟩
              · exact nh (.inr rfl)
              · have nRc : ¬ R c := fun rc => jc.first.2 (.inl rc)
                have nh2c : c ≠ ctx.h₂ := fun e => jc.first.2 (.inr e)
                have ph2 : p = ctx.h₂ := by
                  rcases hp with rp | rfl
                  · rcases ex p c rp pc nRc with rfl | rfl | rfl
                    · exact absurd zh₁ jc.first.1.2
                    · exact absurd rfl nh2c
                    · exact absurd zd₁ jc.first.1.2
                  · rfl
                rw [ph2] at pc
                exact h2_esc ⟨c, ⟨oz_od c jc.first.1, nRc, nh2c⟩, pc,
                  ⟨w, jc.mono fun t ht => ⟨oz_od t ht.1, fun rt => ht.2 (.inl rt), fun e => ht.2 (.inr e)⟩, wr⟩⟩
            · -- `v ∉ R` and `v ≠ h₂`, so `z ∈ {h₁, h₂}`!
              have nRz : ¬ R z := fun rz => by
                rcases ex z v rz zv rv with rfl | rfl | rfl
                · exact ov.2 zh₁
                · exact vh2 rfl
                · exact ov.2 zd₁
              have nRw : ¬ R w := fun rw' => hR_no_r w rw' wr
              have nh2w : w ≠ ctx.h₂ := fun e => ctx.h₂_nr (e ▸ wr)
              rcases jw.suffix_out (P := fun t => R t ∨ t = ctx.h₂) (not_or.2 ⟨nRw, nh2w⟩) with ⟨_, j'⟩ | ⟨p, c, _, hp, pc, jc⟩
              · have hreach_v : ReachR G r O_out v :=
                  ⟨w, j'.mono fun t ht => ⟨oz_od t ht.1, fun rt => ht.2 (.inl rt), fun e => ht.2 (.inr e)⟩, wr⟩
                rcases ex u z (hXR u hu) uz nRz with rfl | rfl | rfl
                · exact h1_esc ⟨v, ⟨oz_od v ov, rv, vh2⟩, zv, hreach_v⟩
                · exact h2_esc ⟨v, ⟨oz_od v ov, rv, vh2⟩, zv, hreach_v⟩
                · exact hXd1 u hu uz
              · have nRc : ¬ R c := fun rc => jc.first.2 (.inl rc)
                have nh2c : c ≠ ctx.h₂ := fun e => jc.first.2 (.inr e)
                have ph2 : p = ctx.h₂ := by
                  rcases hp with rp | rfl
                  · rcases ex p c rp pc nRc with rfl | rfl | rfl
                    · exact absurd zh₁ jc.first.1.2
                    · exact absurd rfl nh2c
                    · exact absurd zd₁ jc.first.1.2
                  · rfl
                rw [ph2] at pc
                exact h2_esc ⟨c, ⟨oz_od c jc.first.1, nRc, nh2c⟩, pc,
                  ⟨w, jc.mono fun t ht => ⟨oz_od t ht.1, fun rt => ht.2 (.inl rt), fun e => ht.2 (.inr e)⟩, wr⟩⟩
      let Scut : V → Prop := fun w => ¬ R' w ∧ R w ∧ (∃ u, R' u ∧ G.adj u w)
      let R'' : V → Prop := fun v => R v ∧ R' v
      have hScut_le : sites G Scut + (if ∃ u, R' u ∧ G.adj u ctx.d₁ then 2 else 0) +
          (if ∃ u, R' u ∧ G.adj u ctx.h₂ then 3 else 0) ≤ total G.verts CostN := by
        have := total_le_total (xs := G.verts)
          (f := fun w => (if Scut w then 1 else 0) +
            (if w = ctx.d₁ then (if ∃ u, R' u ∧ G.adj u ctx.d₁ then 2 else 0) else 0) +
            (if w = ctx.h₂ then (if ∃ u, R' u ∧ G.adj u ctx.h₂ then 3 else 0) else 0))
          (g := CostN) fun w _ => by
            by_cases e1 : w = ctx.d₁
            · subst w
              have ns : ¬ Scut ctx.d₁ := fun h => (sub _ h.2.1).1.2.1 rfl
              rw [if_neg ns, if_pos rfl, if_neg ctx.h₂d₁.symm]
              by_cases hex : ∃ u, R' u ∧ G.adj u ctx.d₁
              · rw [if_pos hex]; dsimp only [CostN]
                have hs : Sink ctx.d₁ := .inr (.inl rfl)
                rw [if_pos ⟨nRd1, hex⟩, if_pos hs, if_pos (.inr rfl)]; omega
              · rw [if_neg hex]; omega
            · by_cases e2 : w = ctx.h₂
              · subst w
                have ns : ¬ Scut ctx.h₂ := fun h => (sub _ h.2.1).2 rfl
                rw [if_neg ns, if_neg e1, if_pos rfl]
                by_cases hex : ∃ u, R' u ∧ G.adj u ctx.h₂
                · rw [if_pos hex]; dsimp only [CostN]
                  have hs : Sink ctx.h₂ := .inr (.inr (.inl rfl))
                  rw [if_pos ⟨nRh2, hex⟩, if_pos hs, if_neg (not_or.2 ⟨ctx.h₂r, ctx.h₂d₁⟩), if_pos rfl]; omega
                · rw [if_neg hex]; omega
              · simp only [if_neg e1, if_neg e2, Nat.add_zero]
                by_cases hs : Scut w
                · rw [if_pos hs]; dsimp only [CostN]
                  have nSw : ¬ Sink w := by
                    rintro (rfl | rfl | rfl | ⟨wr, _⟩)
                    · exact nRr hs.2.1
                    · exact e1 rfl
                    · exact e2 rfl
                    · exact hR_no_r w hs.2.1 wr
                  rw [if_pos ⟨hs.1, hs.2.2⟩, if_neg nSw, if_pos ⟨(sub w hs.2.1).1, nSw⟩]; omega
                · rw [if_neg hs]; omega
        rw [total_add, total_add, ← sites_eq_total, total_ite_eq G.nodup (G.complete ctx.d₁), total_ite_eq G.nodup (G.complete ctx.h₂)] at this
        exact this
      by_cases hh2N : ∃ u, R' u ∧ G.adj u ctx.h₂
      · exfalso
        rw [if_pos hh2N] at hScut_le
        have nd1N : ¬ ∃ u, R' u ∧ G.adj u ctx.d₁ := fun hd1 => by rw [if_pos hd1] at hScut_le; omega
        rw [if_neg nd1N] at hScut_le
        have hS1 : sites G Scut ≤ 1 := by omega
        have hhas : R'' ctx.a₁ ∨ R'' ctx.b₁ := by
          by_cases h1 : R' ctx.a₁
          · exact .inl ⟨ha₁, h1⟩
          · by_cases h2 : R' ctx.b₁
            · exact .inr ⟨hb₁, h2⟩
            · rw [if_pos h1, if_pos h2] at hsup_eq; omega
        let Z : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ Scut v
        have hZr : ¬ Z r := by
          rintro (e | e | e | e | hs)
          · exact ctx.d₁_ne_r e.symm
          · exact ctx.d₂_ne_r e.symm
          · exact ctx.h₁r e.symm
          · exact ctx.h₂r e.symm
          · exact nRr hs.2.1
        have hZ5 : sites G Z ≤ 5 := by
          change sites G (fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ Scut v) ≤ 5
          have s1 := sites_or (G := G) (fun v => v = ctx.d₁) (fun v => v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ Scut v)
          have s2 := sites_or (G := G) (fun v => v = ctx.d₂) (fun v => v = ctx.h₁ ∨ v = ctx.h₂ ∨ Scut v)
          have s3 := sites_or (G := G) (fun v => v = ctx.h₁) (fun v => v = ctx.h₂ ∨ Scut v)
          have s4 := sites_or (G := G) (fun v => v = ctx.h₂) Scut
          simp only [sites_eq] at s1 s2 s3 s4; omega
        obtain ⟨x₀, hx₀⟩ : ∃ x₀, R'' x₀ := hhas.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
        refine kill_nod1 R'' Z x₀ hx₀ (fun _ h => h.1) hZr hZ5 (.inl rfl) (.inr (.inl rfl))
          (.inr (.inr (.inl rfl))) (fun v hv => ?_) (fun a b ha ab nb => ?_) (fun a ha ad1 => nd1N ⟨a, ha.2, ad1⟩)
        · rintro (rfl | rfl | rfl | rfl | hs)
          · exact (sub _ hv.1).1.2.1 rfl
          · exact (sub _ hv.1).1.2.2.1 rfl
          · exact (sub _ hv.1).1.2.2.2 rfl
          · exact (sub _ hv.1).2 rfl
          · exact hs.1 hv.2
        · by_cases rb : R b
          · exact .inr (.inr (.inr (.inr ⟨fun r'b => nb ⟨rb, r'b⟩, rb, a, ha.2, ab⟩)))
          · rcases ex a b ha.1 ab rb with rfl | rfl | rfl
            · exact .inr (.inr (.inl rfl))
            · exact .inr (.inr (.inr (.inl rfl)))
            · exact .inl rfl
      · have na2 : ¬ R' ctx.a₂ := fun h => hh2N ⟨ctx.a₂, h, ctx.a₂h₂⟩
        have nb2 : ¬ R' ctx.b₂ := fun h => hh2N ⟨ctx.b₂, h, ctx.b₂h₂⟩
        rw [if_pos na2, if_pos nb2] at hsup_eq
        rw [if_neg hh2N] at hScut_le
        by_cases hd1N : ∃ u, R' u ∧ G.adj u ctx.d₁
        · -- `d₁ ∈ N(R')` (cost 2) + `a₂, b₂ ∉ R'` (cost 2) = `4`! So `a₁, b₁, x ∈ R'`, `Scut = ∅`, `N(R'') ⊆ {h₁, d₁}`!
          rw [if_pos hd1N] at hScut_le
          have hS0 : sites G Scut = 0 := by omega
          have ha1' : R' ctx.a₁ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
          have hb1' : R' ctx.b₁ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
          have hx' : R' ctx.x := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
          have exR'' : ∀ a b, R'' a → G.adj a b → ¬ R'' b → b = ctx.h₁ ∨ b = ctx.d₁ := fun a b ha ab nb => by
            by_cases rb : R b
            · exfalso
              have hs : Scut b := ⟨fun r'b => nb ⟨rb, r'b⟩, rb, a, ha.2, ab⟩
              have := sites_drop (G := G) (p := Scut) hs; omega
            · rcases ex a b ha.1 ab rb with rfl | rfl | rfl
              · exact .inl rfl
              · exact absurd ⟨a, ha.2, ab⟩ hh2N
              · exact .inr rfl
          obtain ⟨tx, jtx, txd1⟩ := cut_two_reach ctx.conn ⟨hx, hx'⟩ (fun h => nRr h.1) ctx.h₁r
            (fun a b ha ab nb => (exR'' a b ha ab nb).symm)
          have c_x : Can G (onSet R'' ⊞ single ctx.x 2) (single ctx.d₁ 1) :=
            (go jtx txd1 (fun h => (sub _ h.1).1.2.1 rfl)).more fun w => by
              have := Tri.single_two ctx.x w; simp only [addBoard]; omega
          have c_h1 : Can G (single ctx.a₁ 2 ⊞ single ctx.b₁ 2) (single ctx.d₁ 1) :=
            (((Can.move ctx.a₁h₁).add (Can.move ctx.b₁h₁)).less (U := single ctx.h₁ 2) fun w => by
              by_cases e : w = ctx.h₁ <;> simp [addBoard, single, e]).trans (Can.move ctx.hd₁)
          have w1 : Can G (onSet R'' ⊞ single ctx.x 2 ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2) (single r 1) :=
            (LeafFiveProof.can_join_door ctx.d₁r c_x c_h1).more fun w => by simp only [addBoard]; omega
          let W2 : V → Prop := fun v => R v ∧ ¬ R' v
          have exW2 : ∀ a b, W2 a → G.adj a b → ¬ W2 b → b = ctx.h₁ ∨ b = ctx.h₂ ∨ b = ctx.d₁ := fun a b ha ab nb => by
            by_cases rb : R b
            · exfalso
              have r'b : R' b := Classical.byContradiction fun nr'b => nb ⟨rb, nr'b⟩
              have hs : Scut a := ⟨ha.2, ha.1, b, r'b, G.symm ab⟩
              have := sites_drop (G := G) (p := Scut) hs; omega
            · exact ex a b ha.1 ab rb
          rcases reach_two_or_cut (R := W2) (a := ctx.a₂) (b := ctx.b₂) (t := ctx.d₁)
              ⟨ha₂, na2⟩ ⟨hb₂, nb2⟩ (fun h => (sub _ h.1).1.2.1 rfl) with send2 | ⟨X2, hX2W, hX2nd1, hX2cases⟩
          · have w2 : Can G (onSet W2 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2) (single r 1) :=
              send2.trans (Can.move ctx.d₁r)
            refine ctx.wins_of_split (fun w => ?_) w1 w2
            have hle := ctx.le_E_parts (P₁ := R'') (P₂ := W2)
              (fun t ht => (sub t ht.1).1) (fun t ht => (sub t ht.1).1) (fun t ht hw => hw.2 ht.2) w
            simp only [addBoard] at *; omega
          · exfalso
            have hS1 : sites G (Shell G W2 X2) ≤ 1 := by rcases hX2cases with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
            obtain ⟨x₀, hx₀⟩ : ∃ x₀, X2 x₀ := by
              rcases hX2cases with ⟨ha, _, _⟩ | ⟨ha | hb, _⟩
              · exact ⟨_, ha⟩
              · exact ⟨_, ha⟩
              · exact ⟨_, hb⟩
            let Z : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ Shell G W2 X2 v
            have hZr : ¬ Z r := by
              rintro (e | e | e | e | hs)
              · exact ctx.d₁_ne_r e.symm
              · exact ctx.d₂_ne_r e.symm
              · exact ctx.h₁r e.symm
              · exact ctx.h₂r e.symm
              · exact nRr hs.2.1.1
            have hZ5 : sites G Z ≤ 5 := by
              change sites G (fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ Shell G W2 X2 v) ≤ 5
              have s1 := sites_or (G := G) (fun v => v = ctx.d₁) (fun v => v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ Shell G W2 X2 v)
              have s2 := sites_or (G := G) (fun v => v = ctx.d₂) (fun v => v = ctx.h₁ ∨ v = ctx.h₂ ∨ Shell G W2 X2 v)
              have s3 := sites_or (G := G) (fun v => v = ctx.h₁) (fun v => v = ctx.h₂ ∨ Shell G W2 X2 v)
              have s4 := sites_or (G := G) (fun v => v = ctx.h₂) (Shell G W2 X2)
              simp only [sites_eq] at s1 s2 s3 s4; omega
            refine kill_nod1 X2 Z x₀ hx₀ (fun v hv => (hX2W v hv).1) hZr hZ5 (.inl rfl) (.inr (.inl rfl))
              (.inr (.inr (.inl rfl))) (fun v hv => ?_) (fun a b ha ab nb => ?_) (fun a ha ad1 => hX2nd1 a ctx.d₁ ha ad1 rfl)
            · rintro (rfl | rfl | rfl | rfl | hs)
              · exact (sub _ (hX2W _ hv).1).1.2.1 rfl
              · exact (sub _ (hX2W _ hv).1).1.2.2.1 rfl
              · exact (sub _ (hX2W _ hv).1).1.2.2.2 rfl
              · exact (sub _ (hX2W _ hv).1).2 rfl
              · exact hs.1 hv
            · by_cases wb : W2 b
              · exact .inr (.inr (.inr (.inr ⟨nb, wb, a, ha, ab⟩)))
              · rcases exW2 a b (hX2W a ha) ab wb with rfl | rfl | rfl
                · exact .inr (.inr (.inl rfl))
                · exact .inr (.inr (.inr (.inl rfl)))
                · exact .inl rfl
        · exfalso
          rw [if_neg hd1N] at hScut_le
          have hS2 : sites G Scut ≤ 2 := by omega
          have hhas : R'' ctx.a₁ ∨ R'' ctx.b₁ ∨ R'' ctx.x := by
            by_cases h1 : R' ctx.a₁
            · exact .inl ⟨ha₁, h1⟩
            · by_cases h2 : R' ctx.b₁
              · exact .inr (.inl ⟨hb₁, h2⟩)
              · by_cases h3 : R' ctx.x
                · exact .inr (.inr ⟨hx, h3⟩)
                · rw [if_pos h1, if_pos h2, if_pos h3] at hsup_eq; omega
          let Z : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ Scut v
          have hZr : ¬ Z r := by
            rintro (e | e | e | hs)
            · exact ctx.d₁_ne_r e.symm
            · exact ctx.d₂_ne_r e.symm
            · exact ctx.h₁r e.symm
            · exact nRr hs.2.1
          have hZ5 : sites G Z ≤ 5 := by
            change sites G (fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ Scut v) ≤ 5
            have s1 := sites_or (G := G) (fun v => v = ctx.d₁) (fun v => v = ctx.d₂ ∨ v = ctx.h₁ ∨ Scut v)
            have s2 := sites_or (G := G) (fun v => v = ctx.d₂) (fun v => v = ctx.h₁ ∨ Scut v)
            have s3 := sites_or (G := G) (fun v => v = ctx.h₁) Scut
            simp only [sites_eq] at s1 s2 s3; omega
          obtain ⟨x₀, hx₀⟩ : ∃ x₀, R'' x₀ := hhas.elim (fun h => ⟨_, h⟩) (fun h => h.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩))
          refine kill_nod1 R'' Z x₀ hx₀ (fun _ h => h.1) hZr hZ5 (.inl rfl) (.inr (.inl rfl))
            (.inr (.inr (.inl rfl))) (fun v hv => ?_) (fun a b ha ab nb => ?_) (fun a ha ad1 => hd1N ⟨a, ha.2, ad1⟩)
          · rintro (rfl | rfl | rfl | hs)
            · exact (sub _ hv.1).1.2.1 rfl
            · exact (sub _ hv.1).1.2.2.1 rfl
            · exact (sub _ hv.1).1.2.2.2 rfl
            · exact hs.1 hv.2
          · by_cases rb : R b
            · exact .inr (.inr (.inr ⟨fun r'b => nb ⟨rb, r'b⟩, rb, a, ha.2, ab⟩))
            · rcases ex a b ha.1 ab rb with rfl | rfl | rfl
              · exact .inr (.inr (.inl rfl))
              · exact absurd ⟨a, ha.2, ab⟩ hh2N
              · exact .inl rfl

/-- **Helper D (`case_h₁_h₂_q`):** `R ⊆ Od \ {h₂}` has all 5 pairs and `N(R) ⊆ {h₁, h₂, q}` (`q ∈ Od \ {h₂}`, `¬ R q`). -/
theorem case_h₁_h₂_q {R : V → Prop} {q : V} (sub : ∀ v, R v → ctx.Od v ∧ v ≠ ctx.h₂)
    (q_od : ctx.Od q) (q_nh₂ : q ≠ ctx.h₂) (nRq : ¬ R q)
    (ex : ∀ a b, R a → G.adj a b → ¬ R b → b = ctx.h₁ ∨ b = ctx.h₂ ∨ b = q)
    (ha₁ : R ctx.a₁) (hb₁ : R ctx.b₁) (hx : R ctx.x) (ha₂ : R ctx.a₂) (hb₂ : R ctx.b₂) :
    Delivers G E r 2 := by
  classical
  let O_out : V → Prop := fun v => ctx.Od v ∧ ¬ R v ∧ v ≠ ctx.h₂ ∧ v ≠ q
  have nRr : ¬ R r := fun hr => (sub r hr).1.1 rfl
  have hR_no_r : ∀ v, R v → ¬ G.adj v r := fun v hv vr => by
    rcases ex v r hv vr nRr with e | e | e
    · exact ctx.h₁r e.symm
    · exact ctx.h₂r e.symm
    · exact q_od.1 e.symm
  -- Step 1: Run `menger_cap` outside `R ∪ {d₁, d₂}` from `sup_out = {h₁ (1), h₂ (1), q (1)}` to `r` (`k = 2`)!
  let sup_o : V → Nat := fun v => (if v = ctx.h₁ then 1 else 0) + (if v = ctx.h₂ then 1 else 0) + (if v = q then 1 else 0)
  let Sink_o : V → Prop := fun v => v = r
  have hsup_o0 : ∀ v, Sink_o v → sup_o v = 0 := fun v hv => by
    dsimp only [Sink_o] at hv; rw [hv]; simp [sup_o, ctx.h₁r.symm, ctx.h₂r.symm, q_od.1.symm]
  -- Helper: given a `menger_cap` flow `m` of value `2` from `{h₁ (1), h₂ (1), q (1)}` to `r` inside `O_out`,
  -- we directly send `a₁, b₁, x, a₂, b₂` to `{h₁, h₂, q}` and compose with `m`!
  -- ANY board `A` with `2 * outOf m h₁` on `h₁` (or `1` on `h₂`/`q` + their own `1`) works DIRECTLY!
  rcases menger_cap (G := G) sup_o (fun _ => 2) O_out Sink_o 2 hsup_o0 with ⟨m, madj, mstop, mhit, _, mbal⟩ | ⟨K, nK, small⟩
  · -- Flow `m` of value 2 from `{h₁ (1), h₂ (1), q (1)}` to `r` inside `O_out`!
    -- Notice: `outOf m h₁ ≤ 1`, `outOf m h₂ ≤ 1`, `outOf m q ≤ 1` (since `h₁, h₂, q ∉ O_out` so `into = 0`!),
    -- and `into m r = 2`!
    have hr2 : into G m r = 2 := by
      have eq := total_ite_eq G.nodup (G.complete r) (into G m r)
      have h1 : total G.verts (fun v => if Sink_o v then into G m v else 0) = into G m r := by
        rw [← eq]; exact total_congr fun v _ => by by_cases e : v = r <;> simp [Sink_o, e]
      have h2 : total G.verts (fun v => if Sink_o v then into G m v else 0) = 2 :=
        (total_congr fun v _ => by by_cases e : Sink_o v <;> simp [e]).trans mhit
      omega
    have oh1 : outOf G m ctx.h₁ ≤ 1 := by
      have ⟨b1, _, b3⟩ := mbal ctx.h₁ ctx.h₁r
      have no1 : ¬ O_out ctx.h₁ := fun h => h.1.2.2.2 rfl
      have := b3 no1; simp [sup_o, ctx.h₁₂, q_od.2.2.2.symm] at b1; omega
    have oh2 : outOf G m ctx.h₂ ≤ 1 := by
      have ⟨b1, _, b3⟩ := mbal ctx.h₂ ctx.h₂r
      have no2 : ¬ O_out ctx.h₂ := fun h => h.2.2.1 rfl
      have := b3 no2; simp [sup_o, ctx.h₁₂.symm, q_nh₂.symm] at b1; omega
    have oq : outOf G m q ≤ 1 := by
      have ⟨b1, _, b3⟩ := mbal q q_od.1
      have noq : ¬ O_out q := fun h => h.2.2.2 rfl
      have := b3 noq; simp [sup_o, q_od.2.2.2, q_nh₂] at b1; omega
    -- Convert `m` directly to `Can G (onSet O_out ⊞ single h₁ (2 * outOf m h₁) ⊞ single h₂ (2 * outOf m h₂) ⊞ single q (2 * outOf m q)) (single r 2)`!
    have hcan_m : Can G (onSet O_out ⊞ single ctx.h₁ (2 * outOf G m ctx.h₁) ⊞
        single ctx.h₂ (2 * outOf G m ctx.h₂) ⊞ single q (2 * outOf G m q)) (single r 2) := by
      refine reach_of_flow (m := m) ⟨madj, fun v => ?_⟩
      by_cases vr : v = r
      · subst v
        have z0 : outOf G m r = 0 := total_zero_of_all_zero fun w _ => mstop r rfl w
        simp only [single, if_true, z0, hr2]; omega
      · have ⟨b1, b2, b3⟩ := mbal v vr
        simp only [addBoard, onSet, single, if_neg vr]
        by_cases e1 : v = ctx.h₁
        · subst v; simp [ctx.h₁₂, q_od.2.2.2.symm]; omega
        · by_cases e2 : v = ctx.h₂
          · subst v; simp [ctx.h₁₂.symm, q_nh₂.symm]; omega
          · by_cases e3 : v = q
            · subst v; simp [q_od.2.2.2, q_nh₂]; omega
            · simp only [if_neg e1, if_neg e2, if_neg e3]
              have zs : sup_o v = 0 := by simp [sup_o, e1, e2, e3]
              by_cases ov : O_out v
              · have := b2 ov; simp only [if_pos ov]; omega
              · have := b3 ov; simp only [if_neg ov]; omega
    -- Now check whether `outOf m q = 0` or `outOf m q = 1`!
    by_cases hq0 : outOf G m q = 0
    · -- `q` is NOT used by `m`! So `a₁ + b₁ → h₁(2)` and `a₂ + h₂(1) → h₂(2)` directly feed `hcan_m`.
      have c1 : Can G (single ctx.a₁ 2 ⊞ single ctx.b₁ 2) (single ctx.h₁ 2) :=
        ((Can.move ctx.a₁h₁).add (Can.move ctx.b₁h₁)).less fun u => by by_cases e : u = ctx.h₁ <;> simp [addBoard, single, e]
      have c2 : Can G (single ctx.a₂ 2 ⊞ single ctx.h₂ 1) (single ctx.h₂ 2) :=
        ((Can.move ctx.a₂h₂).add (Can.refl _)).less fun u => by by_cases e : u = ctx.h₂ <;> simp [addBoard, single, e]
      have c_all := ((Can.refl (onSet O_out)).add (c1.add c2)).trans (hcan_m.more fun v => by
        simp only [addBoard, single, hq0]
        by_cases e1 : v = ctx.h₁
        · subst v; simp [ctx.h₁₂, q_od.2.2.2.symm]; omega
        · by_cases e2 : v = ctx.h₂
          · subst v; simp [ctx.h₁₂.symm, q_nh₂.symm]; omega
          · simp [e1, e2])
      refine Can.deliver.1 (c_all.more fun v => ?_)
      have hle := ctx.le_E_parts (P₁ := O_out) (P₂ := fun t => t = ctx.h₂)
        (fun _ h => h.1) (fun _ e => e ▸ ctx.h₂_od) (fun _ h e => h.2.2.1 e) v
      have hon : onSet (fun t => t = ctx.h₂) v = single ctx.h₂ 1 v := by by_cases e : v = ctx.h₂ <;> simp [onSet, single, e]
      simp only [addBoard] at *; omega
    ·
      -- Check: can ONE of `x, b₂` reach `q` inside `R`?
      have oq1 : outOf G m q = 1 := by omega
      -- If `x` reaches `q` inside `R`, `a₁+b₁ → h₁(2)`, `a₂+h₂(1) → h₂(2)`, `x → q(1) + q(1) = q(2)` feeds `hcan_m` DIRECTLY (EVEN IF `oh1 = 1 ∧ oh2 = 1`.)!
      have win_of_R_q : ∀ p, (p = ctx.x ∨ p = ctx.b₂) → (∃ t, Join G R p t ∧ G.adj t q) → Delivers G E r 2 := by
        rintro p hp ⟨t, jt, tq⟩
        have c1 : Can G (single ctx.a₁ 2 ⊞ single ctx.b₁ 2) (single ctx.h₁ 2) :=
          ((Can.move ctx.a₁h₁).add (Can.move ctx.b₁h₁)).less fun u => by by_cases e : u = ctx.h₁ <;> simp [addBoard, single, e]
        have c2 : Can G (single ctx.a₂ 2 ⊞ single ctx.h₂ 1) (single ctx.h₂ 2) :=
          ((Can.move ctx.a₂h₂).add (Can.refl _)).less fun u => by by_cases e : u = ctx.h₂ <;> simp [addBoard, single, e]
        have cq : Can G (onSet R ⊞ single p 2 ⊞ single q 1) (single q 2) :=
          (((go jt tq nRq).more fun w => by have := Tri.single_two p w; simp only [addBoard]; omega).add
            (Can.refl (single q 1))).less fun u => by by_cases e : u = q <;> simp [addBoard, single, e]
        have c_all := ((Can.refl (onSet O_out)).add ((c1.add c2).add cq)).trans (hcan_m.more fun v => by
          simp only [addBoard, single, oq1]
          by_cases e1 : v = ctx.h₁
          · subst v; simp [ctx.h₁₂, q_od.2.2.2.symm]; omega
          · by_cases e2 : v = ctx.h₂
            · subst v; simp [ctx.h₁₂.symm, q_nh₂.symm]; omega
            · by_cases e3 : v = q
              · subst v; simp [q_od.2.2.2, q_nh₂]
              · simp [e1, e2, e3])
        refine Can.deliver.1 (c_all.more fun v => ?_)
        have hle := ctx.le_E_parts (P₁ := O_out) (P₂ := fun t => R t ∨ t = ctx.h₂ ∨ t = q)
          (fun _ h => h.1)
          (fun t ht => ht.elim (fun h => (sub t h).1) (fun h => h.elim (fun e => e ▸ ctx.h₂_od) (fun e => e ▸ q_od)))
          (fun t ht h2 => h2.elim ht.2.1 (fun h => h.elim ht.2.2.1 ht.2.2.2)) v
        have hon : onSet R v + single ctx.h₂ 1 v + single q 1 v ≤ onSet (fun t => R t ∨ t = ctx.h₂ ∨ t = q) v := by
          by_cases rv : R v
          · have nh2 : v ≠ ctx.h₂ := (sub v rv).2
            have nq : v ≠ q := fun e => nRq (e ▸ rv)
            simp [onSet, single, rv, nh2, nq]
          · by_cases e2 : v = ctx.h₂
            · subst v; simp [onSet, single, rv, q_nh₂.symm]
            · by_cases e3 : v = q
              · subst v; simp [onSet, single, nRq, q_nh₂]
              · simp [onSet, single, rv, e2, e3]
        have hp_le : single p 2 v ≤ single ctx.x 2 v + single ctx.b₂ 2 v := by rcases hp with rfl | rfl <;> omega
        simp only [addBoard] at *; omega
      by_cases x_q : ∃ t, Join G R ctx.x t ∧ G.adj t q
      · exact win_of_R_q ctx.x (.inl rfl) x_q
      by_cases b2_q : ∃ t, Join G R ctx.b₂ t ∧ G.adj t q
      · exact win_of_R_q ctx.b₂ (.inr rfl) b2_q
      -- Neither `x` nor `b₂` reaches `q` inside `R`!
      -- So `comp_R(x)` has `N ⊆ {h₁, h₂}` AND `comp_R(b₂)` has `N ⊆ {h₁, h₂}`!
      -- Therefore `W := comp_R(x) ∪ comp_R(b₂)` has `N(W) ⊆ {h₁, h₂}` and holds `x, b₂` → `closed_h₁_h₂`.
      let W : V → Prop := fun t => Join G R ctx.x t ∨ Join G R ctx.b₂ t
      refine ctx.closed_h₁_h₂ (R := W) (fun v hv => sub v (hv.elim (fun j => j.last) (fun j => j.last)))
        (fun a b ha ab nb => ?_) (.inr (.inr (.inl (.refl hx)))) (.inr (.inr (.refl hb₂)))
      have nRb : ¬ R b := fun rb => nb (ha.imp (fun j => j.tail ab rb) (fun j => j.tail ab rb))
      rcases ex a b (ha.elim (fun j => j.last) (fun j => j.last)) ab nRb with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
      · exact absurd (ha.elim (fun j => Or.inl ⟨a, j, ab⟩) (fun j => Or.inr ⟨a, j, ab⟩)) (not_or.2 ⟨x_q, b2_q⟩)
  · -- Cut `K` of value `≤ 1` from `{h₁ (1), h₂ (1), q (1)}` to `r` in `O_out`!
    have nKr : ¬ K r := fun kr => nK r kr rfl
    let B : V → Prop := fun w => ¬ K w ∧ (∃ a, K a ∧ G.adj a w) ∧ O_out w
    let CostK : V → Nat := fun w => if ¬ K w ∧ ∃ u, K u ∧ G.adj u w then
      (if Sink_o w then 2 else if O_out w then 1 else 0) else 0
    have hsmall : total G.verts (fun v => if ¬ K v then sup_o v else 0) + total G.verts CostK ≤ 1 :=
      add_lt_of_eq
        (total_congr fun v _ => by by_cases c : ¬ K v <;> simp [c])
        (total_congr fun w _ => by
          dsimp only [CostK]
          by_cases c1 : ¬ K w ∧ ∃ u, K u ∧ G.adj u w
          · rw [if_pos c1, if_pos c1]
            by_cases c2 : Sink_o w
            · rw [if_pos c2, if_pos c2]
            · rw [if_neg c2, if_neg c2]
              by_cases c3 : O_out w <;> simp [c3]
          · rw [if_neg c1, if_neg c1]) small
    have hK_no_r : ∀ u, K u → ¬ G.adj u r := fun u hu ur => by
      have h1 := le_total_of_mem (f := CostK) (G.complete r)
      have h2 : CostK r = 2 := by dsimp only [CostK]; rw [if_pos ⟨nKr, u, hu, ur⟩, if_pos (rfl : Sink_o r)]
      omega
    have hB_le : sites G B ≤ total G.verts CostK := total_le_total fun w _ => by
      by_cases bw : B w
      · rw [if_pos bw]; dsimp only [CostK]
        rw [if_pos ⟨bw.1, bw.2.1⟩, if_neg bw.2.2.1.1, if_pos bw.2.2]; omega
      · rw [if_neg bw]; omega
    have hsup_o_eq : total G.verts (fun v => if ¬ K v then sup_o v else 0) =
        (if ¬ K ctx.h₁ then 1 else 0) + (if ¬ K ctx.h₂ then 1 else 0) + (if ¬ K q then 1 else 0) := by
      have eq1 : total G.verts (fun v => if ¬ K v then sup_o v else 0) =
          total G.verts (fun v =>
            (if v = ctx.h₁ then (if ¬ K ctx.h₁ then 1 else 0) else 0) +
            (if v = ctx.h₂ then (if ¬ K ctx.h₂ then 1 else 0) else 0) +
            (if v = q then (if ¬ K q then 1 else 0) else 0)) := by
        refine total_congr fun v _ => ?_
        unfold sup_o
        by_cases kv : K v
        · rw [if_neg (fun h => h kv)]
          have h : ∀ y, (if v = y then if ¬ K y then 1 else 0 else 0) = 0 := fun y => by
            by_cases e : v = y
            · subst e; simp [kv]
            · simp [e]
          rw [h, h, h]
        · rw [if_pos kv]
          have h : ∀ y, (if v = y then if ¬ K y then 1 else 0 else 0) = if v = y then 1 else 0 := fun y => by
            by_cases e : v = y
            · subst e; simp [kv]
            · simp [e]
          rw [h, h, h]
      rw [eq1, total_add, total_add, total_ite_eq G.nodup (G.complete ctx.h₁),
        total_ite_eq G.nodup (G.complete ctx.h₂), total_ite_eq G.nodup (G.complete q)]
    -- Split on whether `q` reaches `r` via `O_out ∪ {q}`!
    by_cases hq_reach : G.adj q r ∨ ∃ v, O_out v ∧ G.adj q v ∧ ReachR G r O_out v
    · -- Since `hq_reach` holds, BOTH `K h₁` and `K h₂` MUST hold!
      -- (If `¬ K h₁` or `¬ K h₂`, then `K q` and `|B| = 0`, contradicting `hq_reach`!)
      have hKq_dead : K q → sites G B = 0 → False := fun kq hb0 => by
        rcases hq_reach with qr | ⟨v, ov, qv, ⟨w, jw, wr⟩⟩
        · exact hK_no_r q kq qr
        · have stepK : ∀ a b, K a → G.adj a b → O_out b → K b := fun a b ka ab ob =>
            Classical.byContradiction fun nkb => by
              have := sites_drop (G := G) (p := B) (a := b) ⟨nkb, ⟨a, ka, ab⟩, ob⟩; omega
          exact hK_no_r w (jw.stay (stepK q v kq qv ov) stepK) wr
      have Kh1 : K ctx.h₁ := Classical.byContradiction fun nh1 => by
        rw [if_pos nh1] at hsup_o_eq
        have kq : K q := Classical.byContradiction fun nq => by rw [if_pos nq] at hsup_o_eq; omega
        exact hKq_dead kq (by omega)
      have Kh2 : K ctx.h₂ := Classical.byContradiction fun nh2 => by
        rw [if_pos nh2] at hsup_o_eq
        have kq : K q := Classical.byContradiction fun nq => by rw [if_pos nq] at hsup_o_eq; omega
        exact hKq_dead kq (by omega)
      let Blocked : V → Prop := fun v => if K q then B v else v = q
      have hBl_1 : sites G Blocked ≤ 1 := by
        by_cases kq : K q
        · have : Blocked = B := funext fun v => by simp [Blocked, kq]
          rw [this]; omega
        · have : Blocked = (fun v => v = q) := funext fun v => by simp [Blocked, kq]
          rw [this, sites_eq]; omega
      have hBl_r : ¬ Blocked r := by
        by_cases kq : K q
        · simp [Blocked, kq]; exact fun h => h.2.2.1.1 rfl
        · simp [Blocked, kq]; exact q_od.1.symm
      have hBl_sub : ∀ v, Blocked v → ¬ R v ∧ v ≠ r ∧ v ≠ ctx.d₁ ∧ v ≠ ctx.d₂ ∧ v ≠ ctx.h₁ ∧ v ≠ ctx.h₂ := by
        intro v hv
        by_cases kq : K q
        · simp only [Blocked, if_pos kq] at hv
          exact ⟨hv.2.2.2.1, hv.2.2.1.1, hv.2.2.1.2.1, hv.2.2.1.2.2.1, hv.2.2.1.2.2.2, hv.2.2.2.2.1⟩
        · simp only [Blocked, if_neg kq] at hv; subst v
          exact ⟨nRq, q_od.1, q_od.2.1, q_od.2.2.1, q_od.2.2.2, q_nh₂⟩
      have kill_Bl : ∀ (X Z : V → Prop) (x₀ : V), X x₀ → (∀ v, X v → R v) →
          ¬ Z r → sites G Z ≤ 5 → Z ctx.d₁ → Z ctx.d₂ → (∀ v, Blocked v → Z v) →
          (∀ v, X v → ¬ Z v) → (∀ a b, X a → G.adj a b → ¬ X b → Z b) →
          (¬ K q → ∀ a, X a → ¬ G.adj a q) → False := by
        intro X Z x₀ hx₀ hXR hZr hZ5 zd₁ zd₂ zBl hXnZ hXex hXnq
        obtain ⟨z, hz, ⟨u, hu, uz⟩, hzr | ⟨v, ov, zv, ⟨w, jw, wr⟩⟩⟩ :=
          escape_of_three_pairs ctx.up hZr hZ5 (fun v hv => ⟨(sub v (hXR v hv)).1.1, hXnZ v hv⟩) hx₀ hXex
        · by_cases rz : R z
          · exact hR_no_r z rz hzr
          · rcases ex u z (hXR u hu) uz rz with ez | ez | ez
            · exact ctx.h₁_nr (ez ▸ hzr)
            · exact ctx.h₂_nr (ez ▸ hzr)
            · by_cases kq : K q
              · exact hK_no_r q kq (ez ▸ hzr)
              · exact hXnq kq u hu (ez ▸ uz)
        · have hz_RK : R z ∨ K z := by
            by_cases rz : R z
            · exact .inl rz
            · rcases ex u z (hXR u hu) uz rz with ez | ez | ez
              · exact .inr (ez ▸ Kh1)
              · exact .inr (ez ▸ Kh2)
              · by_cases kq : K q
                · exact .inr (ez ▸ kq)
                · exact absurd (ez ▸ uz) (hXnq kq u hu)
          have step_RK : ∀ a b, (R a ∨ K a) → G.adj a b → (b ≠ r ∧ ¬ Z b) → R b ∨ K b := fun a b ha ab ob => by
            by_cases rb : R b
            · exact .inl rb
            · by_cases kb : K b
              · exact .inr kb
              · exfalso
                rcases ha with ra | ka
                · rcases ex a b ra ab rb with eb | eb | eb
                  · exact kb (eb ▸ Kh1)
                  · exact kb (eb ▸ Kh2)
                  · by_cases kq : K q
                    · exact kb (eb ▸ kq)
                    · exact ob.2 (zBl b (by simp [Blocked, kq, eb]))
                · have bh1 : b ≠ ctx.h₁ := fun e => kb (e ▸ Kh1)
                  have bh2 : b ≠ ctx.h₂ := fun e => kb (e ▸ Kh2)
                  have bq : b ≠ q := fun e => by
                    subst b
                    by_cases kq : K q
                    · exact kb kq
                    · exact ob.2 (zBl q (by simp [Blocked, kq]))
                  have ob_out : O_out b := ⟨⟨ob.1, fun e => ob.2 (e ▸ zd₁), fun e => ob.2 (e ▸ zd₂), bh1⟩, rb, bh2, bq⟩
                  by_cases kq : K q
                  · exact ob.2 (zBl b (by simp only [Blocked, if_pos kq]; exact ⟨kb, ⟨a, ka, ab⟩, ob_out⟩))
                  · rw [if_pos kq] at hsup_o_eq
                    have hb0 : sites G B = 0 := by omega
                    have := sites_drop (G := G) (p := B) (a := b) ⟨kb, ⟨a, ka, ab⟩, ob_out⟩; omega
          have hw_RK : R w ∨ K w := jw.stay (X := fun t => R t ∨ K t) (step_RK z v hz_RK zv ov) step_RK
          rcases hw_RK with rw' | kw
          · exact hR_no_r w rw' wr
          · exact hK_no_r w kw wr
      have win_q_one : Can G (onSet O_out ⊞ single q 2) (single r 1) := by
        rcases hq_reach with qr | ⟨v, ov, qv, hrv⟩
        · exact (Can.move qr).more fun w => by simp only [addBoard]; omega
        · exact (((Can.move qv).left (onSet O_out)).more fun w => by simp only [addBoard]; omega).trans
            ((hrv.can (fun h => h.1.1 rfl)).more fun w => by simp only [addBoard]; omega)
      let supR : V → Nat := fun v => if R v then ctx.sup v else 0
      let Sink1 : V → Prop := fun v => v = ctx.h₂ ∨ v = q
      have hsupR0 : ∀ v, Sink1 v → supR v = 0 := fun v hv => by
        have : ¬ R v := hv.elim (fun e => e ▸ fun h => (sub _ h).2 rfl) (fun e => e ▸ nRq)
        simp [supR, this]
      rcases menger_cap (G := G) supR (fun w => if w = ctx.h₂ then 3 else 1) R Sink1 4 hsupR0 with
          ⟨m1, m1adj, m1stop, m1hit, m1cap, m1bal⟩ | ⟨R1, nR1, sm1⟩
      · have hcan1 := can_of_menger_cap (B := onSet R ⊞ (fun v => 2 * supR v)) m1adj m1stop m1bal fun v hv => by
          by_cases rv : R v
          · simp only [if_pos rv, addBoard, onSet]; omega
          · simp only [if_neg rv, supR, addBoard, onSet]; omega
        have hit1 : into G m1 ctx.h₂ + into G m1 q = 4 := by
          have eq := total_add G.verts (fun v => if v = ctx.h₂ then into G m1 ctx.h₂ else 0)
            (fun v => if v = q then into G m1 q else 0)
          rw [total_ite_eq G.nodup (G.complete ctx.h₂), total_ite_eq G.nodup (G.complete q)] at eq
          have eq2 : total G.verts (fun v => if Sink1 v then into G m1 v else 0) = into G m1 ctx.h₂ + into G m1 q := by
            rw [← eq]; refine total_congr fun v _ => ?_
            by_cases e1 : v = ctx.h₂
            · subst v; simp [Sink1, q_nh₂.symm]
            · by_cases e2 : v = q
              · subst v; simp [Sink1, q_nh₂]
              · simp [Sink1, e1, e2]
          rw [← eq2]; exact (total_congr fun v _ => by by_cases e : Sink1 v <;> simp [e]).trans m1hit
        have ch2 : into G m1 ctx.h₂ ≤ 3 := by have := m1cap ctx.h₂ (.inl rfl); simp at this; exact this
        have cq1 : into G m1 q ≤ 1 := by have := m1cap q (.inr rfl); simp [q_nh₂] at this; exact this
        have h3 : into G m1 ctx.h₂ = 3 := by omega
        have h1 : into G m1 q = 1 := by omega
        have c_end : Can G (onSet O_out ⊞ single ctx.h₂ 1 ⊞ single q 1 ⊞
            (fun v => if Sink1 v then (onSet R ⊞ (fun u => 2 * supR u)) v + into G m1 v else 0)) (single r 2) := by
          have wh2 : Can G (single ctx.h₂ 4) (single r 1) := Can.deliver.2 (hub_four_delivers ctx.hd₂ ctx.d₂r)
          refine ((wh2.add win_q_one).more fun v => ?_).less fun v => by by_cases vr : v = r <;> simp [addBoard, single, vr]
          by_cases e1 : v = ctx.h₂
          · subst v; simp [addBoard, single, Sink1, q_nh₂.symm, h3]; omega
          · by_cases e2 : v = q
            · subst v; simp [addBoard, single, Sink1, q_nh₂, h1]; omega
            · simp [addBoard, single, Sink1, e1, e2]
        refine Can.deliver.1 (((hcan1.left (onSet O_out ⊞ single ctx.h₂ 1 ⊞ single q 1)).trans (c_end.more fun v => by
          by_cases sv : Sink1 v <;> simp only [addBoard, sv, if_pos, if_neg] <;> omega)).more fun v => ?_)
        have hle := ctx.le_E_parts (P₁ := O_out) (P₂ := fun t => R t ∨ t = ctx.h₂ ∨ t = q)
          (fun _ h => h.1)
          (fun t ht => ht.elim (fun h => (sub t h).1) (fun h => h.elim (fun e => e ▸ ctx.h₂_od) (fun e => e ▸ q_od)))
          (fun t ht h2 => h2.elim ht.2.1 (fun h => h.elim ht.2.2.1 ht.2.2.2)) v
        have hon : onSet R v + single ctx.h₂ 1 v + single q 1 v ≤ onSet (fun t => R t ∨ t = ctx.h₂ ∨ t = q) v := by
          by_cases rv : R v
          · have nh2 : v ≠ ctx.h₂ := (sub v rv).2
            have nq : v ≠ q := fun e => nRq (e ▸ rv)
            simp [onSet, single, rv, nh2, nq]
          · by_cases e2 : v = ctx.h₂
            · subst v; simp [onSet, single, rv, q_nh₂.symm]
            · by_cases e3 : v = q
              · subst v; simp [onSet, single, nRq, q_nh₂]
              · simp [onSet, single, rv, e2, e3]
        have h2s : 2 * supR v ≤ 2 * ctx.sup v := by simp only [supR]; split <;> omega
        rw [ctx.two_sup] at h2s; simp only [addBoard] at *; omega
      · have nR1h2 : ¬ R1 ctx.h₂ := fun h => nR1 ctx.h₂ h (.inl rfl)
        have nR1q : ¬ R1 q := fun h => nR1 q h (.inr rfl)
        let R1' : V → Prop := fun v => R v ∧ R1 v
        have hsupR_eq : total G.verts (fun v => if ¬ R1 v then supR v else 0) =
            (if ¬ R1 ctx.a₁ then 1 else 0) + (if ¬ R1 ctx.b₁ then 1 else 0) +
            (if ¬ R1 ctx.x then 1 else 0) + (if ¬ R1 ctx.a₂ then 1 else 0) + (if ¬ R1 ctx.b₂ then 1 else 0) := by
          have h1 : total G.verts (fun v => if ¬ R1 v then supR v else 0) =
              total G.verts (fun v => if ¬ R1 v then ctx.sup v else 0) :=
            total_congr fun v _ => by
              by_cases rv : R v
              · simp [supR, rv]
              · have zs : ctx.sup v = 0 := Classical.byContradiction fun h => by
                  have : v = ctx.a₁ ∨ v = ctx.b₁ ∨ v = ctx.x ∨ v = ctx.a₂ ∨ v = ctx.b₂ := by
                    unfold sup at h; by_cases e1 : v = ctx.a₁; exact .inl e1
                    by_cases e2 : v = ctx.b₁; exact .inr (.inl e2)
                    by_cases e3 : v = ctx.x; exact .inr (.inr (.inl e3))
                    by_cases e4 : v = ctx.a₂; exact .inr (.inr (.inr (.inl e4)))
                    by_cases e5 : v = ctx.b₂; exact .inr (.inr (.inr (.inr e5)))
                    simp [e1, e2, e3, e4, e5] at h
                  rcases this with rfl | rfl | rfl | rfl | rfl <;> exact rv (by assumption)
                simp [supR, rv, zs]
          rw [h1, ctx.sup_out_eq R1]
        let Cost1 : V → Nat := fun w => if ¬ R1 w ∧ ∃ u, R1 u ∧ G.adj u w then
          (if Sink1 w then (if w = ctx.h₂ then 3 else 1) else if R w then 1 else 0) else 0
        have hsm1 : total G.verts (fun v => if ¬ R1 v then supR v else 0) + total G.verts Cost1 ≤ 3 :=
          add_lt_of_eq
            (total_congr fun v _ => by by_cases c : ¬ R1 v <;> simp [c])
            (total_congr fun w _ => by
              dsimp only [Cost1]
              by_cases c1 : ¬ R1 w ∧ ∃ u, R1 u ∧ G.adj u w
              · rw [if_pos c1, if_pos c1]
                by_cases c2 : Sink1 w
                · rw [if_pos c2, if_pos c2]
                · rw [if_neg c2, if_neg c2]
              · rw [if_neg c1, if_neg c1]) sm1
        let S1 : V → Prop := fun w => ¬ R1 w ∧ R w ∧ ∃ u, R1 u ∧ G.adj u w
        have hS1_le : sites G S1 + (if ∃ u, R1 u ∧ G.adj u ctx.h₂ then 3 else 0) +
            (if ∃ u, R1 u ∧ G.adj u q then 1 else 0) ≤ total G.verts Cost1 := by
          have := total_le_total (xs := G.verts)
            (f := fun w => (if S1 w then 1 else 0) +
              (if w = ctx.h₂ then (if ∃ u, R1 u ∧ G.adj u ctx.h₂ then 3 else 0) else 0) +
              (if w = q then (if ∃ u, R1 u ∧ G.adj u q then 1 else 0) else 0))
            (g := Cost1) fun w _ => by
              by_cases e1 : w = ctx.h₂
              · subst w
                have ns : ¬ S1 ctx.h₂ := fun h => (sub _ h.2.1).2 rfl
                rw [if_neg ns, if_pos rfl, if_neg q_nh₂.symm]
                by_cases hex : ∃ u, R1 u ∧ G.adj u ctx.h₂
                · rw [if_pos hex]; dsimp only [Cost1]
                  rw [if_pos ⟨nR1h2, hex⟩, if_pos (Or.inl rfl : Sink1 ctx.h₂), if_pos rfl]; omega
                · rw [if_neg hex]; omega
              · by_cases e2 : w = q
                · subst w
                  have ns : ¬ S1 q := fun h => nRq h.2.1
                  rw [if_neg ns, if_neg e1, if_pos rfl]
                  by_cases hex : ∃ u, R1 u ∧ G.adj u q
                  · rw [if_pos hex]; dsimp only [Cost1]
                    rw [if_pos ⟨nR1q, hex⟩, if_pos (Or.inr rfl : Sink1 q), if_neg q_nh₂]; omega
                  · rw [if_neg hex]; omega
                · simp only [if_neg e1, if_neg e2, Nat.add_zero]
                  by_cases hs : S1 w
                  · rw [if_pos hs]; dsimp only [Cost1]
                    have nSw : ¬ Sink1 w := by rintro (rfl | rfl); exact e1 rfl; exact e2 rfl
                    rw [if_pos ⟨hs.1, hs.2.2⟩, if_neg nSw, if_pos hs.2.1]; omega
                  · rw [if_neg hs]; omega
          rw [total_add, total_add, ← sites_eq_total, total_ite_eq G.nodup (G.complete ctx.h₂), total_ite_eq G.nodup (G.complete q)] at this
          exact this
        by_cases hh2_1 : ∃ u, R1 u ∧ G.adj u ctx.h₂
        · rw [if_pos hh2_1] at hS1_le
          have nq1 : ¬ ∃ u, R1 u ∧ G.adj u q := fun h => by rw [if_pos h] at hS1_le; omega
          have hS1_0 : sites G S1 = 0 := by omega
          have ha1_1 : R1 ctx.a₁ := Classical.byContradiction fun h => by rw [if_pos h] at hsupR_eq; omega
          have ha2_1 : R1 ctx.a₂ := Classical.byContradiction fun h => by rw [if_pos h] at hsupR_eq; omega
          refine ctx.closed_h₁_h₂ (R := R1') (fun v hv => sub v hv.1) (fun a b ha ab nb => ?_)
            (.inl ⟨ha₁, ha1_1⟩) (.inl ⟨ha₂, ha2_1⟩)
          by_cases rb : R b
          · exfalso; have := sites_drop (G := G) (p := S1) (a := b) ⟨fun r1b => nb ⟨rb, r1b⟩, rb, a, ha.2, ab⟩; omega
          · rcases ex a b ha.1 ab rb with rfl | rfl | rfl
            · exact .inl rfl
            · exact .inr rfl
            · exact absurd ⟨a, ha.2, ab⟩ nq1
        · have na2_1 : ¬ R1 ctx.a₂ := fun h => hh2_1 ⟨ctx.a₂, h, ctx.a₂h₂⟩
          have nb2_1 : ¬ R1 ctx.b₂ := fun h => hh2_1 ⟨ctx.b₂, h, ctx.b₂h₂⟩
          rw [if_pos na2_1, if_pos nb2_1] at hsupR_eq
          rw [if_neg hh2_1] at hS1_le
          have hhas1 : R1' ctx.a₁ ∨ R1' ctx.b₁ := by
            by_cases h1 : R1 ctx.a₁
            · exact .inl ⟨ha₁, h1⟩
            · by_cases h2 : R1 ctx.b₁
              · exact .inr ⟨hb₁, h2⟩
              · rw [if_pos h1, if_pos h2] at hsupR_eq; omega
          by_cases hq1 : ∃ u, R1 u ∧ G.adj u q
          · rw [if_pos hq1] at hS1_le
            have hS1_0 : sites G S1 = 0 := by omega
            have ha1_1 : R1 ctx.a₁ := Classical.byContradiction fun h => by rw [if_pos h] at hsupR_eq; omega
            have hb1_1 : R1 ctx.b₁ := Classical.byContradiction fun h => by rw [if_pos h] at hsupR_eq; omega
            have hx_1 : R1 ctx.x := Classical.byContradiction fun h => by rw [if_pos h] at hsupR_eq; omega
            have exR1' : ∀ a b, R1' a → G.adj a b → ¬ R1' b → b = ctx.h₁ ∨ b = q := fun a b ha ab nb => by
              by_cases rb : R b
              · exfalso; have := sites_drop (G := G) (p := S1) (a := b) ⟨fun r1b => nb ⟨rb, r1b⟩, rb, a, ha.2, ab⟩; omega
              · rcases ex a b ha.1 ab rb with rfl | rfl | rfl
                · exact .inl rfl
                · exact absurd ⟨a, ha.2, ab⟩ hh2_1
                · exact .inr rfl
            have win_of_q4 : Can G (onSet O_out ⊞ single q 4) (single r 2) → Delivers G E r 2 := fun hq4 => by
              let Sink2 : V → Prop := fun v => v = ctx.h₁ ∨ v = q
              have hsupR0' : ∀ v, Sink2 v → supR v = 0 := fun v hv => by
                have : ¬ R v := hv.elim (fun e => e ▸ fun h => (sub _ h).1.2.2.2 rfl) (fun e => e ▸ nRq)
                simp [supR, this]
              rcases menger_cap (G := G) supR (fun w => if w = ctx.h₁ then 4 else 1) R Sink2 5 hsupR0' with
                  ⟨m2, m2adj, m2stop, m2hit, m2cap, m2bal⟩ | ⟨R2, nR2, sm2⟩
              · have hcan2 := can_of_menger_cap (B := onSet R ⊞ (fun v => 2 * supR v)) m2adj m2stop m2bal fun v hv => by
                  by_cases rv : R v
                  · simp only [if_pos rv, addBoard, onSet]; omega
                  · simp only [if_neg rv, supR, addBoard, onSet]; omega
                have hit2 : into G m2 ctx.h₁ + into G m2 q = 5 := by
                  have eq := total_add G.verts (fun v => if v = ctx.h₁ then into G m2 ctx.h₁ else 0)
                    (fun v => if v = q then into G m2 q else 0)
                  rw [total_ite_eq G.nodup (G.complete ctx.h₁), total_ite_eq G.nodup (G.complete q)] at eq
                  have eq2 : total G.verts (fun v => if Sink2 v then into G m2 v else 0) = into G m2 ctx.h₁ + into G m2 q := by
                    rw [← eq]; refine total_congr fun v _ => ?_
                    by_cases e1 : v = ctx.h₁
                    · subst v; simp [Sink2, q_od.2.2.2.symm]
                    · by_cases e2 : v = q
                      · subst v; simp [Sink2, q_od.2.2.2]
                      · simp [Sink2, e1, e2]
                  rw [← eq2]; exact (total_congr fun v _ => by by_cases e : Sink2 v <;> simp [e]).trans m2hit
                have ch1 : into G m2 ctx.h₁ ≤ 4 := by have := m2cap ctx.h₁ (.inl rfl); simp at this; exact this
                have cq2 : into G m2 q ≤ 1 := by have := m2cap q (.inr rfl); simp [q_od.2.2.2] at this; exact this
                have h4 : into G m2 ctx.h₁ = 4 := by omega
                have h1 : into G m2 q = 1 := by omega
                have c_end : Can G (onSet O_out ⊞ single q 1 ⊞
                    (fun v => if Sink2 v then (onSet R ⊞ (fun u => 2 * supR u)) v + into G m2 v else 0)) (single r 2) := by
                  have wh1 : Can G (single ctx.h₁ 4) (single r 1) := Can.deliver.2 (hub_four_delivers ctx.hd₁ ctx.d₁r)
                  refine ((wh1.add win_q_one).more fun v => ?_).less fun v => by by_cases vr : v = r <;> simp [addBoard, single, vr]
                  by_cases e1 : v = ctx.h₁
                  · subst v; simp [addBoard, single, Sink2, q_od.2.2.2.symm, h4]; omega
                  · by_cases e2 : v = q
                    · subst v; simp [addBoard, single, Sink2, q_od.2.2.2, h1]; omega
                    · simp [addBoard, single, Sink2, e1, e2]
                refine Can.deliver.1 (((hcan2.left (onSet O_out ⊞ single q 1)).trans (c_end.more fun v => by
                  by_cases sv : Sink2 v <;> simp only [addBoard, sv, if_pos, if_neg] <;> omega)).more fun v => ?_)
                have hle := ctx.le_E_parts (P₁ := O_out) (P₂ := fun t => R t ∨ t = q)
                  (fun _ h => h.1) (fun t ht => ht.elim (fun h => (sub t h).1) (fun e => e ▸ q_od))
                  (fun t ht h2 => h2.elim ht.2.1 ht.2.2.2) v
                have hon : onSet R v + single q 1 v ≤ onSet (fun t => R t ∨ t = q) v := by
                  by_cases rv : R v
                  · have nq : v ≠ q := fun e => nRq (e ▸ rv)
                    simp [onSet, single, rv, nq]
                  · by_cases e3 : v = q
                    · subst v; simp [onSet, single, nRq]
                    · simp [onSet, single, rv, e3]
                have h2s : 2 * supR v ≤ 2 * ctx.sup v := by simp only [supR]; split <;> omega
                rw [ctx.two_sup] at h2s; simp only [addBoard] at *; omega
              · have nR2h1 : ¬ R2 ctx.h₁ := fun h => nR2 ctx.h₁ h (.inl rfl)
                have nR2q : ¬ R2 q := fun h => nR2 q h (.inr rfl)
                let R2' : V → Prop := fun v => R v ∧ R2 v
                have hsupR2_eq : total G.verts (fun v => if ¬ R2 v then supR v else 0) =
                    (if ¬ R2 ctx.a₁ then 1 else 0) + (if ¬ R2 ctx.b₁ then 1 else 0) +
                    (if ¬ R2 ctx.x then 1 else 0) + (if ¬ R2 ctx.a₂ then 1 else 0) + (if ¬ R2 ctx.b₂ then 1 else 0) := by
                  have h1 : total G.verts (fun v => if ¬ R2 v then supR v else 0) =
                      total G.verts (fun v => if ¬ R2 v then ctx.sup v else 0) :=
                    total_congr fun v _ => by
                      by_cases rv : R v
                      · simp [supR, rv]
                      · have zs : ctx.sup v = 0 := Classical.byContradiction fun h => by
                          have : v = ctx.a₁ ∨ v = ctx.b₁ ∨ v = ctx.x ∨ v = ctx.a₂ ∨ v = ctx.b₂ := by
                            unfold sup at h; by_cases e1 : v = ctx.a₁; exact .inl e1
                            by_cases e2 : v = ctx.b₁; exact .inr (.inl e2)
                            by_cases e3 : v = ctx.x; exact .inr (.inr (.inl e3))
                            by_cases e4 : v = ctx.a₂; exact .inr (.inr (.inr (.inl e4)))
                            by_cases e5 : v = ctx.b₂; exact .inr (.inr (.inr (.inr e5)))
                            simp [e1, e2, e3, e4, e5] at h
                          rcases this with rfl | rfl | rfl | rfl | rfl <;> exact rv (by assumption)
                        simp [supR, rv, zs]
                  rw [h1, ctx.sup_out_eq R2]
                let Cost2 : V → Nat := fun w => if ¬ R2 w ∧ ∃ u, R2 u ∧ G.adj u w then
                  (if Sink2 w then (if w = ctx.h₁ then 4 else 1) else if R w then 1 else 0) else 0
                have hsm2 : total G.verts (fun v => if ¬ R2 v then supR v else 0) + total G.verts Cost2 ≤ 4 :=
                  add_lt_of_eq
                    (total_congr fun v _ => by by_cases c : ¬ R2 v <;> simp [c])
                    (total_congr fun w _ => by
                      dsimp only [Cost2]
                      by_cases c1 : ¬ R2 w ∧ ∃ u, R2 u ∧ G.adj u w
                      · rw [if_pos c1, if_pos c1]
                        by_cases c2 : Sink2 w
                        · rw [if_pos c2, if_pos c2]
                        · rw [if_neg c2, if_neg c2]
                      · rw [if_neg c1, if_neg c1]) sm2
                let S2 : V → Prop := fun w => ¬ R2 w ∧ R w ∧ ∃ u, R2 u ∧ G.adj u w
                have hS2_le : sites G S2 + (if ∃ u, R2 u ∧ G.adj u ctx.h₁ then 4 else 0) +
                    (if ∃ u, R2 u ∧ G.adj u q then 1 else 0) ≤ total G.verts Cost2 := by
                  have := total_le_total (xs := G.verts)
                    (f := fun w => (if S2 w then 1 else 0) +
                      (if w = ctx.h₁ then (if ∃ u, R2 u ∧ G.adj u ctx.h₁ then 4 else 0) else 0) +
                      (if w = q then (if ∃ u, R2 u ∧ G.adj u q then 1 else 0) else 0))
                    (g := Cost2) fun w _ => by
                      by_cases e1 : w = ctx.h₁
                      · subst w
                        have ns : ¬ S2 ctx.h₁ := fun h => (sub _ h.2.1).1.2.2.2 rfl
                        rw [if_neg ns, if_pos rfl, if_neg q_od.2.2.2.symm]
                        by_cases hex : ∃ u, R2 u ∧ G.adj u ctx.h₁
                        · rw [if_pos hex]; dsimp only [Cost2]
                          rw [if_pos ⟨nR2h1, hex⟩, if_pos (Or.inl rfl : Sink2 ctx.h₁), if_pos rfl]; omega
                        · rw [if_neg hex]; omega
                      · by_cases e2 : w = q
                        · subst w
                          have ns : ¬ S2 q := fun h => nRq h.2.1
                          rw [if_neg ns, if_neg e1, if_pos rfl]
                          by_cases hex : ∃ u, R2 u ∧ G.adj u q
                          · rw [if_pos hex]; dsimp only [Cost2]
                            rw [if_pos ⟨nR2q, hex⟩, if_pos (Or.inr rfl : Sink2 q), if_neg q_od.2.2.2]; omega
                          · rw [if_neg hex]; omega
                        · simp only [if_neg e1, if_neg e2, Nat.add_zero]
                          by_cases hs : S2 w
                          · rw [if_pos hs]; dsimp only [Cost2]
                            have nSw : ¬ Sink2 w := by rintro (rfl | rfl); exact e1 rfl; exact e2 rfl
                            rw [if_pos ⟨hs.1, hs.2.2⟩, if_neg nSw, if_pos hs.2.1]; omega
                          · rw [if_neg hs]; omega
                  rw [total_add, total_add, ← sites_eq_total, total_ite_eq G.nodup (G.complete ctx.h₁), total_ite_eq G.nodup (G.complete q)] at this
                  exact this
                by_cases hh1_2 : ∃ u, R2 u ∧ G.adj u ctx.h₁
                · rw [if_pos hh1_2] at hS2_le
                  have nq2 : ¬ ∃ u, R2 u ∧ G.adj u q := fun h => by rw [if_pos h] at hS2_le; omega
                  have hS2_0 : sites G S2 = 0 := by omega
                  have ha1_2 : R2 ctx.a₁ := Classical.byContradiction fun h => by rw [if_pos h] at hsupR2_eq; omega
                  have ha2_2 : R2 ctx.a₂ := Classical.byContradiction fun h => by rw [if_pos h] at hsupR2_eq; omega
                  refine ctx.closed_h₁_h₂ (R := R2') (fun v hv => sub v hv.1) (fun a b ha ab nb => ?_)
                    (.inl ⟨ha₁, ha1_2⟩) (.inl ⟨ha₂, ha2_2⟩)
                  by_cases rb : R b
                  · exfalso; have := sites_drop (G := G) (p := S2) (a := b) ⟨fun r2b => nb ⟨rb, r2b⟩, rb, a, ha.2, ab⟩; omega
                  · rcases ex a b ha.1 ab rb with rfl | rfl | rfl
                    · exact .inl rfl
                    · exact .inr rfl
                    · exact absurd ⟨a, ha.2, ab⟩ nq2
                · have na1_2 : ¬ R2 ctx.a₁ := fun h => hh1_2 ⟨ctx.a₁, h, ctx.a₁h₁⟩
                  have nb1_2 : ¬ R2 ctx.b₁ := fun h => hh1_2 ⟨ctx.b₁, h, ctx.b₁h₁⟩
                  have nx_2 : ¬ R2 ctx.x := fun h => hh1_2 ⟨ctx.x, h, ctx.xh₁⟩
                  rw [if_pos na1_2, if_pos nb1_2, if_pos nx_2] at hsupR2_eq
                  rw [if_neg hh1_2] at hS2_le
                  have hhas2 : R2' ctx.a₂ ∨ R2' ctx.b₂ := by
                    by_cases h1 : R2 ctx.a₂
                    · exact .inl ⟨ha₂, h1⟩
                    · by_cases h2 : R2 ctx.b₂
                      · exact .inr ⟨hb₂, h2⟩
                      · rw [if_pos h1, if_pos h2] at hsupR2_eq; omega
                  by_cases hq2 : ∃ u, R2 u ∧ G.adj u q
                  · rw [if_pos hq2] at hS2_le
                    have hS2_0 : sites G S2 = 0 := by omega
                    have ha2_2 : R2 ctx.a₂ := Classical.byContradiction fun h => by rw [if_pos h] at hsupR2_eq; omega
                    have hb2_2 : R2 ctx.b₂ := Classical.byContradiction fun h => by rw [if_pos h] at hsupR2_eq; omega
                    have exR2' : ∀ a b, R2' a → G.adj a b → ¬ R2' b → b = ctx.h₂ ∨ b = q := fun a b ha ab nb => by
                      by_cases rb : R b
                      · exfalso; have := sites_drop (G := G) (p := S2) (a := b) ⟨fun r2b => nb ⟨rb, r2b⟩, rb, a, ha.2, ab⟩; omega
                      · rcases ex a b ha.1 ab rb with rfl | rfl | rfl
                        · exact absurd ⟨a, ha.2, ab⟩ hh1_2
                        · exact .inl rfl
                        · exact .inr rfl
                    have disj12 : ∀ v, R1' v → ¬ R2' v := fun v h1 h2 =>
                      ctx.no_one_exit (W := fun t => R1' t ∧ R2' t) (x₀ := v) (u := q) ⟨h1, h2⟩
                        (fun h => nRr h.1.1) q_od.1 fun a b ha ab nb => by
                          by_cases b1 : R1' b
                          · have nb2 : ¬ R2' b := fun b2 => nb ⟨b1, b2⟩
                            exact (exR2' a b ha.2 ab nb2).resolve_left fun e => (sub _ b1.1).2 e
                          · exact (exR1' a b ha.1 ab b1).resolve_left fun e => by
                              by_cases b2 : R2' b
                              · exact (sub _ b2.1).1.2.2.2 e
                              · exact absurd e ((exR2' a b ha.2 ab b2).elim (fun e2 => e2 ▸ ctx.h₁₂.symm) (fun eq' => eq' ▸ q_od.2.2.2))
                    rcases reach_two_or_cut (R := R2') (a := ctx.a₂) (b := ctx.b₂) (t := q)
                        ⟨ha₂, ha2_2⟩ ⟨hb₂, hb2_2⟩ (fun h => nRq h.1) with send2' | ⟨Y2, hY2R2, hY2nq, hY2cases⟩
                    · obtain ⟨tx, jtx, txq⟩ := cut_two_reach ctx.conn ⟨hx, hx_1⟩ (fun h => nRr h.1) ctx.h₁r
                        (fun a b ha ab nb => (exR1' a b ha ab nb).symm)
                      have cxq : Can G (onSet R1' ⊞ single ctx.x 2) (single q 1) :=
                        (go jtx txq (fun h => nRq h.1)).more fun w => by have := Tri.single_two ctx.x w; simp only [addBoard]; omega
                      have c_q4 : Can G (onSet R2' ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2 ⊞ (onSet R1' ⊞ single ctx.x 2) ⊞ single q 1)
                          (single q 4) :=
                        ((send2'.add cxq).add (Can.refl (single q 1))).less fun w => by
                          by_cases e : w = q <;> simp [addBoard, single, e]
                      refine Can.deliver.1 (((c_q4.left (onSet O_out)).trans (hq4.more fun w => by
                        simp only [addBoard]; omega)).more fun w => ?_)
                      have hle := ctx.le_E_parts (P₁ := O_out) (P₂ := fun t => R t ∨ t = q)
                        (fun _ h => h.1) (fun t ht => ht.elim (fun h => (sub t h).1) (fun e => e ▸ q_od))
                        (fun t ht h2 => h2.elim ht.2.1 ht.2.2.2) w
                      have hon : onSet R2' w + onSet R1' w + single q 1 w ≤ onSet (fun t => R t ∨ t = q) w := by
                        by_cases h1 : R1' w
                        · have h2 : ¬ R2' w := disj12 w h1
                          have nqw : w ≠ q := fun e => nRq (e ▸ h1.1)
                          simp [onSet, single, h1, h2, h1.1, nqw]
                        · by_cases h2 : R2' w
                          · have nqw : w ≠ q := fun e => nRq (e ▸ h2.1)
                            simp [onSet, single, h1, h2, h2.1, nqw]
                          · by_cases eqw : w = q
                            · subst w
                              have n1 : ¬ R1' q := fun h => nRq h.1
                              have n2 : ¬ R2' q := fun h => nRq h.1
                              simp [onSet, single, n1, n2]
                            · simp [onSet, single, h1, h2, eqw]
                      simp only [addBoard] at *; omega
                    · exfalso
                      have hSY1 : sites G (Shell G R2' Y2) ≤ 1 := by rcases hY2cases with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
                      obtain ⟨x₀, hx₀⟩ : ∃ x₀, Y2 x₀ := by
                        rcases hY2cases with ⟨ha, _, _⟩ | ⟨ha | hb, _⟩
                        · exact ⟨_, ha⟩
                        · exact ⟨_, ha⟩
                        · exact ⟨_, hb⟩
                      let Z : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₂ ∨ Shell G R2' Y2 v ∨ Blocked v
                      have hZr : ¬ Z r := by
                        rintro (e | e | e | hs | hb)
                        · exact ctx.d₁_ne_r e.symm
                        · exact ctx.d₂_ne_r e.symm
                        · exact ctx.h₂r e.symm
                        · exact nRr hs.2.1.1
                        · exact hBl_r hb
                      have hZ5 : sites G Z ≤ 5 := by
                        change sites G (fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₂ ∨ Shell G R2' Y2 v ∨ Blocked v) ≤ 5
                        have s1 := sites_or (G := G) (fun v => v = ctx.d₁) (fun v => v = ctx.d₂ ∨ v = ctx.h₂ ∨ Shell G R2' Y2 v ∨ Blocked v)
                        have s2 := sites_or (G := G) (fun v => v = ctx.d₂) (fun v => v = ctx.h₂ ∨ Shell G R2' Y2 v ∨ Blocked v)
                        have s3 := sites_or (G := G) (fun v => v = ctx.h₂) (fun v => Shell G R2' Y2 v ∨ Blocked v)
                        have s4 := sites_or (G := G) (Shell G R2' Y2) Blocked
                        simp only [sites_eq] at s1 s2 s3 s4; omega
                      refine kill_Bl Y2 Z x₀ hx₀ (fun v hv => (hY2R2 v hv).1) hZr hZ5 (.inl rfl) (.inr (.inl rfl))
                        (fun _ h => .inr (.inr (.inr (.inr h)))) (fun v hv => ?_) (fun a b ha ab nb => ?_)
                        (fun _ a ha aq => hY2nq a q ha aq rfl)
                      · rintro (rfl | rfl | rfl | hs | hb)
                        · exact (sub _ (hY2R2 _ hv).1).1.2.1 rfl
                        · exact (sub _ (hY2R2 _ hv).1).1.2.2.1 rfl
                        · exact (sub _ (hY2R2 _ hv).1).2 rfl
                        · exact hs.1 hv
                        · exact (hBl_sub v hb).1 (hY2R2 v hv).1
                      · by_cases r2b : R2' b
                        · exact .inr (.inr (.inr (.inl ⟨nb, r2b, a, ha, ab⟩)))
                        · rcases exR2' a b (hY2R2 a ha) ab r2b with eb | eb
                          · exact .inr (.inr (.inl eb))
                          · exact absurd (eb ▸ ab) (fun h => hY2nq a q ha h rfl)
                  · exfalso
                    rw [if_neg hq2] at hS2_le
                    have hS2_1 : sites G S2 ≤ 1 := by omega
                    obtain ⟨x₀, hx₀⟩ : ∃ x₀, R2' x₀ := hhas2.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
                    let Z : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₂ ∨ S2 v ∨ Blocked v
                    have hZr : ¬ Z r := by
                      rintro (e | e | e | hs | hb)
                      · exact ctx.d₁_ne_r e.symm
                      · exact ctx.d₂_ne_r e.symm
                      · exact ctx.h₂r e.symm
                      · exact nRr hs.2.1
                      · exact hBl_r hb
                    have hZ5 : sites G Z ≤ 5 := by
                      change sites G (fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₂ ∨ S2 v ∨ Blocked v) ≤ 5
                      have s1 := sites_or (G := G) (fun v => v = ctx.d₁) (fun v => v = ctx.d₂ ∨ v = ctx.h₂ ∨ S2 v ∨ Blocked v)
                      have s2 := sites_or (G := G) (fun v => v = ctx.d₂) (fun v => v = ctx.h₂ ∨ S2 v ∨ Blocked v)
                      have s3 := sites_or (G := G) (fun v => v = ctx.h₂) (fun v => S2 v ∨ Blocked v)
                      have s4 := sites_or (G := G) S2 Blocked
                      simp only [sites_eq] at s1 s2 s3 s4; omega
                    refine kill_Bl R2' Z x₀ hx₀ (fun _ h => h.1) hZr hZ5 (.inl rfl) (.inr (.inl rfl))
                      (fun _ h => .inr (.inr (.inr (.inr h)))) (fun v hv => ?_) (fun a b ha ab nb => ?_)
                      (fun _ a ha aq => hq2 ⟨a, ha.2, aq⟩)
                    · rintro (rfl | rfl | rfl | hs | hb)
                      · exact (sub _ hv.1).1.2.1 rfl
                      · exact (sub _ hv.1).1.2.2.1 rfl
                      · exact (sub _ hv.1).2 rfl
                      · exact hs.1 hv.2
                      · exact (hBl_sub v hb).1 hv.1
                    · by_cases rb : R b
                      · exact .inr (.inr (.inr (.inl ⟨fun r2b => nb ⟨rb, r2b⟩, rb, a, ha.2, ab⟩)))
                      · rcases ex a b ha.1 ab rb with rfl | rfl | rfl
                        · exact absurd ⟨a, ha.2, ab⟩ hh1_2
                        · exact .inr (.inr (.inl rfl))
                        · exact absurd ⟨a, ha.2, ab⟩ hq2
            by_cases hqr : G.adj q r
            · exact win_of_q4 ((Can.deliver.2 (move_one (k := 2) hqr (lone q 4))).more fun w => by simp only [addBoard]; omega)
            · let sup_q2 : V → Nat := fun v => if v = q then 2 else 0
              have hsq0 : ∀ v, Sink_o v → sup_q2 v = 0 := fun v hv => by dsimp only [Sink_o] at hv; rw [hv]; simp [sup_q2, q_od.1.symm]
              rcases menger_cap (G := G) sup_q2 (fun _ => 2) O_out Sink_o 2 hsq0 with ⟨mq, mqadj, mqstop, mqhit, _, mqbal⟩ | ⟨Kq, nKq, smq⟩
              · refine win_of_q4 ?_
                have hr2' : into G mq r = 2 := by
                  have eq := total_ite_eq G.nodup (G.complete r) (into G mq r)
                  have h1 : total G.verts (fun v => if Sink_o v then into G mq v else 0) = into G mq r := by
                    rw [← eq]; exact total_congr fun v _ => by by_cases e : v = r <;> simp [Sink_o, e]
                  have h2 : total G.verts (fun v => if Sink_o v then into G mq v else 0) = 2 :=
                    (total_congr fun v _ => by by_cases e : Sink_o v <;> simp [e]).trans mqhit
                  omega
                refine (can_of_menger_cap (B := onSet O_out ⊞ single q 4) mqadj mqstop mqbal fun v hv => ?_).less fun v => by
                  by_cases e : v = r
                  · subst v; simp [Sink_o, single, hr2']
                  · simp [Sink_o, single, e]
                by_cases eqv : v = q
                · subst v; have nOq : ¬ O_out q := fun h => h.2.2.2 rfl
                  simp [if_neg nOq, sup_q2, addBoard, onSet, single]
                · simp only [sup_q2, if_neg eqv, addBoard, onSet, single]; split <;> omega
              · exfalso
                have nKqr : ¬ Kq r := fun h => nKq r h rfl
                let Costq : V → Nat := fun w => if ¬ Kq w ∧ ∃ u, Kq u ∧ G.adj u w then
                  (if Sink_o w then 2 else if O_out w then 1 else 0) else 0
                have hsmq : total G.verts (fun v => if ¬ Kq v then sup_q2 v else 0) + total G.verts Costq ≤ 1 :=
                  add_lt_of_eq
                    (total_congr fun v _ => by by_cases c : ¬ Kq v <;> simp [c])
                    (total_congr fun w _ => by
                      dsimp only [Costq]
                      by_cases c1 : ¬ Kq w ∧ ∃ u, Kq u ∧ G.adj u w
                      · rw [if_pos c1, if_pos c1]
                        by_cases c2 : Sink_o w
                        · rw [if_pos c2, if_pos c2]
                        · rw [if_neg c2, if_neg c2]
                          by_cases c3 : O_out w <;> simp [c3]
                      · rw [if_neg c1, if_neg c1]) smq
                have Kqq : Kq q := Classical.byContradiction fun n => by
                  have h1 := le_total_of_mem (f := fun v => if ¬ Kq v then sup_q2 v else 0) (G.complete q)
                  have h2 : (if ¬ Kq q then sup_q2 q else 0) = 2 := by simp [n, sup_q2]
                  omega
                have hKq_no_r : ∀ u, Kq u → ¬ G.adj u r := fun u hu ur => by
                  have h1 := le_total_of_mem (f := Costq) (G.complete r)
                  have h2 : Costq r = 2 := by dsimp only [Costq]; rw [if_pos ⟨nKqr, u, hu, ur⟩, if_pos (rfl : Sink_o r)]
                  omega
                let Bq : V → Prop := fun w => ¬ Kq w ∧ (∃ a, Kq a ∧ G.adj a w) ∧ O_out w
                have hBq1 : sites G Bq ≤ 1 := by
                  have le : sites G Bq ≤ total G.verts Costq := total_le_total fun w _ => by
                    by_cases bw : Bq w
                    · rw [if_pos bw]; dsimp only [Costq]; rw [if_pos ⟨bw.1, bw.2.1⟩, if_neg bw.2.2.1.1, if_pos bw.2.2]; omega
                    · rw [if_neg bw]; omega
                  omega
                let M : V → Prop := fun v => R v ∨ K v ∨ (¬ K q ∧ Kq v)
                let L2 : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ (if K q then B v else Bq v)
                have hL2_3 : sites G L2 ≤ 3 := by
                  change sites G (fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ (if K q then B v else Bq v)) ≤ 3
                  have s1 := sites_or (G := G) (fun v => v = ctx.d₁) (fun v => v = ctx.d₂ ∨ (if K q then B v else Bq v))
                  have s2 := sites_or (G := G) (fun v => v = ctx.d₂) (fun v => if K q then B v else Bq v)
                  simp only [sites_eq] at s1 s2
                  by_cases kq : K q
                  · have : (fun v => if K q then B v else Bq v) = B := funext fun v => by simp [kq]
                    rw [this] at s2; omega
                  · have : (fun v => if K q then B v else Bq v) = Bq := funext fun v => by simp [kq]
                    rw [this] at s2; omega
                let kl : V → Nat := fun v =>
                  if R1' v then 1 else if v = ctx.h₁ ∨ v = q then 2 else if M v then 3 else if L2 v then 4 else 0
                have hkr : kl r = 0 := by
                  have h1 : ¬ R1' r := fun h => nRr h.1
                  have h2 : ¬ (r = ctx.h₁ ∨ r = q) := not_or.2 ⟨ctx.h₁r.symm, q_od.1.symm⟩
                  have h3 : ¬ M r := by rintro (h | h | ⟨_, h⟩); exact nRr h; exact nKr h; exact nKqr h
                  have h4 : ¬ L2 r := by
                    rintro (e | e | hb)
                    · exact ctx.d₁_ne_r e.symm
                    · exact ctx.d₂_ne_r e.symm
                    · by_cases kq : K q
                      · rw [if_pos kq] at hb; exact hb.2.2.1.1 rfl
                      · rw [if_neg kq] at hb; exact hb.2.2.1.1 rfl
                  simp [kl, h1, h2, h3, h4]
                have hka1 : kl ctx.a₁ = 1 := by simp [kl, R1', ha₁, ha1_1]
                have hM_step : ∀ u v, (u = ctx.h₁ ∨ u = q ∨ M u) → G.adj u v →
                    R1' v ∨ (v = ctx.h₁ ∨ v = q) ∨ M v ∨ L2 v := by
                  intro u v hu uv
                  by_cases hv1 : R1' v
                  · exact .inl hv1
                  by_cases hv2 : v = ctx.h₁ ∨ v = q
                  · exact .inr (.inl hv2)
                  by_cases hvM : M v
                  · exact .inr (.inr (.inl hvM))
                  right; right; right
                  have nRv : ¬ R v := fun h => hvM (.inl h)
                  have nKv : ¬ K v := fun h => hvM (.inr (.inl h))
                  have vh1 : v ≠ ctx.h₁ := fun e => hv2 (.inl e)
                  have vq : v ≠ q := fun e => hv2 (.inr e)
                  have vh2 : v ≠ ctx.h₂ := fun e => nKv (e ▸ Kh2)
                  have huM : M u := by
                    rcases hu with hu1 | hu2 | hm
                    · exact .inr (.inl (hu1 ▸ Kh1))
                    · by_cases kq : K q
                      · exact .inr (.inl (hu2 ▸ kq))
                      · exact .inr (.inr ⟨kq, hu2 ▸ Kqq⟩)
                    · exact hm
                  have vr : v ≠ r := by
                    intro e; subst v
                    rcases huM with ru | ku | ⟨_, kqu⟩
                    · exact hR_no_r u ru uv
                    · exact hK_no_r u ku uv
                    · exact hKq_no_r u kqu uv
                  by_cases vd1 : v = ctx.d₁
                  · exact .inl vd1
                  by_cases vd2 : v = ctx.d₂
                  · exact .inr (.inl vd2)
                  right; right
                  have ov : O_out v := ⟨⟨vr, vd1, vd2, vh1⟩, nRv, vh2, vq⟩
                  rcases huM with ru | ku | ⟨nkq, kqu⟩
                  · rcases ex u v ru uv nRv with rfl | rfl | rfl
                    · exact absurd rfl vh1
                    · exact absurd rfl vh2
                    · exact absurd rfl vq
                  · by_cases kq : K q
                    · rw [if_pos kq]; exact ⟨nKv, ⟨u, ku, uv⟩, ov⟩
                    · exfalso; rw [if_pos kq] at hsup_o_eq
                      have hb0 : sites G B = 0 := by omega
                      have := sites_drop (G := G) (p := B) (a := v) ⟨nKv, ⟨u, ku, uv⟩, ov⟩; omega
                  · rw [if_neg nkq]
                    exact ⟨fun kqv => hvM (.inr (.inr ⟨nkq, kqv⟩)), ⟨u, kqu, uv⟩, ov⟩
                have hbig := upN_two_layers ctx.up kl hkr hka1
                  (fun u v uv hu => by
                    have hu1 : R1' u := by
                      dsimp only [kl] at hu; split at hu
                      · assumption
                      · split at hu; omega; split at hu; omega; split at hu <;> omega
                    by_cases hv1 : R1' v
                    · left; simp [kl, hv1]
                    · right; have := exR1' u v hu1 uv hv1; simp [kl, hv1, this])
                  (fun u v uv hu => by
                    have hu' : u = ctx.h₁ ∨ u = q ∨ M u := by
                      dsimp only [kl] at hu; split at hu; omega
                      split at hu
                      · rename_i h; exact h.elim .inl (fun e => .inr (.inl e))
                      · split at hu
                        · rename_i h; exact .inr (.inr h)
                        · split at hu <;> omega
                    have hv := hM_step u v hu' uv
                    dsimp only [kl]
                    by_cases c1 : R1' v
                    · simp [c1]
                    · by_cases c2 : v = ctx.h₁ ∨ v = q
                      · simp [c1, c2]
                      · by_cases c3 : M v
                        · simp [c1, c2, c3]
                        · have c4 : L2 v := hv.resolve_left c1 |>.resolve_left c2 |>.resolve_left c3
                          simp [c1, c2, c3, c4])
                  (fun v => by dsimp only [kl]; split; omega; split; omega; split; omega; split <;> omega)
                have hsmall_g : sites G (fun v => kl v = 2 ∨ kl v = 4) ≤
                    sites G (fun v => v = ctx.h₁ ∨ v = q) + sites G L2 := by
                  refine Nat.le_trans (sites_mono fun v hv => ?_) (sites_or _ _)
                  dsimp only [kl] at hv; split at hv; omega
                  split at hv
                  · exact .inl ‹_›
                  · split at hv; omega
                    split at hv
                    · exact .inr ‹_›
                    · omega
                have h2 : sites G (fun v => v = ctx.h₁ ∨ v = q) ≤ 2 := by
                  have := sites_or (G := G) (fun v => v = ctx.h₁) (fun v => v = q)
                  simp only [sites_eq] at this; omega
                omega
          · exfalso
            rw [if_neg hq1] at hS1_le
            have hS1_1 : sites G S1 ≤ 1 := by omega
            obtain ⟨x₀, hx₀⟩ : ∃ x₀, R1' x₀ := hhas1.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
            let Z : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ S1 v ∨ Blocked v
            have hZr : ¬ Z r := by
              rintro (e | e | e | hs | hb)
              · exact ctx.d₁_ne_r e.symm
              · exact ctx.d₂_ne_r e.symm
              · exact ctx.h₁r e.symm
              · exact nRr hs.2.1
              · exact hBl_r hb
            have hZ5 : sites G Z ≤ 5 := by
              change sites G (fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ S1 v ∨ Blocked v) ≤ 5
              have s1 := sites_or (G := G) (fun v => v = ctx.d₁) (fun v => v = ctx.d₂ ∨ v = ctx.h₁ ∨ S1 v ∨ Blocked v)
              have s2 := sites_or (G := G) (fun v => v = ctx.d₂) (fun v => v = ctx.h₁ ∨ S1 v ∨ Blocked v)
              have s3 := sites_or (G := G) (fun v => v = ctx.h₁) (fun v => S1 v ∨ Blocked v)
              have s4 := sites_or (G := G) S1 Blocked
              simp only [sites_eq] at s1 s2 s3 s4; omega
            refine kill_Bl R1' Z x₀ hx₀ (fun _ h => h.1) hZr hZ5 (.inl rfl) (.inr (.inl rfl))
              (fun _ h => .inr (.inr (.inr (.inr h)))) (fun v hv => ?_) (fun a b ha ab nb => ?_)
              (fun _ a ha aq => hq1 ⟨a, ha.2, aq⟩)
            · rintro (rfl | rfl | rfl | hs | hb)
              · exact (sub _ hv.1).1.2.1 rfl
              · exact (sub _ hv.1).1.2.2.1 rfl
              · exact (sub _ hv.1).1.2.2.2 rfl
              · exact hs.1 hv.2
              · exact (hBl_sub v hb).1 hv.1
            · by_cases rb : R b
              · exact .inr (.inr (.inr (.inl ⟨fun r1b => nb ⟨rb, r1b⟩, rb, a, ha.2, ab⟩)))
              · rcases ex a b ha.1 ab rb with rfl | rfl | rfl
                · exact .inr (.inr (.inl rfl))
                · exact absurd ⟨a, ha.2, ab⟩ hh2_1
                · exact absurd ⟨a, ha.2, ab⟩ hq1
    · -- `¬ hq_reach`: `Kq_comp` (component of `q` in `O_out ∪ {q}`) NEVER touches `r` and NEVER meets ANY `O_out`-path to `r`!
      let Oq : V → Prop := fun v => O_out v ∨ v = q
      let Kqc : V → Prop := fun v => Join G Oq q v
      have Kqc_join : ∀ {u}, Kqc u → Join G Kqc q u := by
        intro u ju
        induction ju with
        | refl h => exact .refl (.refl h)
        | @tail a b j' ab ob ih => exact ih.tail ab (j'.tail ab ob)
      have Kqc_od : ∀ v, Kqc v → ctx.Od v ∧ ¬ R v ∧ v ≠ ctx.h₂ := fun v hv =>
        hv.last.elim (fun h => ⟨h.1, h.2.1, h.2.2.1⟩) (fun e => e ▸ ⟨q_od, nRq, q_nh₂⟩)
      have Kqc_no_r : ∀ v, Kqc v → ¬ G.adj v r := fun v hv vr => by
        by_cases vq : v = q
        · exact hq_reach (.inl (vq ▸ vr))
        · have ov : O_out v := hv.last.resolve_right vq
          rcases hv.suffix_out (P := fun t => t = q) vq with ⟨nq, _⟩ | ⟨p, c, _, hp, pc, jc⟩
          · exact nq rfl
          · subst p
            exact hq_reach (.inr ⟨c, jc.first.1.resolve_right jc.first.2, pc,
              ⟨v, jc.mono fun t ht => ht.1.resolve_right ht.2, vr⟩⟩)
      have Kqc_no_reach : ∀ v, Kqc v → ¬ ReachR G r O_out v := fun v hv ⟨w, jw, wr⟩ =>
        Kqc_no_r w (hv.trans (jw.mono fun _ h => .inl h)) wr
      let O_good : V → Prop := fun t => O_out t ∧ ¬ Kqc t
      -- Helper: any `O_out`-path to `r` automatically avoids `Kqc`!
      have reach_disj_Kqc : ∀ {v}, ReachR G r O_out v → ReachR G r O_good v := by
        intro v ⟨w, jw, wr⟩
        have stay : ∀ t, Join G O_out v t → ¬ Kqc t := fun t jt kt =>
          Kqc_no_reach t kt ⟨w, jt.symm.trans jw, wr⟩
        have lift : ∀ {t}, (jt : Join G O_out v t) → Join G O_good v t := by
          intro t jt
          induction jt with
          | refl hv => exact .refl ⟨hv, stay v (.refl hv)⟩
          | @tail a b j' ab ob ih => exact ih.tail ab ⟨ob, stay b (j'.tail ab ob)⟩
        exact ⟨w, lift jw, wr⟩
      -- Subcase A: `h₂` reaches `r` via `O_out`!
      by_cases h2_esc : ∃ v, O_out v ∧ G.adj ctx.h₂ v ∧ ReachR G r O_out v
      · obtain ⟨v, ov, hv, hreach⟩ := h2_esc
        have hreach_g := reach_disj_Kqc hreach
        have w1 := ctx.win_h₂_path ctx.a₂h₂ hv hreach_g (fun h => h.1.1.1 rfl)
        let Cb : V → Prop := fun t => Join G R ctx.b₂ t
        by_cases b2_h1 : ∃ t, Cb t ∧ G.adj t ctx.h₁
        · obtain ⟨t, jt, th₁⟩ := b2_h1
          have w2 := ctx.win_h₁_four jt th₁ (fun h => (sub _ h).1.2.2.2 rfl)
          refine ctx.wins_of_split (fun w => ?_) w1 w2
          have hle := ctx.le_E_parts (P₁ := fun t => O_good t ∨ t = ctx.h₂) (P₂ := R)
            (fun t ht => ht.elim (fun h => h.1.1) (fun e => e ▸ ctx.h₂_od))
            (fun t ht => (sub t ht).1)
            (fun t ht hr' => ht.elim (fun h => h.1.2.1 hr') (fun e => (sub t hr').2 e)) w
          have hon : onSet O_good w + single ctx.h₂ 1 w ≤ onSet (fun t => O_good t ∨ t = ctx.h₂) w := by
            by_cases ow : O_good w
            · simp [onSet, single, ow, ow.1.2.2.1]
            · by_cases eh : w = ctx.h₂
              · subst w; simp [onSet, single, ow]
              · simp [onSet, single, ow, eh]
          simp only [addBoard] at *; omega
        · have exCb : ∀ a b, Cb a → G.adj a b → ¬ Cb b → b = ctx.h₂ ∨ b = q := fun a b ha ab nb => by
            have nRb : ¬ R b := fun rb => nb (ha.tail ab rb)
            rcases ex a b ha.last ab nRb with rfl | rfl | rfl
            · exact absurd ⟨a, ha, ab⟩ b2_h1
            · exact .inl rfl
            · exact .inr rfl
          obtain ⟨tb, jtb, tbq⟩ := cut_two_reach ctx.conn (Join.refl hb₂) (fun j => nRr j.last) ctx.h₂r
            (fun a b ha ab nb => (exCb a b ha ab nb).symm)
          -- Can ANY vertex `u ∈ R` that reaches `h₁` in `R` ALSO touch `Kqc` (via `q`)?
          let Rh1 : V → Prop := fun t => R t ∧ ∃ w, Join G R t w ∧ G.adj w ctx.h₁
          have ha1_Rh1 : Rh1 ctx.a₁ := ⟨ha₁, ctx.a₁, .refl ha₁, ctx.a₁h₁⟩
          have hb1_Rh1 : Rh1 ctx.b₁ := ⟨hb₁, ctx.b₁, .refl hb₁, ctx.b₁h₁⟩
          have hx_Rh1 : Rh1 ctx.x := ⟨hx, ctx.x, .refl hx, ctx.xh₁⟩
          have nCb_Rh1 : ∀ t, Cb t → ¬ Rh1 t := fun t ht ⟨_, w, jw, wh1⟩ => b2_h1 ⟨w, ht.trans jw, wh1⟩
          -- Case A1: `Rh1` touches `q` (so `b₂ → Cb → q → Rh1 → h₁`)!
          by_cases rh1_q : ∃ u, Rh1 u ∧ G.adj u q
          · obtain ⟨u, ⟨ru, t1, jt1, t1h1⟩, uq⟩ := rh1_q
            let P2 : V → Prop := fun t => R t ∨ t = q
            have j_b2_h1 : Join G P2 ctx.b₂ t1 :=
              ((jtb.mono fun _ h => .inl h.last).tail tbq (.inr rfl)).tail (G.symm uq) (.inl ru) |>.trans
                (jt1.mono fun _ h => .inl h)
            have w2 := ctx.win_h₁_four j_b2_h1 t1h1 (by rintro (h | e); exact (sub _ h).1.2.2.2 rfl; exact q_od.2.2.2 e.symm)
            refine ctx.wins_of_split (fun w => ?_) w1 w2
            have hle := ctx.le_E_parts (P₁ := fun t => O_good t ∨ t = ctx.h₂) (P₂ := P2)
              (fun t ht => ht.elim (fun h => h.1.1) (fun e => e ▸ ctx.h₂_od))
              (fun t ht => ht.elim (fun h => (sub t h).1) (fun e => e ▸ q_od))
              (fun t ht h2 => ht.elim (fun h => h2.elim h.1.2.1 h.1.2.2.2) (fun e => h2.elim (fun r' => (sub t r').2 e) (fun eq' => q_nh₂ (eq'.symm.trans e)))) w
            have hon : onSet O_good w + single ctx.h₂ 1 w ≤ onSet (fun t => O_good t ∨ t = ctx.h₂) w := by
              by_cases ow : O_good w
              · simp [onSet, single, ow, ow.1.2.2.1]
              · by_cases eh : w = ctx.h₂
                · subst w; simp [onSet, single, ow]
                · simp [onSet, single, ow, eh]
            simp only [addBoard] at *; omega
          -- Case A2: `Kqc` touches `h₁`!
          by_cases kqc_h1 : ∃ u, Kqc u ∧ G.adj u ctx.h₁
          · obtain ⟨u, ju, uh1⟩ := kqc_h1
            let P2 : V → Prop := fun t => Cb t ∨ Kqc t
            have j_b2_h1 : Join G P2 ctx.b₂ u :=
              ((jtb.mono fun _ h => .inl h).tail tbq (.inr (.refl (.inr rfl)))).trans ((Kqc_join ju).mono fun _ h => .inr h)
            have w2 := ctx.win_h₁_four j_b2_h1 uh1 (by rintro (h | h); exact (sub _ h.last).1.2.2.2 rfl; exact (Kqc_od _ h).1.2.2.2 rfl)
            refine ctx.wins_of_split (fun w => ?_) w1 w2
            have hle := ctx.le_E_parts (P₁ := fun t => O_good t ∨ t = ctx.h₂) (P₂ := P2)
              (fun t ht => ht.elim (fun h => h.1.1) (fun e => e ▸ ctx.h₂_od))
              (fun t ht => ht.elim (fun h => (sub t h.last).1) (fun h => (Kqc_od t h).1))
              (fun t ht h2 => ht.elim (fun h => h2.elim (fun c => h.1.2.1 c.last) h.2)
                (fun e => h2.elim (fun c => (sub t c.last).2 e) (fun k => (Kqc_od t k).2.2 e))) w
            have hon : onSet O_good w + single ctx.h₂ 1 w ≤ onSet (fun t => O_good t ∨ t = ctx.h₂) w := by
              by_cases ow : O_good w
              · simp [onSet, single, ow, ow.1.2.2.1]
              · by_cases eh : w = ctx.h₂
                · subst w; simp [onSet, single, ow]
                · simp [onSet, single, ow, eh]
            simp only [addBoard] at *; omega
          -- Case A3: `Kqc` touches `d₁`!
          by_cases kqc_d1 : ∃ u, Kqc u ∧ G.adj u ctx.d₁
          · obtain ⟨u, ju, ud1⟩ := kqc_d1
            let P2 : V → Prop := fun t => Cb t ∨ Kqc t
            have j_b2_d1 : Join G P2 ctx.b₂ u :=
              ((jtb.mono fun _ h => .inl h).tail tbq (.inr (.refl (.inr rfl)))).trans ((Kqc_join ju).mono fun _ h => .inr h)
            have c_b2 : Can G (onSet P2 ⊞ single ctx.b₂ 2) (single ctx.d₁ 1) :=
              (go j_b2_d1 ud1 (by rintro (h | h); exact (sub _ h.last).1.2.1 rfl; exact (Kqc_od _ h).1.2.1 rfl)).more fun w => by
                have := Tri.single_two ctx.b₂ w; simp only [addBoard]; omega
            have c_h1 : Can G (single ctx.a₁ 2 ⊞ single ctx.b₁ 2) (single ctx.d₁ 1) :=
              (((Can.move ctx.a₁h₁).add (Can.move ctx.b₁h₁)).less (U := single ctx.h₁ 2) fun w => by
                by_cases e : w = ctx.h₁ <;> simp [addBoard, single, e]).trans (Can.move ctx.hd₁)
            have w2 : Can G (onSet P2 ⊞ single ctx.b₂ 2 ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2) (single r 1) :=
              (LeafFiveProof.can_join_door ctx.d₁r c_b2 c_h1).more fun w => by simp only [addBoard]; omega
            refine ctx.wins_of_split (fun w => ?_) w1 w2
            have hle := ctx.le_E_parts (P₁ := fun t => O_good t ∨ t = ctx.h₂) (P₂ := P2)
              (fun t ht => ht.elim (fun h => h.1.1) (fun e => e ▸ ctx.h₂_od))
              (fun t ht => ht.elim (fun h => (sub t h.last).1) (fun h => (Kqc_od t h).1))
              (fun t ht h2 => ht.elim (fun h => h2.elim (fun c => h.1.2.1 c.last) h.2)
                (fun e => h2.elim (fun c => (sub t c.last).2 e) (fun k => (Kqc_od t k).2.2 e))) w
            have hon : onSet O_good w + single ctx.h₂ 1 w ≤ onSet (fun t => O_good t ∨ t = ctx.h₂) w := by
              by_cases ow : O_good w
              · simp [onSet, single, ow, ow.1.2.2.1]
              · by_cases eh : w = ctx.h₂
                · subst w; simp [onSet, single, ow]
                · simp [onSet, single, ow, eh]
            simp only [addBoard] at *; omega
          -- Case A4: `Kqc` touches `d₂`!
          by_cases kqc_d2 : ∃ u, Kqc u ∧ G.adj u ctx.d₂
          · obtain ⟨u, ju, ud2⟩ := kqc_d2
            -- If `h₁` ALSO reaches `r` via `O_out`, `Q₁` is ALSO disjoint from `Kqc`!
            by_cases h1_esc : ∃ v1, O_out v1 ∧ G.adj ctx.h₁ v1 ∧ ReachR G r O_out v1
            · obtain ⟨v1, ov1, hv1, hreach1⟩ := h1_esc
              have w1' := ctx.win_h₁_path ctx.a₁h₁ ctx.b₁h₁ hv1 (reach_disj_Kqc hreach1) (fun h => h.1.1.1 rfl)
              let P2 : V → Prop := fun t => Cb t ∨ Kqc t
              have j_b2_d2 : Join G P2 ctx.b₂ u :=
                ((jtb.mono fun _ h => .inl h).tail tbq (.inr (.refl (.inr rfl)))).trans ((Kqc_join ju).mono fun _ h => .inr h)
              have c_b2 : Can G (onSet P2 ⊞ single ctx.b₂ 2) (single ctx.d₂ 1) :=
                (go j_b2_d2 ud2 (by rintro (h | h); exact (sub _ h.last).1.2.2.1 rfl; exact (Kqc_od _ h).1.2.2.1 rfl)).more fun w => by
                  have := Tri.single_two ctx.b₂ w; simp only [addBoard]; omega
              have c_a2 : Can G (single ctx.a₂ 2 ⊞ single ctx.h₂ 1) (single ctx.d₂ 1) :=
                LeafFiveProof.can_half_door ctx.a₂h₂ ctx.hd₂
              have w2' : Can G (onSet P2 ⊞ single ctx.h₂ 1 ⊞ single ctx.b₂ 2 ⊞ single ctx.a₂ 2) (single r 1) :=
                (LeafFiveProof.can_join_door ctx.d₂r c_b2 c_a2).more fun w => by simp only [addBoard]; omega
              refine ctx.wins_of_split (fun w => ?_) w1' w2'
              have hle := ctx.le_E_parts (P₁ := O_good) (P₂ := fun t => P2 t ∨ t = ctx.h₂)
                (fun t ht => ht.1.1)
                (fun t ht => ht.elim (fun h => h.elim (fun c => (sub t c.last).1) (fun k => (Kqc_od t k).1))
                  (fun e => e ▸ ctx.h₂_od))
                (fun t ht h2 => h2.elim (fun p => p.elim (fun c => ht.1.2.1 c.last) ht.2) ht.1.2.2.1) w
              have hon : onSet P2 w + single ctx.h₂ 1 w ≤ onSet (fun t => P2 t ∨ t = ctx.h₂) w := by
                by_cases pw : P2 w
                · have nh : w ≠ ctx.h₂ := pw.elim (fun c => (sub _ c.last).2) (fun k => (Kqc_od _ k).2.2)
                  simp [onSet, single, pw, nh]
                · by_cases eh : w = ctx.h₂
                  · subst w; simp [onSet, single, pw]
                  · simp [onSet, single, pw, eh]
              simp only [addBoard] at *; omega
            · -- `h₁` does NOT reach `r` via `O_out`! Check `Rh1`: `N(Rh1) ⊆ {h₁, h₂}` and `a₁, b₁, x ∈ Rh1`!
              have exRh1 : ∀ a b, Rh1 a → G.adj a b → ¬ Rh1 b → b = ctx.h₁ ∨ b = ctx.h₂ := fun a b ha ab nb => by
                have nRb : ¬ R b := fun rb => nb ⟨rb, ha.2.elim fun w ⟨jw, wh1⟩ => ⟨w, ((Join.refl rb).tail (G.symm ab) ha.1).trans jw, wh1⟩⟩
                rcases ex a b ha.1 ab nRb with rfl | rfl | rfl
                · exact .inl rfl
                · exact .inr rfl
                · exact absurd ⟨a, ha, ab⟩ rh1_q
              rcases reach_two_or_cut (R := Rh1) (a := ctx.a₁) (b := ctx.b₁) (t := ctx.h₂)
                  ha1_Rh1 hb1_Rh1 (fun h => (sub _ h.1).2 rfl) with send2 | ⟨X1, hX1Rh, hX1nh2, hX1cases⟩
              · -- `a₁, b₁` send `2` to `h₂` inside `Rh1` (disjoint from `Cb ∪ Kqc ∪ O_good`)!
                -- Additive on `h₂`: `h₂` receives `2` from `a₁, b₁` → sends `1` to `d₂`, PLUS `b₂ → Cb → Kqc → d₂(1)` = second delivery!
                -- While `a₂(2) + h₂(1) → h₂(2) → Q₂ → r` = first delivery!
                let P2 : V → Prop := fun t => Cb t ∨ Kqc t
                have j_b2_d2 : Join G P2 ctx.b₂ u :=
                  ((jtb.mono fun _ h => .inl h).tail tbq (.inr (.refl (.inr rfl)))).trans ((Kqc_join ju).mono fun _ h => .inr h)
                have c_b2 : Can G (onSet P2 ⊞ single ctx.b₂ 2) (single ctx.d₂ 1) :=
                  (go j_b2_d2 ud2 (by rintro (h | h); exact (sub _ h.last).1.2.2.1 rfl; exact (Kqc_od _ h).1.2.2.1 rfl)).more fun w => by
                    have := Tri.single_two ctx.b₂ w; simp only [addBoard]; omega
                have c_h2_d2 : Can G (onSet Rh1 ⊞ single ctx.a₁ 2 ⊞ single ctx.b₁ 2) (single ctx.d₂ 1) :=
                  send2.trans (Can.move ctx.hd₂)
                have w2' := LeafFiveProof.can_join_door ctx.d₂r c_b2 c_h2_d2
                refine ctx.wins_of_split (fun w => ?_) w1 w2'
                have hle := ctx.le_E_parts (P₁ := fun t => O_good t ∨ t = ctx.h₂) (P₂ := fun t => P2 t ∨ Rh1 t)
                  (fun t ht => ht.elim (fun h => h.1.1) (fun e => e ▸ ctx.h₂_od))
                  (fun t ht => ht.elim (fun p => p.elim (fun c => (sub t c.last).1) (fun k => (Kqc_od t k).1)) (fun r' => (sub t r'.1).1))
                  (fun t ht h2 => ht.elim
                    (fun h => h2.elim (fun p => p.elim (fun c => h.1.2.1 c.last) h.2) (fun r' => h.1.2.1 r'.1))
                    (fun e => h2.elim (fun p => p.elim (fun c => (sub t c.last).2 e) (fun k => (Kqc_od t k).2.2 e))
                      (fun r' => (sub t r'.1).2 e))) w
                have hon1 : onSet O_good w + single ctx.h₂ 1 w ≤ onSet (fun t => O_good t ∨ t = ctx.h₂) w := by
                  by_cases ow : O_good w
                  · simp [onSet, single, ow, ow.1.2.2.1]
                  · by_cases eh : w = ctx.h₂
                    · subst w; simp [onSet, single, ow]
                    · simp [onSet, single, ow, eh]
                have hon2 : onSet P2 w + onSet Rh1 w ≤ onSet (fun t => P2 t ∨ Rh1 t) w := by
                  by_cases pw : P2 w
                  · have nr1 : ¬ Rh1 w := pw.elim (nCb_Rh1 w) (fun k r' => (Kqc_od w k).2.1 r'.1)
                    simp [onSet, pw, nr1]
                  · by_cases rw1 : Rh1 w <;> simp [onSet, pw, rw1]
                simp only [addBoard] at *; omega
              · -- `X1 ⊆ Rh1`, `h₂ ∉ N(X1)`, `|Shell Rh1 X1| ≤ 1`: killed by `escape_of_three_pairs` with `Z = {d₁, d₂, h₁, h₂} ∪ Shell`!
                exfalso
                have hS1 : sites G (Shell G Rh1 X1) ≤ 1 := by rcases hX1cases with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
                obtain ⟨x₀, hx₀⟩ : ∃ x₀, X1 x₀ := by
                  rcases hX1cases with ⟨ha, _, _⟩ | ⟨ha | hb, _⟩
                  · exact ⟨_, ha⟩
                  · exact ⟨_, ha⟩
                  · exact ⟨_, hb⟩
                let Z : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ Shell G Rh1 X1 v
                have hZr : ¬ Z r := by
                  rintro (e | e | e | e | hs)
                  · exact ctx.d₁_ne_r e.symm
                  · exact ctx.d₂_ne_r e.symm
                  · exact ctx.h₁r e.symm
                  · exact ctx.h₂r e.symm
                  · exact nRr hs.2.1.1
                have hZ5 : sites G Z ≤ 5 := by
                  change sites G (fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ Shell G Rh1 X1 v) ≤ 5
                  have s1 := sites_or (G := G) (fun v => v = ctx.d₁) (fun v => v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ Shell G Rh1 X1 v)
                  have s2 := sites_or (G := G) (fun v => v = ctx.d₂) (fun v => v = ctx.h₁ ∨ v = ctx.h₂ ∨ Shell G Rh1 X1 v)
                  have s3 := sites_or (G := G) (fun v => v = ctx.h₁) (fun v => v = ctx.h₂ ∨ Shell G Rh1 X1 v)
                  have s4 := sites_or (G := G) (fun v => v = ctx.h₂) (Shell G Rh1 X1)
                  simp only [sites_eq] at s1 s2 s3 s4; omega
                obtain ⟨z, hz, ⟨u0, hu0, u0z⟩, hzr | ⟨v0, ov0, zv0, ⟨w0, jw0, w0r⟩⟩⟩ :=
                  escape_of_three_pairs ctx.up hZr hZ5 (fun v hv => ⟨(sub v (hX1Rh v hv).1).1.1, by
                    rintro (rfl | rfl | rfl | rfl | hs)
                    · exact (sub _ (hX1Rh _ hv).1).1.2.1 rfl
                    · exact (sub _ (hX1Rh _ hv).1).1.2.2.1 rfl
                    · exact (sub _ (hX1Rh _ hv).1).1.2.2.2 rfl
                    · exact (sub _ (hX1Rh _ hv).1).2 rfl
                    · exact hs.1 hv⟩) hx₀ fun a b ha ab nb => by
                    by_cases rb : Rh1 b
                    · exact .inr (.inr (.inr (.inr ⟨nb, rb, a, ha, ab⟩)))
                    · rcases exRh1 a b (hX1Rh a ha) ab rb with rfl | rfl
                      · exact .inr (.inr (.inl rfl))
                      · exact absurd ab (fun h => hX1nh2 a ctx.h₂ ha h rfl)
                · by_cases rz : Rh1 z
                  · exact hR_no_r z rz.1 hzr
                  · rcases exRh1 u0 z (hX1Rh u0 hu0) u0z rz with rfl | rfl
                    · exact ctx.h₁_nr hzr
                    · exact hX1nh2 u0 ctx.h₂ hu0 u0z rfl
                · by_cases rv : Rh1 v0
                  · have rw0 : Rh1 w0 := jw0.stay rv fun a b ha ab ob => Classical.byContradiction fun nb => by
                      rcases exRh1 a b ha ab nb with rfl | rfl
                      · exact ob.2 (.inr (.inr (.inl rfl)))
                      · exact ob.2 (.inr (.inr (.inr (.inl rfl))))
                    exact hR_no_r w0 rw0.1 w0r
                  · have nRz : ¬ Rh1 z := fun rz => by
                      rcases exRh1 z v0 rz zv0 rv with rfl | rfl
                      · exact ov0.2 (.inr (.inr (.inl rfl)))
                      · exact ov0.2 (.inr (.inr (.inr (.inl rfl))))
                    have zh1 : z = ctx.h₁ := (exRh1 u0 z (hX1Rh u0 hu0) u0z nRz).resolve_right fun e =>
                      hX1nh2 u0 ctx.h₂ hu0 (e ▸ u0z) rfl
                    rw [zh1] at zv0
                    -- Remember `q` is dead (`¬ hq_reach`) and `N(R \ Rh1) ⊆ {h₂, q}`!
                    -- Take the last visit of `jw0` to `R ∪ {q}`!
                    have nRw0 : ¬ R w0 := fun rw' => hR_no_r w0 rw' w0r
                    have nqw0 : w0 ≠ q := fun e => hq_reach (.inl (e ▸ w0r))
                    have oz_od : ∀ t, (t ≠ r ∧ ¬ Z t) → ctx.Od t ∧ t ≠ ctx.h₂ := fun t ⟨tr, nzt⟩ =>
                      ⟨⟨tr, fun e => nzt (.inl e), fun e => nzt (.inr (.inl e)), fun e => nzt (.inr (.inr (.inl e)))⟩,
                        fun e => nzt (.inr (.inr (.inr (.inl e))))⟩
                    rcases jw0.suffix_out (P := fun t => R t ∨ t = q) (not_or.2 ⟨nRw0, nqw0⟩) with ⟨nrv, j'⟩ | ⟨p, c, _, hp, pc, jc⟩
                    · exact h1_esc ⟨v0, ⟨(oz_od v0 ov0).1, fun rv' => nrv (.inl rv'), (oz_od v0 ov0).2, fun e => nrv (.inr e)⟩,
                        zv0, ⟨w0, j'.mono fun t ht => ⟨(oz_od t ht.1).1, fun rt => ht.2 (.inl rt),
                          (oz_od t ht.1).2, fun e => ht.2 (.inr e)⟩, w0r⟩⟩
                    · have pq : p = q := by
                        rcases hp with rp | hpq
                        · rcases ex p c rp pc (fun rc => jc.first.2 (.inl rc)) with ec | ec | ec
                          · exact absurd (ec ▸ (.inr (.inr (.inl rfl)) : Z ctx.h₁)) jc.first.1.2
                          · exact absurd (ec ▸ (.inr (.inr (.inr (.inl rfl))) : Z ctx.h₂)) jc.first.1.2
                          · exact absurd (ec ▸ (.inr rfl : R q ∨ q = q)) jc.first.2
                        · exact hpq
                      rw [pq] at pc
                      exact hq_reach (.inr ⟨c, ⟨(oz_od c jc.first.1).1, fun rc => jc.first.2 (.inl rc),
                        (oz_od c jc.first.1).2, fun e => jc.first.2 (.inr e)⟩, pc,
                        ⟨w0, jc.mono fun t ht => ⟨(oz_od t ht.1).1, fun rt => ht.2 (.inl rt),
                          (oz_od t ht.1).2, fun e => ht.2 (.inr e)⟩, w0r⟩⟩)
          -- Case A5: `Kqc` touches NONE of `h₁, d₁, d₂` and `Rh1` does NOT touch `q` → `N(Kqc ∪ (R \ Rh1)) ⊆ {h₂}`!
          · exfalso
            let Uq : V → Prop := fun t => Kqc t ∨ (R t ∧ ¬ Rh1 t)
            refine ctx.no_one_exit (W := Uq) (x₀ := ctx.b₂) (u := ctx.h₂) (.inr ⟨hb₂, nCb_Rh1 ctx.b₂ (.refl hb₂)⟩)
              (by rintro (k | ⟨hr, _⟩); exact (Kqc_od r k).1.1 rfl; exact nRr hr) ctx.h₂r fun a b ha ab nb => ?_
            rcases ha with ka | ⟨ra, nra⟩
            · by_cases ob : Oq b
              · exact absurd (.inl (ka.tail ab ob)) nb
              · by_cases rb : R b
                · exfalso
                  have rhb : Rh1 b := Classical.byContradiction fun h => nb (.inr ⟨rb, h⟩)
                  have aq : a = q := Classical.byContradiction fun naq => by
                    have oa : O_out a := ka.last.resolve_right naq
                    rcases ex b a rb (G.symm ab) oa.2.1 with e | e | e
                    · exact oa.1.2.2.2 e
                    · exact oa.2.2.1 e
                    · exact naq e
                  exact rh1_q ⟨b, rhb, aq ▸ G.symm ab⟩
                · by_cases bh2 : b = ctx.h₂
                  · exact bh2
                  · exfalso
                    have br : b ≠ r := fun e => Kqc_no_r a ka (e ▸ ab)
                    have bd1 : b ≠ ctx.d₁ := fun e => kqc_d1 ⟨a, ka, e ▸ ab⟩
                    have bd2 : b ≠ ctx.d₂ := fun e => kqc_d2 ⟨a, ka, e ▸ ab⟩
                    have bh1 : b ≠ ctx.h₁ := fun e => kqc_h1 ⟨a, ka, e ▸ ab⟩
                    have bq : b ≠ q := fun e => ob (.inr e)
                    exact ob (.inl ⟨⟨br, bd1, bd2, bh1⟩, rb, bh2, bq⟩)
            · by_cases rb : R b
              · exfalso
                have rhb : Rh1 b := Classical.byContradiction fun h => nb (.inr ⟨rb, h⟩)
                obtain ⟨_, w, jw, wh1⟩ := rhb
                exact nra ⟨ra, w, ((Join.refl ra).tail ab rb).trans jw, wh1⟩
              · rcases ex a b ra ab rb with rfl | rfl | rfl
                · exact absurd ⟨ra, a, .refl ra, ab⟩ nra
                · rfl
                · exact absurd (.inl (.refl (.inr rfl))) nb
      -- Subcase B: `¬ h2_esc` (and `¬ hq_reach`)!
      -- By `escape_of_three_pairs` on `R, Z = {d₁, d₂, h₁, h₂, q}`, `h₁` MUST reach `r` via `O_out`!
      · have h1_esc : ∃ v, O_out v ∧ G.adj ctx.h₁ v ∧ ReachR G r O_out v := by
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
          obtain ⟨z, hz, ⟨u, hu, uz⟩, hzr | ⟨v, ov, zv, ⟨w, jw, wr⟩⟩⟩ :=
            escape_of_three_pairs ctx.up hZr hZ5 (fun v hv => ⟨(sub v hv).1.1, by
              rintro (rfl | rfl | rfl | rfl | rfl)
              · exact (sub _ hv).1.2.1 rfl
              · exact (sub _ hv).1.2.2.1 rfl
              · exact (sub _ hv).1.2.2.2 rfl
              · exact (sub _ hv).2 rfl
              · exact nRq hv⟩) ha₁ fun a b ha ab nb => by
              rcases ex a b ha ab nb with rfl | rfl | rfl
              · exact .inr (.inr (.inl rfl))
              · exact .inr (.inr (.inr (.inl rfl)))
              · exact .inr (.inr (.inr (.inr rfl)))
          · exfalso
            have nRz : ¬ R z := fun rz => by
              rcases hz with rfl | rfl | rfl | rfl | rfl
              · exact (sub _ rz).1.2.1 rfl
              · exact (sub _ rz).1.2.2.1 rfl
              · exact (sub _ rz).1.2.2.2 rfl
              · exact (sub _ rz).2 rfl
              · exact nRq rz
            rcases ex u z hu uz nRz with rfl | rfl | rfl
            · exact ctx.h₁_nr hzr
            · exact ctx.h₂_nr hzr
            · exact hq_reach (.inl hzr)
          · have nRz : ¬ R z := fun rz => by
              rcases hz with rfl | rfl | rfl | rfl | rfl
              · exact (sub _ rz).1.2.1 rfl
              · exact (sub _ rz).1.2.2.1 rfl
              · exact (sub _ rz).1.2.2.2 rfl
              · exact (sub _ rz).2 rfl
              · exact nRq rz
            have nRw : ¬ R w := fun rw' => hR_no_r w rw' wr
            have oz_out : ∀ t, (t ≠ r ∧ ¬ Z t) → ¬ R t → O_out t := fun t ⟨tr, nzt⟩ nrt =>
              ⟨⟨tr, fun e => nzt (.inl e), fun e => nzt (.inr (.inl e)), fun e => nzt (.inr (.inr (.inl e)))⟩,
                nrt, fun e => nzt (.inr (.inr (.inr (.inl e)))), fun e => nzt (.inr (.inr (.inr (.inr e))))⟩
            rcases jw.suffix_out nRw with ⟨nrv, j'⟩ | ⟨p, c, _, hp, pc, jc⟩
            · have hrv : ReachR G r O_out v := ⟨w, j'.mono fun t ht => oz_out t ht.1 ht.2, wr⟩
              rcases ex u z hu uz nRz with rfl | rfl | rfl
              · exact ⟨v, oz_out v ov nrv, zv, hrv⟩
              · exact absurd ⟨v, oz_out v ov nrv, zv, hrv⟩ h2_esc
              · exact absurd (.inr ⟨v, oz_out v ov nrv, zv, hrv⟩) hq_reach
            · exfalso
              rcases ex p c hp pc jc.first.2 with rfl | rfl | rfl
              · exact jc.first.1.2 (.inr (.inr (.inl rfl)))
              · exact jc.first.1.2 (.inr (.inr (.inr (.inl rfl))))
              · exact jc.first.1.2 (.inr (.inr (.inr (.inr rfl))))
        obtain ⟨v1, ov1, hv1, hreach1⟩ := h1_esc
        have hreach1_g := reach_disj_Kqc hreach1
        have w1 := ctx.win_h₁_path ctx.a₁h₁ ctx.b₁h₁ hv1 hreach1_g (fun h => h.1.1.1 rfl)
        let Cx : V → Prop := fun t => Join G R ctx.x t
        by_cases x_h2 : ∃ t, Cx t ∧ G.adj t ctx.h₂
        · obtain ⟨t, jt, th₂⟩ := x_h2
          have w2 := ctx.win_h₂_three jt th₂ (fun h => (sub _ h).2 rfl)
          refine ctx.wins_of_split (fun w => ?_) w1 w2
          have hle := ctx.le_E_parts (P₁ := O_good) (P₂ := fun t => R t ∨ t = ctx.h₂)
            (fun t ht => ht.1.1) (fun t ht => ht.elim (fun h => (sub t h).1) (fun e => e ▸ ctx.h₂_od))
            (fun t ht h2 => h2.elim ht.1.2.1 ht.1.2.2.1) w
          have hon : onSet R w + single ctx.h₂ 1 w ≤ onSet (fun t => R t ∨ t = ctx.h₂) w := by
            by_cases rw' : R w
            · simp [onSet, single, rw', (sub w rw').2]
            · by_cases eh : w = ctx.h₂
              · subst w; simp [onSet, single, rw']
              · simp [onSet, single, rw', eh]
          simp only [addBoard] at *; omega
        · have exCx : ∀ a b, Cx a → G.adj a b → ¬ Cx b → b = ctx.h₁ ∨ b = q := fun a b ha ab nb => by
            have nRb : ¬ R b := fun rb => nb (ha.tail ab rb)
            rcases ex a b ha.last ab nRb with rfl | rfl | rfl
            · exact .inl rfl
            · exact absurd ⟨a, ha, ab⟩ x_h2
            · exact .inr rfl
          obtain ⟨tx, jtx, txq⟩ := cut_two_reach ctx.conn (Join.refl hx) (fun j => nRr j.last) ctx.h₁r
            (fun a b ha ab nb => (exCx a b ha ab nb).symm)
          let Rh2 : V → Prop := fun t => R t ∧ ∃ w, Join G R t w ∧ G.adj w ctx.h₂
          have ha2_Rh2 : Rh2 ctx.a₂ := ⟨ha₂, ctx.a₂, .refl ha₂, ctx.a₂h₂⟩
          have hb2_Rh2 : Rh2 ctx.b₂ := ⟨hb₂, ctx.b₂, .refl hb₂, ctx.b₂h₂⟩
          have nCx_Rh2 : ∀ t, Cx t → ¬ Rh2 t := fun t ht ⟨_, w, jw, wh2⟩ => x_h2 ⟨w, ht.trans jw, wh2⟩
          -- Case B1: `Rh2` touches `q`!
          by_cases rh2_q : ∃ u, Rh2 u ∧ G.adj u q
          · obtain ⟨u, ⟨ru, t2, jt2, t2h2⟩, uq⟩ := rh2_q
            let P2 : V → Prop := fun t => R t ∨ t = q
            have j_x_h2 : Join G P2 ctx.x t2 :=
              ((jtx.mono fun _ h => .inl h.last).tail txq (.inr rfl)).tail (G.symm uq) (.inl ru) |>.trans
                (jt2.mono fun _ h => .inl h)
            have w2 := ctx.win_h₂_three j_x_h2 t2h2 (by rintro (h | e); exact (sub _ h).2 rfl; exact q_nh₂ e.symm)
            refine ctx.wins_of_split (fun w => ?_) w1 w2
            have hle := ctx.le_E_parts (P₁ := O_good) (P₂ := fun t => P2 t ∨ t = ctx.h₂)
              (fun t ht => ht.1.1)
              (fun t ht => ht.elim (fun p => p.elim (fun h => (sub t h).1) (fun e => e ▸ q_od)) (fun e => e ▸ ctx.h₂_od))
              (fun t ht h2 => h2.elim (fun p => p.elim ht.1.2.1 ht.1.2.2.2) ht.1.2.2.1) w
            have hon : onSet P2 w + single ctx.h₂ 1 w ≤ onSet (fun t => P2 t ∨ t = ctx.h₂) w := by
              by_cases pw : P2 w
              · have nh : w ≠ ctx.h₂ := pw.elim (fun h => (sub _ h).2) (fun e => e ▸ q_nh₂)
                simp [onSet, single, pw, nh]
              · by_cases eh : w = ctx.h₂
                · subst w; simp [onSet, single, pw]
                · simp [onSet, single, pw, eh]
            simp only [addBoard] at *; omega
          -- Case B2: `Kqc` touches `h₂`!
          by_cases kqc_h2 : ∃ u, Kqc u ∧ G.adj u ctx.h₂
          · obtain ⟨u, ju, uh2⟩ := kqc_h2
            let P2 : V → Prop := fun t => Cx t ∨ Kqc t
            have j_x_h2 : Join G P2 ctx.x u :=
              ((jtx.mono fun _ h => .inl h).tail txq (.inr (.refl (.inr rfl)))).trans ((Kqc_join ju).mono fun _ h => .inr h)
            have w2 := ctx.win_h₂_three j_x_h2 uh2 (by rintro (h | h); exact (sub _ h.last).2 rfl; exact (Kqc_od _ h).2.2 rfl)
            refine ctx.wins_of_split (fun w => ?_) w1 w2
            have hle := ctx.le_E_parts (P₁ := O_good) (P₂ := fun t => P2 t ∨ t = ctx.h₂)
              (fun t ht => ht.1.1)
              (fun t ht => ht.elim (fun p => p.elim (fun c => (sub t c.last).1) (fun k => (Kqc_od t k).1)) (fun e => e ▸ ctx.h₂_od))
              (fun t ht h2 => h2.elim (fun p => p.elim (fun c => ht.1.2.1 c.last) ht.2) ht.1.2.2.1) w
            have hon : onSet P2 w + single ctx.h₂ 1 w ≤ onSet (fun t => P2 t ∨ t = ctx.h₂) w := by
              by_cases pw : P2 w
              · have nh : w ≠ ctx.h₂ := pw.elim (fun c => (sub _ c.last).2) (fun k => (Kqc_od _ k).2.2)
                simp [onSet, single, pw, nh]
              · by_cases eh : w = ctx.h₂
                · subst w; simp [onSet, single, pw]
                · simp [onSet, single, pw, eh]
            simp only [addBoard] at *; omega
          -- Case B3: `Kqc` touches `d₂`!
          by_cases kqc_d2 : ∃ u, Kqc u ∧ G.adj u ctx.d₂
          · obtain ⟨u, ju, ud2⟩ := kqc_d2
            let P2 : V → Prop := fun t => Cx t ∨ Kqc t
            have j_x_d2 : Join G P2 ctx.x u :=
              ((jtx.mono fun _ h => .inl h).tail txq (.inr (.refl (.inr rfl)))).trans ((Kqc_join ju).mono fun _ h => .inr h)
            have c_x : Can G (onSet P2 ⊞ single ctx.x 2) (single ctx.d₂ 1) :=
              (go j_x_d2 ud2 (by rintro (h | h); exact (sub _ h.last).1.2.2.1 rfl; exact (Kqc_od _ h).1.2.2.1 rfl)).more fun w => by
                have := Tri.single_two ctx.x w; simp only [addBoard]; omega
            have c_a2 : Can G (single ctx.a₂ 2 ⊞ single ctx.h₂ 1) (single ctx.d₂ 1) :=
              LeafFiveProof.can_half_door ctx.a₂h₂ ctx.hd₂
            have w2 : Can G (onSet P2 ⊞ single ctx.h₂ 1 ⊞ single ctx.x 2 ⊞ single ctx.a₂ 2) (single r 1) :=
              (LeafFiveProof.can_join_door ctx.d₂r c_x c_a2).more fun w => by simp only [addBoard]; omega
            refine ctx.wins_of_split (fun w => ?_) w1 w2
            have hle := ctx.le_E_parts (P₁ := O_good) (P₂ := fun t => P2 t ∨ t = ctx.h₂)
              (fun t ht => ht.1.1)
              (fun t ht => ht.elim (fun p => p.elim (fun c => (sub t c.last).1) (fun k => (Kqc_od t k).1)) (fun e => e ▸ ctx.h₂_od))
              (fun t ht h2 => h2.elim (fun p => p.elim (fun c => ht.1.2.1 c.last) ht.2) ht.1.2.2.1) w
            have hon : onSet P2 w + single ctx.h₂ 1 w ≤ onSet (fun t => P2 t ∨ t = ctx.h₂) w := by
              by_cases pw : P2 w
              · have nh : w ≠ ctx.h₂ := pw.elim (fun c => (sub _ c.last).2) (fun k => (Kqc_od _ k).2.2)
                simp [onSet, single, pw, nh]
              · by_cases eh : w = ctx.h₂
                · subst w; simp [onSet, single, pw]
                · simp [onSet, single, pw, eh]
            simp only [addBoard] at *; omega
          -- Case B4: `Kqc` touches `d₁`!
          by_cases kqc_d1 : ∃ u, Kqc u ∧ G.adj u ctx.d₁
          · obtain ⟨u, ju, ud1⟩ := kqc_d1
            have exRh2 : ∀ a b, Rh2 a → G.adj a b → ¬ Rh2 b → b = ctx.h₁ ∨ b = ctx.h₂ := fun a b ha ab nb => by
              have nRb : ¬ R b := fun rb => nb ⟨rb, ha.2.elim fun w ⟨jw, wh2⟩ => ⟨w, ((Join.refl rb).tail (G.symm ab) ha.1).trans jw, wh2⟩⟩
              rcases ex a b ha.1 ab nRb with rfl | rfl | rfl
              · exact .inl rfl
              · exact .inr rfl
              · exact absurd ⟨a, ha, ab⟩ rh2_q
            rcases reach_two_or_cut (R := Rh2) (a := ctx.a₂) (b := ctx.b₂) (t := ctx.h₁)
                ha2_Rh2 hb2_Rh2 (fun h => (sub _ h.1).1.2.2.2 rfl) with send2 | ⟨X2, hX2Rh, hX2nh1, hX2cases⟩
            · let P2 : V → Prop := fun t => Cx t ∨ Kqc t
              have j_x_d1 : Join G P2 ctx.x u :=
                ((jtx.mono fun _ h => .inl h).tail txq (.inr (.refl (.inr rfl)))).trans ((Kqc_join ju).mono fun _ h => .inr h)
              have c_x : Can G (onSet P2 ⊞ single ctx.x 2) (single ctx.d₁ 1) :=
                (go j_x_d1 ud1 (by rintro (h | h); exact (sub _ h.last).1.2.1 rfl; exact (Kqc_od _ h).1.2.1 rfl)).more fun w => by
                  have := Tri.single_two ctx.x w; simp only [addBoard]; omega
              have c_h1_d1 : Can G (onSet Rh2 ⊞ single ctx.a₂ 2 ⊞ single ctx.b₂ 2) (single ctx.d₁ 1) :=
                send2.trans (Can.move ctx.hd₁)
              have w2 := LeafFiveProof.can_join_door ctx.d₁r c_x c_h1_d1
              refine ctx.wins_of_split (fun w => ?_) w1 w2
              have hle := ctx.le_E_parts (P₁ := O_good) (P₂ := fun t => P2 t ∨ Rh2 t)
                (fun t ht => ht.1.1)
                (fun t ht => ht.elim (fun p => p.elim (fun c => (sub t c.last).1) (fun k => (Kqc_od t k).1)) (fun r' => (sub t r'.1).1))
                (fun t ht h2 => h2.elim (fun p => p.elim (fun c => ht.1.2.1 c.last) ht.2) (fun r' => ht.1.2.1 r'.1)) w
              have hon2 : onSet P2 w + onSet Rh2 w ≤ onSet (fun t => P2 t ∨ Rh2 t) w := by
                by_cases pw : P2 w
                · have nr2 : ¬ Rh2 w := pw.elim (nCx_Rh2 w) (fun k r' => (Kqc_od w k).2.1 r'.1)
                  simp [onSet, pw, nr2]
                · by_cases rw2 : Rh2 w <;> simp [onSet, pw, rw2]
              simp only [addBoard] at *; omega
            · exfalso
              have hS1 : sites G (Shell G Rh2 X2) ≤ 1 := by rcases hX2cases with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
              obtain ⟨x₀, hx₀⟩ : ∃ x₀, X2 x₀ := by
                rcases hX2cases with ⟨ha, _, _⟩ | ⟨ha | hb, _⟩
                · exact ⟨_, ha⟩
                · exact ⟨_, ha⟩
                · exact ⟨_, hb⟩
              let Z : V → Prop := fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ Shell G Rh2 X2 v
              have hZr : ¬ Z r := by
                rintro (e | e | e | e | hs)
                · exact ctx.d₁_ne_r e.symm
                · exact ctx.d₂_ne_r e.symm
                · exact ctx.h₁r e.symm
                · exact ctx.h₂r e.symm
                · exact nRr hs.2.1.1
              have hZ5 : sites G Z ≤ 5 := by
                change sites G (fun v => v = ctx.d₁ ∨ v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ Shell G Rh2 X2 v) ≤ 5
                have s1 := sites_or (G := G) (fun v => v = ctx.d₁) (fun v => v = ctx.d₂ ∨ v = ctx.h₁ ∨ v = ctx.h₂ ∨ Shell G Rh2 X2 v)
                have s2 := sites_or (G := G) (fun v => v = ctx.d₂) (fun v => v = ctx.h₁ ∨ v = ctx.h₂ ∨ Shell G Rh2 X2 v)
                have s3 := sites_or (G := G) (fun v => v = ctx.h₁) (fun v => v = ctx.h₂ ∨ Shell G Rh2 X2 v)
                have s4 := sites_or (G := G) (fun v => v = ctx.h₂) (Shell G Rh2 X2)
                simp only [sites_eq] at s1 s2 s3 s4; omega
              obtain ⟨z, hz, ⟨u0, hu0, u0z⟩, hzr | ⟨v0, ov0, zv0, ⟨w0, jw0, w0r⟩⟩⟩ :=
                escape_of_three_pairs ctx.up hZr hZ5 (fun v hv => ⟨(sub v (hX2Rh v hv).1).1.1, by
                  rintro (rfl | rfl | rfl | rfl | hs)
                  · exact (sub _ (hX2Rh _ hv).1).1.2.1 rfl
                  · exact (sub _ (hX2Rh _ hv).1).1.2.2.1 rfl
                  · exact (sub _ (hX2Rh _ hv).1).1.2.2.2 rfl
                  · exact (sub _ (hX2Rh _ hv).1).2 rfl
                  · exact hs.1 hv⟩) hx₀ fun a b ha ab nb => by
                  by_cases rb : Rh2 b
                  · exact .inr (.inr (.inr (.inr ⟨nb, rb, a, ha, ab⟩)))
                  · rcases exRh2 a b (hX2Rh a ha) ab rb with rfl | rfl
                    · exact absurd ab (fun h => hX2nh1 a ctx.h₁ ha h rfl)
                    · exact .inr (.inr (.inr (.inl rfl)))
              · by_cases rz : Rh2 z
                · exact hR_no_r z rz.1 hzr
                · rcases exRh2 u0 z (hX2Rh u0 hu0) u0z rz with rfl | rfl
                  · exact hX2nh1 u0 ctx.h₁ hu0 u0z rfl
                  · exact ctx.h₂_nr hzr
              · by_cases rv : Rh2 v0
                · have rw0 : Rh2 w0 := jw0.stay rv fun a b ha ab ob => Classical.byContradiction fun nb => by
                    rcases exRh2 a b ha ab nb with rfl | rfl
                    · exact ob.2 (.inr (.inr (.inl rfl)))
                    · exact ob.2 (.inr (.inr (.inr (.inl rfl))))
                  exact hR_no_r w0 rw0.1 w0r
                · have nRz : ¬ Rh2 z := fun rz => by
                    rcases exRh2 z v0 rz zv0 rv with rfl | rfl
                    · exact ov0.2 (.inr (.inr (.inl rfl)))
                    · exact ov0.2 (.inr (.inr (.inr (.inl rfl))))
                  have zh2 : z = ctx.h₂ := (exRh2 u0 z (hX2Rh u0 hu0) u0z nRz).resolve_left fun e =>
                    hX2nh1 u0 ctx.h₁ hu0 (e ▸ u0z) rfl
                  rw [zh2] at zv0
                  have nRw0 : ¬ R w0 := fun rw' => hR_no_r w0 rw' w0r
                  have nqw0 : w0 ≠ q := fun e => hq_reach (.inl (e ▸ w0r))
                  have oz_od : ∀ t, (t ≠ r ∧ ¬ Z t) → ctx.Od t ∧ t ≠ ctx.h₂ := fun t ⟨tr, nzt⟩ =>
                    ⟨⟨tr, fun e => nzt (.inl e), fun e => nzt (.inr (.inl e)), fun e => nzt (.inr (.inr (.inl e)))⟩,
                      fun e => nzt (.inr (.inr (.inr (.inl e))))⟩
                  rcases jw0.suffix_out (P := fun t => R t ∨ t = q) (not_or.2 ⟨nRw0, nqw0⟩) with ⟨nrv, j'⟩ | ⟨p, c, _, hp, pc, jc⟩
                  · exact h2_esc ⟨v0, ⟨(oz_od v0 ov0).1, fun rv' => nrv (.inl rv'), (oz_od v0 ov0).2, fun e => nrv (.inr e)⟩,
                      zv0, ⟨w0, j'.mono fun t ht => ⟨(oz_od t ht.1).1, fun rt => ht.2 (.inl rt),
                        (oz_od t ht.1).2, fun e => ht.2 (.inr e)⟩, w0r⟩⟩
                  · have pq : p = q := by
                      rcases hp with rp | hpq
                      · rcases ex p c rp pc (fun rc => jc.first.2 (.inl rc)) with ec | ec | ec
                        · exact absurd (ec ▸ (.inr (.inr (.inl rfl)) : Z ctx.h₁)) jc.first.1.2
                        · exact absurd (ec ▸ (.inr (.inr (.inr (.inl rfl))) : Z ctx.h₂)) jc.first.1.2
                        · exact absurd (ec ▸ (.inr rfl : R q ∨ q = q)) jc.first.2
                      · exact hpq
                    rw [pq] at pc
                    exact hq_reach (.inr ⟨c, ⟨(oz_od c jc.first.1).1, fun rc => jc.first.2 (.inl rc),
                      (oz_od c jc.first.1).2, fun e => jc.first.2 (.inr e)⟩, pc,
                      ⟨w0, jc.mono fun t ht => ⟨(oz_od t ht.1).1, fun rt => ht.2 (.inl rt),
                        (oz_od t ht.1).2, fun e => ht.2 (.inr e)⟩, w0r⟩⟩)
          -- Case B5: `Kqc` touches NONE of `h₂, d₁, d₂` and `Rh2` does NOT touch `q` → `N(Kqc ∪ (R \ Rh2)) ⊆ {h₁}`!
          · exfalso
            let Uq : V → Prop := fun t => Kqc t ∨ (R t ∧ ¬ Rh2 t)
            refine ctx.no_one_exit (W := Uq) (x₀ := ctx.x) (u := ctx.h₁) (.inr ⟨hx, nCx_Rh2 ctx.x (.refl hx)⟩)
              (by rintro (k | ⟨hr, _⟩); exact (Kqc_od r k).1.1 rfl; exact nRr hr) ctx.h₁r fun a b ha ab nb => ?_
            rcases ha with ka | ⟨ra, nra⟩
            · by_cases ob : Oq b
              · exact absurd (.inl (ka.tail ab ob)) nb
              · by_cases rb : R b
                · exfalso
                  have rhb : Rh2 b := Classical.byContradiction fun h => nb (.inr ⟨rb, h⟩)
                  have aq : a = q := Classical.byContradiction fun naq => by
                    have oa : O_out a := ka.last.resolve_right naq
                    rcases ex b a rb (G.symm ab) oa.2.1 with e | e | e
                    · exact oa.1.2.2.2 e
                    · exact oa.2.2.1 e
                    · exact naq e
                  exact rh2_q ⟨b, rhb, aq ▸ G.symm ab⟩
                · by_cases bh1 : b = ctx.h₁
                  · exact bh1
                  · exfalso
                    have br : b ≠ r := fun e => Kqc_no_r a ka (e ▸ ab)
                    have bd1 : b ≠ ctx.d₁ := fun e => kqc_d1 ⟨a, ka, e ▸ ab⟩
                    have bd2 : b ≠ ctx.d₂ := fun e => kqc_d2 ⟨a, ka, e ▸ ab⟩
                    have bh2 : b ≠ ctx.h₂ := fun e => kqc_h2 ⟨a, ka, e ▸ ab⟩
                    have bq : b ≠ q := fun e => ob (.inr e)
                    exact ob (.inl ⟨⟨br, bd1, bd2, bh1⟩, rb, bh2, bq⟩)
            · by_cases rb : R b
              · exfalso
                have rhb : Rh2 b := Classical.byContradiction fun h => nb (.inr ⟨rb, h⟩)
                obtain ⟨_, w, jw, wh2⟩ := rhb
                exact nra ⟨ra, w, ((Join.refl ra).tail ab rb).trans jw, wh2⟩
              · rcases ex a b ra ab rb with rfl | rfl | rfl
                · rfl
                · exact absurd ⟨ra, a, .refl ra, ab⟩ nra
                · exact absurd (.inl (.refl (.inr rfl))) nb

/-- **Main theorem for Case B3 (`five_empty_hub`):** Every `EmptyHubCtx` delivers 2 pebbles to `r`! -/
theorem delivers_two (ctx : EmptyHubCtx G r E) : Delivers G E r 2 := by
  classical
  let Sink : V → Prop := fun v => v = r ∨ v = ctx.h₁ ∨ v = ctx.d₁ ∨ v = ctx.d₂ ∨ (G.adj v r ∧ 1 ≤ E v)
  let Pass : V → Prop := fun v => ctx.Od v ∧ ¬ Sink v
  have hsup0 : ∀ v, Sink v → ctx.sup v = 0 := by
    rintro v (rfl | rfl | rfl | rfl | ⟨vr, _⟩)
    · exact Classical.byContradiction fun h => (ctx.pair_od (by omega)).1.1 rfl
    · exact Classical.byContradiction fun h => (ctx.pair_od (by omega)).1.2.2.2 rfl
    · exact Classical.byContradiction fun h => (ctx.pair_od (by omega)).1.2.1 rfl
    · exact Classical.byContradiction fun h => (ctx.pair_od (by omega)).1.2.2.1 rfl
    · exact ctx.sup_zero_of_adj_r vr
  rcases menger_empty_hub (Pass := Pass) ctx.hd₁ ctx.d₁r ctx.d₂r ctx.h₁r ctx.d₁_ne_r ctx.d₂_ne_r
      ctx.h₁_ne_d₁ ctx.h₁d₂ ctx.d₁₂ Sink (fun _ => Iff.rfl) hsup0
      (fun v hv => by
        have hov : ctx.Od v := ⟨fun e => hv (.inl e), fun e => hv (.inr (.inr (.inl e))),
          fun e => hv (.inr (.inr (.inr (.inl e)))), fun e => hv (.inr (.inl e))⟩
        rw [if_pos ⟨hov, hv⟩]; exact ctx.le_E_of_od hov) with win | ⟨R, nR, small⟩
  · exact win
  · have hR_od : ∀ v, R v → ctx.Od v := fun v hv =>
      ⟨fun e => nR v hv (.inl e), fun e => nR v hv (.inr (.inr (.inl e))),
       fun e => nR v hv (.inr (.inr (.inr (.inl e)))), fun e => nR v hv (.inr (.inl e))⟩
    have nRr : ¬ R r := fun h => nR r h (.inl rfl)
    have nRh1 : ¬ R ctx.h₁ := fun h => nR ctx.h₁ h (.inr (.inl rfl))
    have nRd1 : ¬ R ctx.d₁ := fun h => nR ctx.d₁ h (.inr (.inr (.inl rfl)))
    have nRd2 : ¬ R ctx.d₂ := fun h => nR ctx.d₂ h (.inr (.inr (.inr (.inl rfl))))
    have hsup_eq := ctx.sup_out_eq R
    let Cost : V → Nat := fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then
      (if Sink w then (if w = r ∨ w = ctx.h₁ ∨ w = ctx.d₂ then 2 else 1) else if Pass w then 1 else 0) else 0
    have hsmall : total G.verts (fun v => if ¬ R v then ctx.sup v else 0) + total G.verts Cost ≤ 4 :=
      add_lt_of_eq
        (total_congr fun v _ => by by_cases c : ¬ R v <;> simp [c])
        (total_congr fun w _ => by
          dsimp only [Cost]
          by_cases c1 : ¬ R w ∧ ∃ u, R u ∧ G.adj u w
          · rw [if_pos c1, if_pos c1]
            by_cases c2 : Sink w
            · rw [if_pos c2, if_pos c2]
            · rw [if_neg c2, if_neg c2]
              by_cases c3 : Pass w <;> simp [c3]
          · rw [if_neg c1, if_neg c1]) small
    -- Every neighbor `w ∉ R` of `R` has `Cost w ≥ 1` (ZERO free exits!)
    have hCost_pos : ∀ w, ¬ R w → (∃ u, R u ∧ G.adj u w) → 1 ≤ Cost w := fun w nw hex => by
      dsimp only [Cost]; rw [if_pos ⟨nw, hex⟩]
      by_cases sw : Sink w
      · rw [if_pos sw]; split <;> omega
      · rw [if_neg sw]
        have ow : ctx.Od w := ⟨fun e => sw (.inl e), fun e => sw (.inr (.inr (.inl e))),
          fun e => sw (.inr (.inr (.inr (.inl e)))), fun e => sw (.inr (.inl e))⟩
        rw [if_pos ⟨ow, sw⟩]; omega
    -- `h₁` MUST be in `N(R)`! (Else `a₁, b₁, x ∉ R` costs 3, so `total Cost ≤ 1` → `|N(R)| ≤ 1`, impossible!)
    have hh1N : ∃ u, R u ∧ G.adj u ctx.h₁ := Classical.byContradiction fun nh1 => by
      have na1 : ¬ R ctx.a₁ := fun h => nh1 ⟨ctx.a₁, h, ctx.a₁h₁⟩
      have nb1 : ¬ R ctx.b₁ := fun h => nh1 ⟨ctx.b₁, h, ctx.b₁h₁⟩
      have nx : ¬ R ctx.x := fun h => nh1 ⟨ctx.x, h, ctx.xh₁⟩
      rw [if_pos na1, if_pos nb1, if_pos nx] at hsup_eq
      have hC1 : total G.verts Cost ≤ 1 := by omega
      have hhas : R ctx.a₂ ∨ R ctx.b₂ := by
        by_cases h1 : R ctx.a₂
        · exact .inl h1
        · by_cases h2 : R ctx.b₂
          · exact .inr h2
          · rw [if_pos h1, if_pos h2] at hsup_eq; omega
      obtain ⟨x₀, hx₀⟩ : ∃ x₀, R x₀ := hhas.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
      -- Since `R` has `¬ R r` and `total Cost ≤ 1`, `N(R)` has size `≤ 1` and `r ∉ N(R)` (since `Cost r = 2`)!
      have nrN : ¬ ∃ u, R u ∧ G.adj u r := fun hrN => by
        have h1 := le_total_of_mem (f := Cost) (G.complete r)
        have h2 : Cost r = 2 := by dsimp only [Cost]; rw [if_pos ⟨nRr, hrN⟩, if_pos (Or.inl rfl : Sink r), if_pos (.inl rfl)]
        omega
      let NR : V → Prop := fun w => ¬ R w ∧ ∃ u, R u ∧ G.adj u w
      have hNR1 : sites G NR ≤ 1 := Nat.le_trans (total_le_total fun w _ => by
        by_cases hw : NR w
        · rw [if_pos hw]; exact hCost_pos w hw.1 hw.2
        · rw [if_neg hw]; omega) hC1
      by_cases hne : ∃ w, NR w
      · obtain ⟨w, hw⟩ := hne
        have wr : w ≠ r := fun e => nrN (e ▸ hw.2)
        refine ctx.no_one_exit (W := R) (x₀ := x₀) (u := w) hx₀ nRr wr fun a b ha ab nb =>
          Classical.byContradiction fun bw => by
            have h1 := sites_drop (G := G) (p := NR) hw
            have h2 := sites_drop (G := G) (p := fun t => NR t ∧ t ≠ w) (a := b) ⟨⟨nb, a, ha, ab⟩, bw⟩
            omega
      · exact ctx.no_one_exit (W := R) (x₀ := x₀) (u := ctx.h₁) hx₀ nRr ctx.h₁r fun a b ha ab nb =>
          absurd ⟨b, nb, a, ha, ab⟩ hne
    -- Split `total Cost` into `h₁ (2)` + `d₁ (1)` + `d₂ (2)` + `h₂ (if ¬ R h₂, 1)` + `Other (≥ 1 each)`!
    let Other : V → Prop := fun w => ¬ R w ∧ (∃ u, R u ∧ G.adj u w) ∧ w ≠ ctx.h₁ ∧ w ≠ ctx.d₁ ∧ w ≠ ctx.d₂ ∧ w ≠ ctx.h₂
    have hCost_split : 2 + (if ∃ u, R u ∧ G.adj u ctx.d₁ then 1 else 0) +
        (if ∃ u, R u ∧ G.adj u ctx.d₂ then 2 else 0) +
        (if ¬ R ctx.h₂ ∧ ∃ u, R u ∧ G.adj u ctx.h₂ then 1 else 0) + sites G Other ≤ total G.verts Cost := by
      have := total_le_total (xs := G.verts)
        (f := fun w => (if w = ctx.h₁ then 2 else 0) +
          (if w = ctx.d₁ then (if ∃ u, R u ∧ G.adj u ctx.d₁ then 1 else 0) else 0) +
          (if w = ctx.d₂ then (if ∃ u, R u ∧ G.adj u ctx.d₂ then 2 else 0) else 0) +
          (if w = ctx.h₂ then (if ¬ R ctx.h₂ ∧ ∃ u, R u ∧ G.adj u ctx.h₂ then 1 else 0) else 0) +
          (if Other w then 1 else 0))
        (g := Cost) fun w _ => by
          by_cases e1 : w = ctx.h₁
          · subst w
            have no : ¬ Other ctx.h₁ := fun h => h.2.2.1 rfl
            rw [if_pos rfl, if_neg ctx.h₁_ne_d₁, if_neg ctx.h₁d₂, if_neg ctx.h₁₂, if_neg no]
            dsimp only [Cost]
            rw [if_pos ⟨nRh1, hh1N⟩, if_pos (Or.inr (.inl rfl) : Sink ctx.h₁), if_pos (.inr (.inl rfl))]; omega
          · by_cases e2 : w = ctx.d₁
            · subst w
              have no : ¬ Other ctx.d₁ := fun h => h.2.2.2.1 rfl
              rw [if_neg e1, if_pos rfl, if_neg ctx.d₁₂, if_neg ctx.h₂d₁.symm, if_neg no]
              by_cases hex : ∃ u, R u ∧ G.adj u ctx.d₁
              · rw [if_pos hex]; have := hCost_pos ctx.d₁ nRd1 hex; omega
              · rw [if_neg hex]; omega
            · by_cases e3 : w = ctx.d₂
              · subst w
                have no : ¬ Other ctx.d₂ := fun h => h.2.2.2.2.1 rfl
                rw [if_neg e1, if_neg e2, if_pos rfl, if_neg ctx.h₂_ne_d₂.symm, if_neg no]
                by_cases hex : ∃ u, R u ∧ G.adj u ctx.d₂
                · rw [if_pos hex]; dsimp only [Cost]
                  rw [if_pos ⟨nRd2, hex⟩, if_pos (Or.inr (.inr (.inr (.inl rfl))) : Sink ctx.d₂), if_pos (.inr (.inr rfl))]; omega
                · rw [if_neg hex]; omega
              · by_cases e4 : w = ctx.h₂
                · subst w
                  have no : ¬ Other ctx.h₂ := fun h => h.2.2.2.2.2 rfl
                  rw [if_neg e1, if_neg e2, if_neg e3, if_pos rfl, if_neg no]
                  by_cases hex : ¬ R ctx.h₂ ∧ ∃ u, R u ∧ G.adj u ctx.h₂
                  · rw [if_pos hex]; have := hCost_pos ctx.h₂ hex.1 hex.2; omega
                  · rw [if_neg hex]; omega
                · rw [if_neg e1, if_neg e2, if_neg e3, if_neg e4]
                  by_cases ho : Other w
                  · rw [if_pos ho]; have := hCost_pos w ho.1 ho.2.1; omega
                  · rw [if_neg ho]; omega
      rw [total_add, total_add, total_add, total_add, ← sites_eq_total,
        total_ite_eq G.nodup (G.complete ctx.h₁), total_ite_eq G.nodup (G.complete ctx.d₁),
        total_ite_eq G.nodup (G.complete ctx.d₂), total_ite_eq G.nodup (G.complete ctx.h₂)] at this
      exact this
    -- Note: `r ∉ Other` because `Other w` has `Cost w ≥ 2` if `w = r`! Actually `Other r` implies `sites G Other` counts `r` as 1 while `Cost r = 2`!
    -- Even better: check `d₂ ∈ N(R)` FIRST!
    by_cases hd2N : ∃ u, R u ∧ G.adj u ctx.d₂
    · -- `d₂ ∈ N(R)` (cost 2) + `h₁ ∈ N(R)` (cost 2) = `4`! All 5 pairs in `R`, `h₂ ∈ R`, `d₁ ∉ N(R)`, `Other = ∅`!
      rw [if_pos hd2N] at hCost_split
      have ha1 : R ctx.a₁ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
      have hb1 : R ctx.b₁ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
      have hx : R ctx.x := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
      have ha2 : R ctx.a₂ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
      have hb2 : R ctx.b₂ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
      have hh2 : R ctx.h₂ := Classical.byContradiction fun nh2 => by
        rw [if_pos (⟨nh2, ⟨ctx.a₂, ha2, ctx.a₂h₂⟩⟩ : ¬ R ctx.h₂ ∧ ∃ u, R u ∧ G.adj u ctx.h₂)] at hCost_split; omega
      have nd1N : ¬ ∃ u, R u ∧ G.adj u ctx.d₁ := fun h => by rw [if_pos h] at hCost_split; omega
      have hO0 : sites G Other = 0 := by omega
      refine ctx.case_h₁_d₂ hR_od (fun a b ha ab nb => ?_) ha1 hb1 hx ha2 hb2 hh2
      by_cases e1 : b = ctx.h₁
      · exact .inl e1
      by_cases e2 : b = ctx.d₂
      · exact .inr e2
      exfalso
      have bd1 : b ≠ ctx.d₁ := fun e => nd1N ⟨a, ha, e ▸ ab⟩
      have bh2 : b ≠ ctx.h₂ := fun e => nb (e ▸ hh2)
      have := sites_drop (G := G) (p := Other) (a := b) ⟨nb, ⟨a, ha, ab⟩, e1, bd1, e2, bh2⟩
      omega
    · -- `d₂ ∉ N(R)`, hence `h₂ ∉ R`!
      rw [if_neg hd2N] at hCost_split
      have nRh2 : ¬ R ctx.h₂ := fun hh2 => hd2N ⟨ctx.h₂, hh2, ctx.hd₂⟩
      have hR_sub : ∀ v, R v → ctx.Od v ∧ v ≠ ctx.h₂ := fun v hv => ⟨hR_od v hv, fun e => nRh2 (e ▸ hv)⟩
      by_cases h2_any : R ctx.a₂ ∨ R ctx.b₂
      · have hh2N : ¬ R ctx.h₂ ∧ ∃ u, R u ∧ G.adj u ctx.h₂ :=
          ⟨nRh2, h2_any.elim (fun h => ⟨ctx.a₂, h, ctx.a₂h₂⟩) (fun h => ⟨ctx.b₂, h, ctx.b₂h₂⟩)⟩
        rw [if_pos hh2N] at hCost_split
        -- Remaining budget `≤ 1` (`2 + 1 = 3` already spent on `h₁, h₂`!).
        -- So at least 2 of `{a₁, b₁, x}` are in `R`!
        have h1_any : R ctx.a₁ ∨ R ctx.b₁ ∨ R ctx.x := by
          by_cases h1 : R ctx.a₁
          · exact .inl h1
          · by_cases h2 : R ctx.b₁
            · exact .inr (.inl h2)
            · by_cases h3 : R ctx.x
              · exact .inr (.inr h3)
              · rw [if_pos h1, if_pos h2, if_pos h3] at hsup_eq; omega
        by_cases hd1N : ∃ u, R u ∧ G.adj u ctx.d₁
        · -- `d₁ ∈ N(R)` (cost 1) → all 5 pairs in `R`, `Other = ∅`, `N(R) ⊆ {h₁, h₂, d₁}` → `case_h₁_h₂_d₁`!
          rw [if_pos hd1N] at hCost_split
          have ha1 : R ctx.a₁ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
          have hb1 : R ctx.b₁ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
          have hx : R ctx.x := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
          have ha2 : R ctx.a₂ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
          have hb2 : R ctx.b₂ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
          have hO0 : sites G Other = 0 := by omega
          refine ctx.case_h₁_h₂_d₁ hR_sub (fun a b ha ab nb => ?_) ha1 hb1 hx ha2 hb2
          by_cases e1 : b = ctx.h₁
          · exact .inl e1
          by_cases e2 : b = ctx.h₂
          · exact .inr (.inl e2)
          by_cases e3 : b = ctx.d₁
          · exact .inr (.inr e3)
          exfalso
          have bd2 : b ≠ ctx.d₂ := fun e => hd2N ⟨a, ha, e ▸ ab⟩
          have := sites_drop (G := G) (p := Other) (a := b) ⟨nb, ⟨a, ha, ab⟩, e1, e3, bd2, e2⟩
          omega
        · rw [if_neg hd1N] at hCost_split
          by_cases hO_any : ∃ q, Other q
          · -- One `q ∈ Other` (cost 1) → all 5 pairs in `R`, `q ≠ r` (else `Cost r = 2` → total ≥ 5!), `N(R) ⊆ {h₁, h₂, q}` → `case_h₁_h₂_q`!
            obtain ⟨q, hq⟩ := hO_any
            have hO_drop := sites_drop (G := G) (p := Other) hq
            have hO1 : sites G Other = 1 := by omega
            have ha1 : R ctx.a₁ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
            have hb1 : R ctx.b₁ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
            have hx : R ctx.x := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
            have ha2 : R ctx.a₂ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
            have hb2 : R ctx.b₂ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
            have qr : q ≠ r := fun e => by
              subst q
              have hle : Cost ctx.h₁ + Cost ctx.h₂ + Cost r ≤ total G.verts Cost := by
                have := total_le_total (xs := G.verts)
                  (f := fun w => (if w = ctx.h₁ then Cost ctx.h₁ else 0) +
                    (if w = ctx.h₂ then Cost ctx.h₂ else 0) + (if w = r then Cost r else 0))
                  (g := Cost) fun w _ => by
                    by_cases e1 : w = ctx.h₁
                    · subst w; simp [ctx.h₁₂, ctx.h₁r]
                    · by_cases e2 : w = ctx.h₂
                      · subst w; simp [e1, ctx.h₂r]
                      · by_cases e3 : w = r
                        · subst w; simp [e1, e2]
                        · simp [e1, e2, e3]
                rw [total_add, total_add, total_ite_eq G.nodup (G.complete ctx.h₁),
                  total_ite_eq G.nodup (G.complete ctx.h₂), total_ite_eq G.nodup (G.complete r)] at this
                exact this
              have c1 : Cost ctx.h₁ = 2 := by
                dsimp only [Cost]; rw [if_pos ⟨nRh1, hh1N⟩, if_pos (Or.inr (.inl rfl) : Sink ctx.h₁), if_pos (.inr (.inl rfl))]
              have c2 : 1 ≤ Cost ctx.h₂ := hCost_pos ctx.h₂ nRh2 hh2N.2
              have c3 : Cost r = 2 := by
                dsimp only [Cost]; rw [if_pos ⟨nRr, hq.2.1⟩, if_pos (Or.inl rfl : Sink r), if_pos (.inl rfl)]
              omega
            have q_od : ctx.Od q := ⟨qr, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.1⟩
            refine ctx.case_h₁_h₂_q hR_sub q_od hq.2.2.2.2.2 hq.1 (fun a b ha ab nb => ?_) ha1 hb1 hx ha2 hb2
            by_cases e1 : b = ctx.h₁
            · exact .inl e1
            by_cases e2 : b = ctx.h₂
            · exact .inr (.inl e2)
            by_cases e3 : b = q
            · exact .inr (.inr e3)
            exfalso
            have bd1 : b ≠ ctx.d₁ := fun e => hd1N ⟨a, ha, e ▸ ab⟩
            have bd2 : b ≠ ctx.d₂ := fun e => hd2N ⟨a, ha, e ▸ ab⟩
            have := sites_drop (G := G) (p := fun t => Other t ∧ t ≠ q) (a := b)
              ⟨⟨nb, ⟨a, ha, ab⟩, e1, bd1, bd2, e2⟩, e3⟩
            omega
          · -- `d₁ ∉ N(R)` AND `Other = ∅` → `N(R) ⊆ {h₁, h₂}` → `closed_h₁_h₂`!
            refine ctx.closed_h₁_h₂ hR_sub (fun a b ha ab nb => ?_) h1_any h2_any
            by_cases e1 : b = ctx.h₁
            · exact .inl e1
            by_cases e2 : b = ctx.h₂
            · exact .inr e2
            exfalso
            have bd1 : b ≠ ctx.d₁ := fun e => hd1N ⟨a, ha, e ▸ ab⟩
            have bd2 : b ≠ ctx.d₂ := fun e => hd2N ⟨a, ha, e ▸ ab⟩
            exact hO_any ⟨b, nb, ⟨a, ha, ab⟩, e1, bd1, bd2, e2⟩
      · -- `a₂, b₂ ∉ R` (cost 2) + `h₁ ∈ N(R)` (cost 2) = `4`! So `a₁, b₁, x ∈ R`, `N(R) ⊆ {h₁}` → contradicts `no_one_exit`!
        exfalso
        have na2 : ¬ R ctx.a₂ := fun h => h2_any (.inl h)
        have nb2 : ¬ R ctx.b₂ := fun h => h2_any (.inr h)
        rw [if_pos na2, if_pos nb2] at hsup_eq
        have ha1 : R ctx.a₁ := Classical.byContradiction fun h => by rw [if_pos h] at hsup_eq; omega
        have nd1N : ¬ ∃ u, R u ∧ G.adj u ctx.d₁ := fun h => by rw [if_pos h] at hCost_split; omega
        have nh2N : ¬ (¬ R ctx.h₂ ∧ ∃ u, R u ∧ G.adj u ctx.h₂) := fun h => by rw [if_pos h] at hCost_split; omega
        have hO0 : sites G Other = 0 := by omega
        refine ctx.no_one_exit (W := R) (x₀ := ctx.a₁) (u := ctx.h₁) ha1 nRr ctx.h₁r fun a b ha ab nb =>
          Classical.byContradiction fun bh1 => by
            have bd1 : b ≠ ctx.d₁ := fun e => nd1N ⟨a, ha, e ▸ ab⟩
            have bd2 : b ≠ ctx.d₂ := fun e => hd2N ⟨a, ha, e ▸ ab⟩
            have bh2 : b ≠ ctx.h₂ := fun e => nh2N ⟨nRh2, a, ha, e ▸ ab⟩
            have := sites_drop (G := G) (p := Other) (a := b) ⟨nb, ⟨a, ha, ab⟩, bh1, bd1, bd2, bh2⟩
            omega

end EmptyHubCtx
end Seven
#print axioms Seven.EmptyHubCtx.delivers_two
