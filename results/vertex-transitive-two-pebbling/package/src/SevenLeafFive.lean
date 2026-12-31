import SevenLeafOne
import SevenPush
import SevenExits
import SevenSplitLeaf

/-! # Closure of `LeafFive` (seven pairs, five even sites, fill-free)
    Every fill-free board `C` with `pairSum C = 7`, `C r = 0`, `evenCount C = 5`, `Priced G r C`,
    and `Costly G r C` on a 2-connected `Within G r` graph delivers two pebbles to `r`.
    Structure:
    1. Basic utilities (`four_sites`, `Join` and `Can` helpers).
    2. `FFFH` decomposition into three full groups `(P₁,h₁,w₁), (P₂,h₂,w₂), (P₃,h₃,w₃)` and one
       half group `(P₄,h₄,w₄)` with pairwise distinct doors and hubs.
    3. `flow2_wins`: additive lifting of a value-2 `menger_cap` flow into `{r (2), wₐ (1), w_b (1)}`.
    4. `all_joined`: all four hubs lie in a single odd component `K₀` of `O := {v | C v % 2 = 1}`.
    5. `leafFive_connected` & `leafFive_proved`: maximal cuts `(U₁, c₁)` and `(U₂, c₂)` on `K₀`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {C : Board V}
open Ports

theorem Join.hit_or_avoid {P : V → Prop} {u v : V} (t : V) (j : Join G P u v) (ut : u ≠ t) :
    (∃ z, Join G (fun x => P x ∧ x ≠ t) u z ∧ G.adj z t) ∨ Join G (fun x => P x ∧ x ≠ t) u v := by
  induction j with
  | refl hu => exact .inr (.refl ⟨hu, ut⟩)
  | @tail a b j' ab pb ih =>
    rcases ih with h | av
    · exact .inl h
    · by_cases bt : b = t
      · exact .inl ⟨a, av, bt ▸ ab⟩
      · exact .inr (.tail av ab ⟨pb, bt⟩)

theorem Join.hit_first {P : V → Prop} {u t : V} (j : Join G P u t) (ut : u ≠ t) :
    ∃ z, Join G (fun x => P x ∧ x ≠ t) u z ∧ G.adj z t := by
  rcases j.hit_or_avoid t ut with h | av
  · exact h
  · exact absurd rfl av.last.2

theorem Join.leave_last {P : V → Prop} {t v : V} (j : Join G P t v) (tv : t ≠ v) :
    ∃ z, G.adj t z ∧ Join G (fun x => P x ∧ x ≠ t) z v := by
  obtain ⟨z, jz, zt⟩ := j.symm.hit_first tv.symm
  exact ⟨z, G.symm zt, jz.symm⟩

theorem Join.cross {P U : V → Prop} {u v : V} (j : Join G P u v) (hu : U u) (hv : ¬ U v) :
    ∃ x y, P x ∧ U x ∧ P y ∧ ¬ U y ∧ G.adj x y := by
  induction j with
  | refl _ => exact absurd hu hv
  | @tail a b j' ab pb ih =>
    by_cases ua : U a
    · exact ⟨a, b, j'.last, ua, pb, hv, ab⟩
    · exact ih ua

theorem Join.in_comp {P : V → Prop} {h a b : V} (j : Join G P a b) (ha : Join G P h a) :
    Join G (Join G P h) a b := by
  induction j with
  | refl _ => exact .refl ha
  | tail _ ab pb ih => exact .tail ih ab (ih.last.tail ab pb)

namespace LeafFiveProof

/-! ## Section 1: Basic utilities (`four_sites`, `Can` helpers) -/

theorem four_sites {p : V → Prop} (h : sites G p = 4) :
    ∃ w₁ w₂ w₃ w₄, p w₁ ∧ p w₂ ∧ p w₃ ∧ p w₄ ∧
      w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₁ ≠ w₄ ∧ w₂ ≠ w₃ ∧ w₂ ≠ w₄ ∧ w₃ ≠ w₄ ∧
      ∀ v, p v → v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄ := by
  classical
  obtain ⟨a, ha⟩ := site_of (G := G) (p := p) (by omega)
  have h1 := sites_drop (G := G) ha
  obtain ⟨b, hb⟩ := site_of (G := G) (p := fun v => p v ∧ v ≠ a) (by omega)
  have h2 := sites_drop (G := G) (p := fun v => p v ∧ v ≠ a) hb
  obtain ⟨c, hc⟩ := site_of (G := G) (p := fun v => (p v ∧ v ≠ a) ∧ v ≠ b) (by omega)
  have h3 := sites_drop (G := G) (p := fun v => (p v ∧ v ≠ a) ∧ v ≠ b) hc
  obtain ⟨d, hd⟩ := site_of (G := G) (p := fun v => ((p v ∧ v ≠ a) ∧ v ≠ b) ∧ v ≠ c) (by omega)
  have h4 := sites_drop (G := G) (p := fun v => ((p v ∧ v ≠ a) ∧ v ≠ b) ∧ v ≠ c) hd
  refine ⟨a, b, c, d, ha, hb.1, hc.1.1, hd.1.1.1,
    hb.2.symm, hc.1.2.symm, hd.1.1.2.symm, hc.2.symm, hd.1.2.symm, hd.2.symm, fun v hv => ?_⟩
  apply Classical.byContradiction
  intro no
  have h5 := sites_drop (G := G) (p := fun v => (((p v ∧ v ≠ a) ∧ v ≠ b) ∧ v ≠ c) ∧ v ≠ d) (a := v)
    ⟨⟨⟨⟨hv, fun e => no (.inl e)⟩, fun e => no (.inr (.inl e))⟩,
      fun e => no (.inr (.inr (.inl e)))⟩, fun e => no (.inr (.inr (.inr e)))⟩
  omega

theorem can_two_wins {A B : Board V} (hA : Can G A (single r 1)) (hB : Can G B (single r 1)) :
    Delivers G (A ⊞ B) r 2 := by
  refine Can.deliver.1 ((hA.add hB).less fun v => ?_)
  by_cases vr : v = r
  · subst vr; simp [addBoard, single]
  · simp [addBoard, single, vr]

theorem can_join_door {A B : Board V} {w : V} (wr : G.adj w r)
    (hA : Can G A (single w 1)) (hB : Can G B (single w 1)) :
    Can G (A ⊞ B) (single r 1) := by
  refine ((hA.add hB).less (U := single w 2) fun v => ?_).trans (Can.move wr)
  by_cases vw : v = w
  · subst vw; simp [addBoard, single]
  · simp [addBoard, single, vw]

theorem can_half_door {x h w : V} (xh : G.adj x h) (hw : G.adj h w) :
    Can G (single x 2 ⊞ single h 1) (single w 1) := by
  refine (((Can.move xh).left (single h 1)).less (U := single h 2) fun v => ?_).trans (Can.move hw)
  by_cases vh : v = h
  · subst vh; simp [addBoard, single]
  · simp [addBoard, single, vh]

/-- A full group `P` at hub `h` and door `w` is neutral: keeps `1` on `h` and puts `1` on `w`. -/
theorem full_neutral {C P : Board V} {h w : V} (f : FullAt G r C P h w) :
    Can G (P ⊞ single h 1) (single h 1 ⊞ single w 1) := by
  obtain ⟨a, b, le⟩ := two_units (G := G) (U := fun v => P v / 2) (half_four f.four f.even)
  have ha : 1 ≤ P a := by have := le a; simp [single] at this; omega
  have hb : 1 ≤ P b := by have := le b; simp [single] at this; omega
  refine (neutral (f.near a ha) (f.near b hb) f.hw).more fun v => ?_
  have lv := le v; have ev := f.even v
  simp only [addBoard, single] at lv ⊢
  by_cases va : v = a <;> by_cases vb : v = b <;> by_cases vh : v = h <;> simp_all <;> omega

/-- A full group `P` plus an odd region `S` containing `h` and a site `u` joined to `h` inside `S`,
    with one extra pebble on `u`, delivers `1` to `r`. Does NOT require `supp P ⊆ S`! -/
theorem full_win_with_extra {C P : Board V} {h w u : V} {S : V → Prop}
    (f : FullAt G r C P h w) (j : Join G S u h) :
    Can G (onSet S ⊞ P ⊞ single u 1) (single r 1) := by
  have h_four : Can G (single h 4) (single r 1) := by
    have step1 : Can G (single h 4) (single w 2) := by
      have s := (Can.move f.hw).add (Can.move f.hw)
      refine (s.more fun v => ?_).less fun v => ?_
      · by_cases vh : v = h <;> simp [addBoard, single, vh]
      · by_cases vw : v = w <;> simp [addBoard, single, vw]
    exact step1.trans (Can.move f.door.1)
  have p_two : Can G P (single h 2) := Can.deliver.2 f.two
  have s_two : Can G (onSet S ⊞ single u 1) (single h 2) := by
    by_cases uh : u = h
    · subst uh
      refine Can.of_le fun v => ?_
      by_cases vh : v = u
      · subst vh; simp [addBoard, onSet, single, j.last]
      · simp [addBoard, single, vh]
    · obtain ⟨z, jz, zh⟩ := j.hit_first uh
      have g := go (G := G) jz zh (fun k => k.2 rfl)
      refine ((g.left (single h 1)).more fun v => ?_).less fun v => ?_
      · by_cases vh : v = h
        · subst vh; simp [addBoard, onSet, single, j.last, uh]; omega
        · by_cases sv : S v <;> simp [addBoard, onSet, single, sv, vh] <;> omega
      · by_cases vh : v = h <;> simp [addBoard, single, vh]
  refine ((s_two.add p_two).more fun v => ?_).trans
    ((Can.less (T := single h 2 ⊞ single h 2) (Can.refl _) fun v => ?_).trans h_four)
  · simp [addBoard]; omega
  · by_cases vh : v = h <;> simp [addBoard, single, vh]

/-- A full group `P` contains at least one site with `2 ≤ P x`. -/
theorem full_some_pair {C P : Board V} {h w : V} (f : FullAt G r C P h w) :
    ∃ x, 2 ≤ P x ∧ G.adj x h := by
  obtain ⟨x, hx⟩ := some_site (G := G) (U := P) (by rw [f.four]; omega)
  have ev := f.even x
  exact ⟨x, by omega, f.near x hx⟩

/-! ## Section 2: `FFFH` Decomposition of a `LeafFive` board -/

structure FFFH (G : Graph V) (r : V) (C : Board V) where
  conn : IsKConnected G 2
  root : C r = 0
  all : Priced G r C
  co : Costly G r C
  seven : pairSum G C = 7
  ev : evenCount G C = 5
  ff : FillFree G C
  w₁ : V
  w₂ : V
  w₃ : V
  w₄ : V
  h₁ : V
  h₂ : V
  h₃ : V
  h₄ : V
  P₁ : Board V
  P₂ : Board V
  P₃ : Board V
  P₄ : Board V
  x₄ : V
  f₁ : FullAt G r C P₁ h₁ w₁
  f₂ : FullAt G r C P₂ h₂ w₂
  f₃ : FullAt G r C P₃ h₃ w₃
  p₄_eq : P₄ = single x₄ 2
  x₄h₄ : G.adj x₄ h₄
  h₄w₄ : G.adj h₄ w₄
  ch₄ : C h₄ = 1
  door₄ : Exit G r C w₄
  dw₁₂ : w₁ ≠ w₂
  dw₁₃ : w₁ ≠ w₃
  dw₁₄ : w₁ ≠ w₄
  dw₂₃ : w₂ ≠ w₃
  dw₂₄ : w₂ ≠ w₄
  dw₃₄ : w₃ ≠ w₄
  dh₁₂ : h₁ ≠ h₂
  dh₁₃ : h₁ ≠ h₃
  dh₁₄ : h₁ ≠ h₄
  dh₂₃ : h₂ ≠ h₃
  dh₂₄ : h₂ ≠ h₄
  dh₃₄ : h₃ ≠ h₄
  only_zero : ∀ v, C v = 0 → v = r ∨ v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄
  cover : ∀ v, onSet (fun x => C x % 2 = 1) v + P₁ v + P₂ v + P₃ v + P₄ v ≤ C v

namespace FFFH

abbrev O (D : FFFH G r C) (v : V) : Prop := C v % 2 = 1

theorem odd_or_zero (D : FFFH G r C) (v : V) : C v = 0 ∨ D.O v := D.ff.1 v

theorem not_O_iff_zero (D : FFFH G r C) (v : V) : ¬ D.O v ↔ C v = 0 := by
  have := D.ff.1 v; simp only [O]; omega

theorem O_x₄ (D : FFFH G r C) : D.O D.x₄ := by
  have h := D.cover D.x₄; rw [D.p₄_eq] at h
  have := D.ff.1 D.x₄
  simp only [single, if_true] at h
  simp only [O]; omega

theorem O_h₁ (D : FFFH G r C) : D.O D.h₁ := by simp [O, D.f₁.hub]
theorem O_h₂ (D : FFFH G r C) : D.O D.h₂ := by simp [O, D.f₂.hub]
theorem O_h₃ (D : FFFH G r C) : D.O D.h₃ := by simp [O, D.f₃.hub]
theorem O_h₄ (D : FFFH G r C) : D.O D.h₄ := by simp [O, D.ch₄]

theorem w_ne_r (D : FFFH G r C) : D.w₁ ≠ r ∧ D.w₂ ≠ r ∧ D.w₃ ≠ r ∧ D.w₄ ≠ r :=
  ⟨fun e => G.irrefl _ (e ▸ D.f₁.door.1), fun e => G.irrefl _ (e ▸ D.f₂.door.1),
   fun e => G.irrefl _ (e ▸ D.f₃.door.1), fun e => G.irrefl _ (e ▸ D.door₄.1)⟩

theorem h_ne_r (D : FFFH G r C) : D.h₁ ≠ r ∧ D.h₂ ≠ r ∧ D.h₃ ≠ r ∧ D.h₄ ≠ r := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e
  · have := D.f₁.hub; rw [e, D.root] at this; omega
  · have := D.f₂.hub; rw [e, D.root] at this; omega
  · have := D.f₃.hub; rw [e, D.root] at this; omega
  · have := D.ch₄; rw [e, D.root] at this; omega

def swap12 (D : FFFH G r C) : FFFH G r C where
  conn := D.conn; root := D.root; all := D.all; co := D.co; seven := D.seven; ev := D.ev; ff := D.ff
  w₁ := D.w₂; w₂ := D.w₁; w₃ := D.w₃; w₄ := D.w₄
  h₁ := D.h₂; h₂ := D.h₁; h₃ := D.h₃; h₄ := D.h₄
  P₁ := D.P₂; P₂ := D.P₁; P₃ := D.P₃; P₄ := D.P₄; x₄ := D.x₄
  f₁ := D.f₂; f₂ := D.f₁; f₃ := D.f₃
  p₄_eq := D.p₄_eq; x₄h₄ := D.x₄h₄; h₄w₄ := D.h₄w₄; ch₄ := D.ch₄; door₄ := D.door₄
  dw₁₂ := D.dw₁₂.symm; dw₁₃ := D.dw₂₃; dw₁₄ := D.dw₂₄; dw₂₃ := D.dw₁₃; dw₂₄ := D.dw₁₄; dw₃₄ := D.dw₃₄
  dh₁₂ := D.dh₁₂.symm; dh₁₃ := D.dh₂₃; dh₁₄ := D.dh₂₄; dh₂₃ := D.dh₁₃; dh₂₄ := D.dh₁₄; dh₃₄ := D.dh₃₄
  only_zero := fun v hv => by rcases D.only_zero v hv with h | h | h | h | h <;> simp [h]
  cover := fun v => by have := D.cover v; omega

def swap23 (D : FFFH G r C) : FFFH G r C where
  conn := D.conn; root := D.root; all := D.all; co := D.co; seven := D.seven; ev := D.ev; ff := D.ff
  w₁ := D.w₁; w₂ := D.w₃; w₃ := D.w₂; w₄ := D.w₄
  h₁ := D.h₁; h₂ := D.h₃; h₃ := D.h₂; h₄ := D.h₄
  P₁ := D.P₁; P₂ := D.P₃; P₃ := D.P₂; P₄ := D.P₄; x₄ := D.x₄
  f₁ := D.f₁; f₂ := D.f₃; f₃ := D.f₂
  p₄_eq := D.p₄_eq; x₄h₄ := D.x₄h₄; h₄w₄ := D.h₄w₄; ch₄ := D.ch₄; door₄ := D.door₄
  dw₁₂ := D.dw₁₃; dw₁₃ := D.dw₁₂; dw₁₄ := D.dw₁₄; dw₂₃ := D.dw₂₃.symm; dw₂₄ := D.dw₃₄; dw₃₄ := D.dw₂₄
  dh₁₂ := D.dh₁₃; dh₁₃ := D.dh₁₂; dh₁₄ := D.dh₁₄; dh₂₃ := D.dh₂₃.symm; dh₂₄ := D.dh₃₄; dh₃₄ := D.dh₂₄
  only_zero := fun v hv => by rcases D.only_zero v hv with h | h | h | h | h <;> simp [h]
  cover := fun v => by have := D.cover v; omega

end FFFH

/-- Build `FFFH` from any fill-free `LeafFive` board. -/
theorem build_fffh {C : Board V} (conn : IsKConnected G 2) (d : Within G r)
    (seven : pairSum G C = 7) (root : C r = 0) (all : Priced G r C) (co : Costly G r C)
    (ev : evenCount G C = 5) (ff : FillFree G C) : Nonempty (FFFH G r C) := by
  classical
  have F := Filled.start root co
  obtain ⟨q, H⟩ := F.shape ff d
  have e4 : sites G (fun v => v ≠ r ∧ C v = 0) = 4 := by
    have := even_empty (G := G) root ff.1; omega
  obtain ⟨z₁, z₂, z₃, z₄, pz₁, pz₂, pz₃, pz₄,
    dz₁₂, dz₁₃, dz₁₄, dz₂₃, dz₂₄, dz₃₄, onlyZ⟩ := four_sites e4
  have l_le : ∀ w, mass G (load C q w) ≤ 2 := fun w => F.few H w
  have l_zero : ∀ w, w ≠ z₁ → w ≠ z₂ → w ≠ z₃ → w ≠ z₄ → mass G (load C q w) = 0 := by
    intro w n1 n2 n3 n4
    apply Nat.eq_zero_of_not_pos; intro pos
    obtain ⟨wr, cw⟩ := load_door H pos
    rcases onlyZ w ⟨fun e => G.irrefl _ (e ▸ wr), cw⟩ with e | e | e | e
    · exact n1 e
    · exact n2 e
    · exact n3 e
    · exact n4 e
  have sum4 : mass G (load C q z₁) + mass G (load C q z₂) +
      mass G (load C q z₃) + mass G (load C q z₄) = 7 := by
    have ls := load_sum (G := G) (D := C) (q := q)
    rw [seven] at ls
    have eq_sum : total G.verts (fun w => mass G (load C q w)) =
        total G.verts (fun w =>
          (if w = z₁ then mass G (load C q z₁) else 0) +
          (if w = z₂ then mass G (load C q z₂) else 0) +
          (if w = z₃ then mass G (load C q z₃) else 0) +
          (if w = z₄ then mass G (load C q z₄) else 0)) := by
      refine total_congr fun w _ => ?_
      by_cases e1 : w = z₁
      · subst e1; simp [dz₁₂, dz₁₃, dz₁₄]
      · by_cases e2 : w = z₂
        · subst e2; simp [e1, dz₂₃, dz₂₄]
        · by_cases e3 : w = z₃
          · subst e3; simp [e1, e2, dz₃₄]
          · by_cases e4' : w = z₄
            · subst e4'; simp [e1, e2, e3]
            · simp [e1, e2, e3, e4', l_zero w e1 e2 e3 e4']
    rw [eq_sum, total_add, total_add, total_add,
      total_ite_eq G.nodup (G.complete z₁), total_ite_eq G.nodup (G.complete z₂),
      total_ite_eq G.nodup (G.complete z₃), total_ite_eq G.nodup (G.complete z₄)] at ls
    exact ls
  have l1 := l_le z₁; have l2 := l_le z₂; have l3 := l_le z₃; have l4 := l_le z₄
  have reorder : ∃ w₁ w₂ w₃ w₄,
      w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₁ ≠ w₄ ∧ w₂ ≠ w₃ ∧ w₂ ≠ w₄ ∧ w₃ ≠ w₄ ∧
      mass G (load C q w₁) = 2 ∧ mass G (load C q w₂) = 2 ∧
      mass G (load C q w₃) = 2 ∧ mass G (load C q w₄) = 1 ∧
      ∀ v, C v = 0 → v = r ∨ v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄ := by
    have oz : ∀ v, C v = 0 → v = r ∨ v = z₁ ∨ v = z₂ ∨ v = z₃ ∨ v = z₄ := fun v hv => by
      by_cases vr : v = r
      · exact .inl vr
      · exact .inr (onlyZ v ⟨vr, hv⟩)
    rcases (by omega : mass G (load C q z₄) = 1 ∨ mass G (load C q z₃) = 1 ∨
        mass G (load C q z₂) = 1 ∨ mass G (load C q z₁) = 1) with h | h | h | h
    · exact ⟨z₁, z₂, z₃, z₄, dz₁₂, dz₁₃, dz₁₄, dz₂₃, dz₂₄, dz₃₄, by omega, by omega, by omega, h, oz⟩
    · exact ⟨z₁, z₂, z₄, z₃, dz₁₂, dz₁₄, dz₁₃, dz₂₄, dz₂₃, dz₃₄.symm, by omega, by omega, by omega, h,
        fun v hv => by rcases oz v hv with k | k | k | k | k <;> simp [k]⟩
    · exact ⟨z₁, z₃, z₄, z₂, dz₁₃, dz₁₄, dz₁₂, dz₃₄, dz₂₃.symm, dz₂₄.symm, by omega, by omega, by omega, h,
        fun v hv => by rcases oz v hv with k | k | k | k | k <;> simp [k]⟩
    · exact ⟨z₂, z₃, z₄, z₁, dz₂₃, dz₂₄, dz₁₂.symm, dz₃₄, dz₁₃.symm, dz₁₄.symm, by omega, by omega, by omega, h,
        fun v hv => by rcases oz v hv with k | k | k | k | k <;> simp [k]⟩
  obtain ⟨w₁, w₂, w₃, w₄, dw₁₂, dw₁₃, dw₁₄, dw₂₃, dw₂₄, dw₃₄, m1, m2, m3, m4, only0⟩ := reorder
  let mkFull : ∀ w, mass G (load C q w) = 2 →
      ∃ h, FullAt G r C (fun v => 2 * load C q w v) h w := by
    intro w mw
    obtain ⟨x, hx⟩ := some_site (G := G) (U := load C q w) (by omega)
    obtain ⟨xw, cx⟩ := load_at hx
    obtain ⟨xh, ch, hw, door⟩ := H.pick x cx
    rw [xw] at hw door
    have near : ∀ y, 1 ≤ 2 * load C q w y → G.adj y (q x).1 := by
      intro y hy
      obtain ⟨yw, cy⟩ := load_at (by omega : 1 ≤ load C q w y)
      exact H.same co cy cx (yw.trans xw.symm) ▸ (H.pick y cy).1
    refine ⟨(q x).1, ⟨door, hw, ch, by rw [mass_double, mw], fun v => by omega,
      fun v => load_le (C := C) (q := q) (w := w) v, near, ?_⟩⟩
    exact gather_pairs (G := G) (h := (q x).1) 2 (load C q w) mw (fun y hy => near y (by omega))
  obtain ⟨h₁, f₁⟩ := mkFull w₁ m1
  obtain ⟨h₂, f₂⟩ := mkFull w₂ m2
  obtain ⟨h₃, f₃⟩ := mkFull w₃ m3
  obtain ⟨x₄, hx₄⟩ := some_site (G := G) (U := load C q w₄) (by omega)
  obtain ⟨x₄w, cx₄⟩ := load_at hx₄
  obtain ⟨x₄h₄, ch₄, h₄w₄, door₄⟩ := H.pick x₄ cx₄
  rw [x₄w] at h₄w₄ door₄
  have load4_eq : ∀ v, 2 * load C q w₄ v = single x₄ 2 v := by
    have mdrop := mass_drop (G := G) hx₄
    have zdrop : ∀ v, drop (load C q w₄) x₄ v = 0 := fun v => by
      apply Nat.eq_zero_of_not_pos; intro pos
      have := le_total_of_mem (f := drop (load C q w₄) x₄) (G.complete v)
      change mass G (drop (load C q w₄) x₄) ≥ _ at this; omega
    intro v
    have zv := zdrop v
    by_cases e : v = x₄
    · subst e; simp only [drop, if_true] at zv; simp only [single, if_true]; omega
    · simp only [drop, if_neg e] at zv; simp only [single, if_neg e]; omega
  have hubs_ne : ∀ {w w' h h' : V} {P P' : Board V},
      w ≠ w' → (∀ v, P v = 2 * load C q w v) → (∀ v, P' v = 2 * load C q w' v) →
      FullAt G r C P h w → (∃ x, 2 ≤ P' x ∧ G.adj x h') → h ≠ h' := by
    intro w w' h h' P P' ww' eP eP' fp ⟨x, px, xh'⟩ heq
    subst heq
    have ph : P h = 0 := by have := fp.le h; have := fp.even h; have := fp.hub; omega
    have xw' : (q x).2 = w' := (load_at (by have := eP' x; omega : 1 ≤ load C q w' x)).1
    have px0 : P x = 0 := by rw [eP x]; simp [load, xw', ww'.symm]
    have xh_ne : x ≠ h := fun e => G.irrefl _ (e ▸ xh')
    have win : Solves G (P ⊞ single x 2 ⊞ single h 1) r := by
      have g1 : Can G (P ⊞ single x 2 ⊞ single h 1) (single h 4) := by
        have a := (Can.deliver.2 fp.two).add (Can.move xh')
        refine (a.left (single h 1)).less fun v => ?_
        by_cases vh : v = h <;> simp [addBoard, single, vh]
      have g2 : Can G (single h 4) (single r 1) := by
        have s := (Can.move fp.hw).add (Can.move fp.hw)
        exact ((s.more fun v => by by_cases vh : v = h <;> simp [addBoard, single, vh]).less
          fun v => by by_cases vw : v = w <;> simp [addBoard, single, vw]).trans (Can.move fp.door.1)
      exact Can.deliver.1 (g1.trans g2)
    have leC : leBoard (P ⊞ single x 2 ⊞ single h 1) C := fun v => by
      have lp := fp.le v; have lx : 2 * load C q w' v ≤ C v := load_le v; rw [← eP' v] at lx
      by_cases vh : v = h
      · subst vh; simp [addBoard, single, ph, xh_ne.symm, fp.hub]
      · by_cases vx : v = x
        · subst vx; simp [addBoard, single, px0, vh]; omega
        · simp [addBoard, single, vh, vx]; exact lp
    have big := co _ leC win
    rw [mass_add, mass_add, fp.four, mass_single, mass_single] at big
    omega
  have p4_eq : (fun v => 2 * load C q w₄ v) = single x₄ 2 := funext load4_eq
  have ex1 := full_some_pair f₁
  have ex2 := full_some_pair f₂
  have ex3 := full_some_pair f₃
  have ex4 : ∃ x, 2 ≤ (fun v => 2 * load C q w₄ v) x ∧ G.adj x (q x₄).1 :=
    ⟨x₄, by dsimp only; rw [load4_eq]; simp [single], x₄h₄⟩
  have dh₁₂ : h₁ ≠ h₂ := hubs_ne dw₁₂ (fun _ => rfl) (fun _ => rfl) f₁ ex2
  have dh₁₃ : h₁ ≠ h₃ := hubs_ne dw₁₃ (fun _ => rfl) (fun _ => rfl) f₁ ex3
  have dh₁₄ : h₁ ≠ (q x₄).1 := hubs_ne dw₁₄ (fun _ => rfl) (fun _ => rfl) f₁ ex4
  have dh₂₃ : h₂ ≠ h₃ := hubs_ne dw₂₃ (fun _ => rfl) (fun _ => rfl) f₂ ex3
  have dh₂₄ : h₂ ≠ (q x₄).1 := hubs_ne dw₂₄ (fun _ => rfl) (fun _ => rfl) f₂ ex4
  have dh₃₄ : h₃ ≠ (q x₄).1 := hubs_ne dw₃₄ (fun _ => rfl) (fun _ => rfl) f₃ ex4
  refine ⟨⟨conn, root, all, co, seven, ev, ff, w₁, w₂, w₃, w₄, h₁, h₂, h₃, (q x₄).1,
    fun v => 2 * load C q w₁ v, fun v => 2 * load C q w₂ v, fun v => 2 * load C q w₃ v,
    fun v => 2 * load C q w₄ v, x₄, f₁, f₂, f₃, p4_eq, x₄h₄, h₄w₄, ch₄, door₄,
    dw₁₂, dw₁₃, dw₁₄, dw₂₃, dw₂₄, dw₃₄, dh₁₂, dh₁₃, dh₁₄, dh₂₃, dh₂₄, dh₃₄, only0, fun v => ?_⟩⟩
  by_cases c1 : (q v).2 = w₁
  · have := ff.1 v
    simp only [onSet, load, if_pos c1, if_neg (fun e => dw₁₂ (c1.symm.trans e)),
      if_neg (fun e => dw₁₃ (c1.symm.trans e)), if_neg (fun e => dw₁₄ (c1.symm.trans e))]
    split <;> omega
  · by_cases c2 : (q v).2 = w₂
    · have := ff.1 v
      simp only [onSet, load, if_neg c1, if_pos c2,
        if_neg (fun e => dw₂₃ (c2.symm.trans e)), if_neg (fun e => dw₂₄ (c2.symm.trans e))]
      split <;> omega
    · by_cases c3 : (q v).2 = w₃
      · have := ff.1 v
        simp only [onSet, load, if_neg c1, if_neg c2, if_pos c3,
          if_neg (fun e => dw₃₄ (c3.symm.trans e))]
        split <;> omega
      · by_cases c4 : (q v).2 = w₄
        · have := ff.1 v
          simp only [onSet, load, if_neg c1, if_neg c2, if_neg c3, if_pos c4]
          split <;> omega
        · have := ff.1 v
          simp only [onSet, load, if_neg c1, if_neg c2, if_neg c3, if_neg c4]
          split <;> omega

/-! ## Section 3: Additive 2-flow win lemma (`flow2_wins`) -/

/-- Lift a value-2 `menger_cap` flow into `{r (2), wₐ (1), w_b (1)}` to a 2-delivery to `r`
    using two full groups `(Pₐ, hₐ, wₐ)` and `(P_b, h_b, w_b)`. -/
theorem flow2_wins {C Pₐ P_b B_avail : Board V} {hₐ wₐ h_b w_b : V}
    (fa : FullAt G r C Pₐ hₐ wₐ) (fb : FullAt G r C P_b h_b w_b)
    (ww : wₐ ≠ w_b) (hh : hₐ ≠ h_b) (cr : C r = 0)
    (sup : V → Nat) (Pass : V → Prop) [DecidablePred Pass]
    (avail : ∀ v, (if Pass v then 1 else 0) + 2 * sup v + Pₐ v + P_b v ≤ B_avail v)
    (m : Arcs V)
    (madj : ∀ a b, 0 < m a b → G.adj a b)
    (mstop : ∀ u, (u = r ∨ u = wₐ ∨ u = w_b) → ∀ w, m u w = 0)
    (mhit : total G.verts (fun v => if v = r ∨ v = wₐ ∨ v = w_b then into G m v else 0) = 2)
    (mcap : ∀ v, (v = r ∨ v = wₐ ∨ v = w_b) → into G m v ≤ if v = r then 2 else 1)
    (mbal : ∀ v, ¬ (v = r ∨ v = wₐ ∨ v = w_b) →
      outOf G m v ≤ sup v + into G m v ∧ (Pass v → into G m v ≤ 1) ∧ (¬ Pass v → into G m v = 0)) :
    Delivers G B_avail r 2 := by
  classical
  have wₐr : wₐ ≠ r := fun e => G.irrefl _ (e ▸ fa.door.1)
  have w_br : w_b ≠ r := fun e => G.irrefl _ (e ▸ fb.door.1)
  have hₐr : hₐ ≠ r := fun e => by have := fa.hub; rw [e, cr] at this; omega
  have h_br : h_b ≠ r := fun e => by have := fb.hub; rw [e, cr] at this; omega
  have hₐwₐ : hₐ ≠ wₐ := fun e => G.irrefl _ (e ▸ fa.hw)
  have h_bw_b : h_b ≠ w_b := fun e => G.irrefl _ (e ▸ fb.hw)
  have hₐw_b : hₐ ≠ w_b := fun e => by have := fa.hub; rw [e, fb.door.2] at this; omega
  have h_bwₐ : h_b ≠ wₐ := fun e => by have := fb.hub; rw [e, fa.door.2] at this; omega
  have pa_r : Pₐ r = 0 := by have := fa.le r; omega
  have pb_r : P_b r = 0 := by have := fb.le r; omega
  have pa_wₐ : Pₐ wₐ = 0 := by have := fa.le wₐ; have := fa.door.2; omega
  have pa_w_b : Pₐ w_b = 0 := by have := fa.le w_b; have := fb.door.2; omega
  have pb_wₐ : P_b wₐ = 0 := by have := fb.le wₐ; have := fa.door.2; omega
  have pb_w_b : P_b w_b = 0 := by have := fb.le w_b; have := fb.door.2; omega
  have pa_hₐ : Pₐ hₐ = 0 := by have := fa.le hₐ; have := fa.even hₐ; have := fa.hub; omega
  have pb_hₐ : P_b hₐ = 0 := by have := fb.le hₐ; have := fb.even hₐ; have := fa.hub; omega
  have pa_h_b : Pₐ h_b = 0 := by have := fa.le h_b; have := fa.even h_b; have := fb.hub; omega
  have pb_h_b : P_b h_b = 0 := by have := fb.le h_b; have := fb.even h_b; have := fb.hub; omega
  let m1 : Arcs V := fun u v => if v = hₐ then Pₐ u / 2 else 0
  let m2 : Arcs V := fun u v => if v = h_b then P_b u / 2 else 0
  let m3 : Arcs V := fun u v => (if u = hₐ ∧ v = wₐ then 1 else 0) + (if u = h_b ∧ v = w_b then 1 else 0)
  let m4 : Arcs V := fun u v =>
    (if u = wₐ ∧ v = r then into G m wₐ else 0) + (if u = w_b ∧ v = r then into G m w_b else 0)
  let M : Arcs V := addArcs (addArcs (addArcs (addArcs m m1) m2) m3) m4
  have out1 : ∀ v, outOf G m1 v = Pₐ v / 2 := fun v => by
    unfold outOf m1; exact total_ite_eq G.nodup (G.complete hₐ) _
  have out2 : ∀ v, outOf G m2 v = P_b v / 2 := fun v => by
    unfold outOf m2; exact total_ite_eq G.nodup (G.complete h_b) _
  have in1 : ∀ v, into G m1 v = if v = hₐ then 2 else 0 := fun v => by
    unfold into m1
    by_cases e : v = hₐ
    · subst e; simp only [if_true]; exact half_four fa.four fa.even
    · simp only [if_neg e]; exact total_zero_of_all_zero fun _ _ => rfl
  have in2 : ∀ v, into G m2 v = if v = h_b then 2 else 0 := fun v => by
    unfold into m2
    by_cases e : v = h_b
    · subst e; simp only [if_true]; exact half_four fb.four fb.even
    · simp only [if_neg e]; exact total_zero_of_all_zero fun _ _ => rfl
  have out3 : ∀ v, outOf G m3 v = (if v = hₐ then 1 else 0) + (if v = h_b then 1 else 0) := fun v => by
    unfold outOf m3; rw [total_add]
    have t1 : total G.verts (fun b => if v = hₐ ∧ b = wₐ then 1 else 0) = if v = hₐ then 1 else 0 := by
      by_cases e : v = hₐ
      · subst e; simp only [true_and, if_true]; exact total_ite_eq G.nodup (G.complete wₐ) 1
      · simp only [e, false_and, if_false]; exact total_zero_of_all_zero fun _ _ => rfl
    have t2 : total G.verts (fun b => if v = h_b ∧ b = w_b then 1 else 0) = if v = h_b then 1 else 0 := by
      by_cases e : v = h_b
      · subst e; simp only [true_and, if_true]; exact total_ite_eq G.nodup (G.complete w_b) 1
      · simp only [e, false_and, if_false]; exact total_zero_of_all_zero fun _ _ => rfl
    omega
  have in3 : ∀ v, into G m3 v = (if v = wₐ then 1 else 0) + (if v = w_b then 1 else 0) := fun v => by
    unfold into m3; rw [total_add]
    have t1 : total G.verts (fun a => if a = hₐ ∧ v = wₐ then 1 else 0) = if v = wₐ then 1 else 0 := by
      by_cases e : v = wₐ
      · subst e; simp only [and_true, if_true]; exact total_ite_eq G.nodup (G.complete hₐ) 1
      · simp only [e, and_false, if_false]; exact total_zero_of_all_zero fun _ _ => rfl
    have t2 : total G.verts (fun a => if a = h_b ∧ v = w_b then 1 else 0) = if v = w_b then 1 else 0 := by
      by_cases e : v = w_b
      · subst e; simp only [and_true, if_true]; exact total_ite_eq G.nodup (G.complete h_b) 1
      · simp only [e, and_false, if_false]; exact total_zero_of_all_zero fun _ _ => rfl
    omega
  have out4 : ∀ v, outOf G m4 v = (if v = wₐ then into G m wₐ else 0) + (if v = w_b then into G m w_b else 0) := fun v => by
    unfold outOf m4; rw [total_add]
    have t1 : total G.verts (fun b => if v = wₐ ∧ b = r then into G m wₐ else 0) = if v = wₐ then into G m wₐ else 0 := by
      by_cases e : v = wₐ
      · subst e; simp only [true_and, if_true]; exact total_ite_eq G.nodup (G.complete r) _
      · simp only [e, false_and, if_false]; exact total_zero_of_all_zero fun _ _ => rfl
    have t2 : total G.verts (fun b => if v = w_b ∧ b = r then into G m w_b else 0) = if v = w_b then into G m w_b else 0 := by
      by_cases e : v = w_b
      · subst e; simp only [true_and, if_true]; exact total_ite_eq G.nodup (G.complete r) _
      · simp only [e, false_and, if_false]; exact total_zero_of_all_zero fun _ _ => rfl
    omega
  have in4 : ∀ v, into G m4 v = if v = r then into G m wₐ + into G m w_b else 0 := fun v => by
    unfold into m4; rw [total_add]
    by_cases e : v = r
    · subst e; simp only [and_true, if_true]
      rw [total_ite_eq G.nodup (G.complete wₐ), total_ite_eq G.nodup (G.complete w_b)]; rfl
    · simp only [e, and_false, if_false]
      rw [total_zero_of_all_zero (fun _ _ => rfl)]
  have hit_sum : into G m r + into G m wₐ + into G m w_b = 2 := by
    have eq3 : total G.verts (fun v => if v = r ∨ v = wₐ ∨ v = w_b then into G m v else 0) =
        total G.verts (fun v => (if v = r then into G m r else 0) +
          (if v = wₐ then into G m wₐ else 0) + (if v = w_b then into G m w_b else 0)) := by
      refine total_congr fun v _ => ?_
      by_cases e1 : v = r
      · subst e1; simp [wₐr.symm, w_br.symm]
      · by_cases e2 : v = wₐ
        · subst e2; simp [e1, ww]
        · by_cases e3 : v = w_b
          · subst e3; simp [e1, e2]
          · simp [e1, e2, e3]
    rw [eq3, total_add, total_add,
      total_ite_eq G.nodup (G.complete r), total_ite_eq G.nodup (G.complete wₐ),
      total_ite_eq G.nodup (G.complete w_b)] at mhit
    exact mhit
  refine delivers_of_flowK (m := M) ⟨fun a b pos => ?_, fun b => ?_, ?_, fun v vr => ?_⟩
  · simp only [M, addArcs] at pos
    by_cases q0 : 0 < m a b
    · exact madj a b q0
    · by_cases q1 : 0 < m1 a b
      · simp only [m1] at q1; split at q1
        · next e => subst e; exact fa.near a (by omega)
        · omega
      · by_cases q2 : 0 < m2 a b
        · simp only [m2] at q2; split at q2
          · next e => subst e; exact fb.near a (by omega)
          · omega
        · by_cases q3 : 0 < m3 a b
          · simp only [m3] at q3
            by_cases e1 : a = hₐ ∧ b = wₐ
            · exact e1.1 ▸ e1.2 ▸ fa.hw
            · by_cases e2 : a = h_b ∧ b = w_b
              · exact e2.1 ▸ e2.2 ▸ fb.hw
              · simp [e1, e2] at q3
          · have q4 : 0 < m4 a b := by omega
            simp only [m4] at q4
            by_cases e1 : a = wₐ ∧ b = r
            · exact e1.1 ▸ e1.2 ▸ fa.door.1
            · by_cases e2 : a = w_b ∧ b = r
              · exact e2.1 ▸ e2.2 ▸ fb.door.1
              · simp [e1, e2] at q4
  · simp only [M, addArcs, mstop r (.inl rfl) b, m1, m2, m3, m4, pa_r, pb_r,
      hₐr.symm, h_br.symm, wₐr.symm, w_br.symm, false_and, if_false, Nat.zero_div]
    split <;> split <;> rfl
  · simp only [M, into_addArcs, in1, in2, in3, in4, if_pos rfl, ite_true,
      if_neg hₐr.symm, if_neg h_br.symm, if_neg wₐr.symm, if_neg w_br.symm]
    omega
  · simp only [M, outOf_addArcs, into_addArcs, out1, out2, out3, out4, in1, in2, in3, in4, if_neg vr]
    have av := avail v; have epa := fa.even v; have epb := fb.even v
    by_cases vw1 : v = wₐ
    · have zm : outOf G m wₐ = 0 := total_zero_of_all_zero fun b _ => mstop wₐ (.inr (.inl rfl)) b
      have c1 := mcap wₐ (.inr (.inl rfl)); rw [if_neg wₐr] at c1
      rw [vw1] at av epa epb ⊢
      simp only [ite_true, if_neg ww, if_neg hₐwₐ.symm, if_neg h_bwₐ.symm, pa_wₐ, pb_wₐ, zm]; omega
    · by_cases vw2 : v = w_b
      · have zm : outOf G m w_b = 0 := total_zero_of_all_zero fun b _ => mstop w_b (.inr (.inr rfl)) b
        have c2 := mcap w_b (.inr (.inr rfl)); rw [if_neg w_br] at c2
        rw [vw2] at av epa epb ⊢
        simp only [ite_true, if_neg ww.symm, if_neg hₐw_b.symm, if_neg h_bw_b.symm, pa_w_b, pb_w_b, zm]; omega
      · have ns : ¬ (v = r ∨ v = wₐ ∨ v = w_b) := fun h => h.elim vr (fun h => h.elim vw1 vw2)
        obtain ⟨b1, b2, b3⟩ := mbal v ns
        have im : 2 * outOf G m v ≤ (if Pass v then 1 else 0) + 2 * sup v + into G m v := by
          by_cases hp : Pass v
          · have := b2 hp; rw [if_pos hp]; omega
          · have := b3 hp; rw [if_neg hp]; omega
        by_cases vh1 : v = hₐ
        · rw [vh1] at av epa epb im ⊢
          simp only [ite_true, if_neg hh, if_neg hₐwₐ, if_neg hₐw_b, pa_hₐ, pb_hₐ] at *
          omega
        · by_cases vh2 : v = h_b
          · rw [vh2] at av epa epb im ⊢
            simp only [ite_true, if_neg hh.symm, if_neg h_bwₐ, if_neg h_bw_b, pa_h_b, pb_h_b] at *
            omega
          · simp only [if_neg vh1, if_neg vh2, if_neg vw1, if_neg vw2] at *
            omega

/-! ## Section 4: Connectivity of the four hubs in `O` (`all_joined`) -/

namespace FFFH

/-- A single odd component `S` containing a pair `x` sends `1` pebble to any neighbour `z ∉ S`. -/
theorem comp_send_rim {S : V → Prop} {x u z : V} (P : Board V) (px : 2 ≤ P x)
    (j : Join G S x u) (uz : G.adj u z) (nz : ¬ S z) :
    Can G (onSet S ⊞ P) (single z 1) := by
  refine (go (G := G) j uz nz).more fun v => ?_
  by_cases vx : v = x
  · subst vx; simp [addBoard, single]; omega
  · simp [addBoard, single, vx]

/-- By 2-connectivity, an `O`-component containing `u ∈ O` touches either `r` or some zero site `z ≠ w₀`. -/
theorem comp_touches_other (D : FFFH G r C) {u w₀ : V} (hu : D.O u) (w₀r : w₀ ≠ r) :
    ∃ t z, Join G D.O u t ∧ G.adj t z ∧ (z = r ∨ (C z = 0 ∧ z ≠ r ∧ z ≠ w₀)) := by
  have nr : ¬ Join G D.O u r := fun h => by have := h.last; simp [O, D.root] at this
  obtain ⟨t, z, ht, hz, tz, zw, _⟩ := cutless_of_two D.conn (Join G D.O u) w₀ w₀r
    ⟨u, .refl hu⟩ nr (fun _ _ => id)
  have cz : C z = 0 := (D.not_O_iff_zero z).1 fun oz => hz (ht.tail tz oz)
  by_cases zr : z = r
  · exact ⟨t, z, ht, tz, .inl zr⟩
  · exact ⟨t, z, ht, tz, .inr ⟨cz, zr, zw⟩⟩

/-- Any `O`-component `K := Join G D.O h` holding a full group `(P, h, w)` either wins `1` internally
    using `onSet K ⊞ P`, OR touches at least two distinct doors in `{w₁, w₂, w₃, w₄} \ {w}` (and not `r`). -/
theorem full_comp_win_or_two_doors (D : FFFH G r C) {P : Board V} {h w : V}
    (f : FullAt G r C P h w) :
    Can G (onSet (Join G D.O h) ⊞ P) (single r 1) ∨
      ((∀ t, Join G D.O h t → ¬ G.adj t r) ∧
        ∃ d₁ d₂, d₁ ≠ d₂ ∧ d₁ ≠ w ∧ d₂ ≠ w ∧ C d₁ = 0 ∧ C d₂ = 0 ∧ d₁ ≠ r ∧ d₂ ≠ r ∧
          (∃ t, Join G D.O h t ∧ G.adj t d₁) ∧ (∃ t, Join G D.O h t ∧ G.adj t d₂)) := by
  classical
  let K : V → Prop := Join G D.O h
  have oh : D.O h := by simp [O, f.hub]
  have hK : K h := .refl oh
  obtain ⟨x, px, xh⟩ := full_some_pair f
  have ox : D.O x := by have := D.ff.1 x; have := f.le x; simp [O]; omega
  have xK : K x := hK.tail (G.symm xh) ox
  by_cases hitR : ∃ t, K t ∧ G.adj t r
  · obtain ⟨t, ht, tr⟩ := hitR
    have nr : ¬ K r := fun k => by have := k.last; simp [O, D.root] at this
    exact .inl (comp_send_rim P px (Join.in_comp (xK.symm.trans ht) xK) tr nr)
  have noR : ∀ t, K t → ¬ G.adj t r := fun t ht tr => hitR ⟨t, ht, tr⟩
  by_cases twoD : ∃ d₁ d₂, d₁ ≠ d₂ ∧ d₁ ≠ w ∧ d₂ ≠ w ∧ C d₁ = 0 ∧ C d₂ = 0 ∧ d₁ ≠ r ∧ d₂ ≠ r ∧
      (∃ t, K t ∧ G.adj t d₁) ∧ (∃ t, K t ∧ G.adj t d₂)
  · exact .inr ⟨noR, twoD⟩
  left
  have wr : w ≠ r := fun e => G.irrefl _ (e ▸ f.door.1)
  obtain ⟨t₀, c, ht₀, tc, hc⟩ := D.comp_touches_other oh wr
  rcases hc with rfl | ⟨cc, cr, cw⟩
  · exact absurd tc (noR t₀ ht₀)
  have c_adj_r : G.adj c r := by
    rcases D.only_zero c cc with e | e | e | e | e
    · exact absurd e cr
    · exact e ▸ D.f₁.door.1
    · exact e ▸ D.f₂.door.1
    · exact e ▸ D.f₃.door.1
    · exact e ▸ D.door₄.1
  have exit : ∀ u v, K u → G.adj u v → K v ∨ v = w ∨ v = c := by
    intro u v hu uv
    by_cases ov : D.O v
    · exact .inl (hu.tail uv ov)
    · have cv : C v = 0 := (D.not_O_iff_zero v).1 ov
      have vr : v ≠ r := fun e => noR u hu (e ▸ uv)
      by_cases vw : v = w
      · exact .inr (.inl vw)
      · by_cases vc : v = c
        · exact .inr (.inr vc)
        · exfalso; exact twoD ⟨c, v, Ne.symm vc, cw, vw, cc, cv, cr, vr, ⟨t₀, ht₀, tc⟩, ⟨u, hu, uv⟩⟩
  have on_P : ∀ v, 1 ≤ P v / 2 → K v := fun v hv =>
    hK.tail (G.symm (f.near v (by omega))) (by have := f.le v; have := D.ff.1 v; simp [O]; omega)
  have k_r : ¬ K r := fun k => by have := k.last; simp [O, D.root] at this
  have k_w : ¬ K w := fun k => by have := k.last; have := f.door.2; unfold O at this; omega
  have k_c : ¬ K c := fun k => by have := k.last; simp [O, cc] at this
  have eq_loaded : leBoard (loaded K (fun v => P v / 2)) (onSet K ⊞ P) := fun v => by
    have ev := f.even v; simp only [loaded, addBoard, onSet]; split <;> omega
  rcases group_out D.all (by have := D.seven; have := D.ev; omega) exit k_r wr.symm cr.symm k_w k_c on_P
      (Nat.le_of_eq (half_four f.four f.even).symm) hK f.hw (fun v hv => f.near v (by omega)) with k | k
  · exact ((Can.deliver.2 k).more eq_loaded).trans (Can.move f.door.1)
  · exact ((Can.deliver.2 k).more eq_loaded).trans (Can.move c_adj_r)

/-- A component holding any group (full or half) either wins `1` internally or touches another door. -/
theorem any_comp_win_or_door (D : FFFH G r C) {P : Board V} {h w x : V}
    (px : 2 ≤ P x) (xh : G.adj x h) (oh : D.O h) (ox : D.O x) (wr : w ≠ r) :
    Can G (onSet (Join G D.O h) ⊞ P) (single r 1) ∨
      ∃ d, d ≠ w ∧ C d = 0 ∧ d ≠ r ∧ ∃ t, Join G D.O h t ∧ G.adj t d := by
  let K : V → Prop := Join G D.O h
  have xK : K x := (Join.refl oh).tail (G.symm xh) ox
  obtain ⟨t, z, ht, tz, hz⟩ := D.comp_touches_other oh wr
  rcases hz with zr | ⟨cz, zr, zw⟩
  · have nr : ¬ K r := fun k => by have := k.last; simp [O, D.root] at this
    exact .inl (comp_send_rim P px (Join.in_comp (xK.symm.trans ht) xK) (zr ▸ tz) nr)
  · exact .inr ⟨z, zw, cz, zr, t, ht, tz⟩

theorem deliver_of_can (D : FFFH G r C) {A B : Board V}
    (hA : Can G A (single r 1)) (hB : Can G B (single r 1)) (le : leBoard (A ⊞ B) C) :
    Delivers G C r 2 :=
  delivers_mono (G := G) le (can_two_wins hA hB)

/-- Two groups in the SAME component `K` (at least one full) win `1` using `onSet K ⊞ P_full ⊞ P_other`. -/
theorem comp_two_groups_win (D : FFFH G r C) {P Q : Board V} {h w x : V} {K : V → Prop}
    (f : FullAt G r C P h w) (qx : 2 ≤ Q x) (j : Join G K x h) :
    Can G (onSet K ⊞ P ⊞ Q) (single r 1) := by
  refine (full_win_with_extra f j).more fun v => ?_
  by_cases vx : v = x
  · subst vx; simp [addBoard, single]; omega
  · simp [addBoard, single, vx]

/-- Two groups in DISJOINT `O`-components where the first touches the door of the second win `1`. -/
theorem pair_touch_win (D : FFFH G r C) {P₁ P₂ : Board V} {h₁ h₂ w₂ x₁ x₂ : V}
    (px1 : 2 ≤ P₁ x₁) (x1h1 : G.adj x₁ h₁) (oh1 : D.O h₁) (ox1 : D.O x₁)
    (px2 : 2 ≤ P₂ x₂) (x2h2 : G.adj x₂ h₂) (h2w2 : G.adj h₂ w₂) (door2 : Exit G r C w₂) (oh2 : D.O h₂)
    (touch : ∃ t, Join G D.O h₁ t ∧ G.adj t w₂) :
    Can G (onSet (Join G D.O h₁) ⊞ P₁ ⊞ (onSet (Join G D.O h₂) ⊞ P₂)) (single r 1) := by
  obtain ⟨t, ht, tw⟩ := touch
  have x1K : Join G D.O h₁ x₁ := (Join.refl oh1).tail (G.symm x1h1) ox1
  have nw : ¬ Join G D.O h₁ w₂ := fun k => by have := k.last; have := door2.2; unfold O at this; omega
  have s1 : Can G (onSet (Join G D.O h₁) ⊞ P₁) (single w₂ 1) :=
    comp_send_rim P₁ px1 (Join.in_comp (x1K.symm.trans ht) x1K) tw nw
  have s2 : Can G (onSet (Join G D.O h₂) ⊞ P₂) (single w₂ 1) := by
    refine (can_half_door x2h2 h2w2).more fun v => ?_
    have h2K : Join G D.O h₂ h₂ := .refl oh2
    have xh_ne : x₂ ≠ h₂ := fun e => G.irrefl _ (e ▸ x2h2)
    by_cases vx : v = x₂
    · rw [vx]; simp [addBoard, single, xh_ne]; omega
    · by_cases vh : v = h₂
      · rw [vh]; simp [addBoard, onSet, single, h2K, xh_ne.symm]
      · simp [addBoard, single, vx, vh]
  exact can_join_door door2.1 s1 s2

/-- Partition `(2 + 2)`: two disjoint `O`-components each containing two groups (one full in each). -/
theorem split_two_two (D : FFFH G r C)
    (P₁ P₂ P₃ P₄ : Board V) (h₁ h₂ h₃ h₄ w₁ w₃ x₂ x₄ : V)
    (cov : ∀ v, onSet D.O v + P₁ v + P₂ v + P₃ v + P₄ v ≤ C v)
    (f₁ : FullAt G r C P₁ h₁ w₁) (f₃ : FullAt G r C P₃ h₃ w₃)
    (px2 : 2 ≤ P₂ x₂) (x2h2 : G.adj x₂ h₂) (ox2 : D.O x₂)
    (px4 : 2 ≤ P₄ x₄) (x4h4 : G.adj x₄ h₄) (ox4 : D.O x₄)
    (j12 : Join G D.O h₁ h₂) (j34 : Join G D.O h₃ h₄) (sep : ¬ Join G D.O h₁ h₃) :
    Delivers G C r 2 := by
  let K₁ := Join G D.O h₁
  let K₃ := Join G D.O h₃
  have o₁ : D.O h₁ := by simp [O, f₁.hub]
  have o₃ : D.O h₃ := by simp [O, f₃.hub]
  have x2K : K₁ x₂ := j12.tail (G.symm x2h2) ox2
  have x4K : K₃ x₄ := j34.tail (G.symm x4h4) ox4
  have w1 : Can G (onSet K₁ ⊞ P₁ ⊞ P₂) (single r 1) :=
    comp_two_groups_win D f₁ px2 (Join.in_comp (x2K.symm.trans (.refl o₁)) x2K)
  have w2 : Can G (onSet K₃ ⊞ P₃ ⊞ P₄) (single r 1) :=
    comp_two_groups_win D f₃ px4 (Join.in_comp (x4K.symm.trans (.refl o₃)) x4K)
  refine D.deliver_of_can w1 w2 fun v => ?_
  have c := cov v
  simp only [addBoard, onSet] at c ⊢
  by_cases a : K₁ v <;> by_cases b : K₃ v
  · exact absurd (a.trans b.symm) sep
  · rw [if_pos a.last] at c; simp only [if_pos a, if_neg b]; omega
  · rw [if_pos b.last] at c; simp only [if_neg a, if_pos b]; omega
  · simp only [if_neg a, if_neg b]; omega

/-- Partition `(3 + 1)`: `K` holds three groups (`g₁, g₂` full, `g₃` full or half), `K'` holds `g₄`
    (with at least one of `g₃, g₄` full). Always delivers `2`. -/
theorem split_three_one (D : FFFH G r C)
    (P₁ P₂ P₃ P₄ : Board V) (h₁ h₂ h₃ h₄ w₁ w₂ w₃ w₄ : V)
    (cov : ∀ v, onSet D.O v + P₁ v + P₂ v + P₃ v + P₄ v ≤ C v)
    (f₁ : FullAt G r C P₁ h₁ w₁) (f₂ : FullAt G r C P₂ h₂ w₂)
    (g₃₄ : (FullAt G r C P₃ h₃ w₃ ∧ (∃ x₄, 2 ≤ P₄ x₄ ∧ G.adj x₄ h₄ ∧ D.O h₄ ∧ D.O x₄ ∧ Exit G r C w₄)) ∨
           ((∃ x₃, 2 ≤ P₃ x₃ ∧ G.adj x₃ h₃ ∧ D.O x₃) ∧ FullAt G r C P₄ h₄ w₄))
    (j12 : Join G D.O h₁ h₂) (j13 : Join G D.O h₁ h₃) (sep : ¬ Join G D.O h₁ h₄)
    (only_w : ∀ v, C v = 0 → v = r ∨ v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄) :
    Delivers G C r 2 := by
  classical
  let K : V → Prop := Join G D.O h₁
  let K' : V → Prop := Join G D.O h₄
  have dis : ∀ v, K v → K' v → False := fun v kv kv' => sep (kv.trans kv'.symm)
  have o₁ : D.O h₁ := by simp [O, f₁.hub]
  have o₂ : D.O h₂ := by simp [O, f₂.hub]
  have o₄ : D.O h₄ := by
    rcases g₃₄ with ⟨_, _, _, _, oh4, _, _⟩ | ⟨_, f4⟩
    · exact oh4
    · simp [O, f4.hub]
  have h1K : K h₁ := .refl o₁
  have h2K : K h₂ := j12
  have h3K : K h₃ := j13
  obtain ⟨x₁, px1, x1h1⟩ := full_some_pair f₁
  obtain ⟨x₂, px2, x2h2⟩ := full_some_pair f₂
  have ox1 : D.O x₁ := by have := D.ff.1 x₁; have := f₁.le x₁; simp [O]; omega
  have ox2 : D.O x₂ := by have := D.ff.1 x₂; have := f₂.le x₂; simp [O]; omega
  have x1K : K x₁ := h1K.tail (G.symm x1h1) ox1
  have x2K : K x₂ := h2K.tail (G.symm x2h2) ox2
  obtain ⟨x₃, px3, x3h3, ox3⟩ : ∃ x₃, 2 ≤ P₃ x₃ ∧ G.adj x₃ h₃ ∧ D.O x₃ := by
    rcases g₃₄ with ⟨f3, _⟩ | ⟨⟨x, px, xh, ox⟩, _⟩
    · obtain ⟨x, px, xh⟩ := full_some_pair f3
      exact ⟨x, px, xh, by have := D.ff.1 x; have := f3.le x; simp [O]; omega⟩
    · exact ⟨x, px, xh, ox⟩
  obtain ⟨x₄, px4, x4h4, ox4, door4⟩ : ∃ x₄, 2 ≤ P₄ x₄ ∧ G.adj x₄ h₄ ∧ D.O x₄ ∧ Exit G r C w₄ := by
    rcases g₃₄ with ⟨_, ⟨x, px, xh, _, ox, d4⟩⟩ | ⟨_, f4⟩
    · exact ⟨x, px, xh, ox, d4⟩
    · obtain ⟨x, px, xh⟩ := full_some_pair f4
      exact ⟨x, px, xh, by have := D.ff.1 x; have := f4.le x; simp [O]; omega, f4.door⟩
  have x3K : K x₃ := h3K.tail (G.symm x3h3) ox3
  have x4K' : K' x₄ := (Join.refl o₄).tail (G.symm x4h4) ox4
  have K_le : ∀ v, onSet K v + onSet K' v + P₁ v + P₂ v + P₃ v + P₄ v ≤ C v := fun v => by
    have c := cov v; have d := dis v
    simp only [onSet] at c ⊢
    by_cases a : K v <;> by_cases b : K' v
    · exact absurd b (d a)
    · rw [if_pos a.last] at c; simp only [if_pos a, if_neg b]; omega
    · rw [if_pos b.last] at c; simp only [if_neg a, if_pos b]; omega
    · simp only [if_neg a, if_neg b]; omega
  have if_win : Can G (onSet K' ⊞ P₄) (single r 1) → Delivers G C r 2 := fun w4 => by
    have wK : Can G (onSet K ⊞ P₁ ⊞ P₂) (single r 1) :=
      comp_two_groups_win D f₁ px2 (Join.in_comp (x2K.symm.trans h1K) x2K)
    exact D.deliver_of_can wK w4 fun v => by have := K_le v; simp [addBoard]; omega
  have help_at : ∀ (Pa Pb Pc : Board V) (ha hb wa wb : V),
      FullAt G r C Pa ha wa → FullAt G r C Pb hb wb →
      (∃ xc, 2 ≤ Pc xc ∧ K xc) → K ha → K hb →
      (∀ v, onSet K v + onSet K' v + Pa v + Pb v + Pc v + P₄ v ≤ C v) →
      (∃ t, K' t ∧ G.adj t wa) → Delivers G C r 2 := by
    intro Pa Pb Pc ha hb wa wb fa fb ⟨xc, pxc, xcK⟩ haK hbK kle ⟨t, ht, twa⟩
    have nwa : ¬ K' wa := fun k => by have := k.last; have := fa.door.2; unfold O at this; omega
    have send4 : Can G (onSet K' ⊞ P₄) (single wa 1) :=
      comp_send_rim P₄ px4 (Join.in_comp (x4K'.symm.trans ht) x4K') twa nwa
    have neu : Can G (Pa ⊞ single ha 1) (single ha 1 ⊞ single wa 1) := full_neutral fa
    have s_comb : Can G (onSet K' ⊞ P₄ ⊞ (Pa ⊞ single ha 1) ⊞ onSet (fun v => K v ∧ v ≠ ha) ⊞ Pb ⊞ Pc)
        ((single wa 1 ⊞ single wa 1) ⊞ (onSet K ⊞ Pb ⊞ Pc)) := by
      have c2 := (send4.add neu).left (onSet (fun v => K v ∧ v ≠ ha) ⊞ Pb ⊞ Pc)
      refine (c2.more fun v => ?_).less fun v => ?_
      · simp [addBoard]; omega
      · by_cases vha : v = ha
        · subst vha; simp [addBoard, onSet, single, haK]; omega
        · by_cases kv : K v <;> simp [addBoard, onSet, single, kv, vha] <;> omega
    have win1 : Can G (single wa 1 ⊞ single wa 1) (single r 1) :=
      can_join_door fa.door.1 (Can.refl _) (Can.refl _)
    have win2 : Can G (onSet K ⊞ Pb ⊞ Pc) (single r 1) :=
      comp_two_groups_win D fb pxc (Join.in_comp (xcK.symm.trans hbK) xcK)
    refine delivers_mono (G := G) (fun v => ?_)
      (Can.deliver.1 ((s_comb.trans (win1.add win2)).less fun v => by
        by_cases vr : v = r <;> simp [addBoard, single, vr]))
    have l := kle v
    by_cases vha : v = ha
    · subst vha; simp [addBoard, onSet, single, haK] at l ⊢; omega
    · by_cases kv : K v <;> simp [addBoard, onSet, single, kv, vha] at l ⊢ <;> omega
  rcases g₃₄ with ⟨f3, _⟩ | ⟨_, f4⟩
  · -- `g₁, g₂, g₃` are all full; `g₄` touches either `r` or one of `{w₁, w₂, w₃}`.
    have w4r : w₄ ≠ r := fun e => G.irrefl _ (e ▸ door4.1)
    rcases D.any_comp_win_or_door px4 x4h4 o₄ ox4 w4r with w4 | ⟨d, dw4, cd, dr, t, ht, td⟩
    · exact if_win w4
    · rcases only_w d cd with e | e | e | e | e
      · exact absurd e dr
      · exact help_at P₁ P₂ P₃ h₁ h₂ w₁ w₂ f₁ f₂ ⟨x₃, px3, x3K⟩ h1K h2K K_le ⟨t, ht, e ▸ td⟩
      · exact help_at P₂ P₁ P₃ h₂ h₁ w₂ w₁ f₂ f₁ ⟨x₃, px3, x3K⟩ h2K h1K
          (fun v => by have := K_le v; omega) ⟨t, ht, e ▸ td⟩
      · exact help_at P₃ P₁ P₂ h₃ h₁ w₃ w₁ f3 f₁ ⟨x₂, px2, x2K⟩ h3K h1K
          (fun v => by have := K_le v; omega) ⟨t, ht, e ▸ td⟩
      · exact absurd e dw4
  · -- `g₄` is FULL, so if `K'` doesn't win internally, it touches two doors in `{w₁, w₂, w₃}`, hence `w₁` or `w₂`.
    rcases D.full_comp_win_or_two_doors f4 with w4 | ⟨_, d₁, d₂, dd, d1w4, d2w4, cd1, cd2, d1r, d2r, t1, t2⟩
    · exact if_win w4
    · have mem : ∀ d, C d = 0 → d ≠ r → d ≠ w₄ → d = w₁ ∨ d = w₂ ∨ d = w₃ := fun d cd dr dw4 => by
        rcases only_w d cd with e | e | e | e | e
        · exact absurd e dr
        · exact .inl e
        · exact .inr (.inl e)
        · exact .inr (.inr e)
        · exact absurd e dw4
      have touch12 : (∃ t, K' t ∧ G.adj t w₁) ∨ (∃ t, K' t ∧ G.adj t w₂) := by
        rcases mem d₁ cd1 d1r d1w4 with e1 | e1 | e1
        · exact .inl (e1 ▸ t1)
        · exact .inr (e1 ▸ t1)
        · rcases mem d₂ cd2 d2r d2w4 with e2 | e2 | e2
          · exact .inl (e2 ▸ t2)
          · exact .inr (e2 ▸ t2)
          · exact absurd (e1.trans e2.symm) dd
      rcases touch12 with tw1 | tw2
      · exact help_at P₁ P₂ P₃ h₁ h₂ w₁ w₂ f₁ f₂ ⟨x₃, px3, x3K⟩ h1K h2K K_le tw1
      · exact help_at P₂ P₁ P₃ h₂ h₁ w₂ w₁ f₂ f₁ ⟨x₃, px3, x3K⟩ h2K h1K
          (fun v => by have := K_le v; omega) tw2

/-- Partition `(2 + 1 + 1)`: `K` holds `{g₁, g₂}` (`g₁` full), `K₃` holds FULL `g₃`, `K₄` holds `g₄`. -/
theorem split_two_one_one (D : FFFH G r C)
    (P₁ P₂ P₃ P₄ : Board V) (h₁ h₂ h₃ h₄ w₁ w₂ w₃ w₄ x₂ x₄ : V)
    (cov : ∀ v, onSet D.O v + P₁ v + P₂ v + P₃ v + P₄ v ≤ C v)
    (f₁ : FullAt G r C P₁ h₁ w₁) (f₃ : FullAt G r C P₃ h₃ w₃)
    (px2 : 2 ≤ P₂ x₂) (x2h2 : G.adj x₂ h₂) (h2w2 : G.adj h₂ w₂) (door2 : Exit G r C w₂) (oh2 : D.O h₂) (ox2 : D.O x₂)
    (px4 : 2 ≤ P₄ x₄) (x4h4 : G.adj x₄ h₄) (h4w4 : G.adj h₄ w₄) (door4 : Exit G r C w₄) (oh4 : D.O h₄) (ox4 : D.O x₄)
    (h12_ne : h₁ ≠ h₂) (j12 : Join G D.O h₁ h₂)
    (sep13 : ¬ Join G D.O h₁ h₃) (sep14 : ¬ Join G D.O h₁ h₄) (sep34 : ¬ Join G D.O h₃ h₄)
    (only_w : ∀ v, C v = 0 → v = r ∨ v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄) :
    Delivers G C r 2 := by
  classical
  let K := Join G D.O h₁
  let K₃ := Join G D.O h₃
  let K₄ := Join G D.O h₄
  have o₁ : D.O h₁ := by simp [O, f₁.hub]
  have o₃ : D.O h₃ := by simp [O, f₃.hub]
  obtain ⟨x₁, px1, x1h1⟩ := full_some_pair f₁
  obtain ⟨x₃, px3, x3h3⟩ := full_some_pair f₃
  have ox1 : D.O x₁ := by have := D.ff.1 x₁; have := f₁.le x₁; simp [O]; omega
  have ox3 : D.O x₃ := by have := D.ff.1 x₃; have := f₃.le x₃; simp [O]; omega
  have h1K : K h₁ := .refl o₁
  have x2K : K x₂ := j12.tail (G.symm x2h2) ox2
  have x3K3 : K₃ x₃ := (Join.refl o₃).tail (G.symm x3h3) ox3
  have x4K4 : K₄ x₄ := (Join.refl oh4).tail (G.symm x4h4) ox4
  have le3 : ∀ v, onSet K v + onSet K₃ v + onSet K₄ v + P₁ v + P₂ v + P₃ v + P₄ v ≤ C v := fun v => by
    have c := cov v
    simp only [onSet] at c ⊢
    by_cases a : K v <;> by_cases b : K₃ v <;> by_cases d : K₄ v
    · exact absurd (a.trans b.symm) sep13
    · exact absurd (a.trans b.symm) sep13
    · exact absurd (a.trans d.symm) sep14
    · rw [if_pos a.last] at c; simp only [if_pos a, if_neg b, if_neg d]; omega
    · exact absurd (b.trans d.symm) sep34
    · rw [if_pos b.last] at c; simp only [if_neg a, if_pos b, if_neg d]; omega
    · rw [if_pos d.last] at c; simp only [if_neg a, if_neg b, if_pos d]; omega
    · simp only [if_neg a, if_neg b, if_neg d]; omega
  have winK : Can G (onSet K ⊞ P₁ ⊞ P₂) (single r 1) :=
    comp_two_groups_win D f₁ px2 (Join.in_comp (x2K.symm.trans h1K) x2K)
  rcases D.full_comp_win_or_two_doors f₃ with w3 | ⟨_, d₁, d₂, dd, d1w3, d2w3, cd1, cd2, d1r, d2r, t1, t2⟩
  · exact D.deliver_of_can winK w3 fun v => by have := le3 v; simp only [addBoard, K, K₃, K₄] at this ⊢; omega
  have w4r : w₄ ≠ r := fun e => G.irrefl _ (e ▸ door4.1)
  rcases D.any_comp_win_or_door px4 x4h4 oh4 ox4 w4r with w4 | ⟨d, dw4, cd, dr, t4, ht4, t4d⟩
  · exact D.deliver_of_can winK w4 fun v => by have := le3 v; simp only [addBoard, K, K₃, K₄] at this ⊢; omega
  -- If `K₃` touches `w₄` or `K₄` touches `w₃`, then `K₃ + K₄` win #1 and `K` wins #2!
  by_cases t34 : ∃ t, K₃ t ∧ G.adj t w₄
  · have w34 := D.pair_touch_win px3 x3h3 o₃ ox3 px4 x4h4 h4w4 door4 oh4 t34
    exact D.deliver_of_can winK w34 fun v => by have := le3 v; simp only [addBoard, K, K₃, K₄] at this ⊢; omega
  by_cases t43 : ∃ t, K₄ t ∧ G.adj t w₃
  · have w43 := D.pair_touch_win px4 x4h4 oh4 ox4 px3 x3h3 f₃.hw f₃.door o₃ t43
    exact D.deliver_of_can winK w43 fun v => by have := le3 v; simp only [addBoard, K, K₃, K₄] at this ⊢; omega
  -- Otherwise `K₃` touches BOTH `w₁` and `w₂`, and `K₄` touches `w₁` or `w₂`.
  have k3_12 : ∀ e, C e = 0 → e ≠ r → e ≠ w₃ → (∃ t, K₃ t ∧ G.adj t e) → e = w₁ ∨ e = w₂ := by
    intro e ce er ew3 te
    rcases only_w e ce with h | h | h | h | h
    · exact absurd h er
    · exact .inl h
    · exact .inr h
    · exact absurd h ew3
    · exact absurd (h ▸ te) t34
  have k3_w1 : ∃ t, K₃ t ∧ G.adj t w₁ := by
    rcases k3_12 d₁ cd1 d1r d1w3 t1 with e1 | e1
    · exact e1 ▸ t1
    · rcases k3_12 d₂ cd2 d2r d2w3 t2 with e2 | e2
      · exact e2 ▸ t2
      · exact absurd (e1.trans e2.symm) dd
  have k3_w2 : ∃ t, K₃ t ∧ G.adj t w₂ := by
    rcases k3_12 d₁ cd1 d1r d1w3 t1 with e1 | e1
    · rcases k3_12 d₂ cd2 d2r d2w3 t2 with e2 | e2
      · exact absurd (e1.trans e2.symm) dd
      · exact e2 ▸ t2
    · exact e1 ▸ t1
  have k4_12 : (∃ t, K₄ t ∧ G.adj t w₁) ∨ (∃ t, K₄ t ∧ G.adj t w₂) := by
    rcases only_w d cd with e | e | e | e | e
    · exact absurd e dr
    · exact .inl ⟨t4, ht4, e ▸ t4d⟩
    · exact .inr ⟨t4, ht4, e ▸ t4d⟩
    · exact absurd ⟨t4, ht4, e ▸ t4d⟩ t43
    · exact absurd e dw4
  have s_half1 : Can G (P₁ ⊞ single h₁ 1) (single w₁ 1) :=
    (can_half_door x1h1 f₁.hw).more fun v => by
      by_cases vx : v = x₁
      · rw [vx]; simp [addBoard, single]; omega
      · simp [addBoard, single, vx]
  have s_half2 : Can G (P₂ ⊞ single h₂ 1) (single w₂ 1) :=
    (can_half_door x2h2 h2w2).more fun v => by
      by_cases vx : v = x₂
      · rw [vx]; simp [addBoard, single]; omega
      · simp [addBoard, single, vx]
  have h12_onK : ∀ v, single h₁ 1 v + single h₂ 1 v ≤ onSet K v := fun v => by
    have h2K : K h₂ := j12
    by_cases v1 : v = h₁
    · rw [v1]; simp [single, onSet, h1K, h12_ne]
    · by_cases v2 : v = h₂
      · rw [v2]; simp [single, onSet, h2K, h12_ne.symm]
      · simp [single, v1, v2]
  rcases k4_12 with ⟨t, ht, tw1⟩ | ⟨t, ht, tw2⟩
  · -- Pair `(K₄, g₁)` at `w₁` and `(K₃, g₂)` at `w₂`!
    obtain ⟨t', ht', tw2'⟩ := k3_w2
    have nw1 : ¬ K₄ w₁ := fun k => by have := k.last; have := f₁.door.2; unfold O at this; omega
    have nw2 : ¬ K₃ w₂ := fun k => by have := k.last; have := door2.2; unfold O at this; omega
    have wA := can_join_door f₁.door.1
      (comp_send_rim P₄ px4 (Join.in_comp (x4K4.symm.trans ht) x4K4) tw1 nw1) s_half1
    have wB := can_join_door door2.1
      (comp_send_rim P₃ px3 (Join.in_comp (x3K3.symm.trans ht') x3K3) tw2' nw2) s_half2
    exact D.deliver_of_can wA wB fun v => by
      have h1 := le3 v; have h2 := h12_onK v; simp only [addBoard, K, K₃, K₄] at h1 h2 ⊢; omega
  · -- Pair `(K₄, g₂)` at `w₂` and `(K₃, g₁)` at `w₁`!
    obtain ⟨t', ht', tw1'⟩ := k3_w1
    have nw2 : ¬ K₄ w₂ := fun k => by have := k.last; have := door2.2; unfold O at this; omega
    have nw1 : ¬ K₃ w₁ := fun k => by have := k.last; have := f₁.door.2; unfold O at this; omega
    have wA := can_join_door door2.1
      (comp_send_rim P₄ px4 (Join.in_comp (x4K4.symm.trans ht) x4K4) tw2 nw2) s_half2
    have wB := can_join_door f₁.door.1
      (comp_send_rim P₃ px3 (Join.in_comp (x3K3.symm.trans ht') x3K3) tw1' nw1) s_half1
    exact D.deliver_of_can wA wB fun v => by
      have h1 := le3 v; have h2 := h12_onK v; simp only [addBoard, K, K₃, K₄] at h1 h2 ⊢; omega

/-- Partition `(1 + 1 + 1 + 1)`: all four hubs in distinct `O`-components. -/
theorem split_four (D : FFFH G r C)
    (s12 : ¬ Join G D.O D.h₁ D.h₂) (s13 : ¬ Join G D.O D.h₁ D.h₃) (s14 : ¬ Join G D.O D.h₁ D.h₄)
    (s23 : ¬ Join G D.O D.h₂ D.h₃) (s24 : ¬ Join G D.O D.h₂ D.h₄) (s34 : ¬ Join G D.O D.h₃ D.h₄) :
    Delivers G C r 2 := by
  classical
  let K₁ := Join G D.O D.h₁
  let K₂ := Join G D.O D.h₂
  let K₃ := Join G D.O D.h₃
  let K₄ := Join G D.O D.h₄
  have le4 : ∀ v, onSet K₁ v + onSet K₂ v + onSet K₃ v + onSet K₄ v +
      D.P₁ v + D.P₂ v + D.P₃ v + D.P₄ v ≤ C v := fun v => by
    have c := D.cover v
    simp only [onSet] at c ⊢
    by_cases a : K₁ v
    · have nb : ¬ K₂ v := fun b => s12 (a.trans b.symm)
      have nc : ¬ K₃ v := fun b => s13 (a.trans b.symm)
      have nd : ¬ K₄ v := fun b => s14 (a.trans b.symm)
      rw [if_pos a.last] at c; simp only [if_pos a, if_neg nb, if_neg nc, if_neg nd]; omega
    · by_cases b : K₂ v
      · have nc : ¬ K₃ v := fun x => s23 (b.trans x.symm)
        have nd : ¬ K₄ v := fun x => s24 (b.trans x.symm)
        rw [if_pos b.last] at c; simp only [if_neg a, if_pos b, if_neg nc, if_neg nd]; omega
      · by_cases x : K₃ v
        · have nd : ¬ K₄ v := fun y => s34 (x.trans y.symm)
          rw [if_pos x.last] at c; simp only [if_neg a, if_neg b, if_pos x, if_neg nd]; omega
        · by_cases y : K₄ v
          · rw [if_pos y.last] at c; simp only [if_neg a, if_neg b, if_neg x, if_pos y]; omega
          · simp only [if_neg a, if_neg b, if_neg x, if_neg y]; omega
  obtain ⟨x₁, px1, x1h1⟩ := full_some_pair D.f₁
  obtain ⟨x₂, px2, x2h2⟩ := full_some_pair D.f₂
  obtain ⟨x₃, px3, x3h3⟩ := full_some_pair D.f₃
  have px4 : 2 ≤ D.P₄ D.x₄ := by rw [D.p₄_eq]; simp [single]
  have ox1 : D.O x₁ := by have := D.ff.1 x₁; have := D.f₁.le x₁; simp [O]; omega
  have ox2 : D.O x₂ := by have := D.ff.1 x₂; have := D.f₂.le x₂; simp [O]; omega
  have ox3 : D.O x₃ := by have := D.ff.1 x₃; have := D.f₃.le x₃; simp [O]; omega
  have ox4 : D.O D.x₄ := D.O_x₄
  -- Helper: if one component wins internally, a remaining full group touches another remaining door!
  have one_win_helps : ∀ (Pa Pb Pc Pd : Board V) (ha hb hc hd wa wb wc wd xa xb xc xd : V),
      (∀ v, onSet (Join G D.O ha) v + onSet (Join G D.O hb) v + onSet (Join G D.O hc) v +
            onSet (Join G D.O hd) v + Pa v + Pb v + Pc v + Pd v ≤ C v) →
      Can G (onSet (Join G D.O ha) ⊞ Pa) (single r 1) →
      FullAt G r C Pb hb wb →
      (2 ≤ Pc xc ∧ G.adj xc hc ∧ G.adj hc wc ∧ Exit G r C wc ∧ D.O hc ∧ D.O xc) →
      (2 ≤ Pd xd ∧ G.adj xd hd ∧ G.adj hd wd ∧ Exit G r C wd ∧ D.O hd ∧ D.O xd) →
      (∀ v, C v = 0 → v = r ∨ v = wa ∨ v = wb ∨ v = wc ∨ v = wd) →
      Delivers G C r 2 := by
    intro Pa Pb Pc Pd ha hb hc hd wa wb wc wd xa xb xc xd kle winA fb
      ⟨pxc, xchc, hcwc, dc, ohc, oxc⟩ ⟨pxd, xdhd, hdwd, dd_, ohd, oxd⟩ oz
    obtain ⟨xb', pxb, xbhb⟩ := full_some_pair fb
    have oxb : D.O xb' := by have := D.ff.1 xb'; have := fb.le xb'; simp [O]; omega
    have ohb : D.O hb := by simp [O, fb.hub]
    rcases D.full_comp_win_or_two_doors fb with winB | ⟨_, d₁, d₂, d12, d1wb, d2wb, cd1, cd2, d1r, d2r, t1, t2⟩
    · exact D.deliver_of_can winA winB fun v => by have := kle v; simp [addBoard]; omega
    · -- At least one of `d₁, d₂` is in `{wc, wd}` (since `d₁ ≠ d₂` and both `≠ r, wb`).
      have touch_cd : (∃ t, Join G D.O hb t ∧ G.adj t wc) ∨ (∃ t, Join G D.O hb t ∧ G.adj t wd) := by
        have mem : ∀ d, C d = 0 → d ≠ r → d ≠ wb → d = wa ∨ d = wc ∨ d = wd := fun d cd dr dwb => by
          rcases oz d cd with e | e | e | e | e
          · exact absurd e dr
          · exact .inl e
          · exact absurd e dwb
          · exact .inr (.inl e)
          · exact .inr (.inr e)
        rcases mem d₁ cd1 d1r d1wb with e1 | e1 | e1
        · rcases mem d₂ cd2 d2r d2wb with e2 | e2 | e2
          · exact absurd (e1.trans e2.symm) d12
          · exact .inl (e2 ▸ t2)
          · exact .inr (e2 ▸ t2)
        · exact .inl (e1 ▸ t1)
        · exact .inr (e1 ▸ t1)
      rcases touch_cd with tc | td
      · have wBC := D.pair_touch_win pxb xbhb ohb oxb pxc xchc hcwc dc ohc tc
        exact D.deliver_of_can winA wBC fun v => by have := kle v; simp [addBoard]; omega
      · have wBD := D.pair_touch_win pxb xbhb ohb oxb pxd xdhd hdwd dd_ ohd td
        exact D.deliver_of_can winA wBD fun v => by have := kle v; simp [addBoard]; omega
  -- Test if any of K₁, K₂, K₃, K₄ wins internally!
  rcases D.full_comp_win_or_two_doors D.f₁ with w1 | ⟨_, a₁, a₂, da, a1w1, a2w1, ca1, ca2, a1r, a2r, ta1, ta2⟩
  · exact one_win_helps D.P₁ D.P₂ D.P₃ D.P₄ D.h₁ D.h₂ D.h₃ D.h₄ D.w₁ D.w₂ D.w₃ D.w₄ x₁ x₂ x₃ D.x₄
      le4 w1 D.f₂ ⟨px3, x3h3, D.f₃.hw, D.f₃.door, D.O_h₃, ox3⟩
      ⟨px4, D.x₄h₄, D.h₄w₄, D.door₄, D.O_h₄, ox4⟩ D.only_zero
  rcases D.full_comp_win_or_two_doors D.f₂ with w2 | ⟨_, b₁, b₂, db, b1w2, b2w2, cb1, cb2, b1r, b2r, tb1, tb2⟩
  · exact one_win_helps D.P₂ D.P₁ D.P₃ D.P₄ D.h₂ D.h₁ D.h₃ D.h₄ D.w₂ D.w₁ D.w₃ D.w₄ x₂ x₁ x₃ D.x₄
      (fun v => by have := le4 v; dsimp only [K₁, K₂, K₃, K₄] at this; omega) w2 D.f₁ ⟨px3, x3h3, D.f₃.hw, D.f₃.door, D.O_h₃, ox3⟩
      ⟨px4, D.x₄h₄, D.h₄w₄, D.door₄, D.O_h₄, ox4⟩
      (fun v hv => by rcases D.only_zero v hv with e | e | e | e | e <;> simp [e])
  rcases D.full_comp_win_or_two_doors D.f₃ with w3 | ⟨_, c₁, c₂, dc, c1w3, c2w3, cc1, cc2, c1r, c2r, tc1, tc2⟩
  · exact one_win_helps D.P₃ D.P₁ D.P₂ D.P₄ D.h₃ D.h₁ D.h₂ D.h₄ D.w₃ D.w₁ D.w₂ D.w₄ x₃ x₁ x₂ D.x₄
      (fun v => by have := le4 v; dsimp only [K₁, K₂, K₃, K₄] at this; omega) w3 D.f₁ ⟨px2, x2h2, D.f₂.hw, D.f₂.door, D.O_h₂, ox2⟩
      ⟨px4, D.x₄h₄, D.h₄w₄, D.door₄, D.O_h₄, ox4⟩
      (fun v hv => by rcases D.only_zero v hv with e | e | e | e | e <;> simp [e])
  rcases D.any_comp_win_or_door px4 D.x₄h₄ D.O_h₄ ox4 D.w_ne_r.2.2.2 with w4 | ⟨d, dw4, cd, dr, t4, ht4, t4d⟩
  · exact one_win_helps D.P₄ D.P₁ D.P₂ D.P₃ D.h₄ D.h₁ D.h₂ D.h₃ D.w₄ D.w₁ D.w₂ D.w₃ D.x₄ x₁ x₂ x₃
      (fun v => by have := le4 v; dsimp only [K₁, K₂, K₃, K₄] at this; omega) w4 D.f₁ ⟨px2, x2h2, D.f₂.hw, D.f₂.door, D.O_h₂, ox2⟩
      ⟨px3, x3h3, D.f₃.hw, D.f₃.door, D.O_h₃, ox3⟩
      (fun v hv => by rcases D.only_zero v hv with e | e | e | e | e <;> simp [e])
  -- None of K₁, K₂, K₃, K₄ wins internally!
  -- Helper when `K₄` touches `wa` (with `{a, b, c} = {1, 2, 3}`):
  have solve_k4_at : ∀ (Pa Pb Pc : Board V) (ha hb hc wa wb wc xa xb xc : V),
      (∀ v, onSet (Join G D.O ha) v + onSet (Join G D.O hb) v + onSet (Join G D.O hc) v + onSet K₄ v +
            Pa v + Pb v + Pc v + D.P₄ v ≤ C v) →
      (2 ≤ Pa xa ∧ G.adj xa ha ∧ G.adj ha wa ∧ Exit G r C wa ∧ D.O ha ∧ D.O xa) →
      (2 ≤ Pb xb ∧ G.adj xb hb ∧ G.adj hb wb ∧ Exit G r C wb ∧ D.O hb ∧ D.O xb) →
      (2 ≤ Pc xc ∧ G.adj xc hc ∧ G.adj hc wc ∧ Exit G r C wc ∧ D.O hc ∧ D.O xc) →
      (∃ t, K₄ t ∧ G.adj t wa) →
      (∃ u₁ u₂, u₁ ≠ u₂ ∧ u₁ ≠ wb ∧ u₂ ≠ wb ∧ C u₁ = 0 ∧ C u₂ = 0 ∧ u₁ ≠ r ∧ u₂ ≠ r ∧
        (∃ t, Join G D.O hb t ∧ G.adj t u₁) ∧ (∃ t, Join G D.O hb t ∧ G.adj t u₂)) →
      (∃ v₁ v₂, v₁ ≠ v₂ ∧ v₁ ≠ wc ∧ v₂ ≠ wc ∧ C v₁ = 0 ∧ C v₂ = 0 ∧ v₁ ≠ r ∧ v₂ ≠ r ∧
        (∃ t, Join G D.O hc t ∧ G.adj t v₁) ∧ (∃ t, Join G D.O hc t ∧ G.adj t v₂)) →
      (∀ v, C v = 0 → v = r ∨ v = wa ∨ v = wb ∨ v = wc ∨ v = D.w₄) →
      Delivers G C r 2 := by
    intro Pa Pb Pc ha hb hc wa wb wc xa xb xc kle
      ⟨pxa, xaha, hawa, da_, oha, oxa⟩ ⟨pxb, xbhb, hbwb, db_, ohb, oxb⟩ ⟨pxc, xchc, hcwc, dc_, ohc, oxc⟩
      tk4a ⟨u₁, u₂, du, u1wb, u2wb, cu1, cu2, u1r, u2r, tu1, tu2⟩
      ⟨v₁, v₂, dv, v1wc, v2wc, cv1, cv2, v1r, v2r, tv1, tv2⟩ oz
    by_cases tbc : ∃ t, Join G D.O hb t ∧ G.adj t wc
    · have w1 := D.pair_touch_win px4 D.x₄h₄ D.O_h₄ ox4 pxa xaha hawa da_ oha tk4a
      have w2 := D.pair_touch_win pxb xbhb ohb oxb pxc xchc hcwc dc_ ohc tbc
      exact D.deliver_of_can w1 w2 fun v => by have := kle v; simp only [addBoard, K₄] at this ⊢; omega
    by_cases tcb : ∃ t, Join G D.O hc t ∧ G.adj t wb
    · have w1 := D.pair_touch_win px4 D.x₄h₄ D.O_h₄ ox4 pxa xaha hawa da_ oha tk4a
      have w2 := D.pair_touch_win pxc xchc ohc oxc pxb xbhb hbwb db_ ohb tcb
      exact D.deliver_of_can w1 w2 fun v => by have := kle v; simp only [addBoard, K₄] at this ⊢; omega
    -- `Kb` touches `w₄` and `Kc` touches `wa`!
    have kb_w4 : ∃ t, Join G D.O hb t ∧ G.adj t D.w₄ := by
      have mem : ∀ u, C u = 0 → u ≠ r → u ≠ wb → (∃ t, Join G D.O hb t ∧ G.adj t u) → u = wa ∨ u = D.w₄ := by
        intro u cu ur uwb tu
        rcases oz u cu with e | e | e | e | e
        · exact absurd e ur
        · exact .inl e
        · exact absurd e uwb
        · exact absurd (e ▸ tu) tbc
        · exact .inr e
      rcases mem u₁ cu1 u1r u1wb tu1 with e1 | e1
      · rcases mem u₂ cu2 u2r u2wb tu2 with e2 | e2
        · exact absurd (e1.trans e2.symm) du
        · exact e2 ▸ tu2
      · exact e1 ▸ tu1
    have kc_wa : ∃ t, Join G D.O hc t ∧ G.adj t wa := by
      have mem : ∀ u, C u = 0 → u ≠ r → u ≠ wc → (∃ t, Join G D.O hc t ∧ G.adj t u) → u = wa ∨ u = D.w₄ := by
        intro u cu ur uwc tu
        rcases oz u cu with e | e | e | e | e
        · exact absurd e ur
        · exact .inl e
        · exact absurd (e ▸ tu) tcb
        · exact absurd e uwc
        · exact .inr e
      rcases mem v₁ cv1 v1r v1wc tv1 with e1 | e1
      · exact e1 ▸ tv1
      · rcases mem v₂ cv2 v2r v2wc tv2 with e2 | e2
        · exact e2 ▸ tv2
        · exact absurd (e1.trans e2.symm) dv
    have w1 := D.pair_touch_win pxb xbhb ohb oxb px4 D.x₄h₄ D.h₄w₄ D.door₄ D.O_h₄ kb_w4
    have w2 := D.pair_touch_win pxc xchc ohc oxc pxa xaha hawa da_ oha kc_wa
    exact D.deliver_of_can w1 w2 fun v => by have := kle v; simp only [addBoard, K₄] at this ⊢; omega
  rcases D.only_zero d cd with e | e | e | e | e
  · exact absurd e dr
  · exact solve_k4_at D.P₁ D.P₂ D.P₃ D.h₁ D.h₂ D.h₃ D.w₁ D.w₂ D.w₃ x₁ x₂ x₃ le4
      ⟨px1, x1h1, D.f₁.hw, D.f₁.door, D.O_h₁, ox1⟩ ⟨px2, x2h2, D.f₂.hw, D.f₂.door, D.O_h₂, ox2⟩
      ⟨px3, x3h3, D.f₃.hw, D.f₃.door, D.O_h₃, ox3⟩ ⟨t4, ht4, e ▸ t4d⟩
      ⟨b₁, b₂, db, b1w2, b2w2, cb1, cb2, b1r, b2r, tb1, tb2⟩
      ⟨c₁, c₂, dc, c1w3, c2w3, cc1, cc2, c1r, c2r, tc1, tc2⟩ D.only_zero
  · exact solve_k4_at D.P₂ D.P₁ D.P₃ D.h₂ D.h₁ D.h₃ D.w₂ D.w₁ D.w₃ x₂ x₁ x₃
      (fun v => by have := le4 v; dsimp only [K₁, K₂, K₃, K₄] at this ⊢; omega)
      ⟨px2, x2h2, D.f₂.hw, D.f₂.door, D.O_h₂, ox2⟩ ⟨px1, x1h1, D.f₁.hw, D.f₁.door, D.O_h₁, ox1⟩
      ⟨px3, x3h3, D.f₃.hw, D.f₃.door, D.O_h₃, ox3⟩ ⟨t4, ht4, e ▸ t4d⟩
      ⟨a₁, a₂, da, a1w1, a2w1, ca1, ca2, a1r, a2r, ta1, ta2⟩
      ⟨c₁, c₂, dc, c1w3, c2w3, cc1, cc2, c1r, c2r, tc1, tc2⟩
      (fun v hv => by rcases D.only_zero v hv with k | k | k | k | k <;> simp [k])
  · exact solve_k4_at D.P₃ D.P₁ D.P₂ D.h₃ D.h₁ D.h₂ D.w₃ D.w₁ D.w₂ x₃ x₁ x₂
      (fun v => by have := le4 v; dsimp only [K₁, K₂, K₃, K₄] at this ⊢; omega)
      ⟨px3, x3h3, D.f₃.hw, D.f₃.door, D.O_h₃, ox3⟩ ⟨px1, x1h1, D.f₁.hw, D.f₁.door, D.O_h₁, ox1⟩
      ⟨px2, x2h2, D.f₂.hw, D.f₂.door, D.O_h₂, ox2⟩ ⟨t4, ht4, e ▸ t4d⟩
      ⟨a₁, a₂, da, a1w1, a2w1, ca1, ca2, a1r, a2r, ta1, ta2⟩
      ⟨b₁, b₂, db, b1w2, b2w2, cb1, cb2, b1r, b2r, tb1, tb2⟩
      (fun v hv => by rcases D.only_zero v hv with k | k | k | k | k <;> simp [k])
  · exact absurd e dw4

/-- If `C` does not deliver `2` to `r`, all four hubs lie in a single `O`-component. -/
theorem all_joined (D : FFFH G r C) (fail : ¬ Delivers G C r 2) :
    Join G D.O D.h₁ D.h₂ ∧ Join G D.O D.h₁ D.h₃ ∧ Join G D.O D.h₁ D.h₄ := by
  classical
  have cov : ∀ v, onSet D.O v + D.P₁ v + D.P₂ v + D.P₃ v + D.P₄ v ≤ C v := fun v => by
    have h := D.cover v; simp only [onSet, O] at h ⊢; exact h
  obtain ⟨x₁, px1, x1h1⟩ := full_some_pair D.f₁
  obtain ⟨x₂, px2, x2h2⟩ := full_some_pair D.f₂
  obtain ⟨x₃, px3, x3h3⟩ := full_some_pair D.f₃
  have px4 : 2 ≤ D.P₄ D.x₄ := by rw [D.p₄_eq]; simp [single]
  have ox1 : D.O x₁ := by have := D.ff.1 x₁; have := D.f₁.le x₁; simp [O]; omega
  have ox2 : D.O x₂ := by have := D.ff.1 x₂; have := D.f₂.le x₂; simp [O]; omega
  have ox3 : D.O x₃ := by have := D.ff.1 x₃; have := D.f₃.le x₃; simp [O]; omega
  have ox4 : D.O D.x₄ := D.O_x₄
  by_cases j12 : Join G D.O D.h₁ D.h₂
  · by_cases j13 : Join G D.O D.h₁ D.h₃
    · by_cases j14 : Join G D.O D.h₁ D.h₄
      · exact ⟨j12, j13, j14⟩
      · exact absurd (D.split_three_one D.P₁ D.P₂ D.P₃ D.P₄ D.h₁ D.h₂ D.h₃ D.h₄ D.w₁ D.w₂ D.w₃ D.w₄
          cov D.f₁ D.f₂ (.inl ⟨D.f₃, D.x₄, px4, D.x₄h₄, D.O_h₄, ox4, D.door₄⟩) j12 j13 j14 D.only_zero) fail
    · by_cases j14 : Join G D.O D.h₁ D.h₄
      · exact absurd (D.split_three_one D.P₁ D.P₂ D.P₄ D.P₃ D.h₁ D.h₂ D.h₄ D.h₃ D.w₁ D.w₂ D.w₄ D.w₃
          (fun v => by have := cov v; omega) D.f₁ D.f₂
          (.inr ⟨⟨D.x₄, px4, D.x₄h₄, ox4⟩, D.f₃⟩) j12 j14 j13
          (fun v hv => by rcases D.only_zero v hv with e | e | e | e | e <;> simp [e])) fail
      · by_cases j34 : Join G D.O D.h₃ D.h₄
        · exact absurd (D.split_two_two D.P₁ D.P₂ D.P₃ D.P₄ D.h₁ D.h₂ D.h₃ D.h₄ D.w₁ D.w₃ x₂ D.x₄
            cov D.f₁ D.f₃ px2 x2h2 ox2 px4 D.x₄h₄ ox4 j12 j34 j13) fail
        · exact absurd (D.split_two_one_one D.P₁ D.P₂ D.P₃ D.P₄ D.h₁ D.h₂ D.h₃ D.h₄ D.w₁ D.w₂ D.w₃ D.w₄ x₂ D.x₄
            cov D.f₁ D.f₃ px2 x2h2 D.f₂.hw D.f₂.door D.O_h₂ ox2 px4 D.x₄h₄ D.h₄w₄ D.door₄ D.O_h₄ ox4
            D.dh₁₂ j12 j13 j14 j34 D.only_zero) fail
  · by_cases j13 : Join G D.O D.h₁ D.h₃
    · by_cases j14 : Join G D.O D.h₁ D.h₄
      · exact absurd (D.split_three_one D.P₁ D.P₃ D.P₄ D.P₂ D.h₁ D.h₃ D.h₄ D.h₂ D.w₁ D.w₃ D.w₄ D.w₂
          (fun v => by have := cov v; omega) D.f₁ D.f₃
          (.inr ⟨⟨D.x₄, px4, D.x₄h₄, ox4⟩, D.f₂⟩) j13 j14 j12
          (fun v hv => by rcases D.only_zero v hv with e | e | e | e | e <;> simp [e])) fail
      · by_cases j24 : Join G D.O D.h₂ D.h₄
        · exact absurd (D.split_two_two D.P₁ D.P₃ D.P₂ D.P₄ D.h₁ D.h₃ D.h₂ D.h₄ D.w₁ D.w₂ x₃ D.x₄
            (fun v => by have := cov v; omega) D.f₁ D.f₂ px3 x3h3 ox3 px4 D.x₄h₄ ox4 j13 j24 j12) fail
        · exact absurd (D.split_two_one_one D.P₁ D.P₃ D.P₂ D.P₄ D.h₁ D.h₃ D.h₂ D.h₄ D.w₁ D.w₃ D.w₂ D.w₄ x₃ D.x₄
            (fun v => by have := cov v; omega) D.f₁ D.f₂ px3 x3h3 D.f₃.hw D.f₃.door D.O_h₃ ox3
            px4 D.x₄h₄ D.h₄w₄ D.door₄ D.O_h₄ ox4 D.dh₁₃ j13 j12 j14 j24
            (fun v hv => by rcases D.only_zero v hv with e | e | e | e | e <;> simp [e])) fail
    · by_cases j14 : Join G D.O D.h₁ D.h₄
      · by_cases j23 : Join G D.O D.h₂ D.h₃
        · exact absurd (D.split_two_two D.P₁ D.P₄ D.P₂ D.P₃ D.h₁ D.h₄ D.h₂ D.h₃ D.w₁ D.w₂ D.x₄ x₃
            (fun v => by have := cov v; omega) D.f₁ D.f₂ px4 D.x₄h₄ ox4 px3 x3h3 ox3 j14 j23 j12) fail
        · exact absurd (D.split_two_one_one D.P₁ D.P₄ D.P₂ D.P₃ D.h₁ D.h₄ D.h₂ D.h₃ D.w₁ D.w₄ D.w₂ D.w₃ D.x₄ x₃
            (fun v => by have := cov v; omega) D.f₁ D.f₂ px4 D.x₄h₄ D.h₄w₄ D.door₄ D.O_h₄ ox4
            px3 x3h3 D.f₃.hw D.f₃.door D.O_h₃ ox3 D.dh₁₄ j14 j12 j13 j23
            (fun v hv => by rcases D.only_zero v hv with e | e | e | e | e <;> simp [e])) fail
      · by_cases j23 : Join G D.O D.h₂ D.h₃
        · by_cases j24 : Join G D.O D.h₂ D.h₄
          · exact absurd (D.split_three_one D.P₂ D.P₃ D.P₄ D.P₁ D.h₂ D.h₃ D.h₄ D.h₁ D.w₂ D.w₃ D.w₄ D.w₁
              (fun v => by have := cov v; omega) D.f₂ D.f₃
              (.inr ⟨⟨D.x₄, px4, D.x₄h₄, ox4⟩, D.f₁⟩) j23 j24 (fun h => j12 h.symm)
              (fun v hv => by rcases D.only_zero v hv with e | e | e | e | e <;> simp [e])) fail
          · exact absurd (D.split_two_one_one D.P₂ D.P₃ D.P₁ D.P₄ D.h₂ D.h₃ D.h₁ D.h₄ D.w₂ D.w₃ D.w₁ D.w₄ x₃ D.x₄
              (fun v => by have := cov v; omega) D.f₂ D.f₁ px3 x3h3 D.f₃.hw D.f₃.door D.O_h₃ ox3
              px4 D.x₄h₄ D.h₄w₄ D.door₄ D.O_h₄ ox4 D.dh₂₃ j23 (fun h => j12 h.symm) j24 j14
              (fun v hv => by rcases D.only_zero v hv with e | e | e | e | e <;> simp [e])) fail
        · by_cases j24 : Join G D.O D.h₂ D.h₄
          · exact absurd (D.split_two_one_one D.P₂ D.P₄ D.P₁ D.P₃ D.h₂ D.h₄ D.h₁ D.h₃ D.w₂ D.w₄ D.w₁ D.w₃ D.x₄ x₃
              (fun v => by have := cov v; omega) D.f₂ D.f₁ px4 D.x₄h₄ D.h₄w₄ D.door₄ D.O_h₄ ox4
              px3 x3h3 D.f₃.hw D.f₃.door D.O_h₃ ox3 D.dh₂₄ j24 (fun h => j12 h.symm) j23 j13
              (fun v hv => by rcases D.only_zero v hv with e | e | e | e | e <;> simp [e])) fail
          · by_cases j34 : Join G D.O D.h₃ D.h₄
            · exact absurd (D.split_two_one_one D.P₃ D.P₄ D.P₁ D.P₂ D.h₃ D.h₄ D.h₁ D.h₂ D.w₃ D.w₄ D.w₁ D.w₂ D.x₄ x₂
                (fun v => by have := cov v; omega) D.f₃ D.f₁ px4 D.x₄h₄ D.h₄w₄ D.door₄ D.O_h₄ ox4
                px2 x2h2 D.f₂.hw D.f₂.door D.O_h₂ ox2 D.dh₃₄ j34 (fun h => j13 h.symm)
                (fun h => j23 h.symm) j12
                (fun v hv => by rcases D.only_zero v hv with e | e | e | e | e <;> simp [e])) fail
            · exact absurd (D.split_four j12 j13 j14 j23 j24 j34) fail

/-! ## Section 5: Maximal Cuts on Connected `K₀` (`leafFive_connected`) -/

/-- A 1-vertex cut `c` inside the common component `K₀ := Join G D.O D.h₁` separating `P₁ ⊞ P₄`
    from `{r, w₂, w₃}` (and hence from `h₂, h₃`). -/
structure GoodCut (D : FFFH G r C) (U : V → Prop) (c : V) : Prop where
  sub : ∀ v, U v → Join G D.O D.h₁ v
  has1 : ∀ v, 1 ≤ D.P₁ v → U v
  has4 : ∀ v, 1 ≤ D.P₄ v → U v
  cK : Join G D.O D.h₁ c
  nc : ¬ U c
  exitK : ∀ u v, U u → G.adj u v → Join G D.O D.h₁ v → ¬ U v → v = c
  noR : ∀ u, U u → ¬ G.adj u r
  no2 : ∀ u, U u → ¬ G.adj u D.w₂
  no3 : ∀ u, U u → ¬ G.adj u D.w₃

theorem goodCut_or_win (D : FFFH G r C)
    (j12 : Join G D.O D.h₁ D.h₂) (j13 : Join G D.O D.h₁ D.h₃) (j14 : Join G D.O D.h₁ D.h₄) :
    Delivers G C r 2 ∨ ∃ U c, GoodCut D U c := by
  classical
  let K₀ := Join G D.O D.h₁
  let Sink : V → Prop := fun v => v = r ∨ v = D.w₂ ∨ v = D.w₃
  let cs : V → Nat := fun v => if v = r then 2 else 1
  let sup : V → Nat := fun v => D.P₁ v / 2 + D.P₄ v / 2
  have sup0 : ∀ v, Sink v → sup v = 0 := fun v hs => by
    have cv : C v = 0 := by
      rcases hs with rfl | rfl | rfl
      · exact D.root
      · exact D.f₂.door.2
      · exact D.f₃.door.2
    have c := D.cover v; simp only [sup]; omega
  rcases menger_cap (G := G) sup cs K₀ Sink 2 sup0 with ⟨m, madj, mstop, mhit, mcap, mbal⟩ | ⟨R, hR0, hcut⟩
  · left
    have mhit' : total G.verts (fun v => if v = r ∨ v = D.w₂ ∨ v = D.w₃ then into G m v else 0) = 2 :=
      (total_congr fun v _ => by by_cases h : v = r ∨ v = D.w₂ ∨ v = D.w₃ <;> simp [Sink, h]).trans mhit
    refine flow2_wins D.f₂ D.f₃ D.dw₂₃ D.dh₂₃ D.root sup K₀ (fun v => ?_) m madj mstop mhit' mcap mbal
    have cov := D.cover v; have e1 := D.f₁.even v
    have e4 : D.P₄ v % 2 = 0 := by rw [D.p₄_eq]; by_cases h : v = D.x₄ <;> simp [single, h]
    simp only [sup]
    by_cases hv : K₀ v
    · have ov := hv.last; simp only [O] at ov; simp only [onSet, if_pos ov] at cov; rw [if_pos hv]; omega
    · rw [if_neg hv]; omega
  · right
    let U : V → Prop := fun v => R v ∧ K₀ v
    have p1_in_K : ∀ v, 1 ≤ D.P₁ v → K₀ v := fun v hv =>
      (Join.refl D.O_h₁).tail (G.symm (D.f₁.near v hv)) (by have := D.cover v; have := D.ff.1 v; simp [O]; omega)
    have p4_in_K : ∀ v, 1 ≤ D.P₄ v → K₀ v := fun v hv => by
      rw [D.p₄_eq] at hv
      have vx : v = D.x₄ := Classical.byContradiction fun ne => by simp [single, ne] at hv
      rw [vx]; exact j14.tail (G.symm D.x₄h₄) D.O_x₄
    have sup_in_K : ∀ v, 1 ≤ sup v → K₀ v := fun v hv => by
      simp only [sup] at hv
      by_cases h1 : 1 ≤ D.P₁ v
      · exact p1_in_K v h1
      · exact p4_in_K v (by omega)
    have cutU : total G.verts (fun v => if ¬ U v then sup v else 0) +
        sites G (fun w => ¬ U w ∧ K₀ w ∧ ∃ u, U u ∧ G.adj u w) +
        (if ∃ u, U u ∧ G.adj u r then 2 else 0) +
        (if ∃ u, U u ∧ G.adj u D.w₂ then 1 else 0) +
        (if ∃ u, U u ∧ G.adj u D.w₃ then 1 else 0) ≤ 1 := by
      have s1 : total G.verts (fun v => if ¬ U v then sup v else 0) =
          total G.verts (fun v => if ¬ R v then sup v else 0) :=
        total_congr fun v _ => by
          by_cases hv : 1 ≤ sup v
          · have kv := sup_in_K v hv
            by_cases rv : R v <;> simp [U, rv, kv]
          · have z : sup v = 0 := by omega
            simp [z]
      have s2 : sites G (fun w => ¬ U w ∧ K₀ w ∧ ∃ u, U u ∧ G.adj u w) +
          (if ∃ u, U u ∧ G.adj u r then 2 else 0) +
          (if ∃ u, U u ∧ G.adj u D.w₂ then 1 else 0) +
          (if ∃ u, U u ∧ G.adj u D.w₃ then 1 else 0) ≤
          total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then
            (if Sink w then cs w else if K₀ w then 1 else 0) else 0) := by
        have eq_lhs : sites G (fun w => ¬ U w ∧ K₀ w ∧ ∃ u, U u ∧ G.adj u w) +
            (if ∃ u, U u ∧ G.adj u r then 2 else 0) +
            (if ∃ u, U u ∧ G.adj u D.w₂ then 1 else 0) +
            (if ∃ u, U u ∧ G.adj u D.w₃ then 1 else 0) =
            total G.verts (fun w =>
              (if ¬ U w ∧ K₀ w ∧ ∃ u, U u ∧ G.adj u w then 1 else 0) +
              (if w = r then (if ∃ u, U u ∧ G.adj u r then 2 else 0) else 0) +
              (if w = D.w₂ then (if ∃ u, U u ∧ G.adj u D.w₂ then 1 else 0) else 0) +
              (if w = D.w₃ then (if ∃ u, U u ∧ G.adj u D.w₃ then 1 else 0) else 0)) := by
          rw [total_add, total_add, total_add,
            total_ite_eq G.nodup (G.complete r), total_ite_eq G.nodup (G.complete D.w₂),
            total_ite_eq G.nodup (G.complete D.w₃)]
          unfold sites
          congr 3; exact total_congr fun w _ => by congr
        rw [eq_lhs]
        refine total_le_total fun w _ => ?_
        have nr_K : ¬ K₀ r := fun k => by have := k.last; simp [O, D.root] at this
        have nw2_K : ¬ K₀ D.w₂ := fun k => by have := k.last; have := D.f₂.door.2; unfold O at this; omega
        have nw3_K : ¬ K₀ D.w₃ := fun k => by have := k.last; have := D.f₃.door.2; unfold O at this; omega
        by_cases wr : w = r
        · have hnr : ¬ R r := fun hr => hR0 r hr (.inl rfl)
          rw [wr]
          simp only [nr_K, D.w_ne_r.2.1.symm, D.w_ne_r.2.2.1.symm, false_and, and_false, if_false, ite_true]
          by_cases ex : ∃ u, U u ∧ G.adj u r
          · obtain ⟨u, hu, ur⟩ := ex
            rw [if_pos ⟨u, hu, ur⟩, if_pos ⟨hnr, u, hu.1, ur⟩, if_pos (.inl rfl)]
            simp [cs]
          · rw [if_neg ex]; omega
        · by_cases ww2 : w = D.w₂
          · have hnw : ¬ R D.w₂ := fun hr => hR0 D.w₂ hr (.inr (.inl rfl))
            rw [ww2]
            simp only [nw2_K, D.w_ne_r.2.1, D.dw₂₃, false_and, and_false, if_false, ite_true]
            by_cases ex : ∃ u, U u ∧ G.adj u D.w₂
            · obtain ⟨u, hu, uw⟩ := ex
              rw [if_pos ⟨u, hu, uw⟩, if_pos ⟨hnw, u, hu.1, uw⟩, if_pos (.inr (.inl rfl))]
              simp [cs, D.w_ne_r.2.1]
            · rw [if_neg ex]; omega
          · by_cases ww3 : w = D.w₃
            · have hnw : ¬ R D.w₃ := fun hr => hR0 D.w₃ hr (.inr (.inr rfl))
              rw [ww3]
              simp only [nw3_K, D.w_ne_r.2.2.1, D.dw₂₃.symm, false_and, and_false, if_false, ite_true]
              by_cases ex : ∃ u, U u ∧ G.adj u D.w₃
              · obtain ⟨u, hu, uw⟩ := ex
                rw [if_pos ⟨u, hu, uw⟩, if_pos ⟨hnw, u, hu.1, uw⟩, if_pos (.inr (.inr rfl))]
                simp [cs, D.w_ne_r.2.2.1]
              · rw [if_neg ex]; omega
            · simp only [wr, ww2, ww3, if_false]
              by_cases hw : ¬ U w ∧ K₀ w ∧ ∃ u, U u ∧ G.adj u w
              · obtain ⟨nuw, kw, u, hu, uw⟩ := hw
                have nrw : ¬ R w := fun hr => nuw ⟨hr, kw⟩
                have ns : ¬ Sink w := fun hs => hs.elim wr (fun hs => hs.elim ww2 ww3)
                rw [if_pos ⟨nuw, kw, u, hu, uw⟩, if_pos ⟨nrw, u, hu.1, uw⟩, if_neg ns, if_pos kw]
                omega
              · rw [if_neg hw]; omega
      have hcut' : total G.verts (fun v => if ¬ R v then sup v else 0) +
          total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then
            (if Sink w then cs w else if K₀ w then 1 else 0) else 0) < 2 := by
        refine Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) hcut
        congr 1; exact total_congr fun w _ => by congr
      omega
    -- `sup` has total mass 3, so `U` is nonempty!
    have tot_sup : total G.verts sup = 3 := by
      have s1 : total G.verts (fun v => D.P₁ v / 2) = 2 := half_four D.f₁.four D.f₁.even
      have s4 : total G.verts (fun v => D.P₄ v / 2) = 1 := by
        rw [D.p₄_eq]
        have : total G.verts (fun v => single D.x₄ 2 v / 2) = total G.verts (fun v => if v = D.x₄ then 1 else 0) :=
          total_congr fun v _ => by by_cases e : v = D.x₄ <;> simp [single, e]
        rw [this, count_one]
      show total G.verts (fun v => D.P₁ v / 2 + D.P₄ v / 2) = 3
      rw [total_add, s1, s4]
    have u_some : ∃ x, U x := by
      apply Classical.byContradiction; intro no
      have e : total G.verts (fun v => if ¬ U v then sup v else 0) = total G.verts sup :=
        total_congr fun v _ => by rw [if_pos fun h => no ⟨v, h⟩]
      omega
    -- `h₂` and `h₃` cannot BOTH be in `U` (else `w₂, w₃` both touched → cut ≥ 2).
    have not_both_23 : ¬ (U D.h₂ ∧ U D.h₃) := fun ⟨h2U, h3U⟩ => by
      have t2 : ∃ u, U u ∧ G.adj u D.w₂ := ⟨D.h₂, h2U, D.f₂.hw⟩
      have t3 : ∃ u, U u ∧ G.adj u D.w₃ := ⟨D.h₃, h3U, D.f₃.hw⟩
      rw [if_pos t2, if_pos t3] at cutU; omega
    obtain ⟨y, hyK, nyU⟩ : ∃ y, K₀ y ∧ ¬ U y := by
      by_cases h2 : U D.h₂
      · exact ⟨D.h₃, j13, fun h3 => not_both_23 ⟨h2, h3⟩⟩
      · exact ⟨D.h₂, j12, h2⟩
    obtain ⟨x₀, hx₀⟩ := u_some
    obtain ⟨u₀, c, _, u0U, cK, ncU, u0c⟩ := Join.cross (Join.in_comp (hx₀.2.symm.trans hyK) hx₀.2) hx₀ nyU
    have c_in_bd : ¬ U c ∧ K₀ c ∧ ∃ u, U u ∧ G.adj u c := ⟨ncU, cK, u₀, u0U, u0c⟩
    have bd_ge1 : 1 ≤ sites G (fun w => ¬ U w ∧ K₀ w ∧ ∃ u, U u ∧ G.adj u w) := by
      have := sites_drop (G := G) (p := fun w => ¬ U w ∧ K₀ w ∧ ∃ u, U u ∧ G.adj u w) c_in_bd; omega
    have sup_zero : ∀ v, ¬ U v → sup v = 0 := fun v nv => by
      have := le_total_of_mem (f := fun v => if ¬ U v then sup v else 0) (G.complete v)
      rw [if_pos nv] at this; omega
    refine ⟨U, c, fun v hv => hv.2, fun v hv => ?_, fun v hv => ?_, cK, ncU, ?_, ?_, ?_, ?_⟩
    · apply Classical.byContradiction; intro nv
      have hs := sup_zero v nv; have := D.f₁.even v; simp only [sup] at hs; omega
    · apply Classical.byContradiction; intro nv
      have hs := sup_zero v nv
      have e4 : D.P₄ v % 2 = 0 := by rw [D.p₄_eq]; by_cases h : v = D.x₄ <;> simp [single, h]
      simp only [sup] at hs; omega
    · intro u v hu uv kv nv
      apply Classical.byContradiction; intro vc
      have h1 := sites_drop (G := G) (p := fun w => ¬ U w ∧ K₀ w ∧ ∃ u, U u ∧ G.adj u w) c_in_bd
      have h2 := sites_drop (G := G)
        (p := fun w => (¬ U w ∧ K₀ w ∧ ∃ u, U u ∧ G.adj u w) ∧ w ≠ c) (a := v) ⟨⟨nv, kv, u, hu, uv⟩, vc⟩
      omega
    · intro u hu ur
      have h : ∃ u, U u ∧ G.adj u r := ⟨u, hu, ur⟩
      rw [if_pos h] at cutU; omega
    · intro u hu uw
      have h : ∃ u, U u ∧ G.adj u D.w₂ := ⟨u, hu, uw⟩
      rw [if_pos h] at cutU; omega
    · intro u hu uw
      have h : ∃ u, U u ∧ G.adj u D.w₃ := ⟨u, hu, uw⟩
      rw [if_pos h] at cutU; omega

theorem total_ones_eq_order : total G.verts (fun _ => 1) = G.order := by
  unfold Graph.order
  induction G.verts with
  | nil => rfl
  | cons _ l ih => simp [total, ih]; omega

/-- Any `GoodCut` can be enlarged to one of maximum cardinality. -/
theorem exists_max_goodCut (D : FFFH G r C) (ex : ∃ U c, GoodCut D U c) :
    ∃ U c, GoodCut D U c ∧ ∀ U' c', GoodCut D U' c' → sites G U' ≤ sites G U := by
  classical
  have aux : ∀ k, ∀ U c, GoodCut D U c → G.order - sites G U ≤ k →
      ∃ U' c', GoodCut D U' c' ∧ ∀ U'' c'', GoodCut D U'' c'' → sites G U'' ≤ sites G U' := by
    intro k
    induction k with
    | zero =>
      intro U c g hk
      refine ⟨U, c, g, fun U' c' _ => ?_⟩
      have b1 : sites G U' ≤ G.order := by
        have := total_le_total (xs := G.verts) (f := fun v => if U' v then 1 else 0) (g := fun _ => 1)
          (fun _ _ => by split <;> omega)
        have o := total_ones_eq_order (G := G)
        unfold sites; omega
      omega
    | succ k ih =>
      intro U c g hk
      by_cases best : ∀ U' c', GoodCut D U' c' → sites G U' ≤ sites G U
      · exact ⟨U, c, g, best⟩
      · have ex' : ∃ U' c', GoodCut D U' c' ∧ sites G U < sites G U' := by
          apply Classical.byContradiction; intro no
          exact best fun U' c' g' => Nat.le_of_not_lt fun lt => no ⟨U', c', g', lt⟩
        obtain ⟨U', c', g', lt⟩ := ex'
        exact ih U' c' g' (by omega)
  obtain ⟨U, c, g⟩ := ex
  exact aux (G.order - sites G U) U c g (Nat.le_refl _)

/-- **Maximality property:** For a maximal `GoodCut D U₁ c₁`, putting `4` on `c₁` plus `onSet (K₀ \ (U₁ ∪ {c₁})) ⊞ P₂ ⊞ P₃`
    delivers `2` to `r`! -/
theorem max_cut_delivers (D : FFFH G r C)
    (j12 : Join G D.O D.h₁ D.h₂) (j13 : Join G D.O D.h₁ D.h₃)
    {U₁ : V → Prop} {c₁ : V} (g : GoodCut D U₁ c₁)
    (hmax : ∀ U' c', GoodCut D U' c' → sites G U' ≤ sites G U₁) :
    Delivers G (single c₁ 4 ⊞ onSet (fun v => Join G D.O D.h₁ v ∧ ¬ U₁ v ∧ v ≠ c₁) ⊞ D.P₂ ⊞ D.P₃) r 2 := by
  classical
  let K₀ := Join G D.O D.h₁
  let K_out : V → Prop := fun v => K₀ v ∧ ¬ U₁ v
  let Pass : V → Prop := fun v => K_out v ∧ v ≠ c₁
  let Sink : V → Prop := fun v => v = r ∨ v = D.w₂ ∨ v = D.w₃
  let cs : V → Nat := fun v => if v = r then 2 else 1
  let sup : V → Nat := single c₁ 2
  have nc_sink : ¬ Sink c₁ := fun hs => by
    have oc := g.cK.last
    rcases hs with rfl | rfl | rfl
    · simp [O, D.root] at oc
    · have := D.f₂.door.2; simp [O] at oc; omega
    · have := D.f₃.door.2; simp [O] at oc; omega
  have sup0 : ∀ v, Sink v → sup v = 0 := fun v hs => by
    have vc : v ≠ c₁ := fun e => nc_sink (e ▸ hs)
    simp [sup, single, vc]
  rcases menger_cap (G := G) sup cs Pass Sink 2 sup0 with ⟨m, madj, mstop, mhit, mcap, mbal⟩ | ⟨R, hR0, hcut⟩
  · have mhit' : total G.verts (fun v => if v = r ∨ v = D.w₂ ∨ v = D.w₃ then into G m v else 0) = 2 :=
      (total_congr fun v _ => by by_cases h : v = r ∨ v = D.w₂ ∨ v = D.w₃ <;> simp [Sink, h]).trans mhit
    refine flow2_wins D.f₂ D.f₃ D.dw₂₃ D.dh₂₃ D.root sup Pass (fun v => ?_) m madj mstop mhit' mcap mbal
    by_cases vc : v = c₁
    · subst vc; simp [addBoard, onSet, sup, single, Pass, K_out]
    · by_cases hp : Pass v
      · simp only [addBoard, onSet, sup, single, if_neg vc, if_pos hp]
        have hp' : K₀ v ∧ ¬ U₁ v ∧ v ≠ c₁ := ⟨hp.1.1, hp.1.2, hp.2⟩
        rw [if_pos hp']; omega
      · simp only [addBoard, onSet, sup, single, if_neg vc, if_neg hp]; omega
  · exfalso
    have c1R : R c₁ := by
      apply Classical.byContradiction; intro nc
      have h1 := le_total_of_mem (f := fun v => if ¬ R v then sup v else 0) (G.complete c₁)
      have h2 : (if ¬ R c₁ then sup c₁ else 0) = 2 := by simp [nc, sup, single]
      omega
    let R' : V → Prop := fun v => R v ∧ K_out v
    have c1R' : R' c₁ := ⟨c1R, g.cK, g.nc⟩
    let U' : V → Prop := fun v => U₁ v ∨ R' v
    have cutR' : sites G (fun w => ¬ R' w ∧ K_out w ∧ ∃ u, R' u ∧ G.adj u w) +
        (if ∃ u, R' u ∧ G.adj u r then 2 else 0) +
        (if ∃ u, R' u ∧ G.adj u D.w₂ then 1 else 0) +
        (if ∃ u, R' u ∧ G.adj u D.w₃ then 1 else 0) ≤ 1 := by
      have eq_lhs : sites G (fun w => ¬ R' w ∧ K_out w ∧ ∃ u, R' u ∧ G.adj u w) +
          (if ∃ u, R' u ∧ G.adj u r then 2 else 0) +
          (if ∃ u, R' u ∧ G.adj u D.w₂ then 1 else 0) +
          (if ∃ u, R' u ∧ G.adj u D.w₃ then 1 else 0) =
          total G.verts (fun w =>
            (if ¬ R' w ∧ K_out w ∧ ∃ u, R' u ∧ G.adj u w then 1 else 0) +
            (if w = r then (if ∃ u, R' u ∧ G.adj u r then 2 else 0) else 0) +
            (if w = D.w₂ then (if ∃ u, R' u ∧ G.adj u D.w₂ then 1 else 0) else 0) +
            (if w = D.w₃ then (if ∃ u, R' u ∧ G.adj u D.w₃ then 1 else 0) else 0)) := by
        rw [total_add, total_add, total_add,
          total_ite_eq G.nodup (G.complete r), total_ite_eq G.nodup (G.complete D.w₂),
          total_ite_eq G.nodup (G.complete D.w₃)]
        unfold sites; congr 3; exact total_congr fun w _ => by congr
      have le_cut : total G.verts (fun w =>
            (if ¬ R' w ∧ K_out w ∧ ∃ u, R' u ∧ G.adj u w then 1 else 0) +
            (if w = r then (if ∃ u, R' u ∧ G.adj u r then 2 else 0) else 0) +
            (if w = D.w₂ then (if ∃ u, R' u ∧ G.adj u D.w₂ then 1 else 0) else 0) +
            (if w = D.w₃ then (if ∃ u, R' u ∧ G.adj u D.w₃ then 1 else 0) else 0)) ≤
          total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then
            (if Sink w then cs w else if Pass w then 1 else 0) else 0) := by
        refine total_le_total fun w _ => ?_
        have nr_K : ¬ K_out r := fun k => by have := k.1.last; simp [O, D.root] at this
        have nw2_K : ¬ K_out D.w₂ := fun k => by have := k.1.last; have := D.f₂.door.2; unfold O at this; omega
        have nw3_K : ¬ K_out D.w₃ := fun k => by have := k.1.last; have := D.f₃.door.2; unfold O at this; omega
        by_cases wr : w = r
        · have hnr : ¬ R r := fun hr => hR0 r hr (.inl rfl)
          rw [wr]
          simp only [nr_K, D.w_ne_r.2.1.symm, D.w_ne_r.2.2.1.symm, false_and, and_false, if_false, ite_true]
          by_cases ex : ∃ u, R' u ∧ G.adj u r
          · obtain ⟨u, hu, ur⟩ := ex
            rw [if_pos ⟨u, hu, ur⟩, if_pos ⟨hnr, u, hu.1, ur⟩, if_pos (.inl rfl)]; simp [cs]
          · rw [if_neg ex]; omega
        · by_cases ww2 : w = D.w₂
          · have hnw : ¬ R D.w₂ := fun hr => hR0 D.w₂ hr (.inr (.inl rfl))
            rw [ww2]
            simp only [nw2_K, D.w_ne_r.2.1, D.dw₂₃, false_and, and_false, if_false, ite_true]
            by_cases ex : ∃ u, R' u ∧ G.adj u D.w₂
            · obtain ⟨u, hu, uw⟩ := ex
              rw [if_pos ⟨u, hu, uw⟩, if_pos ⟨hnw, u, hu.1, uw⟩, if_pos (.inr (.inl rfl))]; simp [cs, D.w_ne_r.2.1]
            · rw [if_neg ex]; omega
          · by_cases ww3 : w = D.w₃
            · have hnw : ¬ R D.w₃ := fun hr => hR0 D.w₃ hr (.inr (.inr rfl))
              rw [ww3]
              simp only [nw3_K, D.w_ne_r.2.2.1, D.dw₂₃.symm, false_and, and_false, if_false, ite_true]
              by_cases ex : ∃ u, R' u ∧ G.adj u D.w₃
              · obtain ⟨u, hu, uw⟩ := ex
                rw [if_pos ⟨u, hu, uw⟩, if_pos ⟨hnw, u, hu.1, uw⟩, if_pos (.inr (.inr rfl))]; simp [cs, D.w_ne_r.2.2.1]
              · rw [if_neg ex]; omega
            · simp only [wr, ww2, ww3, if_false]
              by_cases hw : ¬ R' w ∧ K_out w ∧ ∃ u, R' u ∧ G.adj u w
              · obtain ⟨nr'w, kw, u, hu, uw⟩ := hw
                have nrw : ¬ R w := fun hr => nr'w ⟨hr, kw⟩
                have wne : w ≠ c₁ := fun e => nrw (e ▸ c1R)
                have ns : ¬ Sink w := fun hs => hs.elim wr (fun hs => hs.elim ww2 ww3)
                rw [if_pos ⟨nr'w, kw, u, hu, uw⟩, if_pos ⟨nrw, u, hu.1, uw⟩, if_neg ns, if_pos ⟨kw, wne⟩]
                omega
              · rw [if_neg hw]; omega
      have hcut' : total G.verts (fun v => if ¬ R v then sup v else 0) +
          total G.verts (fun w => if ¬ R w ∧ ∃ u, R u ∧ G.adj u w then
            (if Sink w then cs w else if Pass w then 1 else 0) else 0) < 2 := by
        refine Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) hcut
        congr 1; exact total_congr fun w _ => by congr
      omega
    have h2_nU1 : ¬ U₁ D.h₂ := fun h => g.no2 D.h₂ h D.f₂.hw
    have h3_nU1 : ¬ U₁ D.h₃ := fun h => g.no3 D.h₃ h D.f₃.hw
    have not_both : ¬ (R' D.h₂ ∧ R' D.h₃) := fun ⟨a, b⟩ => by
      have t2 : ∃ u, R' u ∧ G.adj u D.w₂ := ⟨D.h₂, a, D.f₂.hw⟩
      have t3 : ∃ u, R' u ∧ G.adj u D.w₃ := ⟨D.h₃, b, D.f₃.hw⟩
      rw [if_pos t2, if_pos t3] at cutR'; omega
    obtain ⟨y, hyK, nyU'⟩ : ∃ y, K₀ y ∧ ¬ U' y := by
      by_cases h2 : R' D.h₂
      · exact ⟨D.h₃, j13, fun h => h.elim h3_nU1 (fun h3 => not_both ⟨h2, h3⟩)⟩
      · exact ⟨D.h₂, j12, fun h => h.elim h2_nU1 h2⟩
    obtain ⟨u₀, c', _, u0U', c'K, nc'U', u0c'⟩ :=
      Join.cross (Join.in_comp (g.cK.symm.trans hyK) g.cK) (Or.inr c1R') nyU'
    have from_R' : ∀ u v, U' u → G.adj u v → K₀ v → ¬ U' v → R' u ∧ ¬ R' v ∧ K_out v := by
      intro u v hu uv kv nv
      have nv1 : ¬ U₁ v := fun h => nv (.inl h)
      have nvr : ¬ R' v := fun h => nv (.inr h)
      rcases hu with hu1 | hur
      · have vc : v = c₁ := g.exitK u v hu1 uv kv nv1
        exact absurd (vc ▸ c1R') nvr
      · exact ⟨hur, nvr, kv, nv1⟩
    obtain ⟨u0R', nc'R', c'out⟩ := from_R' u₀ c' u0U' u0c' c'K nc'U'
    have c'_bd : ¬ R' c' ∧ K_out c' ∧ ∃ u, R' u ∧ G.adj u c' := ⟨nc'R', c'out, u₀, u0R', u0c'⟩
    have bd1 : 1 ≤ sites G (fun w => ¬ R' w ∧ K_out w ∧ ∃ u, R' u ∧ G.adj u w) := by
      have := sites_drop (G := G) (p := fun w => ¬ R' w ∧ K_out w ∧ ∃ u, R' u ∧ G.adj u w) c'_bd; omega
    have g' : GoodCut D U' c' := by
      refine ⟨fun v hv => hv.elim (g.sub v) (fun h => h.2.1),
        fun v hv => .inl (g.has1 v hv), fun v hv => .inl (g.has4 v hv), c'K, nc'U', ?_, ?_, ?_, ?_⟩
      · intro u v hu uv kv nv
        obtain ⟨ur, nvr, vout⟩ := from_R' u v hu uv kv nv
        apply Classical.byContradiction; intro vc
        have h1 := sites_drop (G := G) (p := fun w => ¬ R' w ∧ K_out w ∧ ∃ u, R' u ∧ G.adj u w) c'_bd
        have h2 := sites_drop (G := G)
          (p := fun w => (¬ R' w ∧ K_out w ∧ ∃ u, R' u ∧ G.adj u w) ∧ w ≠ c') (a := v) ⟨⟨nvr, vout, u, ur, uv⟩, vc⟩
        omega
      · intro u hu ur
        rcases hu with hu1 | hur
        · exact g.noR u hu1 ur
        · have h : ∃ u, R' u ∧ G.adj u r := ⟨u, hur, ur⟩; rw [if_pos h] at cutR'; omega
      · intro u hu uw
        rcases hu with hu1 | hur
        · exact g.no2 u hu1 uw
        · have h : ∃ u, R' u ∧ G.adj u D.w₂ := ⟨u, hur, uw⟩; rw [if_pos h] at cutR'; omega
      · intro u hu uw
        rcases hu with hu1 | hur
        · exact g.no3 u hu1 uw
        · have h : ∃ u, R' u ∧ G.adj u D.w₃ := ⟨u, hur, uw⟩; rw [if_pos h] at cutR'; omega
    have strict : sites G U₁ < sites G U' := by
      have d := sites_drop (G := G) (p := U') (a := c₁) (.inr c1R')
      have le : sites G U₁ ≤ sites G (fun v => U' v ∧ v ≠ c₁) :=
        sites_mono fun v hv => ⟨.inl hv, fun e => g.nc (e ▸ hv)⟩
      omega
    have := hmax U' c' g'; omega

/-- For any `GoodCut D U₁ c₁`, the outside `K_out := K₀ \ U₁` with `P₂ ⊞ P₃` ALWAYS delivers `1` to `r`!
    (Works even if `supp P₂` or `supp P₃` overlaps `U₁`!) -/
theorem out_wins_one (D : FFFH G r C)
    (j12 : Join G D.O D.h₁ D.h₂) (j13 : Join G D.O D.h₁ D.h₃)
    {U₁ : V → Prop} {c₁ : V} (g : GoodCut D U₁ c₁) :
    Can G (onSet (fun v => Join G D.O D.h₁ v ∧ ¬ U₁ v) ⊞ D.P₂ ⊞ D.P₃) (single r 1) := by
  let K₀ := Join G D.O D.h₁
  let K_out : V → Prop := fun v => K₀ v ∧ ¬ U₁ v
  have h2_out : K_out D.h₂ := ⟨j12, fun h => g.no2 D.h₂ h D.f₂.hw⟩
  have h3_out : K_out D.h₃ := ⟨j13, fun h => g.no3 D.h₃ h D.f₃.hw⟩
  have skip_out' : ∀ {a b}, K_out a → K_out b → Join G K_out a b := fun {a b} ha hb =>
    (Join.in_comp (ha.1.symm.trans hb.1) ha.1).skip ha.2 hb.2 fun x y kx nx xy uy =>
      g.exitK y x uy (G.symm xy) kx nx
  by_cases h2c : D.h₂ = c₁
  · -- `h₃ ≠ c₁`, so every `x₃ ∈ supp P₃` lies in `K_out`!
    have h3c : D.h₃ ≠ c₁ := fun e => D.dh₂₃ (h2c.trans e.symm)
    obtain ⟨x₃, px3, x3h3⟩ := full_some_pair D.f₃
    have ox3 : D.O x₃ := by have := D.ff.1 x₃; have := D.f₃.le x₃; simp [O]; omega
    have x3K : K₀ x₃ := j13.tail (G.symm x3h3) ox3
    have x3_out : K_out x₃ := ⟨x3K, fun hU => h3c (g.exitK x₃ D.h₃ hU x3h3 j13 h3_out.2)⟩
    exact comp_two_groups_win D D.f₂ px3 (skip_out' x3_out h2_out)
  · -- `h₂ ≠ c₁`, so every `x₂ ∈ supp P₂` lies in `K_out`!
    obtain ⟨x₂, px2, x2h2⟩ := full_some_pair D.f₂
    have ox2 : D.O x₂ := by have := D.ff.1 x₂; have := D.f₂.le x₂; simp [O]; omega
    have x2K : K₀ x₂ := j12.tail (G.symm x2h2) ox2
    have x2_out : K_out x₂ := ⟨x2K, fun hU => h2c (g.exitK x₂ D.h₂ hU x2h2 j12 h2_out.2)⟩
    refine (comp_two_groups_win D D.f₃ px2 (skip_out' x2_out h3_out)).more fun v => ?_
    simp [addBoard, K_out, K₀]; omega

/-- **Key Cut Case (Case 3):** Given a maximal `GoodCut D U₁ c₁` and a `GoodCut D.swap12 U₂ c₂`
    with `(U₂ c₁ ∨ c₁ = c₂)` and `¬ U₁ c₂`, proves `Delivers G C r 2`! -/
theorem cut_case (D : FFFH G r C)
    (j12 : Join G D.O D.h₁ D.h₂) (j13 : Join G D.O D.h₁ D.h₃) (j14 : Join G D.O D.h₁ D.h₄)
    {U₁ U₂ : V → Prop} {c₁ c₂ : V}
    (g₁ : GoodCut D U₁ c₁) (hmax : ∀ U' c', GoodCut D U' c' → sites G U' ≤ sites G U₁)
    (g₂ : GoodCut D.swap12 U₂ c₂)
    (hrel : U₂ c₁ ∨ c₁ = c₂) (nc₂U₁ : ¬ U₁ c₂) :
    Delivers G C r 2 := by
  classical
  let K₀ := Join G D.O D.h₁
  let K_out : V → Prop := fun v => K₀ v ∧ ¬ U₁ v
  have K0_eq : ∀ v, Join G D.swap12.O D.swap12.h₁ v ↔ K₀ v := fun v =>
    ⟨fun j => j12.trans j, fun j => j12.symm.trans j⟩
  have x4_in_U1 : U₁ D.x₄ := g₁.has4 D.x₄ (by rw [D.p₄_eq]; simp [single])
  have x4_in_U2 : U₂ D.x₄ := g₂.has4 D.x₄ (by change 1 ≤ D.P₄ D.x₄; rw [D.p₄_eq]; simp [single])
  -- Define `B₁ := U₁ ∩ U₂` and `A₁ := U₁ \ U₂`.
  let B₁ : V → Prop := fun v => U₁ v ∧ U₂ v
  let A₁ : V → Prop := fun v => U₁ v ∧ ¬ U₂ v
  -- Every exit of `B₁` is `c₁` or `w₄`!
  have exitB : Exits G (fun _ => False) B₁ D.w₄ c₁ := by
    intro u v hu uv nv _
    by_cases kv : K₀ v
    · right
      by_cases v1 : U₁ v
      · have v2 : ¬ U₂ v := fun h2 => nv ⟨v1, h2⟩
        have vc2 : v = c₂ := g₂.exitK u v hu.2 uv ((K0_eq v).2 kv) v2
        exact absurd (vc2 ▸ v1) nc₂U₁
      · exact g₁.exitK u v hu.1 uv kv v1
    · left
      have cv : C v = 0 := (D.not_O_iff_zero v).1 fun ov => kv ((g₁.sub u hu.1).tail uv ov)
      rcases D.only_zero v cv with rfl | rfl | rfl | rfl | rfl
      · exact absurd uv (g₁.noR u hu.1)
      · exact absurd uv (g₂.no2 u hu.2)
      · exact absurd uv (g₁.no2 u hu.1)
      · exact absurd uv (g₁.no3 u hu.1)
      · rfl
  have nrB : ¬ B₁ r := fun h => by have := (g₁.sub r h.1).last; simp [O, D.root] at this
  have nc1B : ¬ B₁ c₁ := fun h => g₁.nc h.1
  -- By 2-connectivity (`reach_exit`), `onSet B₁ ⊞ P₄` delivers `1` to `c₁`!
  have B_to_c1 : Can G (onSet B₁ ⊞ D.P₄) (single c₁ 1) := by
    obtain ⟨t, jt, tc1⟩ := reach_exit (cutless_of_two D.conn) exitB D.w_ne_r.2.2.2 nrB (fun _ _ => id)
      (⟨x4_in_U1, x4_in_U2⟩ : B₁ D.x₄)
    exact comp_send_rim D.P₄ (by rw [D.p₄_eq]; simp [single]) jt tc1 nc1B
  have c1_four_wins : Delivers G (single c₁ 4 ⊞ onSet (fun v => K₀ v ∧ ¬ U₁ v ∧ v ≠ c₁) ⊞ D.P₂ ⊞ D.P₃) r 2 :=
    D.max_cut_delivers j12 j13 g₁ hmax
  have out_win : Can G (onSet K_out ⊞ D.P₂ ⊞ D.P₃) (single r 1) := D.out_wins_one j12 j13 g₁
  -- **Subcase 1: `h₁ = c₁`!**
  by_cases h1c : D.h₁ = c₁
  · have p1_c1 : Can G D.P₁ (single c₁ 2) := h1c ▸ Can.deliver.2 D.f₁.two
    have put4 : Can G (onSet B₁ ⊞ D.P₄ ⊞ D.P₁ ⊞ single c₁ 1) (single c₁ 4) := by
      refine (((B_to_c1.add p1_c1).left (single c₁ 1)).less fun v => ?_)
      by_cases vc : v = c₁ <;> simp [addBoard, single, vc]
    have tot := (put4.left (onSet (fun v => K₀ v ∧ ¬ U₁ v ∧ v ≠ c₁) ⊞ D.P₂ ⊞ D.P₃)).trans
      (Can.deliver.2 c1_four_wins |>.more fun v => by simp [addBoard]; omega)
    refine delivers_mono (G := G) (fun v => ?_) (Can.deliver.1 tot)
    have cov := D.cover v
    by_cases vc : v = c₁
    · rw [vc] at cov ⊢
      have oc := g₁.cK.last; simp only [O] at oc
      have no : ¬ (K₀ c₁ ∧ ¬ U₁ c₁ ∧ c₁ ≠ c₁) := fun h => h.2.2 rfl
      simp only [addBoard, onSet, single, ite_true, if_pos oc, if_neg nc1B, if_neg no] at cov ⊢
      omega
    · by_cases hb : B₁ v
      · have ok := (g₁.sub v hb.1).last; simp only [O] at ok
        have no : ¬ (K₀ v ∧ ¬ U₁ v ∧ v ≠ c₁) := fun h => h.2.1 hb.1
        simp only [addBoard, onSet, single, if_neg vc, if_pos hb, if_pos ok, if_neg no] at cov ⊢
        omega
      · by_cases ho : K₀ v ∧ ¬ U₁ v ∧ v ≠ c₁
        · have ok := ho.1.last; simp only [O] at ok
          simp only [addBoard, onSet, single, if_neg vc, if_neg hb, if_pos ok, if_pos ho] at cov ⊢
          omega
        · simp only [addBoard, onSet, single, if_neg vc, if_neg hb, if_neg ho] at cov ⊢
          omega
  -- **Subcase 2: `h₁ ≠ c₁`!**
  -- Then `h₁ ∈ A₁ = U₁ \ U₂`, and `supp P₁ ⊆ A₁`!
  obtain ⟨x₁, px1, x1h1⟩ := full_some_pair D.f₁
  have x1_in_U1 : U₁ x₁ := g₁.has1 x₁ (by omega)
  have h1_in_U1 : U₁ D.h₁ := Classical.byContradiction fun n =>
    h1c (g₁.exitK x₁ D.h₁ x1_in_U1 x1h1 (.refl D.O_h₁) n)
  have h1_nU2 : ¬ U₂ D.h₁ := fun h => g₂.no2 D.h₁ h D.f₁.hw
  have h1A : A₁ D.h₁ := ⟨h1_in_U1, h1_nU2⟩
  have h1_ne_c2 : D.h₁ ≠ c₂ := fun e => nc₂U₁ (e ▸ h1_in_U1)
  have p1_in_A1 : ∀ v, 1 ≤ D.P₁ v → A₁ v := fun v hv => by
    refine ⟨g₁.has1 v hv, fun h2 => ?_⟩
    have := g₂.exitK v D.h₁ h2 (D.f₁.near v hv) ((K0_eq D.h₁).2 (.refl D.O_h₁)) h1_nU2
    exact h1_ne_c2 this
  let A₁' : V → Prop := Join G A₁ D.h₁
  have h1A' : A₁' D.h₁ := .refl h1A
  have p1_in_A1' : ∀ v, 1 ≤ D.P₁ v → A₁' v := fun v hv => h1A'.tail (G.symm (D.f₁.near v hv)) (p1_in_A1 v hv)
  -- Every exit of `A₁'` lies in `{w₁, w₄, c₁}`! (NO edge from `A₁` to `B₁`, since `c₂ ∉ U₁`!)
  have exitA' : ∀ u v, A₁' u → G.adj u v → A₁' v ∨ v = D.w₁ ∨ v = D.w₄ ∨ v = c₁ := by
    intro u v hu uv
    by_cases kv : K₀ v
    · by_cases v1 : U₁ v
      · by_cases v2 : U₂ v
        · -- `v ∈ U₂` and `u ∈ K₀ \ U₂` adjacent → `u = c₂`, contradicting `u ∈ U₁` and `¬ U₁ c₂`!
          have uc2 : u = c₂ := g₂.exitK v u v2 (G.symm uv) ((K0_eq u).2 (g₁.sub u hu.last.1)) hu.last.2
          exact absurd (uc2 ▸ hu.last.1) nc₂U₁
        · exact .inl (hu.tail uv ⟨v1, v2⟩)
      · exact .inr (.inr (.inr (g₁.exitK u v hu.last.1 uv kv v1)))
    · have cv : C v = 0 := (D.not_O_iff_zero v).1 fun ov => kv ((g₁.sub u hu.last.1).tail uv ov)
      rcases D.only_zero v cv with rfl | rfl | rfl | rfl | rfl
      · exact absurd uv (g₁.noR u hu.last.1)
      · exact .inr (.inl rfl)
      · exact absurd uv (g₁.no2 u hu.last.1)
      · exact absurd uv (g₁.no3 u hu.last.1)
      · exact .inr (.inr (.inl rfl))
  -- Split on whether `A₁'` touches `w₄`!
  by_cases touch_w4 : ∃ u, A₁' u ∧ G.adj u D.w₄
  · -- **`w₄ ∈ ∂A₁'`!** `A₁' ⊞ P₁` sends `1` to `w₄`!
    obtain ⟨u₄, hu4, u4w4⟩ := touch_w4
    have nw4A' : ¬ A₁' D.w₄ := fun h => by
      have := (g₁.sub D.w₄ h.last.1).last; have := D.door₄.2; unfold O at this; omega
    have x1A' : A₁' x₁ := p1_in_A1' x₁ (by omega)
    have A'_to_w4 : Can G (onSet A₁' ⊞ D.P₁) (single D.w₄ 1) :=
      comp_send_rim D.P₁ px1 (Join.in_comp (x1A'.symm.trans hu4) x1A') u4w4 nw4A'
    -- Split on whether `h₄ = c₁`!
    by_cases h4c : D.h₄ = c₁
    · -- **Subcase 2b: `h₄ = c₁`!**
      have h2_ne_h4 : D.h₂ ≠ D.h₄ := D.dh₂₄
      have h3_ne_h4 : D.h₃ ≠ D.h₄ := D.dh₃₄
      have win1_u1 : Can G (onSet A₁' ⊞ D.P₁ ⊞ (D.P₄ ⊞ single D.h₄ 1)) (single r 1) := by
        have p4_w4 : Can G (D.P₄ ⊞ single D.h₄ 1) (single D.w₄ 1) := by
          rw [D.p₄_eq]; exact can_half_door D.x₄h₄ D.h₄w₄
        exact can_join_door D.door₄.1 A'_to_w4 p4_w4
      let K_rest : V → Prop := fun v => K_out v ∧ v ≠ D.h₄
      have h2_rest : K_rest D.h₂ := ⟨⟨j12, fun h => g₁.no2 D.h₂ h D.f₂.hw⟩, h2_ne_h4⟩
      have h3_rest : K_rest D.h₃ := ⟨⟨j13, fun h => g₁.no3 D.h₃ h D.f₃.hw⟩, h3_ne_h4⟩
      -- Every `x ∈ supp P₂` lies in `K_rest` (since `h₂ ≠ c₁ = h₄`), and similarly for `P₃`!
      have p2_rest : ∀ v, 1 ≤ D.P₂ v → K_rest v := fun v hv => by
        have ov : D.O v := by have := D.cover v; have := D.ff.1 v; simp [O]; omega
        have kv : K₀ v := j12.tail (G.symm (D.f₂.near v hv)) ov
        have nv1 : ¬ U₁ v := fun hu => h2_ne_h4 ((g₁.exitK v D.h₂ hu (D.f₂.near v hv) j12 h2_rest.1.2).trans h4c.symm)
        have nvh4 : v ≠ D.h₄ := fun e => by
          have := D.cover D.h₄; rw [D.ch₄] at this; rw [e] at hv
          simp only [onSet, if_pos D.O_h₄] at this; omega
        exact ⟨⟨kv, nv1⟩, nvh4⟩
      have p3_rest : ∀ v, 1 ≤ D.P₃ v → K_rest v := fun v hv => by
        have ov : D.O v := by have := D.cover v; have := D.ff.1 v; simp [O]; omega
        have kv : K₀ v := j13.tail (G.symm (D.f₃.near v hv)) ov
        have nv1 : ¬ U₁ v := fun hu => h3_ne_h4 ((g₁.exitK v D.h₃ hu (D.f₃.near v hv) j13 h3_rest.1.2).trans h4c.symm)
        have nvh4 : v ≠ D.h₄ := fun e => by
          have := D.cover D.h₄; rw [D.ch₄] at this; rw [e] at hv
          simp only [onSet, if_pos D.O_h₄] at this; omega
        exact ⟨⟨kv, nv1⟩, nvh4⟩
      have cov_split : ∀ v, onSet A₁' v + single D.h₄ 1 v + onSet K_rest v +
          D.P₁ v + D.P₂ v + D.P₃ v + D.P₄ v ≤ C v := fun v => by
        have cov := D.cover v
        by_cases vh : v = D.h₄
        · rw [vh] at cov ⊢
          have na : ¬ A₁' D.h₄ := fun h => g₁.nc (h4c ▸ h.last.1)
          have nr : ¬ K_rest D.h₄ := fun h => h.2 rfl
          simp only [onSet, single, ite_true, if_neg na, if_neg nr, if_pos D.O_h₄] at cov ⊢; omega
        · by_cases ha : A₁' v
          · have ok := (g₁.sub v ha.last.1).last; simp only [O] at ok
            have nr : ¬ K_rest v := fun h => h.1.2 ha.last.1
            simp only [onSet, single, if_neg vh, if_pos ha, if_neg nr, if_pos ok] at cov ⊢; omega
          · by_cases hr : K_rest v
            · have ok := hr.1.1.last; simp only [O] at ok
              simp only [onSet, single, if_neg vh, if_neg ha, if_pos hr, if_pos ok] at cov ⊢; omega
            · simp only [onSet, single, if_neg vh, if_neg ha, if_neg hr] at cov ⊢; omega
      -- Sub-subcase (b1): `h₂` and `h₃` are joined in `K_rest`!
      by_cases j23 : Join G K_rest D.h₂ D.h₃
      · obtain ⟨x₃, px3, x3h3⟩ := full_some_pair D.f₃
        have x3r : K_rest x₃ := p3_rest x₃ (by omega)
        have w2 := comp_two_groups_win D D.f₂ px3 ((Join.refl x3r).tail x3h3 h3_rest |>.trans j23.symm)
        exact D.deliver_of_can win1_u1 w2 fun v => by have := cov_split v; simp [addBoard]; omega
      -- Sub-subcase (b2): `h₄` separates `h₂` from `h₃` in `K_out`!
      let K₂ : V → Prop := Join G K_rest D.h₂
      let K₃ : V → Prop := Join G K_rest D.h₃
      have h2K2 : K₂ D.h₂ := .refl h2_rest
      have h3K3 : K₃ D.h₃ := .refl h3_rest
      have dis23 : ∀ v, K₂ v → K₃ v → False := fun v a b => j23 (a.trans b.symm)
      -- `h₄` has a neighbour `z₃ ∈ K₃` (since `K_out` is connected via `Join.skip`!).
      have j_h4_h3 : Join G K_out D.h₄ D.h₃ := by
        have h4out : K_out D.h₄ := ⟨j14, h4c.symm ▸ g₁.nc⟩
        exact (Join.in_comp (j14.symm.trans j13) j14).skip h4out.2 h3_rest.1.2 fun x y kx nx xy uy =>
          g₁.exitK y x uy (G.symm xy) kx nx
      obtain ⟨z₃, h4z3, jz3⟩ := j_h4_h3.leave_last h3_ne_h4.symm
      have z3K3 : K₃ z₃ := (jz3.mono fun _ h => h).symm
      -- Using `single h₄ 2 ⊞ onSet K₃ ⊞ P₃`, `h₄` sends `1` to `z₃ ∈ K₃`, winning `1` via `P₃`!
      have h4_via_K3 : Can G (single D.h₄ 2 ⊞ onSet K₃ ⊞ D.P₃) (single r 1) := by
        have step1 : Can G (single D.h₄ 2 ⊞ onSet K₃ ⊞ D.P₃) (onSet K₃ ⊞ D.P₃ ⊞ single z₃ 1) :=
          (((Can.move h4z3).left (onSet K₃ ⊞ D.P₃)).more fun v => by simp [addBoard]; omega).less
            fun v => by simp [addBoard]; omega
        exact step1.trans (full_win_with_extra D.f₃ (Join.in_comp z3K3.symm z3K3))
      have p4_via_K3 : Can G (D.P₄ ⊞ single D.h₄ 1 ⊞ onSet K₃ ⊞ D.P₃) (single r 1) := by
        have p4_h4 : Can G (D.P₄ ⊞ single D.h₄ 1) (single D.h₄ 2) := by
          rw [D.p₄_eq]
          exact ((Can.move D.x₄h₄).left (single D.h₄ 1)).less fun v => by
            by_cases vh : v = D.h₄ <;> simp [addBoard, single, vh]
        exact (((p4_h4.left (onSet K₃ ⊞ D.P₃)).more fun v => by simp [addBoard]; omega).trans
          (h4_via_K3.more fun v => by simp [addBoard]; omega))
      have cov_23 : ∀ v, onSet A₁' v + single D.h₄ 1 v + onSet K₂ v + onSet K₃ v +
          D.P₁ v + D.P₂ v + D.P₃ v + D.P₄ v ≤ C v := fun v => by
        have cs := cov_split v
        by_cases h2 : K₂ v
        · have nh3 : ¬ K₃ v := fun h3 => dis23 v h2 h3
          have hr : K_rest v := h2.last
          simp only [onSet, if_pos h2, if_neg nh3, if_pos hr] at cs ⊢; omega
        · by_cases h3 : K₃ v
          · have hr : K_rest v := h3.last
            simp only [onSet, if_neg h2, if_pos h3, if_pos hr] at cs ⊢; omega
          · simp only [onSet, if_neg h2, if_neg h3] at cs ⊢; omega
      obtain ⟨x₂, px2, x2h2⟩ := full_some_pair D.f₂
      have x2K2 : K₂ x₂ := h2K2.tail (G.symm x2h2) (p2_rest x₂ (by omega))
      -- Check all possible exits of `K₂` other than `w₂` and `h₄`: `r`, `w₃`, `w₁`, `w₄`!
      by_cases k2_r : ∃ u, K₂ u ∧ G.adj u r
      · obtain ⟨u, hu, ur⟩ := k2_r
        have nr : ¬ K₂ r := fun h => by have := h.last.1.1.last; simp [O, D.root] at this
        have w2 := comp_send_rim D.P₂ px2 (Join.in_comp (x2K2.symm.trans hu) x2K2) ur nr
        exact D.deliver_of_can win1_u1 w2 fun v => by have := cov_23 v; simp only [addBoard, K₂, K₃] at this ⊢; omega
      by_cases k2_w3 : ∃ u, K₂ u ∧ G.adj u D.w₃
      · obtain ⟨u, hu, uw3⟩ := k2_w3
        have nw3 : ¬ K₂ D.w₃ := fun h => by have := h.last.1.1.last; have := D.f₃.door.2; unfold O at this; omega
        have s2 := comp_send_rim D.P₂ px2 (Join.in_comp (x2K2.symm.trans hu) x2K2) uw3 nw3
        obtain ⟨x₃, px3, x3h3⟩ := full_some_pair D.f₃
        have s3 : Can G (onSet K₃ ⊞ D.P₃) (single D.w₃ 1) :=
          (can_half_door x3h3 D.f₃.hw).more fun v => by
            have xh_ne : x₃ ≠ D.h₃ := fun e => G.irrefl _ (e ▸ x3h3)
            by_cases vx : v = x₃
            · rw [vx]; simp [addBoard, single, xh_ne]; omega
            · by_cases vh : v = D.h₃
              · rw [vh]; simp [addBoard, onSet, single, h3K3, xh_ne.symm]
              · simp [addBoard, single, vx, vh]
        have w2 := can_join_door D.f₃.door.1 s2 s3
        exact D.deliver_of_can win1_u1 w2 fun v => by have := cov_23 v; simp only [addBoard, K₂, K₃] at this ⊢; omega
      by_cases k2_w1 : ∃ u, K₂ u ∧ G.adj u D.w₁
      · obtain ⟨u, hu, uw1⟩ := k2_w1
        have nw1 : ¬ K₂ D.w₁ := fun h => by have := h.last.1.1.last; have := D.f₁.door.2; unfold O at this; omega
        have s2 := comp_send_rim D.P₂ px2 (Join.in_comp (x2K2.symm.trans hu) x2K2) uw1 nw1
        have s1 : Can G (onSet A₁' ⊞ D.P₁) (single D.w₁ 1) :=
          (can_half_door x1h1 D.f₁.hw).more fun v => by
            have xh_ne : x₁ ≠ D.h₁ := fun e => G.irrefl _ (e ▸ x1h1)
            by_cases vx : v = x₁
            · rw [vx]; simp [addBoard, single, xh_ne]; omega
            · by_cases vh : v = D.h₁
              · rw [vh]; simp [addBoard, onSet, single, h1A', xh_ne.symm]
              · simp [addBoard, single, vx, vh]
        have w1 := can_join_door D.f₁.door.1 s2 s1
        exact D.deliver_of_can w1 p4_via_K3 fun v => by have := cov_23 v; simp only [addBoard, K₂, K₃] at this ⊢; omega
      by_cases k2_w4 : ∃ u, K₂ u ∧ G.adj u D.w₄
      · obtain ⟨u, hu, uw4⟩ := k2_w4
        have nw4 : ¬ K₂ D.w₄ := fun h => by have := h.last.1.1.last; have := D.door₄.2; unfold O at this; omega
        have s2 := comp_send_rim D.P₂ px2 (Join.in_comp (x2K2.symm.trans hu) x2K2) uw4 nw4
        have w1 := can_join_door D.door₄.1 s2 A'_to_w4
        exact D.deliver_of_can w1 p4_via_K3 fun v => by have := cov_23 v; simp only [addBoard, K₂, K₃] at this ⊢; omega
      -- Now `∂K₂ ⊆ {w₂, h₄}`! Apply `group_out` to `K₂`!
      have exitK2 : ∀ u v, K₂ u → G.adj u v → K₂ v ∨ v = D.w₂ ∨ v = D.h₄ := by
        intro u v hu uv
        by_cases kv : K₀ v
        · by_cases vh4 : v = D.h₄
          · exact .inr (.inr vh4)
          · by_cases v1 : U₁ v
            · have uc1 : u = c₁ := g₁.exitK v u v1 (G.symm uv) hu.last.1.1 hu.last.1.2
              exact absurd (uc1.trans h4c.symm) hu.last.2
            · exact .inl (hu.tail uv ⟨⟨kv, v1⟩, vh4⟩)
        · have cv : C v = 0 := (D.not_O_iff_zero v).1 fun ov => kv (hu.last.1.1.tail uv ov)
          rcases D.only_zero v cv with rfl | rfl | rfl | rfl | rfl
          · exact absurd ⟨u, hu, uv⟩ k2_r
          · exact absurd ⟨u, hu, uv⟩ k2_w1
          · exact .inr (.inl rfl)
          · exact absurd ⟨u, hu, uv⟩ k2_w3
          · exact absurd ⟨u, hu, uv⟩ k2_w4
      have k2_nr : ¬ K₂ r := fun h => by have := h.last.1.1.last; simp [O, D.root] at this
      have k2_nw2 : ¬ K₂ D.w₂ := fun h => by have := h.last.1.1.last; have := D.f₂.door.2; unfold O at this; omega
      have k2_nh4 : ¬ K₂ D.h₄ := fun h => h.last.2 rfl
      have on2 : ∀ v, 1 ≤ D.P₂ v / 2 → K₂ v := fun v hv =>
        h2K2.tail (G.symm (D.f₂.near v (by omega))) (p2_rest v (by omega))
      have eq_l2 : leBoard (loaded K₂ fun v => D.P₂ v / 2) (onSet K₂ ⊞ D.P₂) := fun v => by
        have ev := D.f₂.even v; simp only [loaded, addBoard, onSet]; split <;> omega
      rcases group_out D.all (by have := D.seven; have := D.ev; omega) exitK2 k2_nr D.w_ne_r.2.1.symm D.h_ne_r.2.2.2.symm
          k2_nw2 k2_nh4 on2 (Nat.le_of_eq (half_four D.f₂.four D.f₂.even).symm)
          h2K2 D.f₂.hw (fun v hv => D.f₂.near v (by omega)) with k | k
      · have w2 : Can G (onSet K₂ ⊞ D.P₂) (single r 1) := ((Can.deliver.2 k).more eq_l2).trans (Can.move D.f₂.door.1)
        exact D.deliver_of_can win1_u1 w2 fun v => by have := cov_23 v; simp [addBoard]; omega
      · -- `K₂ ⊞ P₂` puts `2` on `h₄`, PLUS `P₄` (`1`) + `single h₄ 1` = `4` on `h₄`:
        -- `2` go `h₄ → w₄` (combining with `A₁' ⊞ P₁` for first delivery), and `2` go `h₄ → z₃ ∈ K₃` for second delivery!
        have k2_h4 : Can G (onSet K₂ ⊞ D.P₂) (single D.h₄ 2) := (Can.deliver.2 k).more eq_l2
        have p4_h4 : Can G (D.P₄ ⊞ single D.h₄ 1) (single D.h₄ 2) := by
          rw [D.p₄_eq]
          exact ((Can.move D.x₄h₄).left (single D.h₄ 1)).less fun v => by
            by_cases vh : v = D.h₄ <;> simp [addBoard, single, vh]
        have w1 : Can G (onSet A₁' ⊞ D.P₁ ⊞ (D.P₄ ⊞ single D.h₄ 1)) (single r 1) :=
          can_join_door D.door₄.1 A'_to_w4 (p4_h4.trans (Can.move D.h₄w₄))
        have w2 : Can G (onSet K₂ ⊞ D.P₂ ⊞ onSet K₃ ⊞ D.P₃) (single r 1) :=
          (((k2_h4.left (onSet K₃ ⊞ D.P₃)).more fun v => by simp [addBoard]; omega).trans
            (h4_via_K3.more fun v => by simp [addBoard]; omega))
        exact D.deliver_of_can w1 w2 fun v => by have := cov_23 v; simp [addBoard]; omega
    · -- **Subcase 2a: `h₄ ≠ c₁`!** Then `h₄ ∈ B₁`, so `B₁ ⊞ P₄` sends `1` to `w₄`!
      have h4B : B₁ D.h₄ := Classical.byContradiction fun n => by
        rcases exitB D.x₄ D.h₄ ⟨x4_in_U1, x4_in_U2⟩ D.x₄h₄ n id with e | e
        · have := D.door₄.2; rw [← e, D.ch₄] at this; omega
        · exact h4c e
      have B_to_w4 : Can G (onSet B₁ ⊞ D.P₄) (single D.w₄ 1) := by
        rw [D.p₄_eq]
        refine (can_half_door D.x₄h₄ D.h₄w₄).more fun v => ?_
        have xh_ne : D.x₄ ≠ D.h₄ := fun e => G.irrefl _ (e ▸ D.x₄h₄)
        by_cases vx : v = D.x₄
        · rw [vx]; simp [addBoard, single, xh_ne]
        · by_cases vh : v = D.h₄
          · rw [vh]; simp [addBoard, onSet, single, h4B, xh_ne.symm]
          · simp [addBoard, single, vx, vh]
      have w1 := can_join_door D.door₄.1 A'_to_w4 B_to_w4
      refine D.deliver_of_can w1 out_win fun v => ?_
      have cov := D.cover v
      by_cases ha : A₁' v
      · have nb : ¬ B₁ v := fun hb => ha.last.2 hb.2
        have no : ¬ K_out v := fun ho => ho.2 ha.last.1
        have ok := (g₁.sub v ha.last.1).last; simp only [O] at ok
        simp only [addBoard, onSet, if_pos ha, if_neg nb, if_neg no, if_pos ok] at cov ⊢; omega
      · by_cases hb : B₁ v
        · have no : ¬ K_out v := fun ho => ho.2 hb.1
          have ok := (g₁.sub v hb.1).last; simp only [O] at ok
          simp only [addBoard, onSet, if_neg ha, if_pos hb, if_neg no, if_pos ok] at cov ⊢; omega
        · by_cases ho : K_out v
          · have ok := ho.1.last; simp only [O] at ok
            simp only [addBoard, onSet, if_neg ha, if_neg hb, if_pos ho, if_pos ok] at cov ⊢; omega
          · simp only [addBoard, onSet, if_neg ha, if_neg hb, if_neg ho] at cov ⊢; omega
  · -- **`w₄ ∉ ∂A₁'`, so `∂A₁' ⊆ {w₁, c₁}`!** Apply `group_out` to `A₁'`!
    have exitA2 : ∀ u v, A₁' u → G.adj u v → A₁' v ∨ v = D.w₁ ∨ v = c₁ := fun u v hu uv => by
      rcases exitA' u v hu uv with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact absurd ⟨u, hu, h ▸ uv⟩ touch_w4
      · exact .inr (.inr h)
    have a_nr : ¬ A₁' r := fun h => by have := (g₁.sub r h.last.1).last; simp [O, D.root] at this
    have a_nw1 : ¬ A₁' D.w₁ := fun h => by have := (g₁.sub D.w₁ h.last.1).last; have := D.f₁.door.2; unfold O at this; omega
    have a_nc1 : ¬ A₁' c₁ := fun h => g₁.nc h.last.1
    have c1_ne_r : r ≠ c₁ := fun e => by have := g₁.cK.last; rw [← e] at this; simp [O, D.root] at this
    have eq_l1 : leBoard (loaded A₁' fun v => D.P₁ v / 2) (onSet A₁' ⊞ D.P₁) := fun v => by
      have ev := D.f₁.even v; simp only [loaded, addBoard, onSet]; split <;> omega
    rcases group_out D.all (by have := D.seven; have := D.ev; omega) exitA2 a_nr D.w_ne_r.1.symm c1_ne_r a_nw1 a_nc1
        (fun v hv => p1_in_A1' v (by omega)) (Nat.le_of_eq (half_four D.f₁.four D.f₁.even).symm)
        h1A' D.f₁.hw (fun v hv => D.f₁.near v (by omega)) with k | k
    · -- `A₁' ⊞ P₁` wins #1 at `w₁`, and `K_out ⊞ P₂ ⊞ P₃` wins #2!
      have w1 : Can G (onSet A₁' ⊞ D.P₁) (single r 1) := ((Can.deliver.2 k).more eq_l1).trans (Can.move D.f₁.door.1)
      refine D.deliver_of_can w1 out_win fun v => ?_
      have cov := D.cover v
      by_cases ha : A₁' v
      · have no : ¬ K_out v := fun ho => ho.2 ha.last.1
        have ok := (g₁.sub v ha.last.1).last; simp only [O] at ok
        simp only [addBoard, onSet, if_pos ha, if_neg no, if_pos ok] at cov ⊢; omega
      · by_cases ho : K_out v
        · have ok := ho.1.last; simp only [O] at ok
          simp only [addBoard, onSet, if_neg ha, if_pos ho, if_pos ok] at cov ⊢; omega
        · simp only [addBoard, onSet, if_neg ha, if_neg ho] at cov ⊢; omega
    · -- `A₁' ⊞ P₁` puts `2` on `c₁`, `B₁ ⊞ P₄` puts `1` on `c₁`, + `single c₁ 1` = `4` on `c₁` → `c1_four_wins`!
      have a_c1 : Can G (onSet A₁' ⊞ D.P₁) (single c₁ 2) := (Can.deliver.2 k).more eq_l1
      have put4 : Can G (onSet A₁' ⊞ D.P₁ ⊞ (onSet B₁ ⊞ D.P₄) ⊞ single c₁ 1) (single c₁ 4) :=
        ((a_c1.add B_to_c1).left (single c₁ 1)).less fun v => by
          by_cases vc : v = c₁ <;> simp [addBoard, single, vc]
      have tot := (put4.left (onSet (fun v => K₀ v ∧ ¬ U₁ v ∧ v ≠ c₁) ⊞ D.P₂ ⊞ D.P₃)).trans
        ((Can.deliver.2 c1_four_wins).more fun v => by simp [addBoard]; omega)
      refine delivers_mono (G := G) (fun v => ?_) (Can.deliver.1 tot)
      have cov := D.cover v
      by_cases vc : v = c₁
      · rw [vc] at cov ⊢
        have oc := g₁.cK.last; simp only [O] at oc
        have no : ¬ (K₀ c₁ ∧ ¬ U₁ c₁ ∧ c₁ ≠ c₁) := fun h => h.2.2 rfl
        simp only [addBoard, onSet, single, ite_true, if_neg a_nc1, if_neg nc1B, if_neg no, if_pos oc] at cov ⊢
        omega
      · by_cases ha : A₁' v
        · have nb : ¬ B₁ v := fun hb => ha.last.2 hb.2
          have no : ¬ (K₀ v ∧ ¬ U₁ v ∧ v ≠ c₁) := fun h => h.2.1 ha.last.1
          have ok := (g₁.sub v ha.last.1).last; simp only [O] at ok
          simp only [addBoard, onSet, single, if_neg vc, if_pos ha, if_neg nb, if_neg no, if_pos ok] at cov ⊢
          omega
        · by_cases hb : B₁ v
          · have no : ¬ (K₀ v ∧ ¬ U₁ v ∧ v ≠ c₁) := fun h => h.2.1 hb.1
            have ok := (g₁.sub v hb.1).last; simp only [O] at ok
            simp only [addBoard, onSet, single, if_neg vc, if_neg ha, if_pos hb, if_neg no, if_pos ok] at cov ⊢
            omega
          · by_cases ho : K₀ v ∧ ¬ U₁ v ∧ v ≠ c₁
            · have ok := ho.1.last; simp only [O] at ok
              simp only [addBoard, onSet, single, if_neg vc, if_neg ha, if_neg hb, if_pos ho, if_pos ok] at cov ⊢
              omega
            · simp only [addBoard, onSet, single, if_neg vc, if_neg ha, if_neg hb, if_neg ho] at cov ⊢
              omega

/-- Connected case: all four hubs lie in `K₀`. Always delivers `2` to `r`! -/
theorem leafFive_connected (D : FFFH G r C)
    (j12 : Join G D.O D.h₁ D.h₂) (j13 : Join G D.O D.h₁ D.h₃) (j14 : Join G D.O D.h₁ D.h₄) :
    Delivers G C r 2 := by
  classical
  rcases D.goodCut_or_win j12 j13 j14 with win | ex1
  · exact win
  obtain ⟨U₁, c₁, g₁, max1⟩ := D.exists_max_goodCut ex1
  have j21 : Join G D.swap12.O D.swap12.h₁ D.swap12.h₂ := j12.symm
  have j23 : Join G D.swap12.O D.swap12.h₁ D.swap12.h₃ := j12.symm.trans j13
  have j24 : Join G D.swap12.O D.swap12.h₁ D.swap12.h₄ := j12.symm.trans j14
  rcases D.swap12.goodCut_or_win j21 j23 j24 with win | ex2
  · exact win
  obtain ⟨U₂, c₂, g₂, max2⟩ := D.swap12.exists_max_goodCut ex2
  let K₀ := Join G D.O D.h₁
  have K0_eq : ∀ v, Join G D.swap12.O D.swap12.h₁ v ↔ K₀ v := fun v =>
    ⟨fun j => j12.trans j, fun j => j12.symm.trans j⟩
  have x4_U1 : U₁ D.x₄ := g₁.has4 D.x₄ (by rw [D.p₄_eq]; simp [single])
  have x4_U2 : U₂ D.x₄ := g₂.has4 D.x₄ (by change 1 ≤ D.P₄ D.x₄; rw [D.p₄_eq]; simp [single])
  have h3_nU1 : ¬ U₁ D.h₃ := fun h => g₁.no3 D.h₃ h D.f₃.hw
  have h3_nU2 : ¬ U₂ D.h₃ := fun h => g₂.no3 D.h₃ h D.f₃.hw
  have j_x4_h3 : Join G D.O D.x₄ D.h₃ := (j14.tail (G.symm D.x₄h₄) D.O_x₄).symm.trans j13
  -- Case 1: `U₂ c₁ ∧ U₁ c₂` → `U₁ ∪ U₂` has no exit in `K₀`, contradiction!
  by_cases h12 : U₂ c₁ ∧ U₁ c₂
  · exfalso
    obtain ⟨u, v, _, hu, ov, nv, uv⟩ := Join.cross (U := fun x => U₁ x ∨ U₂ x) j_x4_h3
      (.inl x4_U1) (fun h => h.elim h3_nU1 h3_nU2)
    have kv : K₀ v := (hu.elim (g₁.sub u) (fun h => (K0_eq u).1 (g₂.sub u h))).tail uv ov
    rcases hu with hu1 | hu2
    · have vc : v = c₁ := g₁.exitK u v hu1 uv kv (fun h => nv (.inl h))
      exact nv (.inr (vc ▸ h12.1))
    · have vc : v = c₂ := g₂.exitK u v hu2 uv ((K0_eq v).2 kv) (fun h => nv (.inr h))
      exact nv (.inl (vc ▸ h12.2))
  -- Case 3: `U₂ c₁ ∨ c₁ = c₂` (and hence `¬ U₁ c₂`)!
  by_cases c1_in : U₂ c₁ ∨ c₁ = c₂
  · have nc2 : ¬ U₁ c₂ := by
      rcases c1_in with h | e
      · exact fun h2 => h12 ⟨h, h2⟩
      · exact e ▸ g₁.nc
    exact D.cut_case j12 j13 j14 g₁ max1 g₂ c1_in nc2
  -- Case 4: `U₁ c₂` (and hence `¬ U₂ c₁`) → symmetric clone on `D.swap12`!
  by_cases c2_in : U₁ c₂
  · have nc1 : ¬ U₂ c₁ := fun h => c1_in (.inl h)
    have g₁_swap : GoodCut D.swap12.swap12 U₁ c₁ := g₁
    exact D.swap12.cut_case j21 j23 j24 g₂ max2 g₁_swap (.inl c2_in) nc1
  -- Case 2: `¬ U₂ c₁ ∧ ¬ U₁ c₂ ∧ c₁ ≠ c₂` → `U₁ ∩ U₂` has no exit in `K₀`, contradiction!
  exfalso
  obtain ⟨u, v, _, hu, ov, nv, uv⟩ := Join.cross (U := fun x => U₁ x ∧ U₂ x) j_x4_h3
    ⟨x4_U1, x4_U2⟩ (fun h => h3_nU1 h.1)
  have kv : K₀ v := (g₁.sub u hu.1).tail uv ov
  by_cases v1 : U₁ v
  · have v2 : ¬ U₂ v := fun h2 => nv ⟨v1, h2⟩
    have vc2 : v = c₂ := g₂.exitK u v hu.2 uv ((K0_eq v).2 kv) v2
    exact c2_in (vc2 ▸ v1)
  · have vc1 : v = c₁ := g₁.exitK u v hu.1 uv kv v1
    have v2 : ¬ U₂ v := vc1 ▸ fun h => c1_in (.inl h)
    have vc2 : v = c₂ := g₂.exitK u v hu.2 uv ((K0_eq v).2 kv) v2
    exact c1_in (.inr (vc1.symm.trans vc2))

end FFFH

/-- Direct delivery theorem for `LeafFive` (without needing `EdgeMaximal`). -/
theorem leafFive_direct {C : Board V} (conn : IsKConnected G 2) (d : Within G r)
    (seven : pairSum G C = 7) (root : C r = 0) (all : Priced G r C) (co : Costly G r C)
    (ev : evenCount G C = 5) (ff : FillFree G C) : Delivers G C r 2 := by
  classical
  obtain ⟨D⟩ := build_fffh conn d seven root all co ev ff
  apply Classical.byContradiction; intro fail
  obtain ⟨j12, j13, j14⟩ := D.all_joined fail
  exact fail (D.leafFive_connected j12 j13 j14)

end LeafFiveProof

/-- **Closure of `LeafFive`.** -/
theorem leafFive_proved : LeafFive := fun _ _ _ _ _ d k _ seven root all co ev ff _ sat =>
  sat.1 (LeafFiveProof.leafFive_direct k d seven root all co ev ff)

end Seven
#print axioms Seven.leafFive_proved
