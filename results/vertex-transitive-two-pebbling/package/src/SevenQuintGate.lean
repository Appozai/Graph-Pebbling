import SevenQuintAlone

/-! # One common gate

    `gate_or_door`: two units in a region with exits `w` and one door both reach `w`, or both reach the door.
    `Quint.Gated`: all units lie behind one odd site `w`.
    `Quint.gate_hub`: the gate is `h₁`: two wins, or no way to the root. -/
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

theorem way_shell {S Z : V → Prop} {c c' a b : V} (ex : ∀ u v, Z u → G.adj u v → Z v ∨ v = c ∨ v = c') (sc : ¬ S c) (sc' : ¬ S c')
    (w : Way G S b a) (za : Z a) : Z b ∨ b = c ∨ b = c' := by
  induction w with
  | edge e => exact ex _ _ za e
  | @step a f e sf _ ih =>
    rcases ex a f za e with h | h | h
    · exact ih h
    · exact absurd (h ▸ sf) sc
    · exact absurd (h ▸ sf) sc'

/-- If two units of `C` cannot both reach the exit `t`, one site of `C` and the other exit `o` close them in. -/
theorem cut_part (conn : IsKConnected G 2) {C : V → Prop} {t o x y : V} (hx : C x) (hy : C y) (nr : ¬ C r) (nt : ¬ C t) (or' : o ≠ r)
    (ex : ∀ a b, C a → G.adj a b → C b ∨ b = t ∨ b = o) :
    Can G (onSet C ⊞ single x 2 ⊞ single y 2) (single t 2) ∨
    ∃ (X : V → Prop) (c : V), (∀ v, X v → C v) ∧ X x ∧ X y ∧ C c ∧ ¬ X c ∧ ∀ a b, X a → G.adj a b → X b ∨ b = c ∨ b = o := by
  classical
  rcases reach_two_or_cut hx hy nt with h | ⟨X, sub, nott, alt⟩
  · exact .inl h
  · right
    have exX : ∀ a b, X a → G.adj a b → ¬ X b → Shell G C X b ∨ b = o := fun a b ha ab nb => by
      rcases ex a b (sub a ha) ab with h | h | h
      · exact .inl ⟨nb, h, a, ha, ab⟩
      · exact absurd h (nott a b ha ab)
      · exact .inr h
    have some : ∀ z, X z → ∃ c, Shell G C X c := fun z hz => by
      obtain ⟨a, b, ha, nb, ab, bo, _⟩ := cutless_of_two (r := r) conn X o or' ⟨z, hz⟩ (fun h => nr (sub _ h)) (fun _ _ => id)
      exact ⟨b, (exX a b ha ab nb).resolve_right bo⟩
    have pos : ∀ z, X z → 1 ≤ sites G (Shell G C X) := fun z hz => by
      obtain ⟨c, hc⟩ := some z hz
      have := sites_drop (G := G) (p := Shell G C X) hc; omega
    rcases alt with ⟨xa, xb, one⟩ | ⟨h, zero⟩
    · obtain ⟨c, hc⟩ := some _ xa
      refine ⟨X, c, sub, xa, xb, hc.2.1, hc.1, fun a b ha ab => ?_⟩
      by_cases nb : X b
      · exact .inl nb
      · rcases exX a b ha ab nb with k | k
        · exact .inr (.inl (sites_only one hc k))
        · exact .inr (.inr k)
    · exact absurd (h.elim (pos _) (pos _)) (by omega)

/-- **Both to the gate or both to the door.** -/
theorem gate_or_door (up : UpN G r) (conn : IsKConnected G 2) {C : V → Prop} {w d x y : V} (hx : C x) (hy : C y) (nr : ¬ C r)
    (nw : ¬ C w) (nd : ¬ C d) (wr : w ≠ r) (dr : d ≠ r) (wd : w ≠ d) (ex : ∀ a b, C a → G.adj a b → C b ∨ b = w ∨ b = d) :
    Can G (onSet C ⊞ single x 2 ⊞ single y 2) (single w 2) ∨ Can G (onSet C ⊞ single x 2 ⊞ single y 2) (single d 2) := by
  classical
  rcases cut_part (r := r) conn hx hy nr nw dr ex with h | ⟨X, c, sX, Xx, _, Cc, Xc, eX⟩
  · exact .inl h
  rcases cut_part (r := r) conn hx hy nr nd wr (fun a b h k => (ex a b h k).imp id Or.symm) with h | ⟨Y, c', sY, Yx, _, Cc', Yc', eY⟩
  · exact .inr h
  exfalso
  let Z : V → Prop := fun v => v = c ∨ v = c' ∨ v = w ∨ v = d
  have few : sites G Z ≤ 5 := Nat.le_trans (Nat.le_trans (sites_mono fun v h => by simpa using h) (sites_list (G := G) [c, c', w, d])) (by simp)
  have zr : ¬ Z r := by
    rintro (e | e | e | e)
    · exact nr (e ▸ Cc)
    · exact nr (e ▸ Cc')
    · exact wr e.symm
    · exact dr e.symm
  have zx : ¬ Z x := by
    rintro (e | e | e | e)
    · exact Xc (e ▸ Xx)
    · exact Yc' (e ▸ Yx)
    · exact nw (e ▸ hx)
    · exact nd (e ▸ hx)
  have eZ : ∀ a b, (X a ∧ Y a) → G.adj a b → (X b ∧ Y b) ∨ b = c ∨ b = c' := fun a b h ab => by
    rcases eX a b h.1 ab with k | k | k
    · rcases eY a b h.2 ab with l | l | l
      · exact .inl ⟨k, l⟩
      · exact .inr (.inr l)
      · exact absurd (l ▸ sX b k) nw
    · exact .inr (.inl k)
    · rcases eY a b h.2 ab with l | l | l
      · exact absurd (k ▸ sY b l) nd
      · exact .inr (.inr l)
      · exact absurd (l.symm.trans k) wd
  have nS : ∀ z, Z z → ¬ ¬ Z z := fun z h k => k h
  rcases upN_common_gate up zr (fun e => nr (e ▸ hx)) zx few with p | ⟨z, hz, p, q⟩
  · rcases way_shell eZ (nS c (.inl rfl)) (nS c' (.inr (.inl rfl))) p ⟨Xx, Yx⟩ with h | h | h
    · exact nr (sX _ h.1)
    · exact nr (h ▸ Cc)
    · exact nr (h ▸ Cc')
  · have Cz : C z := by
      rcases way_shell eZ (nS c (.inl rfl)) (nS c' (.inr (.inl rfl))) p ⟨Xx, Yx⟩ with h | h | h
      · exact sX _ h.1
      · exact h ▸ Cc
      · exact h ▸ Cc'
    rcases way_shell ex (nS w (.inr (.inr (.inl rfl)))) (nS d (.inr (.inr (.inr rfl)))) q Cz with h | h | h
    · exact nr h
    · exact wr h.symm
    · exact dr h.symm

namespace Quint
variable {E : Board V} (Q : Quint G r E)

/-- `U` lies behind the odd site `w` and the doors. -/
structure Gated (U : V → Prop) (w : V) : Prop where
  sub : ∀ v, U v → Q.O v
  w' : Q.O w ∧ ¬ U w
  ex : ∀ a b, U a → G.adj a b → U b ∨ b = w ∨ b = Q.d₁ ∨ b = Q.d₂ ∨ b = Q.d₃

variable {Q}
theorem Gated.comp {U : V → Prop} {w x : V} (g : Q.Gated U w) : ∀ a b, Join G U x a → G.adj a b →
    Join G U x b ∨ b = w ∨ b = Q.d₁ ∨ b = Q.d₂ ∨ b = Q.d₃ := fun a b j ab => (g.ex a b j.last ab).imp (fun h => j.tail ab h) id

/-- A part behind the gate reaches it, or is shut. -/
theorem Gated.to_gate {U : V → Prop} {w x : V} (g : Q.Gated U w) (hx : U x) : To G (Join G U x) x w ∨ Q.Shut (Join G U x) := by
  classical
  by_cases t : To G (Join G U x) x w
  · exact .inl t
  · refine .inr ⟨fun v j => g.sub v j.last, fun a b j ab => ?_⟩
    rcases g.comp a b j ab with h | h | h
    · exact .inl h
    · exact absurd ⟨a, j.in_comp (.refl hx), h ▸ ab⟩ t
    · exact .inr h

/-- Beyond the gate: a lane, or everything is shut in. -/
theorem Gated.lane {U : V → Prop} {w : V} (g : Q.Gated U w) :
    Way G (fun v => Q.O v ∧ ¬ U v ∧ v ≠ w) r w ∨ ∃ K, Q.Shut K ∧ ∀ v, U v → K v := by
  classical
  by_cases l : Way G (fun v => Q.O v ∧ ¬ U v ∧ v ≠ w) r w
  · exact .inl l
  right
  have not : ∀ b, ¬ Q.O b → b = r ∨ b = Q.d₁ ∨ b = Q.d₂ ∨ b = Q.d₃ := fun b h => Classical.byContradiction fun no =>
    h ⟨fun e => no (.inl e), fun e => no (.inr (.inl e)), fun e => no (.inr (.inr (.inl e))), fun e => no (.inr (.inr (.inr e)))⟩
  refine ⟨fun v => U v ∨ v = w ∨ Way G (fun v => Q.O v ∧ ¬ U v ∧ v ≠ w) v w ∧ Q.O v ∧ ¬ U v ∧ v ≠ w, ⟨?_, ?_⟩, fun v h => .inl h⟩
  · rintro v (h | h | h)
    · exact g.sub v h
    · exact h ▸ g.w'.1
    · exact h.2.1
  · intro a b ha ab
    by_cases ub : U b
    · exact .inl (.inl ub)
    by_cases bw : b = w
    · exact .inl (.inr (.inl bw))
    have step : U a ∨ Way G (fun v => Q.O v ∧ ¬ U v ∧ v ≠ w) b w := by
      rcases ha with h | h | h
      · exact .inl h
      · subst h; exact .inr (.edge ab)
      · exact .inr (h.1.snoc h.2 ab)
    rcases step with h | h
    · exact .inr (((g.ex a b h ab).resolve_left ub).resolve_left bw)
    · by_cases ob : Q.O b
      · exact .inl (.inr (.inr ⟨h, ob, ub, bw⟩))
      · rcases not b ob with e | e
        · subst e; exact absurd h l
        · exact .inr e

variable (Q)
theorem pack4 {A B C : V → Prop} {w : V} (oA : ∀ v, A v → Q.O v) (oB : ∀ v, B v → Q.O v) (oC : ∀ v, C v → Q.O v) (ow : Q.O w)
    (ab : ∀ v, A v → B v → False) (ac : ∀ v, A v → C v → False) (bc : ∀ v, B v → C v → False)
    (aw : ¬ A w) (bw : ¬ B w) (cw : ¬ C w) (v : V) : onSet A v + onSet B v + onSet C v + single w 1 v ≤ onSet Q.O v := by
  have h1 := oA v; have h2 := oB v; have h3 := oC v; have h4 := ab v; have h5 := ac v; have h6 := bc v
  simp only [onSet, single]
  by_cases e : v = w
  · subst e; simp [aw, bw, cw, ow]
  · by_cases a : A v <;> by_cases b : B v <;> by_cases c : C v <;> by_cases o : Q.O v <;> simp_all

theorem two_pockets {W W' : V → Prop} {w : V} (P : Q.Pocket W w) (P' : Q.swap.Pocket W' w) : Q.Gated (fun v => W v ∨ W' v) w :=
  ⟨fun v h => h.elim (P.sub v) fun h => Q.swap_O.1 (P'.sub v h), ⟨P.y'.1, fun h => h.elim P.y'.2 P'.y'.2⟩, fun a b h ab => by
    rcases h with h | h
    · rcases P.ex a b h ab with e | e
      · exact .inl (.inl e)
      · exact .inr e
    · rcases P'.ex a b h ab with e | e | e | e | e
      · exact .inl (.inr e)
      · exact .inr (.inl e)
      · exact .inr (.inr (.inr (.inl e)))
      · exact .inr (.inr (.inl e))
      · exact .inr (.inr (.inr (.inr e)))⟩

/-- **The gate is `h₁`.** -/
theorem gate_hub {W W' : V → Prop} (P : Q.Pocket W Q.h₁) (P' : Q.swap.Pocket W' Q.h₁) : Delivers G E r 2 ∨ Q.NoWay := by
  classical
  obtain ⟨U, hU⟩ : ∃ U : V → Prop, ∀ v, U v ↔ W v ∨ W' v := ⟨_, fun _ => Iff.rfl⟩
  have g : Q.Gated U Q.h₁ := by
    have := Q.two_pockets P P'
    exact ⟨fun v h => this.sub v ((hU v).1 h), ⟨this.w'.1, fun h => this.w'.2 ((hU _).1 h)⟩, fun a b h ab =>
      (this.ex a b ((hU a).1 h) ab).imp (hU b).2 id⟩
  have ua₁ : U Q.a₁ := (hU _).2 (.inr P'.a₂')
  have ub₁ : U Q.b₁ := (hU _).2 (.inr P'.b₂')
  have ua₂ : U Q.a₂ := (hU _).2 (.inl P.a₂')
  have ub₂ : U Q.b₂ := (hU _).2 (.inl P.b₂')
  have ue : U Q.e := (hU _).2 (.inl P.e')
  refine g.lane.symm.elim (fun ⟨K, S, sub⟩ => .inr ⟨K, S, sub _ ua₁, sub _ ub₁, sub _ ua₂, sub _ ub₂, sub _ ue⟩) fun lane => .inl ?_
  obtain ⟨T, hT⟩ : ∃ T : V → Prop, ∀ v, T v ↔ Q.O v ∧ ¬ U v ∧ v ≠ Q.h₁ := ⟨_, fun _ => Iff.rfl⟩
  replace lane : Way G T r Q.h₁ := lane.mono fun v h => (hT v).2 h
  -- `W'` is closed inside `U`
  have back : ∀ a b, W' a → G.adj a b → U b → W' b := fun a b h ab ub => by
    rcases P'.ex a b h ab with e | e | e | e | e
    · exact e
    · exact absurd (e ▸ ub) g.w'.2
    · exact absurd (.inr (.inl e)) (Q.notdoor (g.sub b ub))
    · exact absurd (.inl e) (Q.notdoor (g.sub b ub))
    · exact absurd (.inr (.inr e)) (Q.notdoor (g.sub b ub))
  have stay : ∀ {x v}, W' x → Join G U x v → W' v := fun {x v} h j => by
    induction j with
    | refl _ => exact h
    | tail _ ab hb ih => exact back _ _ ih ab hb
  have uh₂ : U Q.h₂ := ((g.ex _ _ ua₂ Q.a₂h₂).resolve_right fun h => h.elim (fun e => Q.h₁₂ e.symm) (Q.notdoor Q.Oh₂))
  have uh₃ : U Q.h₃ := ((g.ex _ _ ue Q.eh₃).resolve_right fun h => h.elim (fun e => Q.h₁₃ e.symm) (Q.notdoor Q.Oh₃))
  obtain ⟨C, hC⟩ : ∃ C : V → Prop, ∀ v, C v ↔ Join G U Q.a₂ v := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : V → Prop, ∀ v, D v ↔ Join G U Q.e v := ⟨_, fun _ => Iff.rfl⟩
  have Ce : (fun v => C v) = Join G U Q.a₂ := funext fun v => propext (hC v)
  have De : (fun v => D v) = Join G U Q.e := funext fun v => propext (hD v)
  have CW : ∀ v, C v → ¬ W' v := fun v h k => by
    have := stay k ((hC v).1 h).symm
    exact P'.h₁' (back _ _ this Q.a₂h₂ uh₂)
  have DW : ∀ v, D v → W' v := fun v h => stay P'.e' ((hD v).1 h)
  have CO : ∀ v, C v → Q.O v := fun v h => g.sub v ((hC v).1 h).last
  have DO : ∀ v, D v → Q.O v := fun v h => g.sub v ((hD v).1 h).last
  have TO : ∀ v, T v → Q.O v := fun v h => ((hT v).1 h).1
  have CD : ∀ v, C v → D v → False := fun v h k => CW v h (DW v k)
  have TC : ∀ v, T v → C v → False := fun v h k => ((hT v).1 h).2.1 ((hC v).1 k).last
  have TD : ∀ v, T v → D v → False := fun v h k => ((hT v).1 h).2.1 ((hD v).1 k).last
  have Tw : ¬ T Q.h₁ := fun h => ((hT _).1 h).2.2 rfl
  have Cw : ¬ C Q.h₁ := fun h => g.w'.2 ((hC _).1 h).last
  have Dw : ¬ D Q.h₁ := fun h => g.w'.2 ((hD _).1 h).last
  have Tr : ¬ T r := fun h => (TO _ h).1 rfl
  have ca₂ : C Q.a₂ := (hC _).2 (.refl ua₂)
  have cb₂ : C Q.b₂ := (hC _).2 (((Join.refl ua₂).tail Q.a₂h₂ uh₂).tail (G.symm Q.b₂h₂) ub₂)
  have de : D Q.e := (hD _).2 (.refl ue)
  -- group two and `e` reach the gate
  have toC : To G C Q.a₂ Q.h₁ ∨ Delivers G E r 2 := by
    rcases g.to_gate ua₂ with t | S
    · left; have := t; rw [← Ce] at this; exact this
    · right
      rw [← Ce] at S
      exact Q.split_win (K := C) (z := Q.a₁) (w := Q.b₁) CO (fun a b h ab ob => (S.ex a b h ab).resolve_right (Q.notdoor ob)) ca₂ cb₂
        ⟨Q.Oa₁, fun h => CW _ h P'.a₂'⟩ ⟨Q.Ob₁, fun h => CW _ h P'.b₂'⟩ fun v => by simp only [u, addBoard]; omega
  refine toC.symm.elim id fun toC => ?_
  have toD : To G D Q.e Q.h₁ ∨ Delivers G E r 2 := by
    rcases g.to_gate ue with t | S
    · left; have := t; rw [← De] at this; exact this
    · right
      rw [← De] at S
      have nh : ∀ x, G.adj x Q.h₁ → ¬ D x := fun x xh h => (S.ex _ _ h xh).elim Dw (Q.notdoor Q.Oh₁)
      exact Q.alone_wins ⟨D, S, de, nh _ Q.a₁h₁, nh _ Q.b₁h₁, CD _ ca₂, CD _ cb₂⟩
  refine toD.symm.elim id fun toD => ?_
  obtain ⟨te, je, teh⟩ := toD
  have sendE := join_send je teh Dw
  have goLane : Can G (onSet T ⊞ single Q.h₁ 2) (single r 1) := way_send lane Tr
  have laneA : Can G (onSet (fun v => T v ∨ v = Q.h₁) ⊞ single Q.a₁ 2) (single r 1) :=
    way_send (.step Q.a₁h₁ (.inr rfl) (lane.mono fun _ => .inl)) (by rintro (h | e); exact Tr h; exact Q.Oh₁.1 e.symm)
  have oneWin : ∀ {S' : V → Prop} {X : Board V}, Can G (onSet S' ⊞ X) (single r 1) → (∀ v, S' v → C v ∨ D v) →
      (∀ v, X v ≤ single Q.a₂ 2 v + single Q.b₂ 2 v + single Q.e 2 v) → Delivers G E r 2 := fun {S' X} c sub le => by
    refine Q.play laneA c ?_ (fun v h => (sub v h).elim (CO v) (DO v)) ?_ fun v => by have := le v; simp only [u, addBoard]; omega
    · exact fun v h => h.elim (TO v) fun e => e ▸ Q.Oh₁
    · rintro v (h | e) k
      · exact (sub v k).elim (TC v h) (TD v h)
      · subst e; exact (sub _ k).elim Cw Dw
  by_cases t₁ : To G C Q.a₂ Q.d₁
  · -- three arrivals at `h₁`: one takes the lane, one goes to `d₁`
    have c := (((Can.move (G := G) Q.a₁h₁).add (Can.move Q.b₁h₁)).add (sendE.add (Can.refl (single Q.h₁ 1)))).less (U := single Q.h₁ 2 ⊞ single Q.h₁ 2)
      fun v => by by_cases k : v = Q.h₁ <;> simp [addBoard, single, k]
    have c₂ := ((c.add (Q.to_door CO (.inl rfl) t₁)).add (Can.refl (onSet T))).trans
      ((((goLane.add (Can.move (G := G) Q.hd₁)).add (Can.refl (single Q.d₁ 1)))).more (B := (single Q.h₁ 2 ⊞ single Q.h₁ 2) ⊞ single Q.d₁ 1 ⊞ onSet T) fun v => by simp only [addBoard]; omega)
    have c₃ := (c₂.less (U := single r 1 ⊞ single Q.d₁ 2) fun v => by simp only [addBoard, single]; split <;> split <;> omega).trans
      ((Can.refl (single r 1)).add (Can.move Q.d₁r))
    refine Q.play_one (S := Q.O) (U := Q.u) ((c₃.more fun v => ?_).less fun v => ?_) (fun _ h => h) fun _ => Nat.le_refl _
    · have := Q.pack4 TO DO CO Q.Oh₁ TD TC (fun v h k => CD v k h) Tw Dw Cw v
      simp only [u, addBoard]; omega
    · simp only [addBoard, single]; split <;> omega
  have tE : To G D Q.e Q.d₃ := by
    have h₃D : D Q.h₃ := (hD _).2 ((Join.refl ue).tail Q.eh₃ uh₃)
    exact ⟨Q.h₃, (Join.refl de).tail Q.eh₃ h₃D, Q.hd₃⟩
  by_cases t₃ : To G C Q.a₂ Q.d₃
  · exact oneWin (door_two Q.d₃r (Q.to_door CO (.inr (.inr rfl)) t₃) (Q.to_door DO (.inr (.inr rfl)) tE) CD) (fun v h => h) fun v => by
      simp only [addBoard]; omega
  -- `C` has the exits `h₁` and `d₂`
  have inC : ∀ {v}, C v → Join G C Q.a₂ v := fun {v} h => (((hC v).1 h).in_comp (.refl ua₂)).mono fun v h => (hC v).2 h
  have exC : ∀ a b, C a → G.adj a b → C b ∨ b = Q.h₁ ∨ b = Q.d₂ := fun a b h ab => by
    rcases g.comp a b ((hC a).1 h) ab with e | e | e | e | e
    · exact .inl ((hC b).2 e)
    · exact .inr (.inl e)
    · exact absurd ⟨a, inC h, e ▸ ab⟩ t₁
    · exact .inr (.inr e)
    · exact absurd ⟨a, inC h, e ▸ ab⟩ t₃
  have d₂r' : Q.d₂ ≠ r := fun e => by have q := Q.d₂r; rw [e] at q; exact G.irrefl _ q
  rcases gate_or_door Q.up Q.conn ca₂ cb₂ (fun h => (CO _ h).1 rfl) Cw (fun h => (CO _ h).2.2.1 rfl) Q.Oh₁.1 d₂r' Q.Oh₁.2.2.1 exC with c | c
  · -- five arrivals at `h₁`
    have four : Can G (single Q.h₁ 4) (single r 1) := Can.deliver.2 (hub_four_delivers Q.hd₁ Q.d₁r)
    have s := (((Can.move (G := G) Q.a₁h₁).add (Can.move Q.b₁h₁)).add (sendE.add (Can.refl (single Q.h₁ 1)))).add c
    have s' := ((s.add (Can.refl (onSet T))).less (U := (onSet T ⊞ single Q.h₁ 2) ⊞ single Q.h₁ 4) fun v => by
      by_cases k : v = Q.h₁ <;> simp [addBoard, single, k] <;> omega).trans (goLane.add four)
    refine Q.play_one (S := Q.O) (U := Q.u) ((s'.more fun v => ?_).less fun v => ?_) (fun _ h => h) fun _ => Nat.le_refl _
    · have := Q.pack4 TO DO CO Q.Oh₁ TD TC (fun v h k => CD v k h) Tw Dw Cw v
      simp only [u, addBoard]; omega
    · simp only [addBoard, single]; split <;> omega
  · refine oneWin (S' := C) (X := single Q.a₂ 2 ⊞ single Q.b₂ 2) ((c.trans (Can.move Q.d₂r)).more fun v => by simp only [addBoard]; omega) (fun v h => .inl h) fun v => by
      simp only [addBoard]; omega

end Quint
end Seven
#print axioms Seven.gate_or_door
#print axioms Seven.Quint.gate_hub
