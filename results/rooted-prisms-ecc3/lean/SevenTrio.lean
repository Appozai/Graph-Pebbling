import SevenTrioPlay
import SevenGuard

/-! # Three full groups win twice (surplus one)
    `trio_win`: a graph without cut site, three full groups, every other site odd, and the price "three pairs on one site win
    against any four even sites besides the root". Then the six pairs win twice. No distance or cost hypothesis. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven.Tri
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {S : V → Prop}
open Ports
variable {g g₁ g₂ g₃ : Grp V} {U U₁ U₂ U₃ : V → Prop} {q q₁ q₂ q₃ : V}

open Classical in
/-- **Each lobe is strong or sends both pairs to its `q`.** -/
theorem Lobe.strong_or (l : Lobe G r S U q g) (o : g.Ok G r S) (two : Cutless G r S) (sr : ¬ S r) (S0 : ∀ v, ¬ S v) (pay : Pay G r) :
    Can G (onSet U ⊞ pr g) (single g.d 2) ∨ Can G (onSet U ⊞ pr g) (single q 2) := by
  rcases two_or_cut two l.ex o.door l.nr l.nS l.uq l.ha l.hb with h | ⟨R,y,Ru,Ra,Rb,Uy,Ry,far,ex⟩
  · exact .inr h
  rcases two_or_cut two l.ex.swap l.qr l.nr l.nS l.ud l.ha l.hb with h | ⟨R',y',Ru',Ra',Rb',Uy',Ry',far',ex'⟩
  · exact .inl h
  exfalso
  let X : V → Prop := fun v => R v ∧ R' v
  let k : V → Nat := fun v => if X v then 1 else if v = y ∨ v = y' then 2 else if U v then 3 else if v = q ∨ v = g.d then 4 else 0
  have kX : ∀ {v}, X v → k v = 1 := fun h => by simp only [k,if_pos h]
  have gn : ∀ v, gain (k v) ≤ 2 := fun v => by
    simp only [k]; split
    · decide
    · split
      · decide
      · split
        · decide
        · split <;> decide
  have dn : ¬ U g.d := l.ud
  have ry : r ≠ y := fun e => l.nr (e ▸ Uy)
  have ry' : r ≠ y' := fun e => l.nr (e ▸ Uy')
  refine guard (ι := Unit) (W := U) (k := fun _ => k) (N := fun _ => 3) ?_ ?_ ?_ ?_ l.nr ?_ (pay g.a y y' q g.d)
  · intro _ u v hu uv
    by_cases h : X u
    · rw [kX h]
      by_cases hv : X v
      · rw [kX hv]; decide
      · have : v = y ∨ v = y' := by
          by_cases a : R v
          · have b : ¬ R' v := fun b => hv ⟨a,b⟩
            rcases ex' u v h.2 uv b (S0 v) with e | e
            · exact .inr e
            · exact absurd (e ▸ uv) (far u h.1)
          · rcases ex u v h.1 uv a (S0 v) with e | e
            · exact .inl e
            · exact absurd (e ▸ uv) (far' u h.2)
        simp only [k,if_neg hv,if_pos this]; decide
    · have : 2 ≤ loss (k u) := by
        show 2 ≤ loss (if X u then 1 else if u = y ∨ u = y' then 2 else if U u then 3 else if u = q ∨ u = g.d then 4 else 0)
        rw [if_neg h]; split
        · decide
        · first | decide | (split <;> first | decide | (rename_i n; exact absurd hu n))
      exact Nat.le_trans (gn v) this
  · intro u v hu uv hv
    have e := l.ex u v hu uv hv (S0 v)
    refine ⟨fun e' => ?_,(),?_⟩
    · subst e'; rcases e with e | e
      · exact l.qr e.symm
      · exact o.door e.symm
    · have a : ¬ X v := fun h => hv (Ru v h.1)
      have b : ¬ (v = y ∨ v = y') := fun h => by rcases h with h | h; exact hv (h ▸ Uy); exact hv (h ▸ Uy')
      simp only [k,if_neg a,if_neg b,if_neg hv,if_pos e]; decide
  · intro _
    refine start_le (a := g.a) (b := g.a) (c := g.a) (n := 3) (m := 0) (l := 0) (fun v => ?_) (by omega)
    by_cases va : v = g.a
    · subst va
      have : X g.a := ⟨Ra,Ra'⟩
      simp only [kX this,if_true]; simp only [wo]; split <;> omega
    · simp only [if_neg va]
      simp only [k]
      by_cases a : X v
      · simp only [if_pos a,wo]; split <;> omega
      · by_cases b : v = y ∨ v = y'
        · have : v = r ∨ v = y ∨ v = y' ∨ v = q ∨ v = g.d := by rcases b with b | b <;> simp [b]
          simp only [if_neg a,if_pos b,if_pos this,wo]; omega
        · by_cases c : U v
          · simp only [if_neg a,if_neg b,if_pos c,wo]; split <;> omega
          · by_cases d : v = q ∨ v = g.d
            · have : v = r ∨ v = y ∨ v = y' ∨ v = q ∨ v = g.d := by rcases d with d | d <;> simp [d]
              simp only [if_neg a,if_neg b,if_neg c,if_pos d,if_pos this,wo]; omega
            · simp only [if_neg a,if_neg b,if_neg c,if_neg d,wo]; omega
  · intro v hv
    have : v ≠ g.a := fun e => hv (e ▸ l.ha)
    simp only [if_neg this]; split <;> omega
  · have : r ≠ g.a := fun e => l.nr (e ▸ l.ha)
    simp [this]

/-- The set that keeps both pairs of a group from its door: `q` is in it and the hub is its only way out in the lobe. -/
structure Weak (G : Graph V) (U : V → Prop) (q : V) (g : Grp V) (R : V → Prop) : Prop where
  sub : ∀ v, R v → U v ∨ v = q
  ha : R g.a
  hq : R q
  hu : U g.h
  nh : ¬ R g.h
  far : ∀ u, R u → ¬ G.adj u g.d
  ex : ∀ u v, R u → G.adj u v → (U v ∨ v = q) → R v ∨ v = g.h

open Classical in
/-- **Prime or weak.** -/
theorem Lobe.prime_or (l : Lobe G r S U q g) (o : g.Ok G r S) (two : Cutless G r S) :
    Can G (onSet U ⊞ single q 1 ⊞ pr g) (single g.d 2) ∨ ∃ R, Weak G U q g R := by
  let P : V → Prop := fun v => U v ∨ v = q
  have Pa : P g.a := .inl l.ha
  have Pb : P g.b := .inl l.hb
  have nd : ¬ P g.d := fun h => h.elim l.ud fun e => l.qd e.symm
  have off : held P g.a g.b g.d = 0 := by
    simp [held,addBoard,onSet,single,nd,Ne.symm o.ad,Ne.symm o.bd]
  rcases send_or_cut (G := G) (held P g.a g.b) g.d 2 off with h | ⟨R,_,far,few⟩
  · refine .inl ((Can.deliver.2 h).more fun v => ?_)
    simp only [held_pr,addBoard]
    have : onSet P v ≤ onSet U v + single q 1 v := by
      by_cases a : U v
      · simp [onSet,P,a]
      · by_cases e : v = q
        · simp [onSet,P,single,e]
        · simp [onSet,P,a,e]
    omega
  · right
    have in1 := (held_units (G := G) (U := P) (a := g.a) (b := g.b) (R := R) (n := 0) (by omega)).1
    have Ph : P g.h := Classical.byContradiction fun n => by
      rcases l.ex _ _ l.ha o.ah (fun k => n (.inl k)) o.hS with e | e
      · exact n (.inr e)
      · exact G.irrefl _ (e ▸ o.hd)
    have nh : ¬ R g.h := fun h => far _ h o.hd
    have oh : OddExit G (held P g.a g.b) R g.h := by
      rcases in1 with h | h
      · exact ⟨nh,held_odd.2 Ph,_,h,o.ah⟩
      · exact ⟨nh,held_odd.2 Ph,_,h,o.bh⟩
    have c1 := card_one (G := G) oh
    have both := (held_units (G := G) (U := P) (a := g.a) (b := g.b) (R := R)
      (n := card G (OddExit G (held P g.a g.b) R)) (by omega)).2 c1
    have ex : ∀ u v, R u → G.adj u v → P v → R v ∨ v = g.h := fun u v hu uv Pv => Classical.byContradiction fun n => by
      obtain ⟨n₁,n₂⟩ := not_or.1 n
      have := card_two (G := G) (A := OddExit G (held P g.a g.b) R) n₂ ⟨n₁,held_odd.2 Pv,u,hu,uv⟩ oh
      omega
    have hq : R q := Classical.byContradiction fun nq => by
      obtain ⟨u,v,hu,hv,uv,vh,vS⟩ := two (fun v => R v ∧ U v) g.h o.hr ⟨_,both.1,l.ha⟩ (fun h => l.nr h.2) (fun v h => l.nS v h.2)
      have Pv : P v := Classical.byContradiction fun n => by
        rcases l.ex u v hu.2 uv (fun k => n (.inl k)) vS with e | e
        · exact n (.inr e)
        · exact far u hu.1 (e ▸ uv)
      have Rv := (ex u v hu.1 uv Pv).resolve_right vh
      rcases Pv with k | k
      · exact hv ⟨Rv,k⟩
      · exact nq (k ▸ Rv)
    have hu : U g.h := Ph.resolve_right fun e => nh (e ▸ hq)
    exact ⟨fun v => R v ∧ P v,fun v h => h.2,⟨both.1,Pa⟩,⟨hq,.inr rfl⟩,hu,fun h => nh h.1,fun u h => far u h.1,
      fun u v h uv Pv => (ex u v h.1 uv Pv).imp (fun k => ⟨k,Pv⟩) id⟩

namespace Lobes

/-- Codes that bar the door of the first group. -/
noncomputable def codeA (U R : V → Prop) (h d : V) (K : V → Prop) (v : V) : Nat := by
  classical exact if v = d then 4 else if v = h then 2 else if U v ∧ ¬ R v then 3 else if K v then 1 else 0

/-- Codes that bar the door of another group. -/
noncomputable def codeB (U₁ U R : V → Prop) (q₁ h d : V) (K : V → Prop) (v : V) : Nat := by
  classical exact if v = d then 6 else if v = h then 4 else if U v ∧ ¬ R v then 5 else if v = q₁ then 2 else if U₁ v then 1
    else if K v then 3 else 0

/-- Edges and start for the coding of another group. -/
theorem codeB_ok (L : Lobes G r S g₁ g₂ g₃ U₁ U₂ U₃ q₁ q₂ q₃) (S0 : ∀ v, ¬ S v) {R₂ : V → Prop} (w : Weak G U₂ q₂ g₂ R₂)
    {K : V → Prop} (K0 : ∀ v, K v → ¬ U₁ v ∧ ¬ U₂ v ∧ ¬ U₃ v ∧ v ≠ r ∧ ¬ G.adj v r) (Kc : ∀ x y, K x → G.adj x y → L.Rest y → K y)
    (Kq₁ : K q₁) (Kq₂ : K q₂) (Kq₃ : K q₃) :
    (∀ x y, (U₁ x ∨ U₂ x ∨ U₃ x ∨ K x) → G.adj x y →
      gain (codeB U₁ U₂ R₂ q₁ g₂.h g₂.d (fun v => U₂ v ∨ U₃ v ∨ K v) y) ≤ loss (codeB U₁ U₂ R₂ q₁ g₂.h g₂.d (fun v => U₂ v ∨ U₃ v ∨ K v) x)) ∧
    codeB U₁ U₂ R₂ q₁ g₂.h g₂.d (fun v => U₂ v ∨ U₃ v ∨ K v) g₂.d = 6 := by
  classical
  let C := codeB U₁ U₂ R₂ q₁ g₂.h g₂.d (fun v => U₂ v ∨ U₃ v ∨ K v)
  have nd : ∀ v, (U₁ v ∨ U₂ v ∨ U₃ v ∨ K v) → v ≠ g₂.d := by
    rintro v h e
    have a : G.adj v r := e ▸ L.t.o₂.dr
    rcases h with h | h | h | h
    · exact L.out₁ a h
    · exact L.out₂ a h
    · exact L.out₃ a h
    · exact (K0 v h).2.2.2.2 a
  have cd : C g₂.d = 6 := by simp only [C,codeB,if_true]
  have le4 : ∀ v, gain (C v) ≤ 4 := fun v => by
    simp only [C,codeB]; repeat' split
    all_goals decide
  have ch : C g₂.h = 4 := by simp only [C,codeB,if_neg (nd _ (.inr (.inl w.hu))),if_true]
  have cB : ∀ v, U₂ v → ¬ R₂ v → 4 ≤ loss (C v) := fun v h n => by
    by_cases e : v = g₂.h
    · rw [e,ch]; decide
    · simp only [C,codeB,if_neg (nd _ (.inr (.inl h))),if_neg e,if_pos (And.intro h n)]; decide
  -- away from the far side of the second lobe every arrival is worth at most 2
  have low : ∀ v, v ≠ g₂.d → (U₂ v → R₂ v ∨ v = g₂.h) → gain (C v) ≤ 2 := fun v h k => by
    by_cases e : v = g₂.h
    · rw [e,ch]; decide
    · have : ¬ (U₂ v ∧ ¬ R₂ v) := fun z => z.2 ((k z.1).resolve_right e)
      simp only [C,codeB,if_neg h,if_neg e,if_neg this]; repeat' split
      all_goals decide
  have q₂d := nd q₂ (.inr (.inr (.inr Kq₂)))
  refine ⟨fun x y hx xy => ?_,cd⟩
  show gain (C y) ≤ loss (C x)
  have xd := nd x hx
  by_cases x₂ : U₂ x
  · by_cases xR : R₂ x
    · -- the near side of the second lobe
      have yd : y ≠ g₂.d := fun e => w.far x xR (e ▸ xy)
      have xh : x ≠ g₂.h := fun e => w.nh (e ▸ xR)
      have xq : x ≠ q₁ := fun e => L.n₂₁ (e ▸ x₂)
      have x₁ : ¬ U₁ x := fun h => L.d₁₂ x h x₂
      have cx : C x = 3 := by
        simp only [C,codeB,if_neg xd,if_neg xh,if_neg (fun z : U₂ x ∧ ¬ R₂ x => z.2 xR),if_neg xq,if_neg x₁,if_pos (Or.inl x₂ : U₂ x ∨ U₃ x ∨ K x)]
      rw [cx]
      exact low y yd fun h => w.ex x y xR xy (.inl h)
    · exact Nat.le_trans (le4 y) (cB x x₂ xR)
  · have xh : x ≠ g₂.h := fun e => x₂ (e ▸ w.hu)
    by_cases x₁ : U₁ x
    · -- inside the first lobe
      have xq : x ≠ q₁ := fun e => L.l₁.uq (e ▸ x₁)
      have cx : C x = 1 := by
        simp only [C,codeB,if_neg xd,if_neg xh,if_neg (fun z : U₂ x ∧ ¬ R₂ x => x₂ z.1),if_neg xq,if_pos x₁]
      rw [cx]
      have y₂ : ¬ U₂ y := fun h => by
        rcases L.l₂.ex y x h (G.symm xy) x₂ (S0 x) with e | e
        · exact L.n₁₂ (e ▸ x₁)
        · exact xd e
      have yh : y ≠ g₂.h := fun e => y₂ (e ▸ w.hu)
      by_cases y₁ : U₁ y
      · have yd := nd y (.inl y₁)
        have yq : y ≠ q₁ := fun e => L.l₁.uq (e ▸ y₁)
        have : C y = 1 := by
          simp only [C,codeB,if_neg yd,if_neg yh,if_neg (fun z : U₂ y ∧ ¬ R₂ y => y₂ z.1),if_neg yq,if_pos y₁]
        rw [this]; decide
      · rcases L.l₁.ex x y x₁ xy y₁ (S0 y) with e | e
        · have yd := nd y (.inr (.inr (.inr (e ▸ Kq₁))))
          have : C y = 2 := by
            simp only [C,codeB,if_neg yd,if_neg yh,if_neg (fun z : U₂ y ∧ ¬ R₂ y => y₂ z.1),if_pos e]
          rw [this]; decide
        · have yd : y ≠ g₂.d := fun k => L.t.p₁₂.dd (e.symm.trans k)
          have yq : y ≠ q₁ := fun k => L.l₁.qd (k.symm.trans e)
          have a : G.adj y r := e ▸ L.t.o₁.dr
          have : ¬ (U₂ y ∨ U₃ y ∨ K y) := fun h => by
            rcases h with h | h | h
            · exact y₂ h
            · exact L.out₃ a h
            · exact (K0 y h).2.2.2.2 a
          have : C y = 0 := by
            simp only [C,codeB,if_neg yd,if_neg yh,if_neg (fun z : U₂ y ∧ ¬ R₂ y => y₂ z.1),if_neg yq,if_neg y₁,if_neg this]
          rw [this]; decide
    · -- the third lobe or a site outside the lobes
      have x' : U₃ x ∨ K x := by rcases hx with h | h | h | h; exact absurd h x₁; exact absurd h x₂; exact .inl h; exact .inr h
      have cx : 2 ≤ loss (C x) := by
        simp only [C,codeB,if_neg xd,if_neg xh,if_neg (fun z : U₂ x ∧ ¬ R₂ x => x₂ z.1),if_neg x₁]
        split
        · decide
        · rw [if_pos (.inr x' : U₂ x ∨ U₃ x ∨ K x)]; decide
      refine Nat.le_trans (low y ?_ fun h => ?_) cx
      · intro e
        rcases x' with h | h
        · rcases L.l₃.ex x y h xy (e ▸ L.out₃ L.t.o₂.dr) (S0 y) with k | k
          · exact nd q₃ (.inr (.inr (.inr Kq₃))) (k.symm.trans e)
          · exact L.t.p₂₃.dd (e.symm.trans k)
        · -- the door would be joined to a `q`
          have a : G.adj y r := e ▸ L.t.o₂.dr
          exact (K0 y (Kc x y h xy ⟨S0 y,L.out₁ a,L.out₂ a,L.out₃ a⟩)).2.2.2.2 a
      · rcases L.l₂.ex y x h (G.symm xy) x₂ (S0 x) with e | e
        · exact w.ex q₂ y w.hq (e ▸ xy) (.inl h)
        · exact absurd e xd

/-- Edges for the coding of the first group. -/
theorem codeA_ok (L : Lobes G r S g₁ g₂ g₃ U₁ U₂ U₃ q₁ q₂ q₃) (S0 : ∀ v, ¬ S v) {R₁ : V → Prop} (w : Weak G U₁ q₁ g₁ R₁)
    {K : V → Prop} (K0 : ∀ v, K v → ¬ U₁ v ∧ ¬ U₂ v ∧ ¬ U₃ v ∧ v ≠ r ∧ ¬ G.adj v r) (Kc : ∀ x y, K x → G.adj x y → L.Rest y → K y)
    (Kq₁ : K q₁) (Kq₂ : K q₂) (Kq₃ : K q₃) :
    (∀ x y, (U₁ x ∨ U₂ x ∨ U₃ x ∨ K x) → G.adj x y →
      gain (codeA U₁ R₁ g₁.h g₁.d (fun v => U₁ v ∨ U₂ v ∨ U₃ v ∨ K v) y) ≤ loss (codeA U₁ R₁ g₁.h g₁.d (fun v => U₁ v ∨ U₂ v ∨ U₃ v ∨ K v) x)) ∧
    codeA U₁ R₁ g₁.h g₁.d (fun v => U₁ v ∨ U₂ v ∨ U₃ v ∨ K v) g₁.d = 4 := by
  classical
  let C := codeA U₁ R₁ g₁.h g₁.d (fun v => U₁ v ∨ U₂ v ∨ U₃ v ∨ K v)
  have nd : ∀ v, (U₁ v ∨ U₂ v ∨ U₃ v ∨ K v) → v ≠ g₁.d := by
    rintro v h e
    have a : G.adj v r := e ▸ L.t.o₁.dr
    rcases h with h | h | h | h
    · exact L.out₁ a h
    · exact L.out₂ a h
    · exact L.out₃ a h
    · exact (K0 v h).2.2.2.2 a
  have cd : C g₁.d = 4 := by simp only [C,codeA,if_true]
  have le2 : ∀ v, gain (C v) ≤ 2 := fun v => by
    simp only [C,codeA]; repeat' split
    all_goals decide
  have ch : C g₁.h = 2 := by simp only [C,codeA,if_neg (nd _ (.inl w.hu)),if_true]
  have cB : ∀ v, U₁ v → ¬ R₁ v → 2 ≤ loss (C v) := fun v h n => by
    by_cases e : v = g₁.h
    · rw [e,ch]; decide
    · simp only [C,codeA,if_neg (nd _ (.inl h)),if_neg e,if_pos (And.intro h n)]; decide
  have low : ∀ v, v ≠ g₁.d → (U₁ v → R₁ v ∨ v = g₁.h) → gain (C v) ≤ 1 := fun v h k => by
    by_cases e : v = g₁.h
    · rw [e,ch]; decide
    · have : ¬ (U₁ v ∧ ¬ R₁ v) := fun z => z.2 ((k z.1).resolve_right e)
      simp only [C,codeA,if_neg h,if_neg e,if_neg this]; repeat' split
      all_goals decide
  refine ⟨fun x y hx xy => ?_,cd⟩
  show gain (C y) ≤ loss (C x)
  have xd := nd x hx
  by_cases far : U₁ x ∧ ¬ R₁ x
  · exact Nat.le_trans (le2 y) (cB x far.1 far.2)
  · have xh : x ≠ g₁.h := fun e => far ⟨e ▸ w.hu,e ▸ w.nh⟩
    have cx : C x = 1 := by simp only [C,codeA,if_neg xd,if_neg xh,if_neg far,if_pos hx]
    rw [cx]
    by_cases x₁ : U₁ x
    · have xR : R₁ x := Classical.byContradiction fun n => far ⟨x₁,n⟩
      exact low y (fun e => w.far x xR (e ▸ xy)) fun h => w.ex x y xR xy (.inl h)
    · refine low y ?_ fun h => ?_
      · intro e
        have a : G.adj y r := e ▸ L.t.o₁.dr
        rcases hx with h | h | h | h
        · exact x₁ h
        · rcases L.l₂.ex x y h xy (L.out₂ a) (S0 y) with k | k
          · exact nd q₂ (.inr (.inr (.inr Kq₂))) (k.symm.trans e)
          · exact L.t.p₁₂.dd (e.symm.trans k)
        · rcases L.l₃.ex x y h xy (L.out₃ a) (S0 y) with k | k
          · exact nd q₃ (.inr (.inr (.inr Kq₃))) (k.symm.trans e)
          · exact L.t.p₁₃.dd (e.symm.trans k)
        · exact (K0 y (Kc x y h xy ⟨S0 y,L.out₁ a,L.out₂ a,L.out₃ a⟩)).2.2.2.2 a
      · rcases L.l₁.ex y x h (G.symm xy) x₁ (S0 x) with e | e
        · exact w.ex q₁ y w.hq (e ▸ xy) (.inl h)
        · exact absurd e xd

theorem codeB_start (L : Lobes G r S g₁ g₂ g₃ U₁ U₂ U₃ q₁ q₂ q₃) {R₂ K : V → Prop} (h₂ : U₂ g₂.h) {B : Board V}
    (Ba : B g₁.a ≤ 7) (Bd : B g₂.d = 0) (low : ∀ v, v ≠ g₁.a → B v ≤ 1) :
    total G.verts (fun v => wo (codeB U₁ U₂ R₂ q₁ g₂.h g₂.d K v) (B v)) ≤ 6 := by
  classical
  have ha := L.l₁.ha
  refine start_le (a := g₁.a) (b := q₁) (c := g₂.h) (n := 3) (m := 1) (l := 2) (fun v => ?_) (by omega)
  by_cases va : v = g₁.a
  · subst va
    have e₁ : g₁.a ≠ g₂.d := L.t.p₁₂.ad
    have e₂ : g₁.a ≠ g₂.h := fun e => L.d₁₂ _ ha (e ▸ h₂)
    have e₃ : g₁.a ≠ q₁ := fun e => L.l₁.uq (e ▸ ha)
    have e₄ : ¬ (U₂ g₁.a ∧ ¬ R₂ g₁.a) := fun z => L.d₁₂ _ ha z.1
    simp only [codeB,if_neg e₁,if_neg e₂,if_neg e₃,if_neg e₄,if_pos ha,if_true,wo]; omega
  · have l := low v va
    simp only [codeB]
    by_cases e₁ : v = g₂.d
    · subst e₁; simp only [if_true,wo,Bd]; omega
    · by_cases e₂ : v = g₂.h
      · simp only [if_neg e₁,if_pos e₂,wo]; omega
      · by_cases e₃ : U₂ v ∧ ¬ R₂ v
        · simp only [if_neg e₁,if_neg e₂,if_pos e₃,wo]; omega
        · by_cases e₄ : v = q₁
          · simp only [if_neg e₁,if_neg e₂,if_neg e₃,if_pos e₄,wo]; omega
          · simp only [if_neg e₁,if_neg e₂,if_neg e₃,if_neg e₄]
            repeat' split
            all_goals (simp only [wo]; omega)

/-- **All three lobes weak and the root not reached outside them**: against the price. -/
theorem weak_none (L : Lobes G r S g₁ g₂ g₃ U₁ U₂ U₃ q₁ q₂ q₃) (S0 : ∀ v, ¬ S v) (pay : Pay G r) {R₁ R₂ R₃ : V → Prop}
    (w₁ : Weak G U₁ q₁ g₁ R₁) (w₂ : Weak G U₂ q₂ g₂ R₂) (w₃ : Weak G U₃ q₃ g₃ R₃)
    (f₁ : ∀ v, Join G L.Rest q₁ v → ¬ G.adj v r) (f₂ : ∀ v, Join G L.Rest q₂ v → ¬ G.adj v r)
    (f₃ : ∀ v, Join G L.Rest q₃ v → ¬ G.adj v r) : False := by
  classical
  let K : V → Prop := fun v => Join G L.Rest q₁ v ∨ Join G L.Rest q₂ v ∨ Join G L.Rest q₃ v
  have Kc : ∀ x y, K x → G.adj x y → L.Rest y → K y := by
    rintro x y (h | h | h) xy Ry
    · exact .inl (h.tail xy Ry)
    · exact .inr (.inl (h.tail xy Ry))
    · exact .inr (.inr (h.tail xy Ry))
  have K1 : ∀ v, K v → L.Rest v ∧ ¬ G.adj v r := by
    rintro v (h | h | h)
    · exact ⟨h.last,f₁ v h⟩
    · exact ⟨h.last,f₂ v h⟩
    · exact ⟨h.last,f₃ v h⟩
  have Kr : ¬ K r := by
    have : ∀ q, q ≠ r → (∀ v, Join G L.Rest q v → ¬ G.adj v r) → ¬ Join G L.Rest q r := by
      intro q qr f j
      cases j with
      | refl _ => exact qr rfl
      | tail j a _ => exact f _ j a
    rintro (h | h | h)
    · exact this _ L.l₁.qr f₁ h
    · exact this _ L.l₂.qr f₂ h
    · exact this _ L.l₃.qr f₃ h
  have K0 : ∀ v, K v → ¬ U₁ v ∧ ¬ U₂ v ∧ ¬ U₃ v ∧ v ≠ r ∧ ¬ G.adj v r := fun v h =>
    ⟨(K1 v h).1.2.1,(K1 v h).1.2.2.1,(K1 v h).1.2.2.2,fun e => Kr (e ▸ h),(K1 v h).2⟩
  have Kq₁ : K q₁ := .inl (.refl L.q_rest)
  have Kq₂ : K q₂ := .inr (.inl (.refl (L.rest_flip ▸ L.flip.q_rest)))
  have Kq₃ : K q₃ := .inr (.inr (.refl (by have := L.rot.rot.q_rest; rwa [L.rot.rest_rot,L.rest_rot] at this)))
  let W : V → Prop := fun v => U₁ v ∨ U₂ v ∨ U₃ v ∨ K v
  obtain ⟨eA,dA⟩ := L.codeA_ok S0 w₁ K0 Kc Kq₁ Kq₂ Kq₃
  obtain ⟨eB,dB⟩ := L.codeB_ok S0 w₂ K0 Kc Kq₁ Kq₂ Kq₃
  -- the third group: exchange the second and the third
  have L' : Lobes G r S g₁ g₃ g₂ U₁ U₃ U₂ q₁ q₃ q₂ := L.flip.rot
  have rest' : L'.Rest = L.Rest := by have a := L.flip.rest_rot; have b := L.rest_flip; exact a.trans b
  obtain ⟨eC,dC⟩ := L'.codeB_ok S0 w₃ (K := K) (fun v h => ⟨(K0 v h).1,(K0 v h).2.2.1,(K0 v h).2.1,(K0 v h).2.2.2⟩)
    (fun x y h xy Ry => Kc x y h xy (rest' ▸ Ry)) Kq₁ Kq₃ Kq₂
  let k : Fin 3 → V → Nat := fun i => if i = 0 then codeA U₁ R₁ g₁.h g₁.d W else
    if i = 1 then codeB U₁ U₂ R₂ q₁ g₂.h g₂.d (fun v => U₂ v ∨ U₃ v ∨ K v) else codeB U₁ U₃ R₃ q₁ g₃.h g₃.d (fun v => U₃ v ∨ U₂ v ∨ K v)
  let B : Board V := fun v => (if v = r ∨ v = g₁.d ∨ v = g₂.d ∨ v = g₃.d ∨ v = g₁.h then 0 else 1) + if v = g₁.a then 6 else 0
  have wa : W g₁.a := .inl L.l₁.ha
  have low : ∀ v, v ≠ g₁.a → B v ≤ 1 := fun v h => by simp only [B,if_neg h]; split <;> omega
  have Ba : B g₁.a ≤ 7 := by simp only [B,if_true]; split <;> omega
  have B0 : ∀ v, (v = r ∨ v = g₁.d ∨ v = g₂.d ∨ v = g₃.d ∨ v = g₁.h) → v ≠ g₁.a → B v = 0 := fun v h n => by
    simp only [B,if_pos h,if_neg n]
  refine guard (ι := Fin 3) (W := W) (k := k) (N := fun i => if i = 0 then 3 else 6) ?_ ?_ ?_
    (fun v h => low v fun e => h (e ▸ wa)) ?_ (B0 r (.inl rfl) (Ne.symm L.t.o₁.ar)) (pay g₁.a g₁.d g₂.d g₃.d g₁.h)
  · intro i x y hx xy
    by_cases i0 : i = 0
    · subst i0; exact eA x y hx xy
    · by_cases i1 : i = 1
      · subst i1; exact eB x y hx xy
      · simp only [k,if_neg i0,if_neg i1]
        exact eC x y (by rcases hx with h | h | h | h <;> simp [h]) xy
  · intro x y hx xy hy
    have : y = g₁.d ∨ y = g₂.d ∨ y = g₃.d := by
      have y₁ : ¬ U₁ y := fun h => hy (.inl h)
      have y₂ : ¬ U₂ y := fun h => hy (.inr (.inl h))
      have y₃ : ¬ U₃ y := fun h => hy (.inr (.inr (.inl h)))
      have yK : ¬ K y := fun h => hy (.inr (.inr (.inr h)))
      rcases hx with h | h | h | h
      · rcases L.l₁.ex x y h xy y₁ (S0 y) with e | e
        · exact absurd (e ▸ Kq₁) yK
        · exact .inl e
      · rcases L.l₂.ex x y h xy y₂ (S0 y) with e | e
        · exact absurd (e ▸ Kq₂) yK
        · exact .inr (.inl e)
      · rcases L.l₃.ex x y h xy y₃ (S0 y) with e | e
        · exact absurd (e ▸ Kq₃) yK
        · exact .inr (.inr e)
      · exact absurd (Kc x y h xy ⟨S0 y,y₁,y₂,y₃⟩) yK
    rcases this with e | e | e
    · subst e; exact ⟨L.t.o₁.door,0,by show 3 < wo (codeA U₁ R₁ g₁.h g₁.d W g₁.d) 2; rw [dA]; decide⟩
    · subst e; exact ⟨L.t.o₂.door,1,by
        show 6 < wo (codeB U₁ U₂ R₂ q₁ g₂.h g₂.d (fun v => U₂ v ∨ U₃ v ∨ K v) g₂.d) 2; rw [dB]; decide⟩
    · subst e; exact ⟨L.t.o₃.door,2,by
        show 6 < wo (codeB U₁ U₃ R₃ q₁ g₃.h g₃.d (fun v => U₃ v ∨ U₂ v ∨ K v) g₃.d) 2; rw [dC]; decide⟩
  · intro i
    by_cases i0 : i = 0
    · subst i0
      show total G.verts (fun v => wo (codeA U₁ R₁ g₁.h g₁.d W v) (B v)) ≤ 3
      refine start_le (a := g₁.a) (b := g₁.a) (c := g₁.a) (n := 3) (m := 0) (l := 0) (fun v => ?_) (by omega)
      have ah : g₁.a ≠ g₁.h := fun e => G.irrefl _ (e ▸ L.t.o₁.ah)
      by_cases va : v = g₁.a
      · subst va
        have e₃ : ¬ (U₁ g₁.a ∧ ¬ R₁ g₁.a) := fun z => z.2 w₁.ha
        simp only [codeA,if_neg L.t.o₁.ad,if_neg ah,if_neg e₃,if_pos wa,if_true,wo]; omega
      · have l := low v va
        simp only [codeA]
        by_cases e₁ : v = g₁.d
        · have := B0 v (.inr (.inl e₁)) va
          simp only [if_pos e₁,wo]; omega
        · by_cases e₂ : v = g₁.h
          · have := B0 v (.inr (.inr (.inr (.inr e₂)))) va
            simp only [if_neg e₁,if_pos e₂,wo]; omega
          · simp only [if_neg e₁,if_neg e₂]
            repeat' split
            all_goals (simp only [wo]; omega)
    · by_cases i1 : i = 1
      · subst i1
        exact L.codeB_start w₂.hu Ba (B0 _ (.inr (.inr (.inl rfl))) (Ne.symm L.t.p₁₂.ad)) low
      · simp only [k,if_neg i0,if_neg i1]
        exact L'.codeB_start w₃.hu Ba (B0 _ (.inr (.inr (.inr (.inl rfl)))) (Ne.symm L.t.p₁₃.ad)) low
  · rintro (h | h | h | h)
    · exact L.l₁.nr h
    · exact L.l₂.nr h
    · exact L.l₃.nr h
    · exact Kr h
end Lobes

/-- **Three full groups win twice.** -/
theorem trio_win (two : Cutless G r (fun _ => False)) (t : Trio G r (fun _ => False) g₁ g₂ g₃) (pay : Pay G r) :
    Win G r (fun _ => False) g₁ g₂ g₃ := by
  have S0 : ∀ v : V, ¬ (fun _ : V => False) v := fun _ h => h
  rcases t.lobe with w | ⟨U₁,q₁,l₁,m₁⟩
  · exact w
  rcases t.rot.lobe with w | ⟨U₂,q₂,l₂,m₂⟩
  · exact w.rot
  rcases t.rot.rot.lobe with w | ⟨U₃,q₃,l₃,m₃⟩
  · exact w.rot.rot
  rcases t.apart l₁ l₂ with w | ⟨d₁₂,n₂₁,n₁₂⟩
  · exact w
  rcases t.rot.apart l₂ l₃ with w | ⟨d₂₃,n₃₂,n₂₃⟩
  · exact w.rot
  rcases t.rot.rot.apart l₃ l₁ with w | ⟨d₃₁,n₁₃,n₃₁⟩
  · exact w.rot.rot
  have L : Lobes G r (fun _ => False) g₁ g₂ g₃ U₁ U₂ U₃ q₁ q₂ q₃ :=
    ⟨t,l₁,l₂,l₃,m₁,m₂,m₃,d₁₂,fun v a b => d₃₁ v b a,d₂₃,n₁₂,n₂₁,n₁₃,n₃₁,n₂₃,n₃₂⟩
  -- no strong lobe
  rcases l₁.strong_or t.o₁ two t.sr S0 pay with s | Q₁
  · exact (L.rot.strong_win s).rot
  rcases l₂.strong_or t.o₂ two t.sr S0 pay with s | Q₂
  · exact (L.rot.rot.strong_win s).rot.rot
  rcases l₃.strong_or t.o₃ two t.sr S0 pay with s | Q₃
  · exact L.strong_win s
  by_cases reach : Join G L.Rest q₁ r ∨ Join G L.Rest q₂ r ∨ Join G L.Rest q₃ r
  · -- the root is reached outside the lobes
    rcases L.cut with w | c₃
    · exact w
    rcases L.rot.cut with w | c₁
    · exact w.rot
    rcases L.rot.rot.cut with w | c₂
    · exact w.rot.rot
    rw [L.rest_rot] at c₁
    rw [L.rot.rest_rot,L.rest_rot] at c₂
    obtain ⟨e₁,e₂⟩ := star t.o₁.dr t.o₂.dr t.o₃.dr t.p₁₂.dd t.p₁₃.dd t.p₂₃.dd c₃ c₁ c₂ reach
    refine L.same_win e₁.symm (e₁.trans e₂).symm Q₁ Q₂ Q₃ ?_
    rcases reach with h | h | h
    · exact h
    · exact e₁ ▸ h
    · exact (e₁.trans e₂) ▸ h
  · have away : ∀ q, q ≠ r → ¬ Join G L.Rest q r → ∀ v, Join G L.Rest q v → ¬ G.adj v r := fun q _ n v j a =>
      n (j.tail a ⟨id,l₁.nr,l₂.nr,l₃.nr⟩)
    have f₁ := away q₁ l₁.qr fun h => reach (.inl h)
    have f₂ := away q₂ l₂.qr fun h => reach (.inr (.inl h))
    have f₃ := away q₃ l₃.qr fun h => reach (.inr (.inr h))
    rcases l₁.prime_or t.o₁ two with s | ⟨R₁,w₁⟩
    · refine (L.rot.prime_win s Q₂ Q₃ ?_ ?_ ?_).rot <;> rw [L.rest_rot] <;> assumption
    rcases l₂.prime_or t.o₂ two with s | ⟨R₂,w₂⟩
    · refine (L.rot.rot.prime_win s Q₃ Q₁ ?_ ?_ ?_).rot.rot <;> rw [L.rot.rest_rot,L.rest_rot] <;> assumption
    rcases l₃.prime_or t.o₃ two with s | ⟨R₃,w₃⟩
    · exact L.prime_win s Q₁ Q₂ f₁ f₂ f₃
    exact (L.weak_none S0 pay w₁ w₂ w₃ f₁ f₂ f₃).elim
end Seven.Tri
#print axioms Seven.Tri.trio_win
