import SevenSixTouch

/-! # The root gate

    The part of `i` touches the root and contains the hub `j`.
    `Cut Q i j R c`: `R` is a set in the part, clear of the hub `j` and of the root, with the single odd exit `c`.
    `Cut.grow`: a largest such set above a given one.
    `Cut.cash`: at a largest cut, three units at `c` pay twice: once at the group `j`, once at the root. -/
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

/-- A walk that leaves `R` does so at a first site outside `R`. -/
theorem way_rim {S R : V → Prop} {t x : V} (w : Way G S t x) (hx : R x) (ht : ¬ R t) :
    ∃ y, ¬ R y ∧ (y = t ∨ S y) ∧ Way G (fun v => S v ∧ R v) y x := by
  induction w with
  | edge e => exact ⟨t, ht, .inl rfl, .edge e⟩
  | @step a c e sc _ ih =>
    by_cases rc : R c
    · obtain ⟨y, ny, hy, w⟩ := ih rc
      exact ⟨y, ny, hy, .step e ⟨sc, rc⟩ w⟩
    · exact ⟨c, rc, .inr sc, .edge e⟩

/-- A way may be prolonged by a join. -/
theorem way_ext {S : V → Prop} {x c v : V} (w : Way G S c x) (j : Join G S c v) : Way G S v x := by
  induction j with
  | refl _ => exact w
  | tail j e _ ih => exact ih.snoc j.last e

/-- Fuel first, then the play. -/
theorem fuel {S T : V → Prop} {U W X Y : Board V} (c : Can G (onSet S ⊞ U) Y) (c' : Can G (onSet T ⊞ (W ⊞ Y)) X) (dis : ∀ v, S v → T v → False) :
    Can G (onSet (fun v => S v ∨ T v) ⊞ (W ⊞ U)) X :=
  ((c.left (onSet T ⊞ W)).more fun v => by
    have := dis v
    simp only [addBoard, onSet]
    by_cases s : S v <;> by_cases t : T v <;> simp [s, t] at this ⊢ <;> omega).trans (c'.more fun v => by simp only [addBoard]; omega)

namespace Sext
variable {C : Board V} {Q : Sext G r C} {i j k : Fin 3}

theorem feed2 {S : V → Prop} {U X : Board V} (nh : ¬ S (Q.h j)) (arr : Can G (onSet S ⊞ U) (single (Q.h j) 1 ⊞ X)) :
    Can G (onSet (fun v => S v ∨ v = Q.h j) ⊞ (Q.u j ⊞ U)) (single r 1 ⊞ X) := by
  have f := (Q.feed j (S := fun _ => False) id ((Can.refl (single (Q.h j) 1)).more (B := onSet (fun _ => False) ⊞ single (Q.h j) 1) fun v => by simp [addBoard, onSet])).left X
  have s := arr.add (Can.refl (onSet (fun v => v = Q.h j) ⊞ Q.u j))
  refine (s.more fun v => ?_).trans (f.more fun v => ?_)
  · simp only [addBoard, onSet]
    by_cases e : v = Q.h j
    · subst e; simp [nh]; omega
    · by_cases t : S v <;> simp [e, t] <;> omega
  · simp only [addBoard, onSet, false_or]
    by_cases e : v = Q.h j <;> simp [e, single] <;> omega

variable (Q)
structure Cut (i j : Fin 3) (R : V → Prop) (c : V) : Prop where
  sub : ∀ v, R v → Q.K i v
  nh : ¬ R (Q.h j)
  nr : ∀ u, R u → ¬ G.adj u r
  kc : Q.K i c
  nc : ¬ R c
  ex : ∀ x y, R x → G.adj x y → Q.O y → R y ∨ y = c
variable {Q}

namespace Cut
variable {R : V → Prop} {c : V}

theorem beside (D : Q.Cut i j R c) {x y : V} (hx : Q.K i x) (hy : Q.K i y) (nx : ¬ R x) (ny : ¬ R y) : Join G (fun v => Q.K i v ∧ ¬ R v) x y :=
  (hx.inside hy).skip nx ny fun a b ka na ab rb => (D.ex b a rb (G.symm ab) ka.odd).resolve_left na

/-- Out to the root from any site beside `R`. -/
theorem out (D : Q.Cut i j R c) {x e : V} (hx : Q.K i x) (nx : ¬ R x) (he : Q.K i e) (er : G.adj e r) : Way G (fun v => Q.K i v ∧ ¬ R v) r x :=
  join_way (D.beside hx he nx fun h => D.nr _ h er) er

/-- A pair of the group `j` reaches the root beside `R`. -/
theorem back (D : Q.Cut i j R c) (near : Q.K i (Q.h j)) {e y : V} (he : Q.K i e) (er : G.adj e r) (o : Q.Own j y) :
    Can G (onSet (fun v => Q.K i v ∧ ¬ R v) ⊞ single y 2) (single r 1) :=
  way_send (.step o.hub ⟨near, D.nh⟩ (D.out near D.nh he er)) fun h => h.1.odd.1 rfl

/-- Inside `R` to the exit. -/
theorem first (D : Q.Cut i j R c) {x : V} (hx : R x) : Way G R c x := by
  have w : Way G (Q.K i) (Q.h j) x ∨ x = Q.h j ∨ True := .inr (.inr trivial)
  obtain ⟨y, e⟩ : ∃ y, G.adj c y := by
    -- the exit has a neighbour because the part is joined and has two sites
    have j := (D.sub _ hx).inside D.kc
    cases j with
    | refl _ => exact absurd hx D.nc
    | tail _ e _ => exact ⟨_, G.symm e⟩
  have j := (D.sub _ hx).inside D.kc
  cases j with
  | refl _ => exact absurd hx D.nc
  | tail j e _ =>
    obtain ⟨y, ny, hy, w⟩ := way_rim (join_way j e) hx D.nc
    have yc : y = c := by
      obtain ⟨s, ns, hs, u, hu, us⟩ := way_exit (R := R) ny hx w
      rcases hs with e | e
      · subst e
        have ky : Q.K i s := hy.elim (fun e => e ▸ D.kc) id
        exact (D.ex u s hu us ky.odd).resolve_left ny
      · exact absurd e.2 ns
    exact way_mono (yc ▸ w) fun v h => h.2

/-- **A largest cut.** -/
theorem grow : ∀ (n : Nat) (R : V → Prop) (c : V), sites G (fun v => ¬ R v) = n → Q.Cut i j R c →
    ∃ R' c', Q.Cut i j R' c' ∧ (∀ v, R v → R' v) ∧ (c' = c ∨ R' c) ∧ ∀ R'' c'', Q.Cut i j R'' c'' → (∀ v, R' v → R'' v) → ¬ R'' c' := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro R c hn D
    by_cases m : ∃ R'' c'', Q.Cut i j R'' c'' ∧ (∀ v, R v → R'' v) ∧ R'' c
    · obtain ⟨R₁, c₁, D₁, sub, hc⟩ := m
      have lt : sites G (fun v => ¬ R₁ v) < n := by
        have h1 := sites_drop (G := G) (p := fun v => ¬ R v) (a := c) D.nc
        have h2 := sites_mono (G := G) (p := fun v => ¬ R₁ v) (q := fun v => ¬ R v ∧ v ≠ c) fun v h => ⟨fun k => h (sub v k), fun e => h (e ▸ hc)⟩
        omega
      obtain ⟨R', c', D', s', e', mx⟩ := ih _ lt R₁ c₁ rfl D₁
      exact ⟨R', c', D', fun v h => s' v (sub v h), .inr (s' _ hc), mx⟩
    · exact ⟨R, c, D, fun _ h => h, .inl rfl, fun R'' c'' D'' sub h => m ⟨R'', c'', D'', sub, h⟩⟩

/-- **The double payout.** -/
theorem cash (D : Q.Cut i j R c) (mx : ∀ R'' c'', Q.Cut i j R'' c'' → (∀ v, R v → R'' v) → ¬ R'' c) (near : Q.K i (Q.h j)) {e : V} (he : Q.K i e) (er : G.adj e r)
    {S : V → Prop} {U : Board V} (SR : ∀ v, S v → R v) (arr : Can G (onSet S ⊞ U) (single c 3)) :
    Can G (onSet (Q.K i) ⊞ (Q.u j ⊞ U)) (single r 1 ⊞ single r 1) := by
  classical
  have cr : c ≠ r := D.kc.odd.1
  by_cases cj : c = Q.h j
  · subst cj
    have w := (D.out near D.nh he er).simple
    have t₁ : Can G (single (Q.h j) 4) (single r 1) := Can.deliver.2 (hub_four_delivers (Q.hd j) (Q.dr j))
    have t₂ := way_send w fun h => h.1.1.odd.1 rfl
    have two := ((Can.move (Q.ah j)).add (Can.move (Q.bh j))).add arr
    have two' := two.add (Can.refl (G := G) (onSet (fun v => (Q.K i v ∧ ¬ R v))))
    refine (two'.more fun v => ?_).trans ((t₁.add t₂).more fun v => ?_)
    · have := SR v; have := D.sub v
      simp only [addBoard, onSet, u]
      by_cases s : S v <;> by_cases ρ : R v <;> by_cases κ : Q.K i v <;> simp [s, ρ, κ] at * <;> omega
    · simp only [addBoard, onSet, single]
      by_cases e : v = Q.h j
      · subst e; simp [near, D.nh]; try omega
      · by_cases ρ : R v <;> by_cases κ : Q.K i v <;> simp [e, ρ, κ]
  · obtain ⟨P, hP⟩ : ∃ P : V → Prop, ∀ v, P v ↔ Q.K i v ∧ ¬ R v ∧ v ≠ c ∧ v ≠ Q.h j := ⟨_, fun _ => Iff.rfl⟩
    have cd : c ≠ Q.d j := D.kc.odd.2.2 j
    rcases flow_cut (G := G) P [c, c] (Q.h j) r (Q.d j) 1 1 0 2 (Q.Oh j).1 ((Q.Oh j).2.2 j) (Q.dne j).symm
      (fun x hx => by have : x = c := by simpa using hx
                      subst this; exact ⟨cj, cr, cd⟩) with ⟨g₁, g₂, g₃, l₁, l₂, l₃, sum, can⟩ | ⟨R', sub, few⟩
    · have e₁ : g₁ = 1 := by omega
      have e₂ : g₂ = 1 := by omega
      subst e₁; subst e₂
      have can' : Can G (onSet P ⊞ single c 4) (single (Q.h j) 1 ⊞ single r 1) := (can.more fun v => by
        simp only [packs, addBoard, single]; split <;> omega).less fun v => by simp only [addBoard]; omega
      have four : Can G (onSet (fun v => S v ∨ v = c) ⊞ U) (single c 4) := by
        refine ((arr.add (Can.refl (single c 1))).more fun v => ?_).less fun v => ?_
        · simp only [addBoard, onSet, single]
          by_cases e : v = c
          · subst e; simp [show ¬ S v from fun h => D.nc (SR _ h)]; try omega
          · by_cases s : S v <;> simp [e, s]
        · simp only [addBoard, single]; split <;> omega
      have go := (((Can.refl (G := G) (onSet P)).add four).more (B := onSet (fun v => P v ∨ S v ∨ v = c) ⊞ U) fun v => by
        have p := hP v; have s := SR v
        simp only [addBoard, onSet]
        by_cases a : P v <;> by_cases b : S v <;> by_cases e : v = c <;> simp [a, b, e] at * <;> first | omega | simp_all).trans can'
      refine wider (feed2 (fun h => ?_) go) (fun v h => ?_) fun v => Nat.le_refl _
      · rcases h with h | h | h
        · exact ((hP _).1 h).2.2.2 rfl
        · exact D.nh (SR _ h)
        · exact cj h.symm
      · rcases h with (h | h | h) | h
        · exact ((hP _).1 h).1
        · exact D.sub _ (SR _ h)
        · exact h ▸ D.kc
        · exact h ▸ near
    · exfalso
      obtain ⟨T, hT⟩ : ∃ T : V → Prop, ∀ w, T w ↔ P w ∧ w ≠ Q.h j ∧ w ≠ r ∧ w ≠ Q.d j ∧ ¬ R' w ∧ Nbr G R' w := ⟨_, fun _ => Iff.rfl⟩
      have eT : (fun w => P w ∧ w ≠ Q.h j ∧ w ≠ r ∧ w ≠ Q.d j ∧ ¬ R' w ∧ Nbr G R' w) = T := funext fun w => propext (hT w).symm
      rw [eT] at few
      have Rc : R' c := Classical.byContradiction fun n => by simp [unmet, n] at few; omega
      have R'K : ∀ v, R' v → Q.K i v := fun v h => (sub v h).1.elim (fun h => ((hP v).1 h).1) fun h => by
        have : v = c := by simpa using h
        exact this ▸ D.kc
      -- exits of the union
      have step : ∀ x y, (R x ∨ R' x) → G.adj x y → Q.O y → (R y ∨ R' y) ∨ (y = Q.h j ∧ Nbr G R' (Q.h j)) ∨ T y := fun x y hx xy oy => by
        have ky : Q.K i y := (hx.elim (D.sub x) (R'K x)).step xy oy
        rcases hx with hx | hx
        · rcases D.ex x y hx xy oy with h | h
          · exact .inl (.inl h)
          · exact .inl (.inr (h ▸ Rc))
        · by_cases y1 : R y
          · exact .inl (.inl y1)
          by_cases y2 : y = c
          · exact .inl (.inr (y2 ▸ Rc))
          by_cases y3 : y = Q.h j
          · exact .inr (.inl ⟨y3, x, hx, y3 ▸ xy⟩)
          by_cases y4 : R' y
          · exact .inl (.inr y4)
          · exact .inr (.inr ((hT y).2 ⟨(hP y).2 ⟨ky, y1, y2, y3⟩, y3, oy.1, oy.2.2 j, y4, x, hx, xy⟩))
      have nhu : ¬ (R (Q.h j) ∨ R' (Q.h j)) := fun h => h.elim D.nh fun h => (sub _ h).2.1 rfl
      have open' : ¬ ((∀ y, ¬ T y) ∧ ¬ Nbr G R' (Q.h j)) := fun ⟨a, b⟩ =>
        nhu ((D.kc.inside near).stay (X := fun v => R v ∨ R' v) (.inr Rc) fun x y hx xy ky => by
          rcases step x y hx xy ky.odd with h | h | h
          · exact h
          · exact absurd h.2 b
          · exact absurd h (a y))
      by_cases nj : Nbr G R' (Q.h j)
      · have nr' : ¬ Nbr G R' r := fun h => by simp [nj, h] at few; omega
        have t0 : ∀ y, ¬ T y := site_none (G := G) (by simp [nj] at few; omega)
        refine mx (fun v => R v ∨ R' v) (Q.h j) ⟨fun v h => h.elim (D.sub v) (R'K v), nhu, fun u h ur => ?_, near, nhu, fun x y hx xy oy => ?_⟩ (fun v h => .inl h) (.inr Rc)
        · exact h.elim (fun h => D.nr u h ur) fun h => nr' ⟨u, h, ur⟩
        · rcases step x y hx xy oy with h | h | h
          · exact .inl h
          · exact .inr h.1
          · exact absurd h (t0 y)
      · obtain ⟨c', ht⟩ : ∃ c', T c' := Classical.byContradiction fun no => open' ⟨fun y h => no ⟨y, h⟩, nj⟩
        have one := sites_drop (G := G) (p := T) ht
        have nr' : ¬ Nbr G R' r := fun h => by simp [nj, h] at few; omega
        have only : ∀ y, T y → y = c' := fun y hy => sites_only (G := G) (p := T) (by simp [nj] at few; omega) ht hy
        have t' := (hT c').1 ht
        have p' := (hP c').1 t'.1
        refine mx (fun v => R v ∨ R' v) c' ⟨fun v h => h.elim (D.sub v) (R'K v), nhu, fun u h ur => ?_, p'.1, fun h => h.elim p'.2.1 t'.2.2.2.2.1, fun x y hx xy oy => ?_⟩ (fun v h => .inl h) (.inr Rc)
        · exact h.elim (fun h => D.nr u h ur) fun h => nr' ⟨u, h, ur⟩
        · rcases step x y hx xy oy with h | h | h
          · exact .inl h
          · exact absurd h.2 nj
          · exact .inr (only y h)

end Cut
end Sext
end Seven
#print axioms Seven.Sext.Cut.grow
#print axioms Seven.Sext.Cut.cash
#print axioms Seven.Sext.Cut.first
