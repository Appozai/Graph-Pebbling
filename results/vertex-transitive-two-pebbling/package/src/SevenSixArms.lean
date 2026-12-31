import SevenSixCross

/-! # Shape 6B, one part without an edge to the root: the three arms

    `Trio Q c` : a separating site `c i` for every group. The arms `X i (c i)` are disjoint (`Trio.apart`), no arm holds the
    separating site of another arm (`Trio.apart1`), and the middle `Trio.K0` is joined and holds all three separating sites. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

namespace Sext
variable {C : Board V} {Q : Sext G r C} {i j k : Fin 3}

namespace X
variable {c u v x t : V}
theorem K (h : Q.X k c v) : Q.K 0 v := h.elim (fun h => h.last.1) fun h => h.last.1
theorem ne (h : Q.X k c v) : v ≠ c := h.elim (fun h => h.last.2) fun h => h.last.2
theorem join (h : Q.X k c u) (j : Join G (fun v => Q.K 0 v ∧ v ≠ c) u v) : Q.X k c v := h.imp (fun h => h.trans j) fun h => h.trans j
theorem step (h : Q.X k c u) (e : G.adj u v) (kv : Q.K 0 v) (n : v ≠ c) : Q.X k c v := h.join ((Join.refl ⟨h.K, h.ne⟩).tail e ⟨kv, n⟩)
theorem go (h : Q.X k c u) (e : G.adj u t) : ∃ x, Q.Own k x ∧ Way G (Q.X k c) t x := by
  rcases h with h | h
  · exact ⟨_, Q.ownA k, join_way ((Join.in_comp h (.refl h.first)).mono fun _ k => .inl k) e⟩
  · exact ⟨_, Q.ownB k, join_way ((Join.in_comp h (.refl h.first)).mono fun _ k => .inr k) e⟩
/-- The part beside an arm is joined. -/
theorem beside (hu : Q.K 0 u) (hv : Q.K 0 v) (nu : ¬ Q.X k c u) (nv : ¬ Q.X k c v) : Join G (fun v => Q.K 0 v ∧ ¬ Q.X k c v) u v :=
  (K.inside hu hv).skip nu nv fun a b ka na ab hb => Classical.byContradiction fun ne => na (hb.step (G.symm ab) ka ne)
end X

theorem Sep.own {c x : V} (s : Q.Sep k c) (A : Q.All) (o : Q.Own k x) : Q.X k c x := by
  have kx := A.own o
  rcases o with e | e
  · subst e; exact .inl (.refl ⟨kx, s.na.symm⟩)
  · subst e; exact .inr (.refl ⟨kx, s.nb.symm⟩)

variable (Q)
structure Trio (c : Fin 3 → V) : Prop where
  all : Q.All
  sep : ∀ i, Q.Sep i (c i)
variable {Q}

theorem All.trio (A : Q.All) : ∃ c, Q.Trio c :=
  ⟨fun i => Classical.choose (A.sep i), A, fun i => Classical.choose_spec (A.sep i)⟩

namespace Trio
variable {c : Fin 3 → V} (T : Q.Trio c)
include T

theorem hubout (ik : i ≠ k) : ¬ Q.X k (c k) (Q.h i) := fun h => (T.sep k).off i ik _ h (Q.hd i)
theorem hub (k : Fin 3) : Q.X k (c k) (Q.h k) ∨ Q.h k = c k := by
  by_cases e : Q.h k = c k
  · exact .inr e
  · exact .inl (((T.sep k).own T.all (Q.ownA k)).step (Q.ah k) (T.all.hub k) e)

theorem apart1 (ik : i ≠ k) : ¬ Q.X k (c k) (c i) := fun hc => by
  have all : ∀ i k : Fin 3, i ≠ k → ∃ l, l ≠ i ∧ l ≠ k := by decide
  obtain ⟨l, li, lk⟩ := all i k ik
  have far : ∀ v, Q.X i (c i) v → Q.X k (c k) v := fun v hv => Classical.byContradiction fun n =>
    T.hubout li (hv.join ((X.beside hv.K (T.all.hub l) n (T.hubout lk)).mono fun w h => ⟨h.1, fun e => h.2 (e ▸ hc)⟩))
  rcases T.hub i with h | h
  · exact T.hubout ik (far _ h)
  · exact T.hubout ik (h ▸ hc)

theorem apart (ik : i ≠ k) {v : V} (a : Q.X k (c k) v) (b : Q.X i (c i) v) : False := by
  -- an arm that meets another arm holds a pair of it, so its site is the hub of that arm
  have go : ∀ {i k : Fin 3}, i ≠ k → Q.X k (c k) v → Q.X i (c i) v → Q.h k = c i := fun {i k} ik a b => by
    have hx : ∃ x, Q.Own k x ∧ Q.X i (c i) x := by
      have mk : ∀ x, Q.Own k x → Join G (fun v => Q.K 0 v ∧ v ≠ c k) x v → Q.X i (c i) x := fun x ox j =>
        b.join (((Join.in_comp j (.refl j.first)).symm).mono fun w h => ⟨h.last.1, fun e => T.apart1 ik (e ▸ ((T.sep k).own T.all ox).join h)⟩)
      exact a.elim (fun h => ⟨_, Q.ownA k, mk _ (Q.ownA k) h⟩) fun h => ⟨_, Q.ownB k, mk _ (Q.ownB k) h⟩
    obtain ⟨x, ox, hx⟩ := hx
    exact Classical.byContradiction fun ne => T.hubout ik.symm (hx.step ox.hub (T.all.hub k) ne)
  have e₁ := go ik a b
  have e₂ := go ik.symm b a
  rcases T.hub k with h | h
  · exact T.apart1 ik (e₁ ▸ h)
  · exact Q.hh k i ik.symm (h.trans e₂.symm)

/-- Every pair walks to the site of its arm. -/
theorem out {x : V} (o : Q.Own k x) : Way G (Q.X k (c k)) (c k) x := by
  obtain ⟨i, _, _, ik, _⟩ := others k
  have hx := (T.sep k).own T.all o
  obtain ⟨y, ny, hy, w⟩ := way_rim (R := Q.X k (c k)) ((T.all.own o).way (T.all.hub i) (Q.hd i)) hx fun h => Q.Od i h.K.odd
  have wk : Way G (Q.X k (c k)) y x := way_mono w fun v h => h.2
  obtain ⟨u, j, e⟩ := way_to_join wk hx
  rcases hy with h | h
  · exact ((T.sep k).off i ik u j.last (h ▸ e)).elim
  · have : y = c k := Classical.byContradiction fun ne => ny (j.last.step e h ne)
    exact this ▸ wk

/-- The middle. -/
def K0 (_ : Q.Trio c) (v : V) : Prop := Q.K 0 v ∧ ∀ i, ¬ Q.X i (c i) v

theorem c_mid (i : Fin 3) : T.K0 (c i) := ⟨(T.sep i).kc, fun k h => by
  by_cases e : i = k
  · subst e; exact h.ne rfl
  · exact T.apart1 e h⟩

theorem mid_join {u v : V} (hu : T.K0 u) (hv : T.K0 v) : Join G T.K0 u v := by
  have s₀ := X.beside (k := 0) (c := c 0) hu.1 hv.1 (hu.2 0) (hv.2 0)
  have ent : ∀ (l : Fin 3) {P : V → Prop}, (∀ v, P v → Q.K 0 v) → ∀ a b, P a → ¬ Q.X l (c l) a → G.adj a b → Q.X l (c l) b → a = c l := fun l P PK a b pa na ab hb =>
    Classical.byContradiction fun ne => na (hb.step (G.symm ab) (PK a pa) ne)
  have s₁ := s₀.skip (hu.2 1) (hv.2 1) (ent 1 fun v h => h.1)
  have s₂ := s₁.skip (hu.2 2) (hv.2 2) (ent 2 fun v h => h.1.1)
  have all : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  exact s₂.mono fun v h => ⟨h.1.1.1, fun i => by
    rcases all i with e | e | e <;> subst e
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2⟩

/-- A unit at the site of the arm walks to the hub. -/
theorem inn (ne : Q.h k ≠ c k) : Way G (Q.X k (c k)) (Q.h k) (c k) :=
  (T.out (Q.ownA k)).rev.snoc ((T.sep k).own T.all (Q.ownA k)) (Q.ah k)

end Trio
end Sext
end Seven
#print axioms Seven.Sext.Trio.apart
