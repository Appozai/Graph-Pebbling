import SevenSixMeet

/-! # Shape 6B, one part without an edge to the root: what `Trio.second` excludes

    `L j c`              : the sites of the arm `X j c` that the pairs of `j` reach without their hub.
    `Trio.no_door`       : no site of `L j` is next to the door `j`.
    `Trio.no_contact`    : if `L j` is next to `c j` and `c j` is not the hub, `c j` does not reach the door `j` without the hub. -/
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

variable (Q)
/-- What the pairs of `k` reach inside their arm without their hub. -/
def L (k : Fin 3) (c v : V) : Prop := Join G (fun v => Q.X k c v ∧ v ≠ Q.h k) (Q.a k) v ∨ Join G (fun v => Q.X k c v ∧ v ≠ Q.h k) (Q.b k) v
variable {Q}

namespace L
variable {c u v t x : V}
theorem X (h : Q.L k c v) : Q.X k c v := h.elim (fun h => h.last.1) fun h => h.last.1
theorem ne (h : Q.L k c v) : v ≠ Q.h k := h.elim (fun h => h.last.2) fun h => h.last.2
theorem stepX (h : Q.L k c u) (e : G.adj u v) (x : Q.X k c v) (n : v ≠ Q.h k) : Q.L k c v := h.imp (fun h => h.tail e ⟨x, n⟩) fun h => h.tail e ⟨x, n⟩
theorem step (h : Q.L k c u) (e : G.adj u v) (kv : Q.K 0 v) (n : v ≠ c) (n' : v ≠ Q.h k) : Q.L k c v := h.stepX e (h.X.step e kv n) n'
theorem go (h : Q.L k c u) (e : G.adj u t) : ∃ x, Q.Own k x ∧ Way G (Q.L k c) t x := by
  rcases h with h | h
  · exact ⟨_, Q.ownA k, join_way ((Join.in_comp h (.refl h.first)).mono fun _ k => .inl k) e⟩
  · exact ⟨_, Q.ownB k, join_way ((Join.in_comp h (.refl h.first)).mono fun _ k => .inr k) e⟩
end L

namespace Trio
variable {c : Fin 3 → V} (T : Q.Trio c)
include T

theorem ownL {x : V} (o : Q.Own k x) : Q.L k (c k) x := by
  have hx := (T.sep k).own T.all o
  rcases o with e | e
  · subst e; exact .inl (.refl ⟨hx, (Q.ownA k).ne_hub k⟩)
  · subst e; exact .inr (.refl ⟨hx, (Q.ownB k).ne_hub k⟩)

theorem K0_X {v : V} (h : T.K0 v) (i : Fin 3) : ¬ Q.X i (c i) v := h.2 i

/-- A pair of `i` walks to the hub `k` through its arm, the middle and the arm of `k`. -/
theorem cross_hub {x : V} (o : Q.Own i x) : Way G (fun v => (Q.X i (c i) v ∨ T.K0 v) ∨ Q.X k (c k) v) (Q.h k) x := by
  have w : Way G (fun v => (Q.X i (c i) v ∨ T.K0 v) ∨ Q.X k (c k) v) (c k) x :=
    way_ext (way_mono (T.out o) fun v h => .inl (.inl h)) ((T.mid_join (T.c_mid i) (T.c_mid k)).mono fun v h => .inl (.inr h))
  by_cases e : Q.h k = c k
  · rw [e]; exact w
  · exact way_join w (.inl (.inr (T.c_mid k))) (way_mono (T.inn e) fun v h => .inr h)
theorem hub_in (k : Fin 3) : T.K0 (Q.h k) ∨ Q.X k (c k) (Q.h k) := (T.hub k).elim .inr fun e => .inl (by rw [e]; exact T.c_mid k)

/-- One pair of `i` pays a win at the hub `k`, beside the arm `j`. -/
theorem cross_win (ij : i ≠ j) (kj : k ≠ j) {x : V} (o : Q.Own i x) :
    ∃ M : V → Prop, (∀ v, M v → Q.K 0 v ∧ ¬ Q.X j (c j) v) ∧ Can G (onSet M ⊞ (Q.u k ⊞ single x 2)) (single r 1) := by
  refine ⟨_, fun v h => ?_, enterh k ((T.hub_in k).elim (fun h => .inl (.inr h)) .inr) (T.cross_hub (k := k) o)⟩
  rcases h with (h | h) | h
  · exact ⟨h.K, fun h' => T.apart ij.symm h h'⟩
  · exact ⟨h.1, h.2 j⟩
  · exact ⟨h.K, fun h' => T.apart kj.symm h h'⟩

theorem no_door {u : V} (hu : Q.L j (c j) u) : ¬ G.adj u (Q.d j) := fun ud => by
  obtain ⟨i, k, ik, ij, kj⟩ := others j
  obtain ⟨y, oy, w⟩ := hu.go ud
  obtain ⟨x, ox, sum⟩ := oy.other
  have nd : ¬ Q.L j (c j) (Q.d j) := fun h => Q.Od j h.X.K.odd
  by_cases e : Q.h j = c j
  · refine T.second (j := j) (N := T.K0) (A := fun _ => False) (E := Q.L j (c j)) (t := c j) (x := x) (y := y)
      ⟨fun v => by have := sum v; omega, way_send w nd, .edge (e ▸ ox.hub), fun v h => h.X.K, fun v h => h.elim, fun v h => h.1, fun v _ h => h,
        fun v a b => b.2 j a.X, fun v a => a.elim, fun i ij v a b => T.apart ij b.X a, fun i ij v a b => b, fun i ij v a b => b.2 i a,
        fun v h n => ⟨h, n⟩, fun u v => T.mid_join, T.c_mid j, e ▸ Q.hd j⟩
  · have hX := (T.hub j).resolve_right e
    obtain ⟨M, MK, wk⟩ := T.cross_win (i := i) (k := k) ij kj (Q.ownA i)
    have wj := Q.feedd ox (S := Q.L j (c j)) (fun h => h.ne rfl) (way_send w nd)
    refine T.all.no (Q.wins ik ij kj (fun v h => (MK v h).1.odd) (fun v h => h.elim (fun h => h.X.K.odd) fun h => h ▸ Q.Oh j)
      (fun v a b => (MK v a).2 (b.elim (fun b => b.X) fun b => b ▸ hX)) (fun v => ?_) wk wj)
    have := sum v; have := (Q.ownA i).le v; simp only [addBoard]; omega

theorem no_contact (ne : Q.h j ≠ c j) {s t : V} (hs : Q.L j (c j) s) (sc : G.adj s (c j)) (jt : Join G (fun v => Q.K 0 v ∧ v ≠ Q.h j) (c j) t) :
    ¬ G.adj t (Q.d j) := fun td => by
  obtain ⟨x, ox, w⟩ := hs.go sc
  obtain ⟨y, oy, sum⟩ := ox.other
  have hX := (T.hub j).resolve_right ne
  obtain ⟨P, hP⟩ : ∃ P : V → Prop, ∀ v, P v ↔ (Q.K 0 v ∧ v ≠ Q.h j) ∧ ¬ Q.L j (c j) v ∧ ∀ i, i ≠ j → ¬ Q.X i (c i) v := ⟨_, fun _ => Iff.rfl⟩
  have cL : ¬ Q.L j (c j) (c j) := fun h => h.X.ne rfl
  have tX : ∀ i, i ≠ j → ¬ Q.X i (c i) t := fun i ij h => (T.sep i).off j ij.symm t h td
  have mid : ∀ v, T.K0 v → P v := fun v h => (hP v).2 ⟨⟨h.1, fun e => h.2 j (e ▸ hX)⟩, fun k => h.2 j k.X, fun i _ => h.2 i⟩
  have j₀ := jt.skip (U := Q.L j (c j)) (q := c j) cL (fun h => T.no_door h td) fun a b pa na ab hb =>
    Classical.byContradiction fun n => na (hb.step (G.symm ab) pa.1 n pa.2)
  obtain ⟨i, k, ik, ij, kj⟩ := others j
  have ent : ∀ (l : Fin 3) {R : V → Prop}, (∀ v, R v → Q.K 0 v) → ∀ a b, R a → ¬ Q.X l (c l) a → G.adj a b → Q.X l (c l) b → a = c l := fun l R RK a b pa na ab hb =>
    Classical.byContradiction fun n => na (hb.step (G.symm ab) (RK a pa) n)
  have j₁ := j₀.skip (U := Q.X i (c i)) (q := c i) (T.apart1 ij.symm) (tX i ij) (ent i fun v h => h.1.1)
  have j₂ := j₁.skip (U := Q.X k (c k)) (q := c k) (T.apart1 kj.symm) (tX k kj) (ent k fun v h => h.1.1.1)
  have jP : Join G P (c j) t := j₂.mono fun v h => (hP v).2 ⟨h.1.1.1, h.1.1.2, fun l lj => by
    rcases three_idx ik ij kj l with e | e | e
    · subst e; exact h.1.2
    · subst e; exact h.2
    · exact absurd e lj⟩
  have PK0 : ∀ v, P v → ∀ l, l ≠ j → ¬ Q.X l (c l) v := fun v h => ((hP v).1 h).2.2
  refine T.second (j := j) (N := Join G P (c j)) (A := Q.L j (c j)) (E := fun v => v = Q.h j) (t := t) (x := x) (y := y)
    ⟨fun v => by have := sum v; omega, Q.hub1 oy, w, fun v h => h ▸ T.all.hub j, fun v h => h.X.K, fun v h => ((hP v).1 h.last).1.1,
      fun v a b => b.ne a, fun v a b => ((hP v).1 b.last).1.2 a, fun v a b => ((hP v).1 b.last).2.1 a, fun l lj v a b => T.apart lj hX (b ▸ a),
      fun l lj v a b => T.apart lj b.X a, fun l lj v a b => PK0 v b.last l lj a,
      fun v h n => (T.mid_join (T.c_mid j) ⟨h, n⟩).mono mid, fun u v hu hv => Join.in_comp (hu.symm.trans hv) hu, jP, td⟩

end Trio
end Sext
end Seven
#print axioms Seven.Sext.Trio.no_door
#print axioms Seven.Sext.Trio.no_contact
