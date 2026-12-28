import SevenSixForm

/-! # Shape 6B, two groups together, the third apart: part A

    `Pair Q i j k`: the hubs `i`, `j` lie in one odd part, the hub `k` in another one.
    `Gift`: the far part sends one unit to the door of `i`. What a gift rules out: `Gift.no_root`, `no_hub`, `no_door`.
    `Pair.no_touch`: the lobe of the far group does not touch the door of `i` (or two wins follow). -/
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

/-- Two units at `s`, then one unit along a way. -/
theorem chain {S T : V → Prop} {U : Board V} {s t : V} (c : Can G (onSet S ⊞ U) (single s 2)) (w : Way G T t s) (nt : ¬ T t)
    (dis : ∀ v, S v → T v → False) : Can G (onSet (fun v => S v ∨ T v) ⊞ U) (single t 1) :=
  (((Can.refl (G := G) (onSet T)).add c).more fun v => by
    have := dis v
    simp only [addBoard, onSet]
    by_cases s : S v <;> by_cases t : T v <;> simp [s, t] at this ⊢ <;> omega).trans (way_send w nt)

namespace Sext
variable {C : Board V} (Q : Sext G r C)

/-- The odd part of the hub `i`. -/
def K (i : Fin 3) (v : V) : Prop := Join G Q.O (Q.h i) v
/-- What the pairs of group `i` reach without the hub. -/
def Lobe (i : Fin 3) (v : V) : Prop := Join G (fun v => Q.O v ∧ v ≠ Q.h i) (Q.a i) v ∨ Join G (fun v => Q.O v ∧ v ≠ Q.h i) (Q.b i) v

variable {Q}
theorem K.odd {i : Fin 3} {v : V} (h : Q.K i v) : Q.O v := h.last
theorem K.hub (i : Fin 3) : Q.K i (Q.h i) := .refl (Q.Oh i)
theorem K.step {i : Fin 3} {u v : V} (h : Q.K i u) (e : G.adj u v) (o : Q.O v) : Q.K i v := h.tail e o
theorem K.own {i : Fin 3} {x : V} (o : Q.Own i x) : Q.K i x := (K.hub i).step (G.symm o.hub) o.O
theorem K.inside {i : Fin 3} {u v : V} (h : Q.K i u) (k : Q.K i v) : Join G (Q.K i) u v := Join.in_comp (h.symm.trans k) h
theorem K.dis {i k : Fin 3} (no : ¬ Q.K i (Q.h k)) {v : V} (h : Q.K i v) (h' : Q.K k v) : False := no (h.trans h'.symm)

theorem Lobe.K {i : Fin 3} {v : V} (h : Q.Lobe i v) : Q.K i v :=
  h.elim (fun h => (K.own (Q.ownA i)).trans (h.mono fun _ k => k.1)) fun h => (K.own (Q.ownB i)).trans (h.mono fun _ k => k.1)
theorem Lobe.ne {i : Fin 3} {v : V} (h : Q.Lobe i v) : v ≠ Q.h i := h.elim (fun h => h.last.2) fun h => h.last.2
theorem Lobe.own {i : Fin 3} {x : V} (o : Q.Own i x) : Q.Lobe i x := by
  have f : Q.O x ∧ x ≠ Q.h i := ⟨o.O, o.ne_hub i⟩
  rcases o with e | e
  · subst e; exact .inl (.refl f)
  · subst e; exact .inr (.refl f)
theorem Lobe.step {i : Fin 3} {u v : V} (h : Q.Lobe i u) (e : G.adj u v) (o : Q.O v) (ne : v ≠ Q.h i) : Q.Lobe i v :=
  h.imp (fun h => h.tail e ⟨o, ne⟩) fun h => h.tail e ⟨o, ne⟩
/-- A pair of the group walks to any site next to the lobe. -/
theorem Lobe.go {i : Fin 3} {u t : V} (h : Q.Lobe i u) (e : G.adj u t) : ∃ x, Q.Own i x ∧ Way G (Q.Lobe i) t x := by
  rcases h with h | h
  · exact ⟨_, Q.ownA i, join_way ((Join.in_comp h (.refl h.first)).mono fun _ k => .inl k) e⟩
  · exact ⟨_, Q.ownB i, join_way ((Join.in_comp h (.refl h.first)).mono fun _ k => .inr k) e⟩
/-- The other hub is in the lobe only if the lobe touches it. -/
theorem Lobe.hub_touch {i j : Fin 3} (h : Q.Lobe i (Q.h j)) : ∃ u, Q.Lobe i u ∧ G.adj u (Q.h j) :=
  ⟨_, h.step (G.symm (Q.ah j)) (Q.ownA j).O ((Q.ownA j).ne_hub i), Q.ah j⟩

theorem Own.le {k : Fin 3} {x : V} (o : Q.Own k x) (v : V) : single x 2 v ≤ Q.u k v := by
  obtain ⟨y, _, e⟩ := o.other; have := e v; omega

/-- The part `i` and one site next to it, reached from any site of the part. -/
theorem K.way {i : Fin 3} {x u t : V} (h : Q.K i x) (k : Q.K i u) (e : G.adj u t) : Way G (Q.K i) t x := join_way (h.inside k) e

/-- A walk out of the part `i` over odd sites and `e`-sites leaves it next to its end or to an even site. -/
theorem K.leave {i : Fin 3} {S : V → Prop} {x t : V} (w : Way G S t x) (h : Q.K i x) (nt : ¬ Q.K i t) :
    ∃ s, (s = t ∨ (S s ∧ ¬ Q.O s)) ∧ ∃ u, Q.K i u ∧ G.adj u s := by
  obtain ⟨s, ns, hs, u, hu, us⟩ := way_exit nt h w
  exact ⟨s, hs.imp id fun k => ⟨k, fun o => ns (hu.step us o)⟩, u, hu, us⟩

variable (Q)
/-- Hubs `i`, `j` together, hub `k` apart. -/
structure Pair (i j k : Fin 3) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  near : Q.K i (Q.h j)
  far : ¬ Q.K i (Q.h k)
  no : ¬ Delivers G C r 2

/-- One unit from the part `k` at the door `i`. -/
structure Gift (i k : Fin 3) (S : V → Prop) (x : V) : Prop where
  sub : ∀ v, S v → Q.K k v
  own : Q.Own k x
  can : Can G (onSet S ⊞ single x 2) (single (Q.d i) 1)

variable {Q}
namespace Pair
variable {i j k : Fin 3}
theorem swap (P : Q.Pair i j k) : Q.Pair j i k :=
  ⟨P.ij.symm, P.jk, P.ik, P.near.symm, fun h => P.far (P.near.trans h), P.no⟩
theorem dis (P : Q.Pair i j k) {v : V} (h : Q.K i v) (h' : Q.K k v) : False := K.dis P.far h h'
theorem K_eq (P : Q.Pair i j k) {v : V} : Q.K j v ↔ Q.K i v := ⟨fun h => P.near.trans h, fun h => P.near.symm.trans h⟩

/-- The near part wins once. -/
theorem one (P : Q.Pair i j k) : Can G (onSet (Q.K i) ⊞ (Q.u j ⊞ single (Q.a i) 2)) (single r 1) := by
  have w : Way G (fun v => Q.K i v ∧ v ≠ Q.h j) (Q.h j) (Q.a i) :=
    way_not_mem (way_of_join (Q.ah i) ((K.hub i).inside P.near))
  exact wider (Q.feed j (fun h => h.2 rfl) (way_send w fun h => h.2 rfl)) (fun v h => h.elim (fun h => h.1) fun h => h ▸ P.near) fun v => Nat.le_refl _

/-- The far part does not touch the root. -/
theorem far_root (P : Q.Pair i j k) {u : V} (h : Q.K k u) : ¬ G.adj u r := fun e =>
  P.no (Q.wins P.ij P.ik P.jk (fun v h => h.odd) (fun v h => h.odd) (fun v h h' => P.dis h h')
    (fun v => by have := (Q.ownA i).le v; have := (Q.ownA k).le v; simp only [addBoard]; omega) P.one
    (way_send ((K.own (Q.ownA k)).way h e) fun h => h.odd.1 rfl))

end Pair

namespace Gift
variable {i j k : Fin 3} {S : V → Prop} {x : V}

theorem no_root (g : Q.Gift i k S x) (P : Q.Pair i j k) {u : V} (h : Q.K i u) : ¬ G.adj u r := fun e => by
  have f := Q.fork_out i (M := Q.K i) (s := Q.a j) (K.hub i) (way_of_join (Q.ah j) (P.near.inside (K.hub i))) ((K.hub i).inside h) e fun h => h.odd.1 rfl
  have p := par (fun v a b => P.dis a (g.sub v b)) f g.can
  refine P.no (Q.finish P.ij P.ik P.jk (fun v h => h.elim (fun h => h.odd) fun h => (g.sub v h).odd)
    (fun v => by have := (Q.ownA j).le v; have := g.own.le v; simp only [addBoard]; omega)
    ((p.less (U := (single (Q.d i) 1 ⊞ single (Q.d i) 1) ⊞ single r 1) fun v => by simp only [addBoard]; omega).trans ((Q.door_r i).left _)))

/-- The gift and one own pair win at the door `i`. -/
theorem win (g : Q.Gift i k S x) (ik : ¬ Q.K i (Q.h k)) {y : V} (o : Q.Own i y) :
    Can G (onSet (fun v => S v ∨ v = Q.h i) ⊞ (single x 2 ⊞ single y 2)) (single r 1) :=
  Q.feedd o (fun h => K.dis ik (K.hub i) (g.sub _ h)) g.can

theorem no_hub (g : Q.Gift i k S x) (P : Q.Pair i j k) {u : V} (h : Q.Lobe i u) : ¬ G.adj u (Q.h j) := fun e => by
  obtain ⟨y, oy, w⟩ := h.go e
  obtain ⟨y', oy', sum⟩ := oy.other
  have f := Q.feed j (S := fun v => Q.Lobe i v ∧ v ≠ Q.h j) (fun h => h.2 rfl) (way_send (way_not_mem w) fun h => h.2 rfl)
  exact P.no (Q.wins P.ij P.ik P.jk (fun v h => h.elim (fun h => h.1.K.odd) fun h => h ▸ Q.Oh j)
    (fun v h => h.elim (fun h => (g.sub v h).odd) fun h => h ▸ Q.Oh i)
    (fun v a b => by
      have ka : Q.K i v ∧ v ≠ Q.h i := a.elim (fun h => ⟨h.1.K, h.1.ne⟩) fun h => ⟨h ▸ P.near, fun e => Q.hh i j P.ij (e.symm.trans h)⟩
      exact b.elim (fun b => P.dis ka.1 (g.sub v b)) ka.2)
    (fun v => by have := g.own.le v; have := sum v; simp only [addBoard]; omega) f (g.win P.far oy'))

theorem hub_out (g : Q.Gift i k S x) (P : Q.Pair i j k) : ¬ Q.Lobe i (Q.h j) := fun h => by
  obtain ⟨u, hu, e⟩ := h.hub_touch; exact g.no_hub P hu e

theorem no_far_door (g : Q.Gift i k S x) (P : Q.Pair i j k) {u : V} (h : Q.Lobe i u) : ¬ G.adj u (Q.d j) := fun e => by
  obtain ⟨y, oy, w⟩ := h.go e
  obtain ⟨y', oy', sum⟩ := oy.other
  have f := Q.feedd (Q.ownA j) (g.hub_out P) (way_send w fun h => Q.Od j h.K.odd)
  exact P.no (Q.wins P.ij P.ik P.jk (fun v h => h.elim (fun h => h.K.odd) fun h => h ▸ Q.Oh j)
    (fun v h => h.elim (fun h => (g.sub v h).odd) fun h => h ▸ Q.Oh i)
    (fun v a b => by
      have ka : Q.K i v ∧ v ≠ Q.h i := a.elim (fun h => ⟨h.K, h.ne⟩) fun h => ⟨h ▸ P.near, fun e => Q.hh i j P.ij (e.symm.trans h)⟩
      exact b.elim (fun b => P.dis ka.1 (g.sub v b)) ka.2)
    (fun v => by have := g.own.le v; have := sum v; have := (Q.ownA j).le v; simp only [addBoard]; omega) f (g.win P.far oy'))

/-- From the hub, or from a site beside the lobe, one walks beside the lobe. -/
theorem beside {v₀ : V} (nh : ¬ Q.Lobe i v₀) (h : Q.K i v₀) : Join G (fun v => Q.K i v ∧ ¬ Q.Lobe i v) (Q.h i) v₀ :=
  ((K.hub i).inside h).skip (fun k => k.ne rfl) nh fun a b ka na ab lb =>
    Classical.byContradiction fun ne => na (lb.step (G.symm ab) ka.odd ne)

theorem no_door (g : Q.Gift i k S x) (P : Q.Pair i j k) {u : V} (h : Q.Lobe i u) : ¬ G.adj u (Q.d i) := fun e => by
  obtain ⟨y, oy, w⟩ := h.go e
  obtain ⟨y', oy', sum⟩ := oy.other
  have c := (par (fun v a b => P.dis (Lobe.K a) (g.sub v b)) (way_send w fun h => Q.Od i h.K.odd) g.can).trans (Q.door_r i)
  have w' : Way G (fun v => (Q.K i v ∧ ¬ Q.Lobe i v) ∧ v ≠ Q.h j) (Q.h j) y' := way_not_mem (way_of_join oy'.hub (beside (g.hub_out P) P.near))
  have f := Q.feed j (fun h => h.2 rfl) (way_send w' fun h => h.2 rfl)
  exact P.no (Q.wins P.ij P.ik P.jk (fun v h => h.elim (fun h => h.K.odd) fun h => (g.sub v h).odd)
    (fun v h => h.elim (fun h => h.1.1.odd) fun h => h ▸ Q.Oh j)
    (fun v a b => by
      have kb : Q.K i v ∧ ¬ Q.Lobe i v := b.elim (fun h => h.1) fun h => ⟨h ▸ P.near, h ▸ g.hub_out P⟩
      exact a.elim kb.2 fun a => P.dis kb.1 (g.sub v a))
    (fun v => by have := g.own.le v; have := sum v; simp only [addBoard]; omega) c f)

/-- The exits of the lobe under a gift. -/
theorem exits (g : Q.Gift i k S x) (P : Q.Pair i j k) {u v : V} (h : Q.Lobe i u) (e : G.adj u v) : Q.Lobe i v ∨ v = Q.h i ∨ v = Q.z ∨ v = Q.d k := by
  by_cases o : Q.O v
  · by_cases v = Q.h i
    · exact .inr (.inl ‹_›)
    · exact .inl (h.step e o ‹_›)
  · rcases Q.nO o with k' | k' | ⟨l, k'⟩
    · exact absurd (k' ▸ e) (g.no_root P h.K)
    · exact .inr (.inr (.inl k'))
    · have all : ∀ i j k l : Fin 3, i ≠ j → i ≠ k → j ≠ k → l = i ∨ l = j ∨ l = k := by decide
      rcases all i j k l P.ij P.ik P.jk with q | q | q <;> subst q
      · exact absurd (k' ▸ e) (g.no_door P h)
      · exact absurd (k' ▸ e) (g.no_far_door P h)
      · exact .inr (.inr (.inr k'))
end Gift

end Sext
end Seven
#print axioms Seven.Sext.Gift.exits
#print axioms Seven.Sext.Pair.far_root
