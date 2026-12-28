import SevenCoreRest

/-! # One pile with six donor pairs

Explicit prism wins around a single donor pile `x`. In a loss the pile is at distance three from the
root, the inner sites of every shortest path are empty in both layers, the odd sites reached from
the pile do not touch those paths, and an even site with an odd way to the root is not next to the
pile and is empty in both layers. No price is used here beyond `Short`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V} {p : Nat} {x : V}

/-- Odd in the donor. -/
def Od (B : Board V) (c : V) : Prop := B c % 2 = 1

/-- The only donor pile `x` holds six pairs, and sites next to the root hold at most one pebble. -/
structure Lone (G : Graph V) (r : V) (A B : Board V) (p : Nat) (x : V) : Prop where
  s : Short G r A B p
  one : ∀ v, A v ≤ 1
  uniq : ∀ v, 2 ≤ B v → v = x
  big : 12 ≤ B x
  d1 : ∀ v, G.adj v r → A v + B v ≤ 1

namespace Lone
variable (L : Lone G r A B p x)
include L

theorem xr : x ≠ r := fun e => by have := L.s.br; have := L.big; rw [e] at this; omega
theorem low {v : V} (h : v ≠ x) : B v ≤ 1 := by
  apply Classical.byContradiction; intro q; exact h (L.uniq v (by omega))

/-- The pile is not next to the root. -/
theorem far1 : ¬ G.adj x r := fun a => by have := L.d1 x a; have := L.big; omega

/-- Nor at distance two. -/
theorem far2 {t : V} (a : G.adj x t) : ¬ G.adj t r := by
  intro b
  have big := L.big
  have h1 := L.xr; have h2 := adj_ne a; have h3 := adj_ne b
  have g1 := h1.symm; have g2 := h2.symm; have g3 := h3.symm
  refine L.s.no (m0:=addArcs (arc x t 2) (arc t r 1)) (m1:=none2)
    ⟨add_adj (arc_adj a) (arc_adj b),none_adj,add_stop (arc_stop g1) (arc_stop g3),none_stop,?_,?_,?_⟩
  · fsum; ffin
  all_goals
    intro c cr
    fsum
    rcases Classical.em (c = x) with h | h
    · subst h; ffin
    rcases Classical.em (c = t) with h | h
    · subst h; ffin
    ffin

variable {v t : V}

/-- **Shortest paths are empty.** -/
theorem path_void (a : G.adj x v) (b : G.adj v t) (e : G.adj t r) :
    (A v = 0 ∧ B v = 0) ∧ A t = 0 ∧ B t = 0 := by
  have big := L.big
  have h1 := L.xr; have h2 := adj_ne a; have h3 := adj_ne b; have h4 := adj_ne e
  have h5 : x ≠ t := fun q => L.far1 (by rw [q]; exact e)
  have h6 : v ≠ r := fun q => L.far1 (by rw [← q]; exact a)
  have g1 := h1.symm; have g2 := h2.symm; have g3 := h3.symm; have g4 := h4.symm
  have g5 := h5.symm; have g6 := h6.symm
  have dt := L.d1 t e
  have lv := L.low g2
  have ov := L.one v
  have At : A t = 0 := by
    apply Classical.byContradiction
    intro no
    refine L.s.no (m0:=addArcs (addArcs (arc x v 2) (arc v t 1)) (arc t r 1)) (m1:=none2)
      ⟨add_adj (add_adj (arc_adj a) (arc_adj b)) (arc_adj e),none_adj,
       add_stop (add_stop (arc_stop g1) (arc_stop g6)) (arc_stop g4),none_stop,?_,?_,?_⟩
    · fsum; ffin
    all_goals
      intro c cr
      fsum
      rcases Classical.em (c = x) with h | h
      · subst h; ffin
      rcases Classical.em (c = v) with h | h
      · subst h; ffin
      rcases Classical.em (c = t) with h | h
      · subst h; ffin
      ffin
  have Bt : B t = 0 := by
    apply Classical.byContradiction
    intro no
    refine L.s.no (m1:=addArcs (addArcs (arc x v 6) (arc v t 3)) (arc t r 2)) (m0:=none2)
      ⟨none_adj,add_adj (add_adj (arc_adj a) (arc_adj b)) (arc_adj e),none_stop,
       add_stop (add_stop (arc_stop g1) (arc_stop g6)) (arc_stop g4),?_,?_,?_⟩
    · fsum; ffin
    all_goals
      intro c cr
      fsum
      rcases Classical.em (c = x) with h | h
      · subst h; ffin
      rcases Classical.em (c = v) with h | h
      · subst h; ffin
      rcases Classical.em (c = t) with h | h
      · subst h; ffin
      ffin
  have Bv : B v = 0 := by
    apply Classical.byContradiction
    intro no
    have f := lone_full L.s L.one L.uniq (by omega) h2 (by omega) (Way.edge a)
    refine L.s.no (m0:=addArcs (addArcs (arc x v 2) (arc v t 2)) (arc t r 1)) (m1:=arc x v 1)
      ⟨add_adj (add_adj (arc_adj a) (arc_adj b)) (arc_adj e),arc_adj a,
       add_stop (add_stop (arc_stop g1) (arc_stop g6)) (arc_stop g4),arc_stop g1,?_,?_,?_⟩
    · fsum; ffin
    all_goals
      intro c cr
      fsum
      rcases Classical.em (c = x) with h | h
      · subst h; have := lone_odd L.s L.one L.uniq (by omega); ffin
      rcases Classical.em (c = v) with h | h
      · subst h; ffin
      rcases Classical.em (c = t) with h | h
      · subst h; ffin
      ffin
  refine ⟨⟨?_,Bv⟩,At,Bt⟩
  apply Classical.byContradiction
  intro no
  refine L.s.no (m0:=addArcs (addArcs (arc x v 3) (arc v t 2)) (arc t r 1)) (m1:=none2)
    ⟨add_adj (add_adj (arc_adj a) (arc_adj b)) (arc_adj e),none_adj,
     add_stop (add_stop (arc_stop g1) (arc_stop g6)) (arc_stop g4),none_stop,?_,?_,?_⟩
  · fsum; ffin
  all_goals
    intro c cr
    fsum
    rcases Classical.em (c = x) with h | h
    · subst h; ffin
    rcases Classical.em (c = v) with h | h
    · subst h; ffin
    rcases Classical.em (c = t) with h | h
    · subst h; ffin
    ffin

/-- **No short exit.** With a shortest path at hand, an even neighbour of the pile has no odd way
    to the root. -/
theorem no_exit (a : G.adj x v) (b : G.adj v t) (e : G.adj t r) {z : V} (xz : G.adj x z)
    (ez : B z % 2 = 0) : ¬ Way G (Od B) r z := by
  intro way
  have big := L.big
  obtain ⟨⟨Av,Bv⟩,At,Bt⟩ := L.path_void a b e
  have br := L.s.br
  have h1 := L.xr; have h2 := adj_ne a; have h3 := adj_ne b; have h4 := adj_ne e
  have h5 : x ≠ t := fun q => L.far1 (by rw [q]; exact e)
  have h6 : v ≠ r := fun q => L.far1 (by rw [← q]; exact a)
  have h7 : z ≠ r := fun q => L.far1 (by rw [← q]; exact xz)
  have h8 : z ≠ t := fun q => L.far2 xz (by rw [q]; exact e)
  have h9 := adj_ne xz
  have g1 := h1.symm; have g2 := h2.symm; have g3 := h3.symm; have g4 := h4.symm
  have g5 := h5.symm; have g6 := h6.symm; have g7 := h7.symm; have g8 := h8.symm
  have g9 := h9.symm
  obtain ⟨l,K⟩ := way.lane h7
  have le := K.ends h7; have ls := K.start; have lt := K.stop
  have kt := K.off g8 h4 (fun q => by unfold Od at q; omega)
  have kx := K.mid h9 h1
  unfold Od at kx
  have rs := K.stop_row g7 (fun q => by unfold Od at q; omega)
  refine L.s.no (m0:=none2)
    (m1:=addArcs (addArcs (addArcs (addArcs l (arc x z 2)) (arc x v 4)) (arc v t 2)) (arc t r 1))
    ⟨none_adj,add_adj (add_adj (add_adj (add_adj K.adj (arc_adj xz)) (arc_adj a)) (arc_adj b))
      (arc_adj e),none_stop,add_stop (add_stop (add_stop (add_stop rs (arc_stop g1)) (arc_stop g1))
      (arc_stop g6)) (arc_stop g4),?_,?_,?_⟩
  · fsum; ffin
  all_goals
    intro c cr
    fsum
    rcases Classical.em (c = x) with h | h
    · subst h; ffin
    rcases Classical.em (c = t) with h | h
    · subst h; ffin
    rcases Classical.em (c = z) with h | h
    · subst h
      rcases Classical.em (c = v) with k | k
      · subst k; ffin
      · ffin
    rcases Classical.em (c = v) with h | h
    · subst h
      have kv := K.off h h6 (fun q => by unfold Od at q; omega)
      ffin
    have q := K.mid (c:=c) (by assumption) cr
    unfold Od at q
    simp only [*,if_false]; omega

omit L in
/-- Refine a walk by a property that holds at every inner site reached from its start. -/
theorem _root_.Seven.Way.sharpen {S T : V → Prop} {b : V}
    (good : ∀ c, S c → Way G S c x → T c) : ∀ {a}, Way G S b a →
    (a = x ∨ (S a ∧ Way G S a x)) → Way G T b a := by
  intro a w
  induction w with
  | edge h => intro _; exact Way.edge h
  | @step a c h sc _ ih =>
    intro q
    have reach : Way G S c x := by
      rcases q with e | ⟨sa,wa⟩
      · rw [← e]; exact Way.edge h
      · exact wa.snoc sa h
    exact Way.step h (good c sc reach) (ih (Or.inr ⟨sc,reach⟩))

/-- Occupied in both layers, or the pile. -/
def _root_.Seven.Twin (A B : Board V) (x c : V) : Prop := c = x ∨ (A c = 1 ∧ B c = 1)

theorem twin {b : V} (w : Way G (Od B) b x) : Way G (Twin A B x) b x := by
  refine Way.sharpen ?_ w (Or.inl rfl)
  intro c oc wc
  rcases Classical.em (c = x) with h | h
  · exact Or.inl h
  · exact Or.inr (lone_full L.s L.one L.uniq (by have := L.big; omega) (Ne.symm h) oc wc)

/-- **Reached sites stay away from the shortest paths.** -/
theorem apart (a : G.adj x v) (b : G.adj v t) (e : G.adj t r) {c : V} (xc : x ≠ c)
    (oc : B c % 2 = 1) (w : Way G (Od B) c x) : ¬ G.adj c v ∧ ¬ G.adj c t := by
  have big := L.big
  obtain ⟨⟨Av,Bv⟩,At,Bt⟩ := L.path_void a b e
  have br := L.s.br
  have h1 := L.xr; have h2 := adj_ne a; have h3 := adj_ne b; have h4 := adj_ne e
  have h5 : x ≠ t := fun q => L.far1 (by rw [q]; exact e)
  have h6 : v ≠ r := fun q => L.far1 (by rw [← q]; exact a)
  have h7 : c ≠ r := fun q => by rw [q] at oc; omega
  have h8 : c ≠ t := fun q => by rw [q] at oc; omega
  have h9 : c ≠ v := fun q => by rw [q] at oc; omega
  have g1 := h1.symm; have g2 := h2.symm; have g3 := h3.symm; have g4 := h4.symm
  have g5 := h5.symm; have g6 := h6.symm; have g7 := h7.symm; have g8 := h8.symm
  have g9 := h9.symm; have gc := xc.symm
  have full := lone_full L.s L.one L.uniq (by omega) xc oc w
  have Fc := full.1; have Gc := full.2
  have Ax := lone_odd L.s L.one L.uniq (by omega)
  obtain ⟨l,K⟩ := (L.twin w).lane xc
  have le := K.ends xc; have ls := K.start; have lt := K.stop
  have kt := K.off g5 g8 (fun q => q.elim g5 (fun q => by omega))
  have kv := K.off g2 g9 (fun q => q.elim g2 (fun q => by omega))
  have kr := K.off g1 g7 (fun q => q.elim g1 (fun q => by omega))
  have rs := K.stop_row g1 (fun q => q.elim g1 (fun q => by omega))
  have six : B x = 12 ∨ B x = 13 ∨ 14 ≤ B x := by omega
  constructor
  · intro cv
    refine L.s.no (m0:=addArcs (addArcs (addArcs (arc c v 1) (arc x v 3)) (arc v t 2)) (arc t r 1))
      (m1:=l) ⟨add_adj (add_adj (add_adj (arc_adj cv) (arc_adj a)) (arc_adj b)) (arc_adj e),K.adj,
       add_stop (add_stop (add_stop (arc_stop g7) (arc_stop g1)) (arc_stop g6)) (arc_stop g4),rs,
       ?_,?_,?_⟩
    · fsum; ffin
    all_goals
      intro k kr'
      fsum
      rcases Classical.em (k = x) with h | h
      · subst h; ffin
      rcases Classical.em (k = v) with h | h
      · subst h; ffin
      rcases Classical.em (k = t) with h | h
      · subst h; ffin
      rcases Classical.em (k = c) with h | h
      · subst h; ffin
      have q := K.mid (c:=k) (by assumption) (by assumption)
      have q' : 0 < outOf G l k → A k = 1 ∧ B k = 1 :=
        fun o => (q.2.2 o).elim (fun e => absurd e (by assumption)) id
      simp only [*,if_false]; omega
  · intro ct
    refine L.s.no (m0:=addArcs (addArcs (addArcs (arc c t 1) (arc x v 2)) (arc v t 1)) (arc t r 1))
      (m1:=l) ⟨add_adj (add_adj (add_adj (arc_adj ct) (arc_adj a)) (arc_adj b)) (arc_adj e),K.adj,
       add_stop (add_stop (add_stop (arc_stop g7) (arc_stop g1)) (arc_stop g6)) (arc_stop g4),rs,
       ?_,?_,?_⟩
    · fsum; ffin
    all_goals
      intro k kr'
      fsum
      rcases Classical.em (k = x) with h | h
      · subst h; ffin
      rcases Classical.em (k = v) with h | h
      · subst h; ffin
      rcases Classical.em (k = t) with h | h
      · subst h; ffin
      rcases Classical.em (k = c) with h | h
      · subst h; ffin
      have q := K.mid (c:=k) (by assumption) (by assumption)
      have q' : 0 < outOf G l k → A k = 1 ∧ B k = 1 :=
        fun o => (q.2.2 o).elim (fun e => absurd e (by assumption)) id
      simp only [*,if_false]; omega

/-- Reached from the pile along odd sites. -/
def _root_.Seven.Hit (G : Graph V) (B : Board V) (x c : V) : Prop := Od B c ∧ Way G (Od B) c x

/-- No reached site, and not the pile, has an odd way to the root. -/
theorem no_way_out {a : V} (w : Way G (Od B) r a) : ¬ (a = x ∨ Hit G B x a) := by
  induction w with
  | @edge a h =>
    intro q
    rcases Classical.em (a = x) with e | e
    · subst e; exact L.far1 h
    · rcases q with q | ⟨o,w⟩
      · exact e q
      · have f := lone_full L.s L.one L.uniq (by have := L.big; omega) (Ne.symm e) o w
        have := L.d1 a h; omega
  | @step a c h sc _ ih =>
    intro q
    refine ih (Or.inr ⟨sc,?_⟩)
    rcases q with e | ⟨sa,wa⟩
    · rw [← e]; exact Way.edge h
    · exact wa.snoc sa h

/-- An odd way to the root uses no reached site. -/
theorem clean {a : V} (w : Way G (Od B) r a) :
    Way G (fun c => Od B c ∧ c ≠ x ∧ ¬ Hit G B x c) r a := by
  induction w with
  | edge h => exact Way.edge h
  | step h sc w' ih =>
    exact Way.step h ⟨sc,fun e => L.no_way_out w' (Or.inl e),
      fun e => L.no_way_out w' (Or.inr e)⟩ ih

/-- **Exits are empty.** An even site reached from the pile that has an odd way to the root is
    empty in both layers. The two layers of the reached sites carry two pebbles side by side. -/
theorem exit_void (a : G.adj x v) (b : G.adj v t) (e : G.adj t r) {z : V} (zx : z ≠ x)
    (ez : B z % 2 = 0) (w : Way G (Od B) z x) (way : Way G (Od B) r z) :
    A z = 0 ∧ B z = 0 := by
  have bz : B z = 0 := by have := L.low zx; omega
  refine ⟨?_,bz⟩
  have big := L.big
  obtain ⟨⟨Av,Bv⟩,At,Bt⟩ := L.path_void a b e
  apply Classical.byContradiction
  intro no
  have az : A z = 1 := by have := L.one z; omega
  have zv : z ≠ v := fun q => no (by rw [q]; exact Av)
  have zt : z ≠ t := fun q => no (by rw [q]; exact At)
  have br := L.s.br; have ar := L.s.ar
  have zr : z ≠ r := fun q => no (by rw [q]; exact ar)
  have h1 := L.xr; have h2 := adj_ne a; have h3 := adj_ne b; have h4 := adj_ne e
  have h5 : x ≠ t := fun q => L.far1 (by rw [q]; exact e)
  have h6 : v ≠ r := fun q => L.far1 (by rw [← q]; exact a)
  have g1 := h1.symm; have g2 := h2.symm; have g3 := h3.symm; have g4 := h4.symm
  have g5 := h5.symm; have g6 := h6.symm; have g7 := zr.symm; have g8 := zt.symm
  have g9 := zv.symm; have xz := zx.symm
  have Ax := lone_odd L.s L.one L.uniq (by omega)
  have w1 : Way G (fun c => c = x ∨ (A c = 1 ∧ B c = 1 ∧ Hit G B x c)) z x := by
    refine Way.sharpen ?_ w (Or.inl rfl)
    intro c oc wc
    rcases Classical.em (c = x) with h | h
    · exact Or.inl h
    · have f := lone_full L.s L.one L.uniq (by omega) (Ne.symm h) oc wc
      exact Or.inr ⟨f.1,f.2,oc,wc⟩
  obtain ⟨l,K⟩ := w1.lane xz
  obtain ⟨k,M⟩ := (L.clean way).lane zr
  have le := K.ends xz; have ls := K.start; have lt := K.stop
  have me := M.ends zr; have ms := M.start; have mt := M.stop
  have kt := K.off g5 g8 (fun q => q.elim g5 (fun q => by omega))
  have kv := K.off g2 g9 (fun q => q.elim g2 (fun q => by omega))
  have kr := K.off g1 g7 (fun q => q.elim g1 (fun q => by omega))
  have rs := K.stop_row g1 (fun q => q.elim g1 (fun q => by omega))
  have nt := M.off g8 h4 (fun q => by have := q.1; unfold Od at this; omega)
  have nv := M.off g9 h6 (fun q => by have := q.1; unfold Od at this; omega)
  have nx := M.off xz h1 (fun q => q.2.1 rfl)
  have ns := M.stop_row g7 (fun q => by have := q.1; unfold Od at this; omega)
  refine L.s.no (m0:=l)
    (m1:=addArcs (addArcs (addArcs (addArcs l k) (arc x v 4)) (arc v t 2)) (arc t r 1))
    ⟨K.adj,add_adj (add_adj (add_adj (add_adj K.adj M.adj) (arc_adj a)) (arc_adj b)) (arc_adj e),
     rs,add_stop (add_stop (add_stop (add_stop rs ns) (arc_stop g1)) (arc_stop g6)) (arc_stop g4),
     ?_,?_,?_⟩
  · fsum; ffin
  all_goals
    intro c cr
    fsum
    rcases Classical.em (c = x) with h | h
    · subst h; ffin
    rcases Classical.em (c = v) with h | h
    · subst h; ffin
    rcases Classical.em (c = t) with h | h
    · subst h; ffin
    rcases Classical.em (c = z) with h | h
    · subst h; ffin
    have q := K.mid (c:=c) (by assumption) (by assumption)
    have q' := M.mid (c:=c) (by assumption) cr
    have u : 0 < outOf G l c → A c = 1 ∧ B c = 1 ∧ outOf G k c = 0 := by
      intro o
      rcases q.2.2 o with i | ⟨i,j,hc⟩
      · exact absurd i (by assumption)
      · refine ⟨i,j,Nat.eq_zero_of_not_pos fun o' => (q'.2.2 o').2.2 hc⟩
    have u' : 0 < outOf G k c → B c % 2 = 1 := fun o => (q'.2.2 o).1
    simp only [*,if_false]
    by_cases o : 0 < outOf G l c
    · have := u o; omega
    · by_cases o' : 0 < outOf G k c
      · have := u' o'; omega
      · omega
end Lone
end Seven
#print axioms Seven.Lone.far2
#print axioms Seven.Lone.path_void
#print axioms Seven.Lone.no_exit
#print axioms Seven.Lone.apart
#print axioms Seven.Lone.exit_void
