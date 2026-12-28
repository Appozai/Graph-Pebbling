import SevenPileCore

/-! # Each exit has one reached neighbour

Two reached neighbours `c`, `d` of an exit `z` win: one pebble goes to `d` in the donor layer,
another to `c` in the root layer, where it changes layer. No disjoint paths are needed. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V} {p : Nat} {x : V}

/-- The first of two sites on a walk to one of them. -/
theorem Way.first {S : V → Prop} {c d : V} : ∀ {a}, Way G S c a →
    Way G (fun e => S e ∧ e ≠ c ∧ e ≠ d) c a ∨ Way G (fun e => S e ∧ e ≠ c ∧ e ≠ d) d a := by
  intro a w
  induction w with
  | edge h => exact Or.inl (Way.edge h)
  | @step a e h se _ ih =>
    by_cases ec : e = c
    · subst ec; exact Or.inl (Way.edge h)
    by_cases ed : e = d
    · subst ed; exact Or.inr (Way.edge h)
    exact ih.imp (Way.step h ⟨se,ec,ed⟩) (Way.step h ⟨se,ec,ed⟩)

/-- Pile or reached, with both layers occupied. -/
def Tw (G : Graph V) (A B : Board V) (x c : V) : Prop :=
  c = x ∨ (A c = 1 ∧ B c = 1 ∧ Hit G B x c)

namespace Lone
variable (L : Lone G r A B p x)
include L

theorem tw {b : V} (w : Way G (Od B) b x) : Way G (Tw G A B x) b x := by
  refine Way.sharpen ?_ w (Or.inl rfl)
  intro c oc wc
  rcases Classical.em (c = x) with h | h
  · exact Or.inl h
  · have f := lone_full L.s L.one L.uniq (by have := L.big; omega) (Ne.symm h) oc wc
    exact Or.inr ⟨f.1,f.2,oc,wc⟩

/-- The win, once `d` is reached without passing `c`. -/
theorem two_doors (Ax : A x = 1) (Bx : B x = 13) {v t z c d : V} (a : G.adj x v) (b : G.adj v t)
    (e : G.adj t r) (zx : z ≠ x) (vz : v ≠ z) (tz : t ≠ z) (bz : B z = 0)
    (way : Way G (Od B) r z) (cd : c ≠ d) (hc : c ≠ x) (hd : d ≠ x)
    (ic : Hit G B x c) (id : Hit G B x d) (cz : G.adj c z) (dz : G.adj d z)
    (wd : Way G (fun e => Tw G A B x e ∧ e ≠ c ∧ e ≠ d) d x) : False := by
  obtain ⟨⟨Av,Bv⟩,At,Bt⟩ := L.path_void a b e
  have br := L.s.br; have ar := L.s.ar
  have fc := lone_full L.s L.one L.uniq (by omega) hc.symm ic.1 ic.2
  have fd := lone_full L.s L.one L.uniq (by omega) hd.symm id.1 id.2
  have Ac := fc.1; have Bc := fc.2; have Ad := fd.1; have Bd := fd.2
  have h1 := L.xr; have h2 := adj_ne a; have h3 := adj_ne b; have h4 := adj_ne e
  have h5 : x ≠ t := fun q => L.far1 (by rw [q]; exact e)
  have h6 : v ≠ r := fun q => L.far1 (by rw [← q]; exact a)
  have h7 : z ≠ r := fun q => L.no_way_out (Way.edge (by rw [← q]; exact cz)) (Or.inr ic)
  have h8 := adj_ne cz; have h9 := adj_ne dz
  have k1 : c ≠ r := fun q => by rw [q] at Bc; omega
  have k2 : d ≠ r := fun q => by rw [q] at Bd; omega
  have k3 : c ≠ v := fun q => by rw [q] at Bc; omega
  have k4 : d ≠ v := fun q => by rw [q] at Bd; omega
  have k5 : c ≠ t := fun q => by rw [q] at Bc; omega
  have k6 : d ≠ t := fun q => by rw [q] at Bd; omega
  have g1 := h1.symm; have g2 := h2.symm; have g3 := h3.symm; have g4 := h4.symm
  have g5 := h5.symm; have g6 := h6.symm; have g7 := h7.symm; have g8 := h8.symm
  have g9 := h9.symm; have j1 := k1.symm; have j2 := k2.symm; have j3 := k3.symm
  have j4 := k4.symm; have j5 := k5.symm; have j6 := k6.symm; have dc := cd.symm
  have xc := hc.symm; have xd := hd.symm; have xz := zx.symm; have zv := vz.symm
  have zt := tz.symm
  obtain ⟨l,K⟩ := wd.lane xd
  obtain ⟨n,N⟩ := (L.tw ic.2).lane xc
  obtain ⟨k,M⟩ := (L.clean way).lane h7
  have le := K.ends xd; have ls := K.start; have lt := K.stop
  have ne := N.ends xc; have ns := N.start; have nt := N.stop
  have me := M.ends h7; have ms := M.start; have mt := M.stop
  have off : ∀ {u}, u ≠ x → B u = 0 → ¬ Tw G A B x u := fun ux u0 q =>
    q.elim ux (fun q => by omega)
  have odd : ∀ {u}, B u = 0 → ¬ (Od B u ∧ u ≠ x ∧ ¬ Hit G B x u) := fun u0 q => by
    have := q.1; unfold Od at this; omega
  have lv := K.off g2 j4 (fun q => off g2 Bv q.1); have lt' := K.off g5 j6 (fun q => off g5 Bt q.1)
  have lz := K.off zx g9 (fun q => off zx bz q.1); have lr := K.off g1 j2 (fun q => off g1 br q.1)
  have lc := K.off hc cd (fun q => q.2.1 rfl)
  have nv := N.off g2 j3 (off g2 Bv); have nt' := N.off g5 j5 (off g5 Bt)
  have nz := N.off zx g8 (off zx bz); have nr := N.off g1 j1 (off g1 br)
  have mv := M.off vz h6 (odd Bv); have mt' := M.off tz h4 (odd Bt)
  have mx := M.off xz h1 (fun q => q.2.1 rfl)
  have mc := M.off h8 k1 (fun q => q.2.2 ic); have md := M.off h9 k2 (fun q => q.2.2 id)
  have rl := K.stop_row g1 (fun q => off g1 br q.1); have rn := N.stop_row g1 (off g1 br)
  have rm := M.stop_row g7 (odd br)
  have nd := N.mid hd dc
  refine L.s.no (m0:=n)
    (m1:=addArcs (addArcs (addArcs (addArcs (addArcs (addArcs l k) (arc c z 1)) (arc d z 1))
      (arc x v 4)) (arc v t 2)) (arc t r 1))
    ⟨N.adj,add_adj (add_adj (add_adj (add_adj (add_adj (add_adj K.adj M.adj) (arc_adj cz))
      (arc_adj dz)) (arc_adj a)) (arc_adj b)) (arc_adj e),rn,
     add_stop (add_stop (add_stop (add_stop (add_stop (add_stop rl rm) (arc_stop j1))
      (arc_stop j2)) (arc_stop g1)) (arc_stop g6)) (arc_stop g4),?_,?_,?_⟩
  · fsum; ffin
  all_goals
    intro u ur
    fsum
    rcases Classical.em (u = x) with h | h
    · subst h; ffin
    rcases Classical.em (u = v) with h | h
    · subst h; ffin
    rcases Classical.em (u = t) with h | h
    · subst h; ffin
    rcases Classical.em (u = z) with h | h
    · subst h; ffin
    rcases Classical.em (u = c) with h | h
    · subst h; ffin
    rcases Classical.em (u = d) with h | h
    · subst h; ffin
    have q := K.mid (c:=u) (by assumption) (by assumption)
    have q1 := N.mid (c:=u) (by assumption) (by assumption)
    have q2 := M.mid (c:=u) (by assumption) ur
    have ux : u ≠ x := by assumption
    have full : Tw G A B x u → A u = 1 ∧ B u = 1 ∧ outOf G k u = 0 := by
      intro i
      rcases i with i | ⟨i,j,hu⟩
      · exact absurd i ux
      · exact ⟨i,j,Nat.eq_zero_of_not_pos fun o => (q2.2.2 o).2.2 hu⟩
    have u1 : 0 < outOf G l u → A u = 1 ∧ B u = 1 ∧ outOf G k u = 0 := fun o => full (q.2.2 o).1
    have u2 : 0 < outOf G n u → A u = 1 ∧ B u = 1 ∧ outOf G k u = 0 := fun o => full (q1.2.2 o)
    have u3 : 0 < outOf G k u → B u % 2 = 1 := fun o => (q2.2.2 o).1
    simp only [*,if_false]
    by_cases o : 0 < outOf G l u
    · have := u1 o; omega
    by_cases o1 : 0 < outOf G n u
    · have := u2 o1; omega
    by_cases o2 : 0 < outOf G k u
    · have := u3 o2; omega
    · omega

/-- **One door.** An exit has at most one reached neighbour. -/
theorem one_door (d : Within G r) (Ax : A x = 1) (Bx : B x = 13) {z c c' : V} (zx : z ≠ x)
    (ez : B z % 2 = 0) (way : Way G (Od B) r z) (hc : c ≠ x) (hc' : c' ≠ x)
    (ic : Hit G B x c) (ic' : Hit G B x c') (cz : G.adj c z) (cz' : G.adj c' z) : c = c' := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨v,t,a,b,e⟩ := path_three d L.xr L.far1 (fun _ a => L.far2 a)
  have bz : B z = 0 := by have := L.low zx; omega
  have ap := L.apart a b e hc.symm ic.1 ic.2
  have vz : v ≠ z := fun q => ap.1 (by rw [q]; exact cz)
  have tz : t ≠ z := fun q => ap.2 (by rw [q]; exact cz)
  rcases (L.tw ic.2).first (d:=c') with w | w
  · refine L.two_doors Ax Bx a b e zx vz tz bz way (Ne.symm ne) hc' hc ic' ic cz' cz ?_
    exact w.mono (fun _ q => ⟨q.1,q.2.2,q.2.1⟩)
  · exact L.two_doors Ax Bx a b e zx vz tz bz way ne hc hc' ic ic' cz cz' w
end Lone
end Seven
#print axioms Seven.Lone.one_door
