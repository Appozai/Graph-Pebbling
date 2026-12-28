import SevenPileShut

/-! # No loss of `Core` has all six donor pairs on one site -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V} {p : Nat} {x : V}

/-- An exit `z` and its reached neighbour `c`. -/
structure Door (G : Graph V) (r : V) (A B : Board V) (x z c : V) : Prop where
  zr : z ≠ r
  ez : B z % 2 = 0
  void : A z = 0 ∧ B z = 0
  out : Way G (Od B) r z
  hit : Hit G B x c
  cx : c ≠ x
  adj : G.adj c z

namespace Lone
variable (L : Lone G r A B p x)
include L

/-- The exit that avoids `q`, with its door. -/
theorem door_past (d : Within G r) (Bx : B x = 13) (h : p + 7 ≤ mass G B) {q : V} (qx : q ≠ x) :
    ∃ y c, Door G r A B x y c ∧ c ≠ q ∧ Way G (Sq B x q) y x ∧ Way G (Sq B x q) r y := by
  obtain ⟨v,t,a,b,e⟩ := path_three d L.xr L.far1 (fun _ a => L.far2 a)
  obtain ⟨y,yr,ey,w,w'⟩ := L.exit_past d Bx h qx
  have o : Way G (Od B) r y := w'.mono fun _ h => h.1.1
  have o' : Way G (Od B) y x := w.mono fun _ h => h.1.1
  have yx : y ≠ x := fun q => by rw [q,Bx] at ey; omega
  rcases w.last with xy | ⟨c,sc,wc,cy⟩
  · exact absurd o (L.no_exit a b e xy ey)
  · exact ⟨y,c,⟨yr,ey,L.exit_void a b e yx ey o' o,o,⟨sc.1.1,wc.mono fun _ h => h.1.1⟩,sc.1.2,cy⟩,
      sc.2,w,w'⟩

/-- Doors determine the exit. -/
theorem door_ne (d : Within G r) (Ax : A x = 1) (Bx : B x = 13) {z c z' c' : V}
    (D : Door G r A B x z c) (D' : Door G r A B x z' c') (ne : c' ≠ c) : z' ≠ z := by
  intro e
  subst e
  have zx : z' ≠ x := fun q => by have := D.ez; rw [q,Bx] at this; omega
  exact ne (L.one_door d Ax Bx zx D.ez D.out D'.cx D.cx D'.hit D.hit D'.adj D.adj)

/-- **A door is next to the pile**, if the exit can be reached without the other door. -/
theorem beside (d : Within G r) (Ax : A x = 1) (Bx : B x = 13) {z c z' c' : V}
    (D : Door G r A B x z c) (D' : Door G r A B x z' c')
    (all : ∀ w h, G.adj h w → Hit G B x h → h ≠ x → B w % 2 = 0 → w ≠ r → w = z ∨ w = z')
    (w : Way G (Sq B x c') z x) : G.adj x c := by
  obtain ⟨v,t,a,b,e⟩ := path_three d L.xr L.far1 (fun _ a => L.far2 a)
  have zx : z ≠ x := fun q => by have := D.ez; rw [q,Bx] at this; omega
  have zx' : z' ≠ x := fun q => by have := D'.ez; rw [q,Bx] at this; omega
  have oz : Way G (Od B) z x := w.mono fun _ h => h.1.1
  cases w with
  | edge h => exact absurd D.out (L.no_exit a b e h D.ez)
  | @step _ h xh sh _ =>
    have hx := sh.1.2
    have ih : Hit G B x h := ⟨sh.1.1,Way.edge xh⟩
    have big := L.big
    have fh := lone_full L.s L.one L.uniq (by omega) hx.symm ih.1 ih.2
    have br := L.s.br
    obtain ⟨w,y,hw,wy,yr⟩ := path_three d (x:=h) (fun q => by rw [q] at fh; omega)
      (fun q => L.no_way_out (Way.edge q) (Or.inr ih))
      (fun t' q q' => by have := (L.path_void xh q q').1; omega)
    have wx : w ≠ x := fun q => L.far2 (q ▸ wy) yr
    have wr : w ≠ r := fun q => L.no_way_out (Way.edge (q ▸ hw)) (Or.inr ih)
    by_cases ow : B w % 2 = 1
    · have iw : Hit G B x w := ⟨ow,Way.step xh ih.1 (Way.edge hw)⟩
      have fw := lone_full L.s L.one L.uniq (by omega) wx.symm iw.1 iw.2
      have ey : B y % 2 = 0 := by
        by_cases oy : B y % 2 = 1
        · exact absurd (Or.inr ⟨oy,iw.2.snoc iw.1 wy⟩) (L.no_way_out (Way.edge yr))
        · omega
      have yx : y ≠ x := fun q => by rw [q,Bx] at ey; omega
      exact (L.near_exit Ax Bx xh hw wy yr fh fw
        (L.exit_void a b e yx ey (iw.2.snoc iw.1 wy) (Way.edge yr))).elim
    · rcases all w h hw ih hx (by omega) wr with e | e
      · subst e
        have := L.one_door d Ax Bx zx D.ez D.out hx D.cx ih D.hit hw D.adj
        rw [← this]; exact xh
      · subst e
        exact absurd (L.one_door d Ax Bx zx' D'.ez D'.out hx D'.cx ih D'.hit hw D'.adj) sh.2

/-- Two exits whose doors are next to the pile, with disjoint ways out, win. -/
theorem two_exits (Ax : A x = 1) (Bx : B x = 13) {z c z' c' : V} (D : Door G r A B x z c)
    (D' : Door G r A B x z' c') (zz : z ≠ z') (cc : c ≠ c') (xc : G.adj x c) (xc' : G.adj x c')
    (f : Fork G (fun u => Od B u ∧ u ≠ x) z z' r) : False := by
  obtain ⟨P,Q,wp,wq,dis,iP,iQ,_,_⟩ := f
  have big := L.big; have br := L.s.br
  have full : ∀ {c}, Hit G B x c → c ≠ x → A c = 1 ∧ B c = 1 := fun i n =>
    lone_full L.s L.one L.uniq (by omega) n.symm i.1 i.2
  obtain ⟨Ac,Bc⟩ := full D.hit D.cx; obtain ⟨Ac',Bc'⟩ := full D'.hit D'.cx
  obtain ⟨Az,Bz⟩ := D.void; obtain ⟨Az',Bz'⟩ := D'.void
  have h1 := L.xr; have h2 := D.cx; have h3 := D'.cx; have h4 := adj_ne D.adj
  have h5 := adj_ne D'.adj; have h6 := D.zr; have h7 := D'.zr
  have h8 : c ≠ z' := fun q => by rw [q] at Bc; omega
  have h9 : c' ≠ z := fun q => by rw [q] at Bc'; omega
  have k1 : c ≠ r := fun q => by rw [q] at Bc; omega
  have k2 : c' ≠ r := fun q => by rw [q] at Bc'; omega
  have k3 : x ≠ z := fun q => by rw [q] at Bx; omega
  have k4 : x ≠ z' := fun q => by rw [q] at Bx; omega
  have g1 := h1.symm; have g2 := h2.symm; have g3 := h3.symm; have g4 := h4.symm
  have g5 := h5.symm; have g6 := h6.symm; have g7 := h7.symm; have g8 := h8.symm
  have g9 := h9.symm; have j1 := k1.symm; have j2 := k2.symm; have j3 := k3.symm
  have j4 := k4.symm; have zz' := zz.symm; have cc' := cc.symm
  obtain ⟨l,K⟩ := wp.rev.keep.lane h6
  obtain ⟨n,N⟩ := wq.rev.keep.lane h7
  have le := K.ends h6; have ls := K.start; have lt := K.stop
  have ne := N.ends h7; have ns := N.start; have nt := N.stop
  have wP : ∀ u, P u ∧ Way G P r u → Od B u ∧ u ≠ x ∧ ¬ Hit G B x u := fun u h =>
    ⟨(iP u h.1).1,(iP u h.1).2,fun i => L.no_way_out (h.2.mono fun c q => (iP c q).1) (Or.inr i)⟩
  have wQ : ∀ u, Q u ∧ Way G Q r u → Od B u ∧ u ≠ x ∧ ¬ Hit G B x u := fun u h =>
    ⟨(iQ u h.1).1,(iQ u h.1).2,fun i => L.no_way_out (h.2.mono fun c q => (iQ c q).1) (Or.inr i)⟩
  have even : ∀ {u}, B u = 0 → ¬ Od B u := fun h q => by unfold Od at q; omega
  have lx := K.off k3 h1 (fun q => (wP _ q).2.1 rfl)
  have lc := K.off h4 k1 (fun q => (wP _ q).2.2 D.hit)
  have lc' := K.off h9 k2 (fun q => (wP _ q).2.2 D'.hit)
  have lz := K.off zz' h7 (fun q => even Bz' (wP _ q).1)
  have nx := N.off k4 h1 (fun q => (wQ _ q).2.1 rfl)
  have nc := N.off h8 k1 (fun q => (wQ _ q).2.2 D.hit)
  have nc' := N.off h5 k2 (fun q => (wQ _ q).2.2 D'.hit)
  have nz := N.off zz h6 (fun q => even Bz (wQ _ q).1)
  have rl := K.stop_row g6 (fun q => even br (wP _ q).1)
  have rn := N.stop_row g7 (fun q => even br (wQ _ q).1)
  refine L.s.no (m0:=none2)
    (m1:=addArcs (addArcs (addArcs (addArcs (addArcs l n) (arc x c 3)) (arc c z 2)) (arc x c' 3))
      (arc c' z' 2))
    ⟨none_adj,add_adj (add_adj (add_adj (add_adj (add_adj K.adj N.adj) (arc_adj xc))
      (arc_adj D.adj)) (arc_adj xc')) (arc_adj D'.adj),none_stop,
     add_stop (add_stop (add_stop (add_stop (add_stop rl rn) (arc_stop g1)) (arc_stop j1))
      (arc_stop g1)) (arc_stop j2),?_,?_,?_⟩
  · fsum; ffin
  all_goals
    intro u ur
    fsum
    rcases Classical.em (u = x) with h | h
    · subst h; ffin
    rcases Classical.em (u = c) with h | h
    · subst h; ffin
    rcases Classical.em (u = c') with h | h
    · subst h; ffin
    rcases Classical.em (u = z) with h | h
    · subst h; ffin
    rcases Classical.em (u = z') with h | h
    · subst h; ffin
    have q := K.mid (c:=u) (by assumption) ur
    have q' := N.mid (c:=u) (by assumption) ur
    have o : 0 < outOf G l u → B u % 2 = 1 ∧ outOf G n u = 0 := fun o =>
      ⟨(wP u (q.2.2 o)).1,Nat.eq_zero_of_not_pos fun o' => dis u (q.2.2 o).1 (q'.2.2 o').1⟩
    have o' : 0 < outOf G n u → B u % 2 = 1 := fun o => (wQ u (q'.2.2 o)).1
    simp only [*,if_false]
    by_cases i : 0 < outOf G l u
    · have := o i; omega
    by_cases i' : 0 < outOf G n u
    · have := o' i'; omega
    · omega

/-- **One pile is impossible.** -/
theorem shut (d : Within G r) (Ax : A x = 1) (Bx : B x = 13) (h : p + 7 ≤ mass G B)
    (five : evenCount G B ≤ 5) : False := by
  obtain ⟨v,t,a,b,e⟩ := path_three d L.xr L.far1 (fun _ a => L.far2 a)
  obtain ⟨⟨Av,Bv⟩,At,Bt⟩ := L.path_void a b e
  have br := L.s.br
  obtain ⟨z,c,D,_,_,_⟩ := L.door_past d Bx h (q:=r) L.xr.symm
  obtain ⟨z',c',D',cc,w1,w2⟩ := L.door_past d Bx h D.cx
  have zz := L.door_ne d Ax Bx D D' cc
  -- an even site next to a reached site is one of the two exits
  have all : ∀ w h, G.adj h w → Hit G B x h → h ≠ x → B w % 2 = 0 → w ≠ r → w = z ∨ w = z' := by
    intro w h hw ih hx ew wr
    have ap := L.apart a b e hx.symm ih.1 ih.2
    have az := L.apart a b e D.cx.symm D.hit.1 D.hit.2
    have az' := L.apart a b e D'.cx.symm D'.hit.1 D'.hit.2
    have vr : v ≠ r := fun q => L.far1 (q ▸ a)
    rcases five_even five (a:=r) (b:=v) (c:=t) (d:=z) (e:=z') (u:=w) (by omega) (by omega) (by omega)
      D.ez D'.ez ew vr.symm (adj_ne e).symm D.zr.symm D'.zr.symm (adj_ne b)
      (fun q => az.1 (q ▸ D.adj)) (fun q => az'.1 (q ▸ D'.adj)) (fun q => az.2 (q ▸ D.adj))
      (fun q => az'.2 (q ▸ D'.adj)) zz.symm with q | q | q | q | q
    · exact absurd q wr
    · exact absurd (q ▸ hw) ap.1
    · exact absurd (q ▸ hw) ap.2
    · exact Or.inl q
    · exact Or.inr q
  -- every exit is one of the two
  have pick : ∀ {y k}, Door G r A B x y k → y = z ∨ y = z' := fun E =>
    all _ _ E.adj E.hit E.cx E.ez E.zr
  -- the first exit again, now without the second door
  obtain ⟨y,k,E,kc,u1,u2⟩ := L.door_past d Bx h D'.cx
  have yz : y = z := (pick E).resolve_right (L.door_ne d Ax Bx D' E kc)
  subst yz
  have xc := L.beside d Ax Bx D D' all u1
  have xc' := L.beside d Ax Bx D' D (fun w h i j k l m => (all w h i j k l m).symm) w1
  refine L.two_exits Ax Bx D D' zz.symm cc.symm xc xc' ?_
  have nS : ∀ {u}, B u % 2 = 0 → ¬ (Od B u ∧ u ≠ x) := fun h q => by
    have := q.1; unfold Od at this; omega
  refine fork (nS D.ez) (nS D'.ez) D.zr.symm D'.zr.symm ?_
  intro q qr
  by_cases odd : B q % 2 = 1 ∧ q ≠ x
  · obtain ⟨y',k',F,_,_,f⟩ := L.door_past d Bx h odd.2
    have ne : y' ≠ q := fun i => by have := F.ez; rw [i] at this; omega
    rcases pick F with i | i
    · subst i; exact Or.inl ⟨ne,f.rev⟩
    · subst i; exact Or.inr ⟨ne,f.rev⟩
  · have ok : ∀ {k u}, Sq B x k u → (Od B u ∧ u ≠ x) ∧ u ≠ q := fun h =>
      ⟨h.1,fun i => odd (i ▸ h.1)⟩
    by_cases i : y = q
    · exact Or.inr ⟨fun j => zz (j.trans i.symm),w2.rev.mono fun _ h => ok h⟩
    · exact Or.inl ⟨i,u2.rev.mono fun _ h => ok h⟩
end Lone

/-- **No one-pile loss with six donor pairs.** -/
theorem six_needs_two_piles {c : Connected G} (d : Within G r) (hk : IsKConnected G 2)
    (below : GoalBelow G.order) (L : Left G c r A B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (six : pairSum G B = 6) :
    ¬ ∀ v, 2 ≤ B v → v = x := by
  intro uniq
  have q := lone_of_left d hk below L bad six uniq
  have ev := evenCount_add_oddCount G B
  have eB := mass_eq_two_pairSum_add_odd G B
  have pn := L.price
  have h1 : halfFloor B x ≤ pairSum G B := le_total_of_mem (f := halfFloor B) (G.complete x)
  have h2 : halfFloor B x = B x / 2 := rfl
  have five : evenCount G B = 5 := by rcases L.split with q | q <;> omega
  have f := q.facts d (by omega) (by omega)
  exact q.shut d f.recv f.load (by omega) (by omega)

/-- **The gap of `Core` now.** Five pairs around one empty site with a receiver pair, or six pairs on
    at least two sites. -/
def Core5 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → GoalBelow G.order →
    ∀ A B : Board V, Left G c r A B →
      (pairSum G B = 6 → ∀ x, ∃ v, 2 ≤ B v ∧ v ≠ x) →
      ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

theorem core3_iff_core5 : Core3 ↔ Core5 := by
  constructor
  · intro h V _ G c r d k below A B L _
    exact h V G c r d k below A B L
  · intro h V _ G c r d k below A B L sat
    refine h V G c r d k below A B L (fun six x => ?_) sat
    apply Classical.byContradiction
    intro no
    exact six_needs_two_piles (x:=x) d k below L sat.1 six
      (fun v q => Classical.byContradiction fun ne => no ⟨v,q,ne⟩)

theorem goal_of_dense_and_core5 (law : DenseTwoFold) (h : Core5) : Goal :=
  goal_of_dense_and_core3 law (core3_iff_core5.2 h)
end Seven
#print axioms Seven.Lone.shut
#print axioms Seven.six_needs_two_piles
#print axioms Seven.core3_iff_core5
#print axioms Seven.goal_of_dense_and_core5
