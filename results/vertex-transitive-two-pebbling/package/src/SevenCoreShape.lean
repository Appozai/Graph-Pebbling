import SevenCoreLine

/-! # The two shapes of a single pile -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- With at most four even sites, the root and `y` among them, three others are not distinct. -/
theorem evens {B : Board V} (four : evenCount G B ≤ 4) {y a b c : V} (br : B r % 2 = 0)
    (yr : y ≠ r) (y0 : B y % 2 = 0) (ar : a ≠ r) (ay : a ≠ y) (a0 : B a % 2 = 0)
    (cr : b ≠ r) (cy : b ≠ y) (b0 : B b % 2 = 0) (dr : c ≠ r) (dy : c ≠ y) (c0 : B c % 2 = 0) :
    a = b ∨ a = c ∨ b = c := by
  apply Classical.byContradiction
  intro no
  have ab : a ≠ b := fun e => no (Or.inl e)
  have ac : a ≠ c := fun e => no (Or.inr (Or.inl e))
  have bc : b ≠ c := fun e => no (Or.inr (Or.inr e))
  let S : Board V := addBoard (addBoard (addBoard (addBoard (single r 1) (single y 1)) (single a 1))
    (single b 1)) (single c 1)
  have m : mass G S = 5 := by simp only [S,mass_add,mass_single]
  have le : mass G S ≤ evenCount G B := total_le_total (fun v _ => by
    simp only [S,addBoard,single]
    have h1 := yr.symm; have h2 := ar.symm; have h3 := ay.symm; have h4 := cr.symm
    have h5 := cy.symm; have h6 := dr.symm; have h7 := dy.symm; have h8 := ab.symm
    have h9 := ac.symm; have h10 := bc.symm
    rcases Classical.em (v = r) with h | h
    · subst h; ffin
    rcases Classical.em (v = y) with h | h
    · subst h; ffin
    rcases Classical.em (v = a) with h | h
    · subst h; ffin
    rcases Classical.em (v = b) with h | h
    · subst h; ffin
    rcases Classical.em (v = c) with h | h
    · subst h; ffin
    simp only [*,if_false]; omega)
  omega

theorem two_out {m : Arcs V} {u b c : V} (h : 0 < m u b) (k : 0 < m u c) (ne : c ≠ b) :
    2 ≤ outOf G m u := by
  have le : ∀ s t, addArcs (arc u b 1) (arc u c 1) s t ≤ m s t := by
    intro s t
    have q := arc_le (k:=1) h s t
    have q' := arc_le (k:=1) k s t
    unfold addArcs
    by_cases z : 0 < arc u b 1 s t
    · have : arc u c 1 s t = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro z'
        exact ne ((arc_pos z').2.symm.trans (arc_pos z).2)
      omega
    · omega
  have := out_minus (G:=G) le u
  rw [outOf_addArcs,out_arc,out_arc,if_pos rfl] at this
  omega

variable {A B : Board V} {p : Nat} {x y w u v : V} {m : Arcs V}

/-- `y` is next to a doubly empty neighbour of the root. -/
structure Shape1 (G : Graph V) (r : V) (A B : Board V) (y w : V) : Prop where
  yw : G.adj y w
  wr : G.adj w r
  a0 : A w = 0
  b0 : B w = 0

/-- `y - u - w - r` with `u` doubly empty and one receiver pebble on `w`. -/
structure Shape2 (G : Graph V) (r : V) (A B : Board V) (y u w : V) : Prop where
  yu : G.adj y u
  uw : G.adj u w
  wr : G.adj w r
  au : A u = 0
  bu : B u = 0
  aw : A w = 1
  bw : B w = 0

theorem Pile.root_far (P : Pile G r A B p x y) : ¬ G.adj x r := fun a =>
  two_at_root P.s.bad P.s.br (by have := P.lo; omega) (by have := P.lo; omega) a a
    (Or.inr (by have := P.lo; omega))

theorem Pile.void (P : Pile G r A B p x y) (yw : G.adj y w) (wr : G.adj w r) (e : B w % 2 = 0) :
    Shape1 G r A B y w := by
  have xr := P.xr; have xy := P.xy; have yr := P.t.yr; have y0 := P.t.y0; have lo := P.lo
  have wx : w ≠ x := fun q => P.root_far (by rw [← q]; exact wr)
  have b0 : B w = 0 := by have := P.low wx; omega
  refine ⟨yw,wr,?_,b0⟩
  apply Classical.byContradiction
  intro na
  have aw : A w = 1 := by have := P.one w; omega
  have wy : w ≠ y := fun q => G.irrefl w (by rw [← q] at yw; exact yw)
  have wr' : w ≠ r := fun q => G.irrefl w (by rw [← q] at wr; exact wr)
  have h1 := xr.symm; have h2 := xy.symm; have h3 := yr.symm; have h4 := wx.symm
  have h5 := wy.symm; have h6 := wr'.symm
  refine P.s.no (m0:=addArcs (arc y w 1) (arc w r 1)) (m1:=arc x y 4)
    ⟨add_adj (arc_adj yw) (arc_adj wr),arc_adj P.axy,add_stop (arc_stop h3) (arc_stop h6),
      arc_stop h1,?_,?_,?_⟩
  · fsum; ffin
  all_goals
    intro v vr
    fsum
    rcases Classical.em (v = x) with h | h
    · subst h; ffin
    rcases Classical.em (v = y) with h' | h'
    · subst h'; ffin
    rcases Classical.em (v = w) with h' | h'
    · subst h'; ffin
    ffin

/-- `y` has a single target `u`, not next to the root: then `u` is doubly empty. -/
theorem Lined.mid_void (L : Lined G r A B x y m) (P : Pile G r A B p x y) (yu : m y u = 2)
    (iu : into G m u = 2) (ou : 1 ≤ outOf G m u) (bu : B u = 0) : A u = 0 := by
  apply Classical.byContradiction
  intro na
  have lo := P.lo; have hi := P.hi; have yr := P.t.yr; have xy := P.xy; have xr := P.xr
  have y0 := P.t.y0; have au := P.one u
  have a := L.f.adj y u (by omega)
  have ux : u ≠ x := fun e => by rw [e] at bu; omega
  have uy : u ≠ y := fun e => G.irrefl u (by rw [← e] at a; exact a)
  have ur : u ≠ r := fun e => by rw [e] at a; exact P.far a
  have le : ∀ c d, addArcs (arc x y 1) (arc y u 1) c d ≤ m c d := by
    intro c d
    have q := arc_le (k:=1) (m:=m) (u:=x) (w:=y) (by have := L.tx; omega) c d
    have q' := arc_le (k:=1) (m:=m) (u:=y) (w:=u) (by omega) c d
    unfold addArcs
    by_cases k : 0 < arc x y 1 c d
    · have : arc y u 1 c d = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro k'
        exact xy ((arc_pos k).1.symm.trans (arc_pos k').1)
      omega
    · omega
  refine P.s.no (m0:=minus m (addArcs (arc x y 1) (arc y u 1))) (m1:=none2)
    ⟨?_,none_adj,?_,none_stop,?_,?_,?_⟩
  · intro c d q; exact L.f.adj c d (by unfold minus at q; omega)
  · intro b; have := L.f.stop b; unfold minus; omega
  · have := L.f.hit
    have i := into_minus (G:=G) le r
    fsumat
    simp only [if_neg yr.symm,if_neg ur.symm] at *
    omega
  all_goals
    intro v vr
    have b := L.f.bal v vr
    have o := out_minus (G:=G) le v
    have i := into_minus (G:=G) le v
    fsum
    simp only [outOf_addArcs,into_addArcs,out_arc,into_arc] at o i
    by_cases e : v = x
    · subst e
      simp only [if_true,if_neg xy,if_neg ux.symm] at *; omega
    by_cases e' : v = y
    · subst e'
      have := L.oy; have := L.iy; have := L.ty
      simp only [if_true,if_neg e,if_neg uy.symm] at *; omega
    by_cases e'' : v = u
    · subst e''
      simp only [if_true,if_neg e,if_neg e'] at *; omega
    simp only [if_neg e,if_neg e',if_neg e''] at *; omega

/-- **Third step.** If `y` has a single target `u`, the flow leaves `u` to an even site. -/
theorem Lined.even_mid (L : Lined G r A B x y m) (P : Pile G r A B p x y) (yu : m y u = 2)
    (iu : into G m u = 2) (ou : outOf G m u = 1) (bu : B u = 0) (au : A u = 0) {b : V}
    (h : 0 < m u b) (br : b ≠ r) : B b % 2 = 0 := by
  apply Classical.byContradiction
  intro odd
  have lo := P.lo; have hi := P.hi; have yr := P.t.yr; have xy := P.xy; have xr := P.xr
  have y0 := P.t.y0
  have a := L.f.adj y u (by omega)
  have a' := L.f.adj u b h
  have ux : u ≠ x := fun e => by rw [e] at bu; omega
  have uy : u ≠ y := fun e => G.irrefl u (by rw [← e] at a; exact a)
  have ur : u ≠ r := fun e => by rw [e] at a; exact P.far a
  have by' : b ≠ y := fun e => by rw [e,y0] at odd; exact odd rfl
  have bu' : b ≠ u := fun e => by rw [e,bu] at odd; exact odd rfl
  have bx : b ≠ x := fun e => by
    rw [e] at h
    exact PathTo.irrefl L.f.src (.step (show 0 < m x y by have := L.tx; omega)
      (.step (show 0 < m y u by omega) (.edge h)))
  have le : ∀ c d, addArcs (addArcs (arc x y (m x y)) (arc y u 2)) (arc u b 1) c d ≤ m c d := by
    intro c d
    have q := arc_le (k:=m x y) (m:=m) (u:=x) (w:=y) (Nat.le_refl _) c d
    have q' := arc_le (k:=2) (m:=m) (u:=y) (w:=u) (by omega) c d
    have q'' := arc_le (k:=1) h c d
    unfold addArcs
    unfold arc at *
    by_cases k : c = x ∧ d = y
    · have k1 : ¬ (c = y ∧ d = u) := fun z => xy (k.1.symm.trans z.1)
      have k2 : ¬ (c = u ∧ d = b) := fun z => ux (z.1.symm.trans k.1)
      rw [if_neg k1,if_neg k2]; omega
    by_cases k1 : c = y ∧ d = u
    · have k2 : ¬ (c = u ∧ d = b) := fun z => uy (z.1.symm.trans k1.1)
      rw [if_neg k,if_neg k2]; omega
    rw [if_neg k,if_neg k1]; omega
  refine P.s.no (m0:=minus m (addArcs (addArcs (arc x y (m x y)) (arc y u 2)) (arc u b 1)))
    (m1:=addArcs (addArcs (arc x y 4) (arc y u 2)) (arc u b 1)) ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro c d q; exact L.f.adj c d (by unfold minus at q; omega)
  · exact add_adj (add_adj (arc_adj P.axy) (arc_adj a)) (arc_adj a')
  · intro b; have := L.f.stop b; unfold minus; omega
  · exact add_stop (add_stop (arc_stop xr.symm) (arc_stop yr.symm)) (arc_stop ur.symm)
  · have := L.f.hit
    have i := into_minus (G:=G) le r
    fsumat
    simp only [if_neg yr.symm,if_neg ur.symm,if_neg br.symm] at *
    omega
  all_goals
    intro v vr
    have b1 := L.f.bal v vr
    have o := out_minus (G:=G) le v
    have i := into_minus (G:=G) le v
    fsum
    simp only [outOf_addArcs,into_addArcs,out_arc,into_arc] at o i
    by_cases e : v = x
    · subst e
      have := L.ox
      simp only [if_true,if_neg xy,if_neg ux.symm,if_neg bx.symm] at *; omega
    by_cases e' : v = y
    · subst e'
      have := L.oy; have := L.iy; have := L.ty
      simp only [if_true,if_neg e,if_neg uy.symm,if_neg by'.symm] at *; omega
    by_cases e'' : v = u
    · subst e''
      simp only [if_true,if_neg e,if_neg e',if_neg bu'.symm] at *; omega
    by_cases e3 : v = b
    · subst e3
      simp only [if_true,if_neg e,if_neg e',if_neg e''] at *; omega
    simp only [if_neg e,if_neg e',if_neg e'',if_neg e3] at *; omega

/-- **Shapes.** -/
theorem Pile.shape (P : Pile G r A B p x y) (four : evenCount G B ≤ 4) {w0 : V}
    (wr : G.adj w0 r) (we : B w0 % 2 = 0) :
    (∃ w, Shape1 G r A B y w) ∨ ∃ u, Shape2 G r A B y u w0 := by
  by_cases c : ∃ w, G.adj w r ∧ B w % 2 = 0 ∧ G.adj y w
  · obtain ⟨w,a,b,e⟩ := c
    exact Or.inl ⟨w,P.void e a b⟩
  right
  have lo := P.lo; have hi := P.hi; have yr := P.t.yr; have xy := P.xy; have xr := P.xr
  have y0 := P.t.y0
  have br : B r % 2 = 0 := by rw [P.s.br]
  have ey : B y % 2 = 0 := by rw [y0]
  have w0r : w0 ≠ r := fun e => G.irrefl w0 (by rw [← e] at wr; exact wr)
  have w0y : w0 ≠ y := fun e => P.far (by rw [← e]; exact wr)
  have w0x : w0 ≠ x := fun e => P.root_far (by rw [← e]; exact wr)
  obtain ⟨m,L⟩ := P.lined
  have pxy : 0 < m x y := by have := L.tx; omega
  have tgt : ∀ b, 0 < m y b → B b % 2 = 0 ∧ b ≠ r ∧ b ≠ y ∧ b ≠ w0 ∧ b ≠ x := by
    intro b hb
    have ab := L.f.adj y b hb
    have eb := L.even P hb
    refine ⟨eb,?_,?_,?_,?_⟩
    · intro e; rw [e] at ab; exact P.far ab
    · intro e; exact G.irrefl b (by rw [← e] at ab; exact ab)
    · intro e; exact c ⟨w0,wr,we,by rw [← e]; exact ab⟩
    · intro e; rw [e] at hb; exact PathTo.irrefl L.f.src (.step pxy (.edge hb))
  obtain ⟨u,hu⟩ := of_out (G:=G) (m:=m) (a:=y) (by have := L.oy; omega)
  obtain ⟨eu,ur,uy,uw,ux⟩ := tgt u hu
  have only : ∀ b, 0 < m y b → b = u := by
    intro b hb
    obtain ⟨eb,br',by',bw,bx⟩ := tgt b hb
    rcases evens four br yr ey br' by' eb ur uy eu w0r w0y we with e | e | e
    · exact e
    · exact absurd e bw
    · exact absurd e uw
  have yu : m y u = 2 := by rw [← out_only (G:=G) only]; exact L.oy
  have bu : B u = 0 := by have := P.low ux; omega
  have zero : ∀ c, 0 < outOf G m c → into G m c = 0 → c = x := by
    intro c hc z
    obtain ⟨d,hd⟩ := of_out hc
    exact P.uniq c (L.f.source P.one (by omega) (.edge hd) z).1
  have iu : into G m u = 2 := by
    rw [into_only (x:=y),yu]
    intro c hc
    have oc := Nat.lt_of_lt_of_le hc (le_out (G:=G) m c u)
    by_cases z : into G m c = 0
    · rw [zero c oc z] at hc; exact absurd (L.only u hc) uy
    rcases (L.sole c (by omega)).via L.only with e | e
    · exact e
    rcases e.via only with e | e
    · rw [e] at hc; exact absurd (.edge hc) (PathTo.irrefl L.f.src)
    · exact absurd (e.trans (.edge hc)) (PathTo.irrefl L.f.src)
  have ur' : PathTo m u r := by
    rcases (L.sole r (by have := L.f.hit; omega)).via L.only with e | e
    · exact absurd e.symm yr
    rcases e.via only with e | e
    · exact absurd e.symm ur
    · exact e
  have ou := ur'.out_pos (G:=G)
  have au := L.mid_void P yu iu ou bu
  have ou1 : outOf G m u = 1 := by
    have := L.f.bal u ur
    rw [au,bu,if_neg ux,iu] at this; omega
  obtain ⟨b,hb⟩ := of_out ou
  have ab := L.f.adj u b hb
  have br' : b ≠ r := fun e => c ⟨u,by rw [← e]; exact ab,eu,L.f.adj y u hu⟩
  have eb := L.even_mid P yu iu ou1 bu au hb br'
  have bu' : b ≠ u := fun e => G.irrefl b (by rw [← e] at ab; exact ab)
  have by' : b ≠ y := fun e => by
    rw [e] at hb; exact PathTo.irrefl L.f.src (.step hu (.edge hb))
  have bw : b = w0 := by
    rcases evens four br yr ey br' by' eb ur uy eu w0r w0y we with e | e | e
    · exact absurd e bu'
    · exact e
    · exact absurd e uw
  subst bw
  have onlyb : ∀ c, 0 < m u c → c = b := by
    intro c hc
    apply Classical.byContradiction
    intro ne
    have := two_out (G:=G) hb hc ne; omega
  have ib : into G m b = m u b := by
    apply into_only
    intro c hc
    have oc := Nat.lt_of_lt_of_le hc (le_out (G:=G) m c b)
    by_cases z : into G m c = 0
    · rw [zero c oc z] at hc; exact absurd (L.only b hc) by'
    rcases (L.sole c (by omega)).via L.only with e | e
    · rw [e] at hc; exact absurd (only b hc) bu'
    rcases e.via only with e | e
    · exact e
    rcases e.via onlyb with e | e
    · rw [e] at hc; exact absurd (.edge hc) (PathTo.irrefl L.f.src)
    · exact absurd (e.trans (.edge hc)) (PathTo.irrefl L.f.src)
  have obr : PathTo m b r := by
    rcases ur'.via onlyb with e | e
    · exact absurd e.symm br'
    · exact e
  have ob := obr.out_pos (G:=G)
  have bb : B b = 0 := by have := P.low w0x; omega
  have q := L.f.bal b br'
  have := le_out (G:=G) m u b
  rw [bb,if_neg w0x,ib] at q
  exact ⟨u,⟨L.f.adj y u hu,ab,wr,au,bu,by have := P.one b; omega,bb⟩⟩
end Seven
