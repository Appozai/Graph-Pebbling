import SevenCoreShape

/-! # Around the pile

Every neighbour of `x` other than `y` is odd in both layers and next to the last even site. The
second shape is impossible, and in the first one the last even site is away from the root. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

theorem adj_ne {u v : V} (h : G.adj u v) : u ≠ v := fun e => G.irrefl u (by rw [← e] at h; exact h)

/-- In a 2-connected graph a site not next to `z` alone has another neighbour. -/
theorem other_nbr (hk : IsKConnected G 2) {x y z : V} (xy : x ≠ y) (zy : z ≠ y) (xz : x ≠ z) :
    ∃ v, G.adj x v ∧ v ≠ y := by
  have w := hk.2 [y] (by simp) x z (by simpa using xy) (by simpa using zy)
  cases w with
  | refl _ => exact absurd rfl xz
  | step _ a t =>
    refine ⟨_,a,?_⟩
    cases t with
    | refl h => simpa using h
    | step h _ _ => simpa using h

variable {A B : Board V} {p : Nat} {x y w u v : V} {m : Arcs V}

theorem Pile.parity (P : Pile G r A B p x y) :
    (B x ≤ 11 ∧ A x = 0 ∧ A y = 1) ∨ (12 ≤ B x ∧ A x = 1 ∧ A y = 0) := by
  obtain ⟨m,L⟩ := P.lined
  have := L.oy; have := L.ty; have := L.tx; have := P.lo; have := P.hi
  have := P.one x; have := P.one y; have := P.odd
  omega

/-- Neighbours of the pile other than `y` are odd in both layers. -/
theorem Pile.nbr (P : Pile G r A B p x y) (a : G.adj x v) (vy : v ≠ y) :
    v ≠ r ∧ v ≠ x ∧ B v = 1 ∧ A v = 1 := by
  have lo := P.lo; have hi := P.hi; have xr := P.xr
  have vx : v ≠ x := (adj_ne a).symm
  have od : B v % 2 = 1 := by
    apply Classical.byContradiction
    intro e
    exact vy (P.t.only x v (by omega) a (by omega))
  have vr : v ≠ r := fun e => by have := P.s.br; rw [e,this] at od; omega
  have bv : B v = 1 := by have := P.low vx; omega
  refine ⟨vr,vx,bv,?_⟩
  apply Classical.byContradiction
  intro na
  have av : A v = 0 := by have := P.one v; omega
  obtain ⟨m,f⟩ := P.s.flow vr
  have ix : into G m x = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro q
    obtain ⟨u,path,z⟩ := source_of_into f.src q
    have o := path.out_pos (G:=G)
    have ur : u ≠ r := fun e => by rw [e,no_out f.stop] at o; omega
    have b := f.bal u ur
    have := P.one u
    have uv : u ≠ v := fun e => by rw [e] at b o z; rw [if_pos rfl,av,bv,z] at b; omega
    rw [if_neg uv] at b
    have : u = x := P.uniq u (by omega)
    rw [this] at path; exact PathTo.irrefl f.src path
  have od' := P.odd
  refine P.s.no (m0:=m) (m1:=arc x v 1) ⟨f.adj,arc_adj a,f.stop,arc_stop xr.symm,?_,?_,?_⟩
  · have := f.hit; omega
  all_goals
    intro c cr
    have b := f.bal c cr
    fsum
    by_cases e : c = x
    · subst e
      simp only [if_true,if_neg vx.symm] at *; omega
    by_cases e' : c = v
    · subst e'
      simp only [if_true,if_neg e] at *; omega
    simp only [if_neg e,if_neg e'] at *; omega

theorem Pile.nbr_root (P : Pile G r A B p x y) (a : G.adj x v) (vy : v ≠ y) : ¬ G.adj v r := by
  intro b
  obtain ⟨vr,vx,bv,av⟩ := P.nbr a vy
  have lo := P.lo
  have h1 := P.xr.symm; have h2 := vr.symm; have h3 := vx.symm; have h0 := P.xr
  refine P.s.no (m0:=arc v r 1) (m1:=arc x v 1) ⟨arc_adj b,arc_adj a,arc_stop h2,arc_stop h1,?_,?_,?_⟩
  · fsum; ffin
  all_goals
    intro c cr
    fsum
    rcases Classical.em (c = x) with h | h
    · subst h; ffin
    rcases Classical.em (c = v) with h | h
    · subst h; ffin
    ffin

theorem Shape1.wx (S : Shape1 G r A B y w) (P : Pile G r A B p x y) : w ≠ x := fun e => by
  have a := S.b0; have := P.lo; rw [e] at a; omega

/-- In the first shape no neighbour of the pile touches `y`. -/
theorem Shape1.not_y (S : Shape1 G r A B y w) (P : Pile G r A B p x y) (a : G.adj x v)
    (vy : v ≠ y) : ¬ G.adj v y := by
  intro b
  obtain ⟨vr,vx,bv,av⟩ := P.nbr a vy
  have lo := P.lo; have hi := P.hi; have pa := P.parity; have y0 := P.t.y0
  have h1 := P.xr; have h2 := P.xy; have h3 := P.t.yr; have h4 := S.wx P
  have h5 := adj_ne S.yw; have h6 := adj_ne S.wr; have a0 := S.a0; have b0 := S.b0
  have h7 : v ≠ w := fun e => by rw [e,b0] at bv; omega
  have g1 := h1.symm; have g2 := h2.symm; have g3 := h3.symm; have g4 := h4.symm
  have g5 := h5.symm; have g6 := h6.symm; have g7 := h7.symm; have g8 := vr.symm
  have g9 := vx.symm; have g10 := vy.symm
  refine P.s.no
    (m0:=addArcs (addArcs (addArcs (arc x y (A x)) (arc v y 1)) (arc y w 2)) (arc w r 1))
    (m1:=addArcs (arc x v 1) (arc x y 4))
    ⟨add_adj (add_adj (add_adj (arc_adj P.axy) (arc_adj b)) (arc_adj S.yw)) (arc_adj S.wr),
     add_adj (arc_adj a) (arc_adj P.axy),
     add_stop (add_stop (add_stop (arc_stop g1) (arc_stop g8)) (arc_stop g3)) (arc_stop g6),
     add_stop (arc_stop g1) (arc_stop g1),?_,?_,?_⟩
  · fsum; ffin
  all_goals
    intro c cr
    fsum
    rcases Classical.em (c = x) with h | h
    · subst h; ffin
    rcases Classical.em (c = y) with h | h
    · subst h; ffin
    rcases Classical.em (c = w) with h | h
    · subst h; ffin
    rcases Classical.em (c = v) with h | h
    · subst h; ffin
    ffin

/-- **Receiver lane.** In the first shape a neighbour of the pile has no walk to `w` through
    sites with a receiver pebble. -/
theorem Shape1.no_lane (S : Shape1 G r A B y w) (P : Pile G r A B p x y) (a : G.adj x v)
    (vy : v ≠ y) : ¬ Way G (fun c => A c = 1 ∧ c ≠ x ∧ c ≠ y ∧ c ≠ r) w v := by
  intro way
  obtain ⟨vr,vx,bv,av⟩ := P.nbr a vy
  have lo := P.lo; have hi := P.hi; have pa := P.parity; have y0 := P.t.y0
  have h1 := P.xr; have h2 := P.xy; have h3 := P.t.yr; have h4 := S.wx P
  have h5 := adj_ne S.yw; have h6 := adj_ne S.wr; have a0 := S.a0; have b0 := S.b0
  have h7 : v ≠ w := fun e => by rw [e,b0] at bv; omega
  have g1 := h1.symm; have g2 := h2.symm; have g3 := h3.symm; have g4 := h4.symm
  have g5 := h5.symm; have g6 := h6.symm; have g7 := h7.symm; have g8 := vr.symm
  have g9 := vx.symm; have g10 := vy.symm
  obtain ⟨l,L⟩ := way.lane h7
  have lx := L.off g9 g4 (fun q => q.2.1 rfl)
  have ly := L.off g10 h5 (fun q => q.2.2.1 rfl)
  have lr := L.off g8 g6 (fun q => q.2.2.2 rfl)
  have le := L.ends h7
  have ls := L.start
  have lt := L.stop
  refine P.s.no
    (m0:=addArcs (addArcs (addArcs (arc x y (A x)) l) (arc y w 1)) (arc w r 1))
    (m1:=addArcs (arc x v 1) (arc x y 2))
    ⟨add_adj (add_adj (add_adj (arc_adj P.axy) L.adj) (arc_adj S.yw)) (arc_adj S.wr),
     add_adj (arc_adj a) (arc_adj P.axy),
     add_stop (add_stop (add_stop (arc_stop g1) (L.stop_row g8 (fun q => q.2.2.2 rfl)))
       (arc_stop g3)) (arc_stop g6),
     add_stop (arc_stop g1) (arc_stop g1),?_,?_,?_⟩
  · fsum; ffin
  all_goals
    intro c cr
    fsum
    rcases Classical.em (c = x) with h | h
    · subst h; ffin
    rcases Classical.em (c = y) with h | h
    · subst h; ffin
    rcases Classical.em (c = w) with h | h
    · subst h; ffin
    rcases Classical.em (c = v) with h | h
    · subst h; ffin
    have lb := L.bal c
    have lo1 := L.one c
    have on := L.on c
    rw [if_neg h,if_neg (by assumption)] at lb
    by_cases z : 0 < outOf G l c
    · have ac : A c = 1 := by
        rcases on z with q | q
        · exact absurd q h
        · exact q.1
      simp only [*,if_false]; omega
    · simp only [*,if_false]; omega

/-- **The second shape is impossible.** -/
theorem Shape2.no (S : Shape2 G r A B y u w) (P : Pile G r A B p x y)
    (four : evenCount G B ≤ 4) (hk : IsKConnected G 2) : False := by
  have lo := P.lo; have hi := P.hi; have pa := P.parity; have y0 := P.t.y0
  have h1 := P.xr; have h2 := P.xy; have h3 := P.t.yr
  obtain ⟨v,a,vy⟩ := other_nbr hk h2 h3.symm h1
  obtain ⟨vr,vx,bv,av⟩ := P.nbr a vy
  have b0 := S.bu; have b1 := S.bw; have a0 := S.au; have a1 := S.aw
  have h4 := adj_ne S.yu; have h5 := adj_ne S.uw; have h6 := adj_ne S.wr
  have ux : u ≠ x := fun e => by rw [e] at b0; omega
  have wx : w ≠ x := fun e => by rw [e] at b1; omega
  have ur : u ≠ r := fun e => P.far (by rw [← e]; exact S.yu)
  have wy : w ≠ y := fun e => P.far (by rw [← e]; exact S.wr)
  have vu : v ≠ u := fun e => by rw [e,b0] at bv; omega
  have vw : v ≠ w := fun e => by rw [e,b1] at bv; omega
  have g1 := h1.symm; have g2 := h2.symm; have g3 := h3.symm; have g4 := h4.symm
  have g5 := h5.symm; have g6 := h6.symm; have g7 := ux.symm; have g8 := wx.symm
  have g9 := ur.symm; have g10 := wy.symm; have g11 := vu.symm; have g12 := vw.symm
  have g13 := vr.symm; have g14 := vx.symm; have g15 := vy.symm
  have way : Walked G B x [v,x] v _ := .step .start a (by omega) (by simpa using vx)
  obtain ⟨z,az,ez,oz,_⟩ := locked P.s.up P.s.size P.s.bad (by omega) way
  have zx : z ≠ x := fun e => oz (by rw [e]; simp)
  have zr : z ≠ r := fun e => P.nbr_root a vy (by rw [← e]; exact az)
  have hz : z = y ∨ z = u ∨ z = w := by
    by_cases e : z = y
    · exact Or.inl e
    rcases evens four (by rw [P.s.br]) h3 (by rw [y0]) zr e ez ur g4 (by rw [b0]) h6 wy
      (by rw [b1]) with q | q | q
    · exact Or.inr (Or.inl q)
    · exact Or.inr (Or.inr q)
    · exact absurd q h5
  rcases hz with e | e | e
  · rw [e] at az
    refine P.s.no
      (m0:=addArcs (addArcs (addArcs (addArcs (arc x y (A x)) (arc v y 1)) (arc y u 2)) (arc u w 1)) (arc w r 1))
      (m1:=addArcs (arc x v 1) (arc x y 4))
      ⟨add_adj (add_adj (add_adj (add_adj (arc_adj P.axy) (arc_adj az)) (arc_adj S.yu)) (arc_adj S.uw)) (arc_adj S.wr),
       add_adj (arc_adj a) (arc_adj P.axy),
       add_stop (add_stop (add_stop (add_stop (arc_stop g1) (arc_stop g13)) (arc_stop g3)) (arc_stop g9)) (arc_stop g6),
       add_stop (arc_stop g1) (arc_stop g1),?_,?_,?_⟩
    · fsum; ffin
    all_goals
      intro c cr
      fsum
      rcases Classical.em (c = x) with h | h
      · subst h; ffin
      rcases Classical.em (c = y) with h | h
      · subst h; ffin
      rcases Classical.em (c = u) with h | h
      · subst h; ffin
      rcases Classical.em (c = w) with h | h
      · subst h; ffin
      rcases Classical.em (c = v) with h | h
      · subst h; ffin
      ffin
  · rw [e] at az
    refine P.s.no
      (m0:=addArcs (addArcs (addArcs (addArcs (arc x y (A x)) (arc v u 1)) (arc y u 1)) (arc u w 1)) (arc w r 1))
      (m1:=addArcs (arc x v 1) (arc x y 2))
      ⟨add_adj (add_adj (add_adj (add_adj (arc_adj P.axy) (arc_adj az)) (arc_adj S.yu)) (arc_adj S.uw)) (arc_adj S.wr),
       add_adj (arc_adj a) (arc_adj P.axy),
       add_stop (add_stop (add_stop (add_stop (arc_stop g1) (arc_stop g13)) (arc_stop g3)) (arc_stop g9)) (arc_stop g6),
       add_stop (arc_stop g1) (arc_stop g1),?_,?_,?_⟩
    · fsum; ffin
    all_goals
      intro c cr
      fsum
      rcases Classical.em (c = x) with h | h
      · subst h; ffin
      rcases Classical.em (c = y) with h | h
      · subst h; ffin
      rcases Classical.em (c = u) with h | h
      · subst h; ffin
      rcases Classical.em (c = w) with h | h
      · subst h; ffin
      rcases Classical.em (c = v) with h | h
      · subst h; ffin
      ffin
  · rw [e] at az
    refine P.s.no (m0:=addArcs (arc v w 1) (arc w r 1)) (m1:=arc x v 1)
      ⟨add_adj (arc_adj az) (arc_adj S.wr),arc_adj a,add_stop (arc_stop g13) (arc_stop g6),
        arc_stop g1,?_,?_,?_⟩
    · fsum; ffin
    all_goals
      intro c cr
      fsum
      rcases Classical.em (c = x) with h | h
      · subst h; ffin
      rcases Classical.em (c = w) with h | h
      · subst h; ffin
      rcases Classical.em (c = v) with h | h
      · subst h; ffin
      ffin

/-- The frame of the first shape: the fourth even site `z` carries every other neighbour of
    the pile and is away from the root. -/
structure Frame (G : Graph V) (r : V) (A B : Board V) (x y w z : V) : Prop where
  s1 : Shape1 G r A B y w
  zr : z ≠ r
  zy : z ≠ y
  zw : z ≠ w
  zx : z ≠ x
  bz : B z = 0
  all : ∀ v, B v % 2 = 0 → v = r ∨ v = y ∨ v = w ∨ v = z
  near : ∀ v, G.adj x v → v ≠ y → G.adj v z
  far : ¬ G.adj z r

theorem Shape1.frame (S : Shape1 G r A B y w) (P : Pile G r A B p x y)
    (four : evenCount G B ≤ 4) (hk : IsKConnected G 2) : ∃ z, Frame G r A B x y w z := by
  have lo := P.lo; have hi := P.hi; have y0 := P.t.y0
  have h1 := P.xr; have h2 := P.xy; have h3 := P.t.yr
  have wr := adj_ne S.wr; have wy := (adj_ne S.yw).symm; have b0 := S.b0
  have key : ∀ v, G.adj x v → v ≠ y → ∃ z, G.adj v z ∧ B z % 2 = 0 ∧ z ≠ x ∧ z ≠ r ∧ z ≠ y ∧ z ≠ w := by
    intro v a vy
    obtain ⟨vr,vx,bv,av⟩ := P.nbr a vy
    have way : Walked G B x [v,x] v _ := .step .start a (by omega) (by simpa using vx)
    obtain ⟨z,az,ez,oz,_⟩ := locked P.s.up P.s.size P.s.bad (by omega) way
    refine ⟨z,az,ez,fun e => oz (by rw [e]; simp),fun e => P.nbr_root a vy (by rw [← e]; exact az),
      fun e => S.not_y P a vy (by rw [← e]; exact az),
      fun e => S.no_lane P a vy (.edge (by rw [← e]; exact az))⟩
  obtain ⟨v,a,vy⟩ := other_nbr hk h2 h3.symm h1
  obtain ⟨z,az,ez,zx,zr,zy,zw⟩ := key v a vy
  have all : ∀ v, B v % 2 = 0 → v = r ∨ v = y ∨ v = w ∨ v = z := by
    intro c ec
    by_cases c1 : c = r
    · exact Or.inl c1
    by_cases c2 : c = y
    · exact Or.inr (Or.inl c2)
    rcases evens four (by rw [P.s.br]) h3 (by rw [y0]) c1 c2 ec wr wy (by rw [b0]) zr zy ez with
      q | q | q
    · exact Or.inr (Or.inr (Or.inl q))
    · exact Or.inr (Or.inr (Or.inr q))
    · exact absurd q.symm zw
  have bz : B z = 0 := by have := P.low zx; omega
  have near : ∀ v, G.adj x v → v ≠ y → G.adj v z := by
    intro v a vy
    obtain ⟨z',az,ez,zx,zr,zy,zw⟩ := key v a vy
    rcases all z' ez with q | q | q | q
    · exact absurd q zr
    · exact absurd q zy
    · exact absurd q zw
    · rw [← q]; exact az
  refine ⟨z,S,zr,zy,zw,zx,bz,all,near,?_⟩
  intro b
  obtain ⟨vr,vx,bv,av⟩ := P.nbr a vy
  have vz : v ≠ z := fun e => by rw [e,bz] at bv; omega
  have g1 := h1.symm; have g2 := vr.symm; have g3 := vx.symm; have g4 := vz.symm
  have g5 := zr.symm; have g6 := zx.symm
  refine P.s.no (m0:=addArcs (arc v z 2) (arc z r 1)) (m1:=arc x v 5)
    ⟨add_adj (arc_adj az) (arc_adj b),arc_adj a,add_stop (arc_stop g2) (arc_stop g5),arc_stop g1,?_,?_,?_⟩
  · fsum; ffin
  all_goals
    intro c cr
    fsum
    rcases Classical.em (c = x) with h | h
    · subst h; ffin
    rcases Classical.em (c = v) with h | h
    · subst h; ffin
    rcases Classical.em (c = z) with h | h
    · subst h; ffin
    ffin
end Seven
