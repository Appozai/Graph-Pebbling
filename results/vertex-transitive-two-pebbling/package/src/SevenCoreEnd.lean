import SevenCoreFrame

/-! # The price ends the first shape

Six pairs: the two empty sites `w`, `z` cut the pile off from the root, so two exits of the pile
win and one exit gives a losing board of mass `p`. Five pairs: the receiver sites reachable from
the pile are cut off by `y` and receiver zeros away from the root, again a losing board of mass `p`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- An inner site of a lane, for the balance checks. -/
theorem Lane2.mid {S : V → Prop} {a b : V} {l : Arcs V} (L : Lane2 G S a b l) {c : V}
    (ca : c ≠ a) (cb : c ≠ b) : outOf G l c = into G l c ∧ outOf G l c ≤ 1 ∧
      (0 < outOf G l c → S c) := by
  have q := L.bal c
  rw [if_neg ca,if_neg cb] at q
  refine ⟨by omega,L.one c,fun h => ?_⟩
  rcases L.on c h with e | e
  · exact absurd e ca
  · exact e

variable {A B : Board V} {p : Nat} {x y w z u v : V} {m : Arcs V}

/-- Donor sites odd and off the pile. -/
def OddOff (B : Board V) (x : V) (c : V) : Prop := B c % 2 = 1 ∧ c ≠ x

theorem Frame.no_direct (F : Frame G r A B x y w z) (P : Pile G r A B p x y) (hi6 : 12 ≤ B x) :
    ¬ Way G (OddOff B x) r x := by
  intro way
  have y0 := P.t.y0; have b0 := F.s1.b0; have br := P.s.br
  have h1 := P.xr; have h2 := P.xy; have h3 := P.t.yr; have h4 := F.s1.wx P
  have h5 := adj_ne F.s1.yw; have h6 := adj_ne F.s1.wr
  have g1 := h1.symm; have g2 := h2.symm; have g3 := h3.symm; have g4 := h4.symm
  have g5 := h5.symm; have g6 := h6.symm
  obtain ⟨l,L⟩ := way.lane h1
  have ly := L.off g2 h3 (fun q => by unfold OddOff at q; omega)
  have lw := L.off h4 h6 (fun q => by unfold OddOff at q; omega)
  have le := L.ends h1; have ls := L.start; have lt := L.stop
  refine P.s.no (m0:=none2)
    (m1:=addArcs (addArcs (addArcs l (arc x y 4)) (arc y w 2)) (arc w r 1))
    ⟨none_adj,add_adj (add_adj (add_adj L.adj (arc_adj P.axy)) (arc_adj F.s1.yw)) (arc_adj F.s1.wr),
     none_stop,add_stop (add_stop (add_stop (L.stop_row g1 (fun q => by unfold OddOff at q; omega))
       (arc_stop g1)) (arc_stop g3)) (arc_stop g6),?_,?_,?_⟩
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
    have q := L.mid (c:=c) (by assumption) (by assumption)
    unfold OddOff at q
    simp only [*,if_false]; omega

theorem Frame.no_turn (F : Frame G r A B x y w z) (P : Pile G r A B p x y) (hi6 : 12 ≤ B x) :
    ¬ Way G (OddOff B x) r y := by
  intro way
  have y0 := P.t.y0; have b0 := F.s1.b0; have br := P.s.br
  have h1 := P.xr; have h2 := P.xy; have h3 := P.t.yr; have h4 := F.s1.wx P
  have h5 := adj_ne F.s1.yw; have h6 := adj_ne F.s1.wr
  have g1 := h1.symm; have g2 := h2.symm; have g3 := h3.symm; have g4 := h4.symm
  have g5 := h5.symm; have g6 := h6.symm
  obtain ⟨l,L⟩ := way.lane h3
  have lx := L.off h2 h1 (fun q => q.2 rfl)
  have lw := L.off g5 h6 (fun q => by unfold OddOff at q; omega)
  have le := L.ends h3; have ls := L.start; have lt := L.stop
  refine P.s.no (m0:=none2)
    (m1:=addArcs (addArcs (addArcs l (arc x y 6)) (arc y w 2)) (arc w r 1))
    ⟨none_adj,add_adj (add_adj (add_adj L.adj (arc_adj P.axy)) (arc_adj F.s1.yw)) (arc_adj F.s1.wr),
     none_stop,add_stop (add_stop (add_stop (L.stop_row g3 (fun q => by unfold OddOff at q; omega))
       (arc_stop g1)) (arc_stop g3)) (arc_stop g6),?_,?_,?_⟩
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
    have q := L.mid (c:=c) (by assumption) (by assumption)
    unfold OddOff at q
    simp only [*,if_false]; omega

/-- The side of the pile: `x`, `y` and what they reach through odd donor sites. -/
def Side (G : Graph V) (B : Board V) (x y c : V) : Prop :=
  c = x ∨ c = y ∨ (OddOff B x c ∧ (Way G (OddOff B x) c x ∨ Way G (OddOff B x) c y))

theorem Frame.side_closed (F : Frame G r A B x y w z) (P : Pile G r A B p x y) (hi6 : 12 ≤ B x)
    {a b : V} (k : Side G B x y a) (e : G.adj a b) (bw : b ≠ w) (bz : b ≠ z) :
    Side G B x y b ∧ b ≠ r := by
  have nr : b ≠ r := by
    intro q
    rw [q] at e
    rcases k with k | k | ⟨o,k | k⟩
    · rw [k] at e; exact P.root_far e
    · rw [k] at e; exact P.far e
    · exact F.no_direct P hi6 (k.snoc o e)
    · exact F.no_turn P hi6 (k.snoc o e)
  refine ⟨?_,nr⟩
  by_cases bx : b = x
  · exact Or.inl bx
  by_cases by' : b = y
  · exact Or.inr (Or.inl by')
  have o : OddOff B x b := by
    refine ⟨?_,bx⟩
    apply Classical.byContradiction
    intro ne
    rcases F.all b (by omega) with q | q | q | q
    · exact nr q
    · exact by' q
    · exact bw q
    · exact bz q
  refine Or.inr (Or.inr ⟨o,?_⟩)
  rcases k with k | k | ⟨o',k | k⟩
  · rw [k] at e; exact Or.inl (.edge e)
  · rw [k] at e; exact Or.inr (.edge e)
  · exact Or.inl (k.snoc o' e)
  · exact Or.inr (k.snoc o' e)

/-- Past the cut `{w, z}` there is a walk from `z` to the root through odd sites off the side. -/
theorem Frame.outlet (F : Frame G r A B x y w z) (P : Pile G r A B p x y) (hi6 : 12 ≤ B x)
    (hk : IsKConnected G 2) :
    Way G (fun c => B c % 2 = 1 ∧ ¬ Side G B x y c) r z := by
  have start : ∀ a b, WalkAvoid G [w] a b → a ≠ w := by
    intro a b h
    cases h with
    | refl h => simpa using h
    | step h _ _ => simpa using h
  have main : ∀ a b, WalkAvoid G [w] a b → b = r →
      a = r ∨ Way G (fun c => B c % 2 = 1 ∧ ¬ Side G B x y c) r z ∨
        (¬ Side G B x y a ∧ a ≠ z ∧ Way G (fun c => B c % 2 = 1 ∧ ¬ Side G B x y c) r a) := by
    intro a b h
    induction h with
    | refl _ => intro e; exact Or.inl e
    | @step a b' c na e t ih =>
      intro cr
      have bw := start _ _ t
      rcases ih cr with q | q | ⟨k,bz,q⟩
      · rw [q] at e
        refine Or.inr (Or.inr ⟨?_,fun f => F.far (by rw [← f]; exact e),.edge e⟩)
        intro k
        exact absurd rfl (F.side_closed P hi6 k e (by rw [← q]; exact bw) F.zr.symm).2
      · exact Or.inr (Or.inl q)
      · by_cases br : b' = r
        · rw [br] at e
          refine Or.inr (Or.inr ⟨?_,fun f => F.far (by rw [← f]; exact e),.edge e⟩)
          intro k'
          exact absurd rfl (F.side_closed P hi6 k' e (by rw [← br]; exact bw) F.zr.symm).2
        have o : B b' % 2 = 1 := by
          apply Classical.byContradiction
          intro ne
          rcases F.all b' (by omega) with f | f | f | f
          · exact br f
          · exact k (Or.inr (Or.inl f))
          · exact bw f
          · exact bz f
        by_cases az : a = z
        · rw [← az]; exact Or.inr (Or.inl (.step e ⟨o,k⟩ q))
        refine Or.inr (Or.inr ⟨fun k' => k (F.side_closed P hi6 k' e bw bz).1,az,.step e ⟨o,k⟩ q⟩)
  rcases main x r (hk.2 [w] (by simp) x r (by simpa using (F.s1.wx P).symm)
    (by simpa using (adj_ne F.s1.wr).symm)) rfl with q | q | q
  · exact absurd q P.xr
  · exact q
  · exact absurd (Or.inl rfl) q.1

/-- **Six pairs.** -/
theorem Frame.six (F : Frame G r A B x y w z) (P : Pile G r A B p x y) (hi6 : 12 ≤ B x)
    (hk : IsKConnected G 2) (size : p + 7 ≤ mass G B) : False := by
  classical
  have y0 := P.t.y0; have b0 := F.s1.b0; have br := P.s.br; have bz := F.bz
  have h1 := P.xr; have h2 := P.xy; have h3 := P.t.yr; have h4 := F.s1.wx P
  have h5 := adj_ne F.s1.yw; have h6 := adj_ne F.s1.wr
  have h7 := F.zr; have h8 := F.zy; have h9 := F.zw; have h10 := F.zx
  have g1 := h1.symm; have g2 := h2.symm; have g3 := h3.symm; have g4 := h4.symm
  have g5 := h5.symm; have g6 := h6.symm; have g7 := h7.symm; have g8 := h8.symm
  have g9 := h9.symm; have g10 := h10.symm; have hi := P.hi
  have bx : B x = 13 := by
    have : B x % 2 = 1 := by
      apply Classical.byContradiction
      intro ne
      rcases F.all x (by omega) with q | q | q | q
      · exact h1 q
      · exact h2 q
      · exact g4 q
      · exact g10 q
    omega
  obtain ⟨v,a,vy⟩ := other_nbr hk h2 g3 h1
  obtain ⟨vr,vx,bv,av⟩ := P.nbr a vy
  have az := F.near v a vy
  have vz := adj_ne az
  have vw : v ≠ w := fun e => by rw [e,b0] at bv; omega
  have k1 := vr.symm; have k2 := vx.symm; have k3 := vy.symm; have k4 := vz.symm; have k5 := vw.symm
  by_cases two : ∃ u, G.adj x u ∧ u ≠ y ∧ u ≠ v
  · obtain ⟨u,a',uy,uv⟩ := two
    obtain ⟨ur,ux,bu,au⟩ := P.nbr a' uy
    have az' := F.near u a' uy
    have uz := adj_ne az'
    have uw : u ≠ w := fun e => by rw [e,b0] at bu; omega
    have j1 := ur.symm; have j2 := ux.symm; have j3 := uy.symm; have j4 := uz.symm
    have j5 := uw.symm; have j6 := uv.symm
    obtain ⟨l,L⟩ := (F.outlet P hi6 hk).lane h7
    have sv : Side G B x y v := Or.inr (Or.inr ⟨⟨by omega,vx⟩,Or.inl (.edge a)⟩)
    have su : Side G B x y u := Or.inr (Or.inr ⟨⟨by omega,ux⟩,Or.inl (.edge a')⟩)
    have lx := L.off g10 h1 (fun q => q.2 (Or.inl rfl))
    have ly := L.off g8 h3 (fun q => q.2 (Or.inr (Or.inl rfl)))
    have lw := L.off g9 h6 (fun q => by omega)
    have lv := L.off vz vr (fun q => q.2 sv)
    have lu := L.off uz ur (fun q => q.2 su)
    have le := L.ends h7; have ls := L.start; have lt := L.stop
    refine P.s.no (m0:=none2)
      (m1:=addArcs (addArcs (addArcs (addArcs (addArcs (addArcs (addArcs l (arc x y 4))
        (arc y w 2)) (arc w r 1)) (arc x v 1)) (arc x u 1)) (arc v z 1)) (arc u z 1))
      ⟨none_adj,add_adj (add_adj (add_adj (add_adj (add_adj (add_adj (add_adj L.adj
        (arc_adj P.axy)) (arc_adj F.s1.yw)) (arc_adj F.s1.wr)) (arc_adj a)) (arc_adj a'))
        (arc_adj az)) (arc_adj az'),none_stop,
       add_stop (add_stop (add_stop (add_stop (add_stop (add_stop (add_stop
        (L.stop_row g7 (fun q => by omega)) (arc_stop g1)) (arc_stop g3)) (arc_stop g6))
        (arc_stop g1)) (arc_stop g1)) (arc_stop k1)) (arc_stop j1),?_,?_,?_⟩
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
      rcases Classical.em (c = z) with h | h
      · subst h; ffin
      rcases Classical.em (c = v) with h | h
      · subst h; ffin
      rcases Classical.em (c = u) with h | h
      · subst h; ffin
      have q := L.mid (c:=c) (by assumption) (by assumption)
      simp only [*,if_false]; omega
  -- a single exit: seven pebbles on `x`, nothing on `y`, `v`, `w`, `z`
  let T : Board V := fun c => if c = x then 7 else if c = v then 0 else B c
  have mT : p ≤ mass G T := by
    have le : mass G B ≤ mass G (addBoard (addBoard T (single x 6)) (single v 1)) :=
      total_le_total (fun c _ => by
        simp only [T,addBoard,single]
        rcases Classical.em (c = x) with h | h
        · subst h; ffin
        rcases Classical.em (c = v) with h | h
        · subst h; ffin
        simp only [*,if_false]; omega)
    rw [mass_add,mass_add,mass_single,mass_single] at le
    omega
  refine two_layer_zero_barrier_loses (G:=G) (r:=r) (T:=T) (x:=x) ?_ ?_ ?_
    (fun c => c = x) (fun c => c = y ∨ c = v) (fun c => ¬ Side G B x y c ∧ c ≠ w ∧ c ≠ z)
    (fun c => c = w ∨ c = z) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (P.s.up T mT)
  · simp only [T]; ffin
  · simp only [T,if_true]
  · intro c cx
    simp only [T,if_neg cx]
    have := P.low cx
    split <;> omega
  · refine ⟨?_,g6,g7⟩
    intro k
    rcases k with k | k | ⟨k,_⟩
    · exact g1 k
    · exact g3 k
    · unfold OddOff at k; omega
  · intro c hc
    rcases hc with e | e
    · subst e; simp only [T]; ffin
    · subst e; simp only [T]; ffin
  · intro c hc
    rcases hc with e | e
    · subst e; simp only [T]; ffin
    · subst e; simp only [T]; ffin
  · intro c hc
    subst hc
    exact ⟨fun q => q.elim h2 k2,fun q => q.elim g4 g10,h1⟩
  · intro c hc
    rcases hc with e | e
    · subst e; exact ⟨fun q => q.elim h5 g8,h3⟩
    · subst e; exact ⟨fun q => q.elim vw vz,vr⟩
  · intro c hc
    refine ⟨fun e => hc.1 (Or.inl e),?_,fun q => q.elim hc.2.1 hc.2.2⟩
    intro q
    rcases q with e | e
    · exact hc.1 (Or.inr (Or.inl e))
    · subst e; exact hc.1 (Or.inr (Or.inr ⟨⟨by omega,vx⟩,Or.inl (.edge a)⟩))
  · intro b c hb e
    subst hb
    right
    by_cases cy : c = y
    · exact Or.inl cy
    · right
      apply Classical.byContradiction
      intro cv
      exact two ⟨c,e,cy,cv⟩
  · intro b c hc e
    by_cases bw : b = w
    · exact Or.inr (Or.inl bw)
    by_cases bz' : b = z
    · exact Or.inr (Or.inr bz')
    refine Or.inl ⟨?_,bw,bz'⟩
    intro k
    exact hc.1 (F.side_closed P hi6 k e hc.2.1 hc.2.2).1
end Seven
