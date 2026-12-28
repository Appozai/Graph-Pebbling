import SevenCoreEnd

/-! # Five pairs on one pile -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
variable {A B : Board V} {p : Nat} {x y w z u v t : V} {m : Arcs V}

/-- Receiver sites off `y`. -/
def Occ (A : Board V) (y : V) (c : V) : Prop := A c = 1 ∧ c ≠ y
/-- Sites odd in both layers. -/
def Full (A B : Board V) (y : V) (c : V) : Prop := A c = 1 ∧ B c % 2 = 1 ∧ c ≠ y

/-- **Two lanes.** Three pairs send one pebble in each layer along sites odd in both. -/
theorem Frame.two_lanes (F : Frame G r A B x y w z) (P : Pile G r A B p x y)
    (tr : G.adj t r) (at0 : A t = 0) (bt : B t = 1) (a : G.adj x v) (vy : v ≠ y) :
    ¬ Way G (Full A B y) t v := by
  intro way
  obtain ⟨vr,vx,bv,av⟩ := P.nbr a vy
  have lo := P.lo; have hi := P.hi; have ar := P.s.ar; have br := P.s.br
  have low := P.uniq
  have h1 := P.xr; have tr' := adj_ne tr
  have tx : t ≠ x := fun e => P.root_far (by rw [← e]; exact tr)
  have tv : t ≠ v := fun e => by rw [e,av] at at0; omega
  have g1 := h1.symm; have g2 := vr.symm; have g3 := vx.symm; have g4 := tr'.symm
  have g5 := tx.symm; have g6 := tv.symm
  -- keep the lane off the pile
  have way' : Way G (fun c => Full A B y c ∧ c ≠ x) t v ∨ G.adj x t ∨
      ∃ d, G.adj x d ∧ d ≠ y ∧ Way G (fun c => Full A B y c ∧ c ≠ x) t d := by
    clear g6 tv g3 g2 av bv vx vr a vy
    induction way with
    | edge e => exact Or.inl (.edge e)
    | @step b c e s _ ih =>
      rcases ih with q | q
      · by_cases cx : c = x
        · subst cx
          cases q with
          | edge e' => exact Or.inr (Or.inl e')
          | step e' s' q' => exact Or.inr (Or.inr ⟨_,e',s'.1.2.2,q'⟩)
        · exact Or.inl (.step e ⟨s,cx⟩ q)
      · exact Or.inr q
  have done : ∀ d, G.adj x d → d ≠ y → Way G (fun c => Full A B y c ∧ c ≠ x) t d → False := by
    intro v a vy way
    obtain ⟨vr,vx,bv,av⟩ := P.nbr a vy
    have tv : t ≠ v := fun e => by rw [e,av] at at0; omega
    have g2 := vr.symm; have g3 := vx.symm; have g6 := tv.symm
    obtain ⟨l,L⟩ := way.lane g6
    have lx := L.off g3 g5 (fun q => q.2 rfl)
    have lr := L.off g2 g4 (fun q => by unfold Full at q; omega)
    have le := L.ends g6; have ls := L.start; have lt := L.stop
    refine P.s.no (m0:=addArcs l (arc t r 1)) (m1:=addArcs l (arc x v 3))
      ⟨add_adj L.adj (arc_adj tr),add_adj L.adj (arc_adj a),
       add_stop (L.stop_row g2 (fun q => by unfold Full at q; omega)) (arc_stop g4),
       add_stop (L.stop_row g2 (fun q => by unfold Full at q; omega)) (arc_stop g1),?_,?_,?_⟩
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
      have q := L.mid (c:=c) (by assumption) (by assumption)
      unfold Full at q
      simp only [*,if_false]; omega
  rcases way' with q | q | ⟨d,e,dy,q⟩
  · exact done v a vy q
  · by_cases ty : t = y
    · subst ty; have := P.t.y0; omega
    · have := (P.nbr q ty).2.2.2; omega
  · exact done d e dy q

/-- **Two lanes through the last even site.** All five pairs are used. -/
theorem Frame.via_mid (F : Frame G r A B x y w z) (P : Pile G r A B p x y)
    (tr : G.adj t r) (at0 : A t = 0) (bt : B t = 1) (az : A z = 1) (a : G.adj x v) (vy : v ≠ y) :
    ¬ Way G (Full A B y) t z := by
  intro way
  obtain ⟨vr,vx,bv,av⟩ := P.nbr a vy
  have lo := P.lo; have hi := P.hi; have ar := P.s.ar; have br := P.s.br; have bz := F.bz
  have h1 := P.xr; have tr' := adj_ne tr
  have tx : t ≠ x := fun e => P.root_far (by rw [← e]; exact tr)
  have tv : t ≠ v := fun e => by rw [e,av] at at0; omega
  have tz : t ≠ z := fun e => by rw [e,az] at at0; omega
  have avz := F.near v a vy
  have vz := adj_ne avz
  have zx := F.zx; have zr := F.zr
  have g1 := h1.symm; have g2 := vr.symm; have g3 := vx.symm; have g4 := tr'.symm
  have g5 := tx.symm; have g6 := tv.symm; have g7 := tz.symm; have g8 := vz.symm
  have g9 := zx.symm; have g10 := zr.symm
  have off : ∀ d, G.adj x d → d ≠ y → ¬ Way G (Full A B y) t d := fun d e dy =>
    F.two_lanes P tr at0 bt e dy
  have way' : Way G (fun c => Full A B y c ∧ Way G (Full A B y) t c) t z := by
    clear g7 g8 g9 g10 tz vz zx zr avz bz az F
    induction way with
    | edge e => exact .edge e
    | step e s q ih => exact .step e ⟨s,q⟩ ih
  obtain ⟨l,L⟩ := way'.lane g7
  have noxt : ¬ Way G (Full A B y) t x := by
    intro q
    cases q with
    | edge e =>
      by_cases ty : t = y
      · subst ty; have := P.t.y0; omega
      · have := (P.nbr e ty).2.2.2; omega
    | step e s q => exact off _ e s.2.2 q
  have lx := L.off g9 g5 (fun q => noxt q.2)
  have lv := L.off vz g6 (fun q => off v a vy q.2)
  have lr := L.off g10 g4 (fun q => by have := q.1; unfold Full at this; omega)
  have le := L.ends g7; have ls := L.start; have lt := L.stop
  refine P.s.no (m0:=addArcs (addArcs l (arc t r 1)) (arc v z 1))
    (m1:=addArcs (addArcs l (arc x v 5)) (arc v z 2))
    ⟨add_adj (add_adj L.adj (arc_adj tr)) (arc_adj avz),
     add_adj (add_adj L.adj (arc_adj a)) (arc_adj avz),
     add_stop (add_stop (L.stop_row g10 (fun q => by have := q.1; unfold Full at this; omega))
       (arc_stop g4)) (arc_stop g2),
     add_stop (add_stop (L.stop_row g10 (fun q => by have := q.1; unfold Full at this; omega))
       (arc_stop g1)) (arc_stop g2),?_,?_,?_⟩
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
    rcases Classical.em (c = t) with h | h
    · subst h; ffin
    have q := L.mid (c:=c) (by assumption) (by assumption)
    have q' : 0 < outOf G l c → Full A B y c := fun h => (q.2.2 h).1
    have q1 := q.1; have q2 := q.2.1
    clear q
    unfold Full at q'
    simp only [*,if_false]; omega

/-- **Five pairs.** -/
theorem Frame.five (F : Frame G r A B x y w z) (P : Pile G r A B p x y) (lo5 : B x ≤ 11)
    (hk : IsKConnected G 2) (size : p ≤ mass G A + 6)
    (d1 : ∀ t, G.adj t r → A t + B t ≤ 1) : False := by
  classical
  have ax : A x = 0 := by have := P.parity; omega
  have ar := P.s.ar; have y0 := P.t.y0
  have h1 := P.xr; have h2 := P.xy; have h3 := P.t.yr
  obtain ⟨v0,a0,v0y⟩ := other_nbr hk h2 h3.symm h1
  -- root neighbours other than `w`
  have side : ∀ t, G.adj t r → t ≠ w → A t = 0 ∧ B t = 1 := by
    intro t tr tw
    have odd : B t % 2 = 1 := by
      apply Classical.byContradiction
      intro ne
      rcases F.all t (by omega) with q | q | q | q
      · exact adj_ne tr q
      · exact P.far (by rw [← q]; exact tr)
      · exact tw q
      · exact F.far (by rw [← q]; exact tr)
    have := d1 t tr
    omega
  have zeroD : ∀ t, G.adj t r → A t = 0 := by
    intro t tr
    by_cases tw : t = w
    · rw [tw]; exact F.s1.a0
    · exact (side t tr tw).1
  -- walks through occupied receiver sites never reach the root neighbours
  have noW : ¬ Way G (Occ A y) w x := by
    intro q
    cases q with
    | edge e => exact (adj_ne F.s1.yw).symm (P.t.only x w (by have := P.lo; omega) e (by rw [F.s1.b0]))
    | step e s q =>
      refine F.s1.no_lane P e s.2 (q.mono ?_)
      intro c hc
      refine ⟨hc.1,?_,hc.2,?_⟩
      · intro f; have := hc.1; rw [f,ax] at this; omega
      · intro f; have := hc.1; rw [f,ar] at this; omega
  have noT : ∀ t, G.adj t r → ¬ Way G (Occ A y) t x := by
    intro t tr q
    by_cases tw : t = w
    · rw [tw] at q; exact noW q
    obtain ⟨at0,bt⟩ := side t tr tw
    have split : ∀ a, Way G (Occ A y) t a → Way G (Full A B y) t a ∨
        (A z = 1 ∧ Way G (Full A B y) t z) := by
      intro a q
      induction q with
      | edge e => exact Or.inl (.edge e)
      | @step b c e s _ ih =>
        rcases ih with q | q
        · by_cases o : B c % 2 = 1
          · exact Or.inl (.step e ⟨s.1,o,s.2⟩ q)
          · have sa := s.1
            rcases F.all c (by omega) with f | f | f | f
            · rw [f,ar] at sa; omega
            · exact absurd f s.2
            · rw [f,F.s1.a0] at sa; omega
            · subst f; exact Or.inr ⟨sa,q⟩
        · exact Or.inr q
    rcases split x q with q | ⟨az,q⟩
    · cases q with
      | edge e =>
        by_cases ty : t = y
        · subst ty; omega
        · have := (P.nbr e ty).2.2.2; omega
      | step e s q => exact F.two_lanes P tr at0 bt e s.2.2 q
    · exact F.via_mid P tr at0 bt az a0 v0y q
  let U : V → Prop := fun c => c = x ∨ (Occ A y c ∧ Way G (Occ A y) c x)
  have U0 : ∀ c, U c → ¬ G.adj c r := by
    intro c hc e
    rcases hc with q | q
    · rw [q] at e; exact P.root_far e
    · have := zeroD c e; have := q.1.1; omega
  have Ur : ¬ U r := by
    intro q
    rcases q with q | q
    · exact h1 q.symm
    · have := q.1.1; omega
  have Uout : ∀ c d, U c → G.adj c d → ¬ G.adj d r := by
    intro c d hc e f
    rcases hc with q | q
    · rw [q] at e; exact noT d f (.edge e)
    · exact noT d f (q.2.snoc q.1 e)
  have Unext : ∀ c d, U c → G.adj c d → A d = 1 → d ≠ y → U d := by
    intro c d hc e f g
    rcases hc with q | q
    · rw [q] at e; exact Or.inr ⟨⟨f,g⟩,.edge e⟩
    · exact Or.inr ⟨⟨f,g⟩,q.2.snoc q.1 e⟩
  let T : Board V := fun c => if c = x then 7 else if c = y then 0 else A c
  have mT : p ≤ mass G T := by
    have le : mass G (addBoard A (single x 7)) ≤ mass G (addBoard T (single y 1)) :=
      total_le_total (fun c _ => by
        simp only [T,addBoard,single]
        have g2 := h2.symm
        have := P.one y
        rcases Classical.em (c = x) with h | h
        · subst h; ffin
        rcases Classical.em (c = y) with h | h
        · subst h; ffin
        simp only [*,if_false]; omega)
    rw [mass_add,mass_add,mass_single,mass_single] at le
    omega
  refine two_layer_zero_barrier_loses (G:=G) (r:=r) (T:=T) (x:=x) ?_ ?_ ?_
    U (fun c => ¬ U c ∧ ∃ u, U u ∧ G.adj u c) (fun c => c = r)
    (fun c => G.adj c r) (Or.inl rfl) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ (P.s.up T mT)
  · simp only [T,if_neg h1.symm,if_neg h3.symm,ar]
  · simp only [T,if_true]
  · intro c cx
    simp only [T,if_neg cx]
    have := P.one c
    split <;> omega
  · intro c hc
    obtain ⟨no,u,hu,e⟩ := hc
    have cx : c ≠ x := fun f => no (Or.inl f)
    simp only [T,if_neg cx]
    by_cases cy : c = y
    · rw [if_pos cy]
    · rw [if_neg cy]
      have := P.one c
      have : A c ≠ 1 := fun f => no (Unext u c hu e f cy)
      omega
  · intro c hc
    have cx : c ≠ x := fun f => P.root_far (by rw [← f]; exact hc)
    simp only [T,if_neg cx]
    split
    · rfl
    · exact zeroD c hc
  · intro c hc
    exact ⟨fun q => q.1 hc,U0 c hc,fun e => Ur (by rw [← e]; exact hc)⟩
  · intro c hc
    obtain ⟨_,u,hu,e⟩ := hc
    exact ⟨Uout u c hu e,fun f => U0 u hu (by rw [← f]; exact e)⟩
  · intro c hc
    subst hc
    refine ⟨Ur,?_,G.irrefl c⟩
    intro q
    obtain ⟨_,u,hu,e⟩ := q
    exact U0 u hu e
  · intro b c hb e
    by_cases uc : U c
    · exact Or.inl uc
    · exact Or.inr ⟨uc,b,hb,e⟩
  · intro b c hc e
    rw [hc] at e; exact Or.inr e
end Seven
