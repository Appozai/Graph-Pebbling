import SevenSpread

/-! # Six plain pairs around two centres always win
    `six_plain`: a six-pair loss with two centres has a pair that is not plain. This is the whole plain case, with no
    condition on holes or on the doors. No loan is used.
    Idea. A pair that has no centre next to it, or whose centres are more than two steps from the root, reaches a door (an even
    neighbour of the root) for three pebbles through one odd site. Three pairs cannot use the same door (seven pebbles). There
    are at most two even sites besides the root and the centres, and a door of a centre is not free either.
    The cost lemmas hold for piles of any size. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

/-- No win of seven pebbles or fewer. -/
def Cost8 (G : Graph V) (r : V) (B : Board V) : Prop := ∀ W, leBoard W B → Solves G W r → 8 ≤ mass G W

theorem SixLoss.cost {c : Connected G} (L : SixLoss G c r A B) : Cost8 G r B := by
  intro W le win
  apply Classical.byContradiction; intro few
  have split : B = addBoard W (fun v => B v - W v) := by funext v; have := le v; simp only [addBoard]; omega
  have m := congrArg (mass G) split
  rw [mass_add] at m
  have hB := L.massB; have pn := L.price
  have rest : Solves G (fun v => B v - W v) r := L.s.up _ (by omega)
  have two : Delivers G (addBoard W (fun v => B v - W v)) r 2 := plus_two win rest
  exact L.s.bad (solves1 (split ▸ two))

theorem Cost8.two (co : Cost8 G r B) {W : Board V} (le : leBoard W B) {w : V} (wr : G.adj w r) (d : Delivers G W w 2)
    (few : mass G W ≤ 7) : False := by
  have := co W le (near_two wr d); omega

theorem Cost8.off (co : Cost8 G r B) {x : V} (px : 2 ≤ B x) : ¬ G.adj x r := fun a =>
  co.two (W:=single x 2) (fun v => by unfold single; split <;> simp_all) a (lone x 2) (by rw [mass_single]; omega)

theorem Cost8.door_even (co : Cost8 G r B) {x w : V} (px : 2 ≤ B x) (d : Door1 G r B x w) : B w % 2 = 0 := by
  obtain ⟨wr,h⟩ := d
  have xw : x ≠ w := fun q => co.off px (q ▸ wr)
  apply Classical.byContradiction; intro o
  rcases h with a | ⟨y,oy,a,b⟩
  · refine co.two (W:=addBoard (single x 2) (single w 1)) (fun v => ?_) wr
      (plus_two (pass_one a (lone x 2)) (lone w 1)) (by rw [mass_add,mass_single,mass_single]; omega)
    simp only [addBoard,single]; grind
  · have xy := adj_ne a; have yw := adj_ne b
    refine co.two (W:=addBoard (addBoard (single x 2) (single y 1)) (single w 1)) (fun v => ?_) wr
      (plus_two (pass_one b (plus_two (pass_one a (lone x 2)) (lone y 1))) (lone w 1))
      (by rw [mass_add,mass_add,mass_single,mass_single,mass_single]; omega)
    simp only [addBoard,single]; grind

/-- Two pairs at one door share the odd site before it. -/
theorem Cost8.door_two (co : Cost8 G r B) {x x' w : V} (ne : x ≠ x') (px : 2 ≤ B x) (px' : 2 ≤ B x')
    (d : Door1 G r B x w) (d' : Door1 G r B x' w) :
    ∃ y, B y % 2 = 1 ∧ G.adj x y ∧ G.adj x' y ∧ G.adj y w ∧ ∀ y', B y' % 2 = 1 → G.adj x' y' → G.adj y' w → y' = y := by
  obtain ⟨wr,h⟩ := d
  obtain ⟨_,h'⟩ := d'
  have mixed : ∀ {x x' : V}, x ≠ x' → 2 ≤ B x → 2 ≤ B x' → G.adj x w → ∀ y, B y % 2 = 1 → G.adj x' y → G.adj y w → False := by
    intro x x' ne px px' a y oy a' b
    have x'y := adj_ne a'
    by_cases q : y = x
    · subst q
      refine co.two (W:=addBoard (single x' 2) (single y 3)) (fun v => ?_) wr
        (pass_two b (plus_four (pass_one a' (lone x' 2)) (lone y 3))) (by rw [mass_add,mass_single,mass_single]; omega)
      simp only [addBoard,single]; grind
    · refine co.two (W:=addBoard (single x 2) (addBoard (single x' 2) (single y 1))) (fun v => ?_) wr
        (plus_two (pass_one a (lone x 2)) (pass_one b (plus_two (pass_one a' (lone x' 2)) (lone y 1))))
        (by rw [mass_add,mass_add,mass_single,mass_single,mass_single]; omega)
      simp only [addBoard,single]; grind
  rcases h with a | ⟨y,oy,a,b⟩ <;> rcases h' with a' | ⟨y',oy',a',b'⟩
  · refine (co.two (W:=addBoard (single x 2) (single x' 2)) (fun v => ?_) wr
      (plus_two (pass_one a (lone x 2)) (pass_one a' (lone x' 2))) (by rw [mass_add,mass_single,mass_single]; omega)).elim
    simp only [addBoard,single]; grind
  · exact (mixed ne px px' a y' oy' a' b').elim
  · exact (mixed ne.symm px' px a' y oy a b).elim
  · have same : ∀ y', B y' % 2 = 1 → G.adj x' y' → G.adj y' w → y' = y := by
      intro y' oy' a' b'
      apply Classical.byContradiction; intro yy
      by_cases q : y = x'
      · rw [q] at a b oy; exact mixed ne.symm px' px b x' oy a b
      by_cases q' : y' = x
      · rw [q'] at a' b' oy'; exact mixed ne px px' b' x oy' a' b'
      have xy := adj_ne a; have x'y := adj_ne a'
      refine co.two (W:=addBoard (addBoard (single x 2) (single y 1)) (addBoard (single x' 2) (single y' 1))) (fun v => ?_) wr
        (plus_two (pass_one b (plus_two (pass_one a (lone x 2)) (lone y 1)))
          (pass_one b' (plus_two (pass_one a' (lone x' 2)) (lone y' 1))))
        (by rw [mass_add,mass_add,mass_add,mass_single,mass_single,mass_single,mass_single]; omega)
      simp only [addBoard,single]; grind
    have e := same y' oy' a' b'
    exact ⟨y,oy,a,e ▸ a',b,same⟩

/-- **Three pairs do not use the same door.** -/
theorem Cost8.door_three (co : Cost8 G r B) {x1 x2 x3 w : V} (n12 : x1 ≠ x2) (n13 : x1 ≠ x3) (n23 : x2 ≠ x3)
    (p1 : 2 ≤ B x1) (p2 : 2 ≤ B x2) (p3 : 2 ≤ B x3) (d1 : Door1 G r B x1 w) (d2 : Door1 G r B x2 w) (d3 : Door1 G r B x3 w) :
    False := by
  obtain ⟨y,oy,a1,a2,b,_⟩ := co.door_two n12 p1 p2 d1 d2
  obtain ⟨y',oy',a1',a3,b',_⟩ := co.door_two n13 p1 p3 d1 d3
  obtain ⟨_,_,_,_,_,same⟩ := co.door_two n12.symm p2 p1 d2 d1
  have e : y' = y := (same y' oy' a1' b').trans (same y oy a1 b).symm
  rw [e] at a3
  have k1 := adj_ne a1; have k2 := adj_ne a2; have k3 := adj_ne a3
  refine co.two (W:=addBoard (single x1 2) (addBoard (single x2 2) (addBoard (single x3 2) (single y 1)))) (fun v => ?_) d1.1
    (pass_two b (delivers_plus (i:=1) (j:=3) (pass_one a1 (lone x1 2)) (delivers_plus (i:=1) (j:=2) (pass_one a2 (lone x2 2))
      (plus_two (pass_one a3 (lone x3 2)) (lone y 1))))) (by simp only [mass_add,mass_single]; omega)
  simp only [addBoard,single]; grind

theorem Cost8.duo_door (co : Cost8 G r B) {a b e d : V} (ne : a ≠ b) (pa : 2 ≤ B a) (pb : 2 ≤ B b) (ae : G.adj a e)
    (be : G.adj b e) (ed : G.adj e d) (dr : G.adj d r) : B d % 2 = 0 := by
  have ad : a ≠ d := fun q => co.off pa (q ▸ dr)
  have bd : b ≠ d := fun q => co.off pb (q ▸ dr)
  apply Classical.byContradiction; intro o
  refine co.two (W:=addBoard (addBoard (single a 2) (single b 2)) (single d 1)) (fun v => ?_) dr
    (plus_two (pass_one ed (plus_two (pass_one ae (lone a 2)) (pass_one be (lone b 2)))) (lone d 1))
    (by rw [mass_add,mass_add,mass_single,mass_single,mass_single]; omega)
  simp only [addBoard,single]; grind

theorem Cost8.duo_near (co : Cost8 G r B) {a b e : V} (ne : a ≠ b) (pa : 2 ≤ B a) (pb : 2 ≤ B b) (ae : G.adj a e)
    (be : G.adj b e) : ¬ G.adj e r := fun er => by
  refine co.two (W:=addBoard (single a 2) (single b 2)) (fun v => ?_) er
    (plus_two (pass_one ae (lone a 2)) (pass_one be (lone b 2))) (by rw [mass_add,mass_single,mass_single]; omega)
  simp only [addBoard,single]; grind

/-- A duo and a single pair do not use the same door. -/
theorem Cost8.duo_single (co : Cost8 G r B) {a b x e d : V} (ne : a ≠ b) (pa : 2 ≤ B a) (pb : 2 ≤ B b) (px : 2 ≤ B x)
    (na : ¬ G.adj a d) (nb : ¬ G.adj b d) (xa : x ≠ a) (xb : x ≠ b) (ae : G.adj a e) (be : G.adj b e) (ed : G.adj e d)
    (h : Door1 G r B x d) : False := by
  obtain ⟨dr,h⟩ := h
  rcases h with c | ⟨y,oy,c,c'⟩
  · refine co.two (W:=addBoard (addBoard (single a 2) (single b 2)) (single x 2)) (fun v => ?_) dr
      (plus_two (pass_one ed (plus_two (pass_one ae (lone a 2)) (pass_one be (lone b 2)))) (pass_one c (lone x 2)))
      (by rw [mass_add,mass_add,mass_single,mass_single,mass_single]; omega)
    simp only [addBoard,single]; grind
  · have ya : y ≠ a := fun q => na (q ▸ c')
    have yb : y ≠ b := fun q => nb (q ▸ c')
    have xy := adj_ne c
    refine co.two (W:=addBoard (addBoard (single a 2) (single b 2)) (addBoard (single x 2) (single y 1))) (fun v => ?_) dr
      (plus_two (pass_one ed (plus_two (pass_one ae (lone a 2)) (pass_one be (lone b 2))))
        (pass_one c' (plus_two (pass_one c (lone x 2)) (lone y 1))))
      (by rw [mass_add,mass_add,mass_add,mass_single,mass_single,mass_single,mass_single]; omega)
    simp only [addBoard,single]; grind

/-- Pairs that each reach a door in `D` number at most twice the size of `D`. -/
theorem Cost8.doors (co : Cost8 G r B) {T D : V → Prop} (h : ∀ x, T x → 2 ≤ B x ∧ ∃ w, D w ∧ Door1 G r B x w) :
    sites G T ≤ 2 * sites G D := by
  classical
  obtain ⟨g,hg⟩ : ∃ g : V → V, ∀ x, T x → D (g x) ∧ Door1 G r B x (g x) := by
    refine Classical.axiomOfChoice (r:=fun x w => T x → D w ∧ Door1 G r B x w) fun x => ?_
    by_cases q : T x
    · obtain ⟨w,k⟩ := (h x q).2; exact ⟨w,fun _ => k⟩
    · exact ⟨x,fun k => (q k).elim⟩
  rw [← times_sum (G:=G) T g]
  have e : 2 * sites G D = total G.verts (fun w => if D w then 1 else 0) + total G.verts (fun w => if D w then 1 else 0) := by
    have : sites G D = total G.verts (fun w => if D w then 1 else 0) := rfl
    omega
  rw [e,← total_add]
  refine total_le_total fun w _ => ?_
  rw [times_eq]
  by_cases q : D w
  · rw [if_pos q]
    apply Classical.byContradiction; intro big
    obtain ⟨a,ha⟩ := sites_some (G:=G) (p:=fun j => T j ∧ w = g j) (by omega)
    have k1 := sites_drop (G:=G) (p:=fun j => T j ∧ w = g j) ha
    obtain ⟨b,hb⟩ := sites_some (G:=G) (p:=fun j => (T j ∧ w = g j) ∧ j ≠ a) (by omega)
    have k2 := sites_drop (G:=G) (p:=fun j => (T j ∧ w = g j) ∧ j ≠ a) hb
    obtain ⟨c,hc⟩ := sites_some (G:=G) (p:=fun j => ((T j ∧ w = g j) ∧ j ≠ a) ∧ j ≠ b) (by omega)
    have da := (hg a ha.1).2; have db := (hg b hb.1.1).2; have dc := (hg c hc.1.1.1).2
    rw [← ha.2] at da; rw [← hb.1.2] at db; rw [← hc.1.1.2] at dc
    exact co.door_three hb.2.symm hc.1.2.symm hc.2.symm (h a ha.1).1 (h b hb.1.1).1 (h c hc.1.1.1).1 da db dc
  · rw [if_neg q]
    refine Nat.le_of_eq (Nat.eq_zero_of_not_pos fun p => ?_)
    obtain ⟨x,hx,k⟩ := sites_some p
    exact q (k ▸ (hg x hx).1)

theorem TwoCentres.symm {e f : V} (C : TwoCentres G r B e f) : TwoCentres G r B f e :=
  ⟨C.ne.symm,C.fr,C.er,C.ef,C.ee,C.two,C.one,fun x w p a o => (C.only x w p a o).symm,fun x p o => (C.pile x p o).symm⟩

/-- **The plain case of two centres is closed.** -/
theorem six_plain {c : Connected G} (L : SixLoss G c r A B) (d : Within G r) (pl : Plain A B) {e f : V}
    (C : TwoCentres G r B e f) : False := by
  classical
  have br := L.s.br
  have co := L.cost
  have six : sites G (fun v => 2 ≤ B v) = 6 := (sites_pairs pl).trans L.six
  have five : sites G (fun v => B v % 2 = 0) = 5 := (sites_evens (G:=G) B).trans L.five
  have near : ∀ {e f : V}, TwoCentres G r B e f → ∀ v, 2 ≤ B v → G.adj v e ∨ G.adj v f := by
    intro e f C v h
    obtain ⟨y,a,ey⟩ := fill_needed L.s.up L.s.bad L.s.size h
    rcases C.only v y h a ey with q | q
    · exact .inl (q ▸ a)
    · exact .inr (q ▸ a)
  -- every centre has two pairs
  have duo : ∀ {e f : V}, TwoCentres G r B e f → ∃ a b, a ≠ b ∧ 2 ≤ B a ∧ 2 ≤ B b ∧ G.adj a e ∧ G.adj b e := by
    intro e f C
    obtain ⟨a,pa,ae⟩ := C.one
    apply Classical.byContradiction; intro no
    have alone : ∀ x, x ≠ a → 2 ≤ B x → ¬ G.adj x e := fun x n p q => no ⟨x,a,n,p,pa,q,ae⟩
    have b3 := (pl a pa).1
    obtain ⟨x,_,_,k⟩ := L.no_crown d (e:=f) (x0:=a) ⟨C.fr,C.ef,by omega,⟨e,C.ne,C.er,pa,C.ee,.inr ae⟩,
      fun x n p => ⟨by have := (pl x p).1; omega,((near C x p).resolve_left (alone x n p))⟩,
      fun x w n p q o => (C.only x w p q o).resolve_left fun k => alone x n p (k ▸ q)⟩
    rcases k with k | ⟨k,k'⟩
    · have := (pl x (by omega)).1; omega
    · have := (pl x (by omega)).2; omega
  -- a centre within two steps has an even door
  have doored : ∀ {e f : V}, TwoCentres G r B e f → ¬ G.adj e r ∧ ∀ w, G.adj e w → G.adj w r → B w % 2 = 0 := by
    intro e f C
    obtain ⟨a,b,ab,pa,pb,ae,be⟩ := duo C
    exact ⟨co.duo_near ab pa pb ae be,fun w ew wr => co.duo_door ab pa pb ae be ew wr⟩
  -- a pair without a centre within two steps reaches a door for three pebbles
  have go : ∀ x, 2 ≤ B x → (G.adj x e → ¬ Close G r e) → (G.adj x f → ¬ Close G r f) → ∃ w, Door1 G r B x w := by
    intro x px he hf
    rcases Within.cases d x with q | q | ⟨w,a,b⟩ | ⟨y,w,a,b,k⟩
    · rw [q,br] at px; omega
    · exact (co.off px q).elim
    · exact ⟨w,b,.inl a⟩
    · by_cases o : B y % 2 = 1
      · exact ⟨w,k,.inr ⟨y,o,a,b⟩⟩
      · rcases C.only x y px a (by omega) with q | q
        · rw [q] at a b; exact (he a (.inr ⟨w,b,k⟩)).elim
        · rw [q] at a b; exact (hf a (.inr ⟨w,b,k⟩)).elim
  have free : ∀ {x w}, 2 ≤ B x → Door1 G r B x w → (B w % 2 = 0 ∧ w ≠ r) ∧ w ≠ e ∧ w ≠ f := fun px h =>
    ⟨⟨co.door_even px h,adj_ne h.1⟩,fun q => (doored C).1 (q ▸ h.1),fun q => (doored C.symm).1 (q ▸ h.1)⟩
  have k1 := sites_drop (G:=G) (p:=fun v => B v % 2 = 0) (a:=r) (by rw [br])
  have k2 := sites_drop (G:=G) (p:=fun v => B v % 2 = 0 ∧ v ≠ r) (a:=e) ⟨C.ee,C.er⟩
  have k3 := sites_drop (G:=G) (p:=fun v => (B v % 2 = 0 ∧ v ≠ r) ∧ v ≠ e) (a:=f) ⟨⟨C.ef,C.fr⟩,C.ne.symm⟩
  -- one centre near, the other far
  have half : ∀ {e f : V}, TwoCentres G r B e f → Close G r e → ¬ Close G r f → False := by
    intro e f C ce cf
    obtain ⟨g,eg,gr⟩ := ce.resolve_left (doored C).1
    have og := (doored C).2 g eg gr
    obtain ⟨a,b,ab,pa,pb,ae,be⟩ := duo C
    have le : sites G (fun v => 2 ≤ B v ∧ G.adj v e) ≤ 3 := by
      apply Classical.byContradiction; intro no
      obtain ⟨a,b,x,y,sa,sb,sx,sy,ab,xa,xb,ya,yb,xy⟩ := pick_four (G:=G) (S:=fun v => 2 ≤ B v ∧ G.adj v e) (by omega)
      exact L.s.bad (door_win br pl C.ee C.er eg gr og ab sa sb
        (.inr (.inr (.inl ⟨x,y,xa,xb,ya,yb,xy,sx.1,sy.1,sx.2,sy.2⟩))))
    have gf : g ≠ f := fun q => cf (.inl (q ▸ gr))
    have ge : g ≠ e := (adj_ne eg).symm
    have notg : ∀ x, 2 ≤ B x → ¬ G.adj x g := fun x px h => by
      rcases C.only x g px h og with q | q
      · exact ge q
      · exact gf q
    have few := co.doors (T:=fun x => 2 ≤ B x ∧ ¬ G.adj x e)
      (D:=fun w => (((B w % 2 = 0 ∧ w ≠ r) ∧ w ≠ e) ∧ w ≠ f) ∧ w ≠ g) fun x h => by
        refine ⟨h.1,?_⟩
        have xa : x ≠ a := fun q => h.2 (q ▸ ae)
        have xb : x ≠ b := fun q => h.2 (q ▸ be)
        have w1 : ∃ w, Door1 G r B x w := by
          rcases Within.cases d x with q | q | ⟨w,a,b⟩ | ⟨y,w,a,b,k⟩
          · have := h.1; rw [q,br] at this; omega
          · exact (co.off h.1 q).elim
          · exact ⟨w,b,.inl a⟩
          · by_cases o : B y % 2 = 1
            · exact ⟨w,k,.inr ⟨y,o,a,b⟩⟩
            · rcases C.only x y h.1 a (by omega) with q | q
              · exact (h.2 (q ▸ a)).elim
              · rw [q] at b; exact (cf (.inr ⟨w,b,k⟩)).elim
        obtain ⟨w,hw⟩ := w1
        refine ⟨w,⟨⟨⟨⟨co.door_even h.1 hw,adj_ne hw.1⟩,fun q => (doored C).1 (q ▸ hw.1)⟩,
          fun q => cf (.inl (q ▸ hw.1))⟩,fun q => ?_⟩,hw⟩
        exact co.duo_single ab pa pb h.1 (notg a pa) (notg b pb) xa xb ae be eg (q ▸ hw)
    have j1 := sites_drop (G:=G) (p:=fun v => B v % 2 = 0) (a:=r) (by rw [br])
    have j2 := sites_drop (G:=G) (p:=fun v => B v % 2 = 0 ∧ v ≠ r) (a:=e) ⟨C.ee,C.er⟩
    have j3 := sites_drop (G:=G) (p:=fun v => (B v % 2 = 0 ∧ v ≠ r) ∧ v ≠ e) (a:=f) ⟨⟨C.ef,C.fr⟩,C.ne.symm⟩
    have j4 := sites_drop (G:=G) (p:=fun v => ((B v % 2 = 0 ∧ v ≠ r) ∧ v ≠ e) ∧ v ≠ f) (a:=g) ⟨⟨⟨og,adj_ne gr⟩,ge⟩,gf⟩
    have cover := sites_mono (G:=G) (p:=fun v => 2 ≤ B v) (q:=fun v => (2 ≤ B v ∧ G.adj v e) ∨ (2 ≤ B v ∧ ¬ G.adj v e))
      fun v h => by by_cases q : G.adj v e
                    · exact .inl ⟨h,q⟩
                    · exact .inr ⟨h,q⟩
    have := sites_or (G:=G) (fun v => 2 ≤ B v ∧ G.adj v e) (fun v => 2 ≤ B v ∧ ¬ G.adj v e)
    omega
  by_cases ce : Close G r e
  · by_cases cf : Close G r f
    · obtain ⟨w,ew,wr⟩ := ce.resolve_left (doored C).1
      obtain ⟨w',fw,wr'⟩ := cf.resolve_left (doored C.symm).1
      exact L.no_doors pl C ew wr ((doored C).2 w ew wr) fw wr' ((doored C.symm).2 w' fw wr')
    · exact half C ce cf
  · by_cases cf : Close G r f
    · exact half C.symm cf ce
    · have few := co.doors (T:=fun x => 2 ≤ B x) (D:=fun w => ((B w % 2 = 0 ∧ w ≠ r) ∧ w ≠ e) ∧ w ≠ f) fun x px => by
        obtain ⟨w,hw⟩ := go x px (fun _ => ce) (fun _ => cf)
        have k := free px hw
        exact ⟨px,w,⟨⟨k.1,k.2.1⟩,k.2.2⟩,hw⟩
      omega
end Seven
#print axioms Seven.six_plain
