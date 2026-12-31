import SevenLift

/-! # Two debts and one reserve
    `D = A + ⌊B/2⌋` is one pebble short. Lend one pebble to each of two pair sites `x`, `x'` and take one from a third pair
    site `z`. This board (`lent`) has the price, so it wins. If the two lent pebbles can be paid back in the donor layer, the
    two layers win. `pay` is the exact rule: arcs `n` are added to a one-layer win `m`, and the arcs `k` are played in the
    donor layer.
    `Tied`: a site with an odd donor pile of three or more whose only even neighbour is `e`.
    `two_debts`: let `x`, `x'`, `z` be tied to `e`. In a loss every one-layer win of `lent` has one of two forms.
    * `Common`: `x` and `x'` share an odd site `y`, not next to `z`, and `z` shares no other odd site with `x` or `x'`.
    * `Drains`: `x`, `x'` and `z` send everything to `e`, all four are used to the last pebble, and `e` sends only to the
      root or to even sites.
    `one_common`: the first form cannot hold for two choices of the reserve among three sites.
    Any graph, any root, any price, any shape of the other sites. No distance or connectivity hypothesis. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- **Paying back.** `n` is added to the win `m`; the part `k` of both is played in the donor layer. -/
theorem pay {A B X : Board V} {m n k : Arcs V} (f : Flow G r X m) (some : 1 ≤ into G m r)
    (edge : ∀ a b, 0 < n a b → G.adj a b) (stop : ∀ b, n r b = 0) (part : ∀ a b, k a b ≤ m a b + n a b)
    (kr : into G k r = 0)
    (low : ∀ v, v ≠ r → 4 * (outOf G m v + outOf G n v) + into G k v ≤
      2 * A v + B v + 2 * (into G m v + into G n v) + 2 * outOf G k v)
    (high : ∀ v, v ≠ r → 2 * (outOf G m v + outOf G n v) + 2 * outOf G k v ≤
      A v + 2 * B v + (into G m v + into G n v) + into G k v) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  refine lift_flow (X := fun v => 2 * outOf G (addArcs m n) v) (m := addArcs m n) (m1 := k) ⟨?_,?_,?_,?_⟩ part ?_ ?_ ?_
  · intro a b h
    simp only [addArcs] at h
    by_cases q : 0 < m a b
    · exact f.adj a b q
    · exact edge a b (by omega)
  · intro b; simp only [addArcs]; have := f.stop b; have := stop b; omega
  · rw [into_addArcs]; omega
  · intro v _; omega
  · rw [into_addArcs,kr]; omega
  · intro v vr; rw [outOf_addArcs,into_addArcs]; exact low v vr
  · intro v vr; rw [outOf_addArcs,into_addArcs]; exact high v vr

/-- One pebble more at `x` and at `x'`, one less at `z`. -/
def lent (A B : Board V) (x x' z : V) : Board V := fun v =>
  A v + B v / 2 + (if v = x then 1 else 0) + (if v = x' then 1 else 0) - (if v = z then 1 else 0)

theorem mass_lent {A B : Board V} {x x' z : V} (pz : 2 ≤ B z) :
    mass G (lent A B x x' z) = mass G A + pairSum G B + 1 := by
  have e : addBoard (lent A B x x' z) (single z 1) =
      addBoard (addBoard (addBoard A (halfFloor B)) (single x 1)) (single x' 1) := by
    funext v
    simp only [addBoard,lent,single,halfFloor]
    by_cases q : v = z
    · subst q; simp only [if_true]; omega
    · simp only [if_neg q]; omega
  have h := congrArg (mass G) e
  rw [mass_add,mass_add,mass_add,mass_add,mass_single,mass_single,mass_single] at h
  have : mass G (halfFloor B) = pairSum G B := rfl
  omega

/-- An odd donor pile of three or more whose only even neighbour is `e`, not next to the root. -/
structure Tied (G : Graph V) (r : V) (B : Board V) (e x : V) : Prop where
  b : 3 ≤ B x
  o : B x % 2 = 1
  xe : G.adj x e
  xr : x ≠ r
  off : ¬ G.adj x r
  only : ∀ w, G.adj x w → B w % 2 = 0 → w = e

/-- `x` and `x'` share an odd site away from `z`, and `z` shares no other odd site with them. -/
def Common (G : Graph V) (r : V) (B : Board V) (x x' z : V) : Prop :=
  ∃ y, y ≠ r ∧ B y % 2 = 1 ∧ G.adj x y ∧ G.adj x' y ∧ y ≠ z ∧ ¬ G.adj z y ∧
    ∀ t, t ≠ r → B t % 2 = 1 → t ≠ x → t ≠ x' → t ≠ y → G.adj z t → ¬ G.adj x' t ∧ ¬ G.adj x t

/-- Everything of `x`, `x'` and `z` goes to `e`, with nothing to spare. -/
structure Drains (G : Graph V) (r : V) (A B : Board V) (m : Arcs V) (e x x' z : V) : Prop where
  to : ∀ b, 0 < m x b → b = e
  to' : ∀ b, 0 < m x' b → b = e
  toz : ∀ b, 0 < m z b → b = e
  tx : 2 * outOf G m x = A x + B x / 2 + 1 + into G m x
  tx' : 2 * outOf G m x' = A x' + B x' / 2 + 1 + into G m x'
  tz : 2 * outOf G m z + 1 = A z + B z / 2 + into G m z
  te : 2 * outOf G m e = A e + B e / 2 + into G m e
  on : ∀ c, 0 < m e c → c = r ∨ B c % 2 = 0

theorem oneArc_edge {x b : V} (a : G.adj x b) : ∀ u w, 0 < oneArc x b u w → G.adj u w := by
  intro u w h; unfold oneArc at h; split at h
  · next e => rw [e.1,e.2]; exact a
  · omega

theorem oneArc_stop {x b : V} (xr : x ≠ r) : ∀ w, oneArc x b r w = 0 := by
  intro w; unfold oneArc; rw [if_neg (fun e => xr e.1.symm)]

theorem out_blank (v : V) : outOf G (fun _ _ => 0) v = 0 := total_zero_of_all_zero (fun _ _ => rfl)
theorem into_blank (v : V) : into G (fun _ _ => 0) v = 0 := total_zero_of_all_zero (fun _ _ => rfl)
theorem edge_add {m n : Arcs V} (h : ∀ a b, 0 < m a b → G.adj a b) (h' : ∀ a b, 0 < n a b → G.adj a b) :
    ∀ a b, 0 < addArcs m n a b → G.adj a b := by
  intro a b q; simp only [addArcs] at q
  by_cases p : 0 < m a b
  · exact h a b p
  · exact h' a b (by omega)

theorem stop_add {m n : Arcs V} (h : ∀ b, m r b = 0) (h' : ∀ b, n r b = 0) : ∀ b, addArcs m n r b = 0 := by
  intro b; simp only [addArcs]; have := h b; have := h' b; omega

/-- What a flow of `lent` says at each site. -/
theorem lent_bal {A B : Board V} {x x' z : V} {m : Arcs V} (f : Flow G r (lent A B x x' z) m) (pz : 2 ≤ B z)
    (v : V) (vr : v ≠ r) :
    2 * outOf G m v + (if v = z then 1 else 0) ≤
      A v + B v / 2 + into G m v + (if v = x then 1 else 0) + (if v = x' then 1 else 0) := by
  have := f.bal v vr
  simp only [lent] at this
  by_cases e : v = z
  · subst e; simp only [if_true] at this ⊢; omega
  · simp only [if_neg e] at this ⊢; omega

/-- The last step of a payment: the two rules at one site. -/
macro "settle_site" : tactic => `(tactic| (simp only [into_addArcs,outOf_addArcs,out_oneArc,into_oneArc,out_blank,into_blank]; grind))

set_option maxHeartbeats 3200000 in
/-- **Two debts, one reserve.** -/
theorem two_debts {A B : Board V} (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (ar : A r = 0) (br : B r = 0)
    {e x x' z : V} (er : e ≠ r) (ee : B e % 2 = 0) (T : Tied G r B e x) (T' : Tied G r B e x') (S : Tied G r B e z)
    (n : x ≠ x') (n1 : x ≠ z) (n2 : x' ≠ z) {m : Arcs V} (f : Flow G r (lent A B x x' z) m) :
    Common G r B x x' z ∨ Drains G r A B m e x x' z := by
  have pz : 2 ≤ B z := by have := S.b; omega
  have bal := lent_bal f pz
  have some : 1 ≤ into G m r := by
    have := f.hit
    simp only [lent,if_neg T.xr.symm,if_neg T'.xr.symm,if_neg S.xr.symm,ar,br] at this; omega
  have px := T.b; have px' := T'.b; have pz3 := S.b
  have ox := T.o; have ox' := T'.o; have oz := S.o
  have ne : ∀ {u w : V}, G.adj u w → u ≠ w := fun {u w} a q => G.irrefl u (by rwa [← q] at a)
  have ex := ne T.xe; have ex' := ne T'.xe; have ez := ne S.xe
  have xr := T.xr; have xr' := T'.xr; have zr := S.xr
  have to : ∀ {u b : V}, Tied G r B e u → 0 < m u b → b ≠ r ∧ (B b % 2 = 1 ∨ b = e) := fun {u b} t h => by
    have a := f.adj u b h
    refine ⟨fun q => t.off (q ▸ a),?_⟩
    by_cases o : B b % 2 = 0
    · exact .inr (t.only b a o)
    · exact .inl (by omega)
  have none : ∀ a b, 0 < (fun _ _ => 0 : Arcs V) a b → G.adj a b := fun _ _ h => absurd h (Nat.lt_irrefl 0)
  have win : ∀ n k : Arcs V, (∀ a b, 0 < n a b → G.adj a b) → (∀ b, n r b = 0) → (∀ a b, k a b ≤ m a b + n a b) →
      into G k r = 0 →
      (∀ v, v ≠ r → 4 * (outOf G m v + outOf G n v) + into G k v ≤
        2 * A v + B v + 2 * (into G m v + into G n v) + 2 * outOf G k v) →
      (∀ v, v ≠ r → 2 * (outOf G m v + outOf G n v) + 2 * outOf G k v ≤
        A v + 2 * B v + (into G m v + into G n v) + into G k v) → False :=
    fun n k a b c d g h => bad (pay f some a b c d g h)
  -- one lent pebble is not used at all, or neither
  have single : ∀ {u u' : V}, (u = x ∧ u' = x' ∨ u = x' ∧ u' = x) → 2 * outOf G m u' ≤ A u' + B u' / 2 + into G m u' →
      ∀ b, 0 < m u b → False := by
    intro u u' names slack b hb
    have Tu : Tied G r B e u := by rcases names with h | h <;> rw [h.1] <;> assumption
    obtain ⟨br',o⟩ := to Tu hb
    have ub := ne (f.adj u b hb)
    have low1 := oneArc_le hb
    rcases o with o | o
    · refine win (fun _ _ => 0) (oneArc u b) none (fun _ => rfl) (fun a c => by have := low1 a c; omega) ?_ ?_ ?_
      · rw [into_oneArc,if_neg (Ne.symm br')]
      all_goals
        intro v vr
        have h := bal v vr
        clear win bal to none ne low1 hb Tu f T T' S bad some
        settle_site
    · rw [o] at hb low1
      refine win (oneArc z e) (addArcs (oneArc u e) (oneArc z e)) (oneArc_edge S.xe) (oneArc_stop zr) ?_ ?_ ?_ ?_
      · intro a c; have := low1 a c; simp only [addArcs]; omega
      · rw [into_addArcs,into_oneArc,into_oneArc,if_neg (Ne.symm er)]
      all_goals
        intro v vr
        have h := bal v vr
        clear win bal to none ne low1 hb Tu f T T' S bad some
        settle_site
  have zero : ∀ {u : V}, (∀ b, 0 < m u b → False) → outOf G m u = 0 := fun {u} h =>
    total_zero_of_all_zero (fun b _ => Nat.eq_zero_of_not_pos (h b))
  have hx := bal x xr; have hx' := bal x' xr'; have hz := bal z zr; have he := bal e er
  simp only [if_true,if_neg n,if_neg n.symm,if_neg n1,if_neg n2,if_neg n1.symm,if_neg n2.symm,if_neg ex.symm,
    if_neg ex'.symm,if_neg ez.symm] at hx hx' hz he
  have rest : ¬ (2 * outOf G m x ≤ A x + B x / 2 + into G m x ∧ 2 * outOf G m x' ≤ A x' + B x' / 2 + into G m x') := by
    rintro ⟨s1,s2⟩
    refine win (fun _ _ => 0) (fun _ _ => 0) none (fun _ => rfl) (fun _ _ => Nat.zero_le _) (into_blank r) ?_ ?_
    all_goals
      intro v vr
      have h := bal v vr
      clear win bal to none ne single zero f T T' S bad some ar br
      settle_site
  have ux : A x + B x / 2 + into G m x < 2 * outOf G m x := by
    apply Classical.byContradiction; intro h
    have := zero (single (.inr ⟨rfl,rfl⟩) (by omega))
    exact rest ⟨by omega,by omega⟩
  have ux' : A x' + B x' / 2 + into G m x' < 2 * outOf G m x' := by
    apply Classical.byContradiction; intro h
    have := zero (single (.inl ⟨rfl,rfl⟩) (by omega))
    exact rest ⟨by omega,by omega⟩
  obtain ⟨b,hb⟩ := of_out (show 0 < outOf G m x by omega)
  obtain ⟨b',hb'⟩ := of_out (show 0 < outOf G m x' by omega)
  have two : ∀ {c c' : V}, 0 < m x c → 0 < m x' c' → ∀ u w, addArcs (oneArc x c) (oneArc x' c') u w ≤ m u w := by
    intro c c' h h' u w
    simp only [addArcs,oneArc]
    by_cases p : u = x ∧ w = c
    · have q : ¬ (u = x' ∧ w = c') := fun q => n (p.1.symm.trans q.1)
      rw [if_pos p,if_neg q,p.1,p.2]; exact h
    · rw [if_neg p]
      by_cases q : u = x' ∧ w = c'
      · rw [if_pos q,q.1,q.2]; omega
      · rw [if_neg q]; omega
  have apart : ∀ {c c' : V}, 0 < m x c → 0 < m x' c' → B c % 2 = 1 → B c' % 2 = 1 → c = c' := by
    intro c c' h h' o o'
    apply Classical.byContradiction; intro d
    have r1 := (to T h).1; have r2 := (to T' h').1
    have d1 := ne (f.adj _ _ h); have d2 := ne (f.adj _ _ h')
    refine win (fun _ _ => 0) (addArcs (oneArc x c) (oneArc x' c')) none (fun _ => rfl)
      (fun u w => by have := two h h' u w; omega) ?_ ?_ ?_
    · rw [into_addArcs,into_oneArc,into_oneArc,if_neg r1.symm,if_neg r2.symm]
    all_goals
      intro v vr
      have g := bal v vr
      clear win bal to none ne single zero two h h' f T T' S bad some ar br rest hx hx' hz he ux ux' hb hb'
      settle_site
  have mixed : ∀ {c c' : V}, 0 < m x c → 0 < m x' c' → (c = e ∧ B c' % 2 = 1 ∨ c' = e ∧ B c % 2 = 1) → False := by
    intro c c' h h' o
    have r1 := (to T h).1; have r2 := (to T' h').1
    have d1 := ne (f.adj _ _ h); have d2 := ne (f.adj _ _ h')
    refine win (oneArc z e) (addArcs (addArcs (oneArc x c) (oneArc x' c')) (oneArc z e)) (oneArc_edge S.xe) (oneArc_stop zr)
      (fun u w => by have := two h h' u w; simp only [addArcs] at this ⊢; omega) ?_ ?_ ?_
    · rw [into_addArcs,into_addArcs,into_oneArc,into_oneArc,into_oneArc,if_neg r1.symm,if_neg r2.symm,if_neg er.symm]
    all_goals
      intro v vr
      have g := bal v vr
      clear win bal to none ne single zero two h h' f T T' S bad some ar br rest hx hx' hz he ux ux' hb hb' apart
      settle_site
  by_cases odd : (∃ y, 0 < m x y ∧ B y % 2 = 1) ∨ ∃ y, 0 < m x' y ∧ B y % 2 = 1
  · -- all arcs of `x` and `x'` go to one odd site
    have both : ∃ y, 0 < m x y ∧ 0 < m x' y ∧ B y % 2 = 1 := by
      rcases odd with ⟨y,h,o⟩ | ⟨y,h,o⟩
      · rcases (to T' hb').2 with o' | o'
        · rw [← apart h hb' o o'] at hb'; exact ⟨y,h,hb',o⟩
        · exact (mixed h hb' (.inr ⟨o',o⟩)).elim
      · rcases (to T hb).2 with o' | o'
        · rw [apart hb h o' o] at hb; exact ⟨y,hb,h,o⟩
        · exact (mixed hb h (.inl ⟨o',o⟩)).elim
    obtain ⟨y,h,h',o⟩ := both
    have yr := (to T h).1
    have d1 := ne (f.adj _ _ h); have d2 := ne (f.adj _ _ h')
    have le := two h h'
    have yz : y ≠ z := by
      intro q; subst q
      refine win (fun _ _ => 0) (addArcs (oneArc x y) (oneArc x' y)) none (fun _ => rfl)
        (fun u w => by have := le u w; omega) ?_ ?_ ?_
      · rw [into_addArcs,into_oneArc,into_oneArc,if_neg yr.symm]
      all_goals
        intro v vr
        have g := bal v vr
        clear win bal to none ne single zero two f T T' S bad some ar br rest ux ux' hb hb' apart mixed hx hx' hz he h h' le
        settle_site
    have far : ¬ G.adj z y := by
      intro a
      refine win (oneArc z y) (addArcs (addArcs (oneArc x y) (oneArc x' y)) (oneArc z y)) (oneArc_edge a)
        (oneArc_stop zr) (fun u w => by have := le u w; simp only [addArcs] at this ⊢; omega) ?_ ?_ ?_
      · rw [into_addArcs,into_addArcs,into_oneArc,into_oneArc,into_oneArc,if_neg yr.symm]
      all_goals
        intro v vr
        have g := bal v vr
        clear win bal to none ne single zero two f T T' S bad some ar br rest ux ux' hb hb' apart mixed hx hx' hz he h h' le
        settle_site
    refine .inl ⟨y,yr,o,f.adj _ _ h,f.adj _ _ h',yz,far,fun t tr ot tx tx' ty at_ => ⟨fun a => ?_,fun a => ?_⟩⟩
    · have tz := ne at_
      have low1 := oneArc_le h
      refine win (addArcs (oneArc z t) (oneArc t x')) (addArcs (oneArc x y) (addArcs (oneArc z t) (oneArc t x')))
        (edge_add (oneArc_edge at_) (oneArc_edge (G.symm a))) (stop_add (oneArc_stop zr) (oneArc_stop tr))
        (fun u w => by have := low1 u w; simp only [addArcs] at this ⊢; omega) ?_ ?_ ?_
      · rw [into_addArcs,into_addArcs,into_oneArc,into_oneArc,into_oneArc,if_neg yr.symm,if_neg tr.symm,if_neg xr'.symm]
      all_goals
        intro v vr
        have g := bal v vr
        clear win bal to none ne single zero two f T T' S bad some ar br rest ux ux' hb hb' apart mixed hx hx' hz he h h' le low1
        settle_site
    · have tz := ne at_
      have low1 := oneArc_le h'
      refine win (addArcs (oneArc z t) (oneArc t x)) (addArcs (oneArc x' y) (addArcs (oneArc z t) (oneArc t x)))
        (edge_add (oneArc_edge at_) (oneArc_edge (G.symm a))) (stop_add (oneArc_stop zr) (oneArc_stop tr))
        (fun u w => by have := low1 u w; simp only [addArcs] at this ⊢; omega) ?_ ?_ ?_
      · rw [into_addArcs,into_addArcs,into_oneArc,into_oneArc,into_oneArc,if_neg yr.symm,if_neg tr.symm,if_neg xr.symm]
      all_goals
        intro v vr
        have g := bal v vr
        clear win bal to none ne single zero two f T T' S bad some ar br rest ux ux' hb hb' apart mixed hx hx' hz he h h' le low1
        settle_site
  · -- everything goes to `e`
    have all : ∀ b, 0 < m x b → b = e := fun b h =>
      (to T h).2.resolve_left (fun o => odd (.inl ⟨b,h,o⟩))
    have all' : ∀ b, 0 < m x' b → b = e := fun b h =>
      (to T' h).2.resolve_left (fun o => odd (.inr ⟨b,h,o⟩))
    have h : 0 < m x e := by have q := hb; rw [all b hb] at q; exact q
    have h' : 0 < m x' e := by have q := hb'; rw [all' b' hb'] at q; exact q
    have le := two h h'
    have te : ¬ 2 * outOf G m e + 1 ≤ A e + B e / 2 + into G m e := by
      intro s
      refine win (fun _ _ => 0) (addArcs (oneArc x e) (oneArc x' e)) none (fun _ => rfl)
        (fun u w => by have := le u w; omega) ?_ ?_ ?_
      · rw [into_addArcs,into_oneArc,into_oneArc,if_neg er.symm]
      all_goals
        intro v vr
        have g := bal v vr
        clear win bal to none ne single zero two f T T' S bad some ar br rest ux ux' hb hb' apart mixed hx hx' hz he h h' le odd all all'
        settle_site
    have tz : ¬ 2 * outOf G m z + 2 ≤ A z + B z / 2 + into G m z := by
      intro s
      refine win (oneArc z e) (addArcs (oneArc x e) (oneArc x' e)) (oneArc_edge S.xe) (oneArc_stop zr)
        (fun u w => by have := le u w; omega) ?_ ?_ ?_
      · rw [into_addArcs,into_oneArc,into_oneArc,if_neg er.symm]
      all_goals
        intro v vr
        have g := bal v vr
        clear win bal to none ne single zero two f T T' S bad some ar br rest ux ux' hb hb' apart mixed hx hx' hz he h h' le odd all all' te
        settle_site
    have lift : ∀ {a c : V}, 0 < m a c → a ≠ x → a ≠ x' → ∀ u w,
        addArcs (addArcs (oneArc x e) (oneArc x' e)) (oneArc a c) u w ≤ m u w := by
      intro a c p ax ax' u w
      have := le u w
      simp only [addArcs,oneArc] at this ⊢
      by_cases q : u = a ∧ w = c
      · have q1 : ¬ (u = x ∧ w = e) := fun k => ax (q.1.symm.trans k.1)
        have q2 : ¬ (u = x' ∧ w = e) := fun k => ax' (q.1.symm.trans k.1)
        rw [if_pos q,if_neg q1,if_neg q2,q.1,q.2]; omega
      · rw [if_neg q]; omega
    refine .inr ⟨all,all',fun c hc => ?_,by omega,by omega,by omega,by omega,fun c hc => ?_⟩
    · rcases (to S hc).2 with o | o
      · exfalso
        have cr := (to S hc).1
        have d1 := ne (f.adj _ _ hc)
        have le3 := lift hc n1.symm n2.symm
        refine win (oneArc z e) (addArcs (addArcs (oneArc x e) (oneArc x' e)) (oneArc z c)) (oneArc_edge S.xe)
          (oneArc_stop zr) (fun u w => by have := le3 u w; omega) ?_ ?_ ?_
        · rw [into_addArcs,into_addArcs,into_oneArc,into_oneArc,into_oneArc,if_neg er.symm,if_neg cr.symm]
        all_goals
          intro v vr
          have g := bal v vr
          clear win bal to none ne single zero two f T T' S bad some ar br rest ux ux' hb hb' apart mixed hx hx' hz he h h' le odd all all' te tz le3 lift hc
          settle_site
      · exact o
    · by_cases cr : c = r
      · exact .inl cr
      by_cases o : B c % 2 = 0
      · exact .inr o
      exfalso
      have d1 := ne (f.adj _ _ hc)
      have le3 := lift hc ex.symm ex'.symm
      refine win (fun _ _ => 0) (addArcs (addArcs (oneArc x e) (oneArc x' e)) (oneArc e c)) none
        (fun _ => rfl) (fun u w => by have := le3 u w; omega) ?_ ?_ ?_
      · rw [into_addArcs,into_addArcs,into_oneArc,into_oneArc,into_oneArc,if_neg er.symm,if_neg (Ne.symm cr)]
      all_goals
        intro v vr
        have g := bal v vr
        clear win bal to none ne single zero two f T T' S bad some ar br rest ux ux' hb hb' apart mixed hx hx' hz he h h' le odd all all' te tz le3 lift hc
        settle_site
end Seven
#print axioms Seven.two_debts
