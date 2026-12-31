import SevenSpread

/-! # The count for spread-out boards
    `spread_count` and `spread_split`, as described in `SevenSpread`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

/-- **Spread-out boards have at least as many even sites as pairs.** -/
theorem spread_count (d : Within G r) (br : B r = 0) (co : Costly G r B) (three : ∀ x, 2 ≤ B x → B x = 3)
    (fork : ¬ Forked G r B) (near : ∀ x e, 2 ≤ B x → G.adj x e → B e % 2 = 0 → Close G r e)
    (spread : ∀ E : V → Prop, (∀ e, E e → e ≠ r ∧ B e % 2 = 0) → sites G (TiedIn G r B E) ≤ 2 * sites G E) :
    sites G (fun v => 2 ≤ B v) ≤ sites G (fun v => v ≠ r ∧ B v % 2 = 0) := by
  classical
  let Da : V → Prop := fun x => 2 ≤ B x ∧ ∃ w, Door1 G r B x w
  let Db : V → Prop := fun x => 2 ≤ B x ∧ ¬ ∃ w, Door1 G r B x w
  let H : V → Prop := fun e => (e ≠ r ∧ B e % 2 = 0) ∧ ∃ a b, a ≠ b ∧ Db a ∧ Db b ∧ G.adj a e ∧ G.adj b e
  let L : V → Prop := fun e => (e ≠ r ∧ B e % 2 = 0) ∧ ¬ H e ∧ ∃ a, Db a ∧ G.adj a e
  have notdoor : ∀ {a e : V}, Db a → G.adj a e → ¬ G.adj e r := fun da ae er => da.2 ⟨_,er,.inl ae⟩
  have evenNbr : ∀ x, Db x → ∃ e, G.adj x e ∧ e ≠ r ∧ B e % 2 = 0 := by
    intro x dx
    rcases Within.cases d x with q | q | ⟨w,a,b⟩ | ⟨y,w,a,b,c⟩
    · have := dx.1; rw [q,br] at this; omega
    · exact (pair_off co dx.1 q).elim
    · exact (dx.2 ⟨w,b,.inl a⟩).elim
    · refine ⟨y,a,fun q => pair_off co dx.1 (q ▸ a),?_⟩
      apply Classical.byContradiction; intro o
      exact dx.2 ⟨w,c,.inr ⟨y,by omega,a,b⟩⟩
  obtain ⟨δ,hδ⟩ : ∃ δ : V → V, ∀ x, Da x → Door1 G r B x (δ x) := by
    refine Classical.axiomOfChoice (r:=fun x w => Da x → Door1 G r B x w) fun x => ?_
    by_cases q : Da x
    · obtain ⟨w,h⟩ := q.2; exact ⟨w,fun _ => h⟩
    · exact ⟨x,fun k => (q k).elim⟩
  obtain ⟨dr,hdr⟩ : ∃ dr : V → V, ∀ e, H e → G.adj e (dr e) ∧ G.adj (dr e) r := by
    refine Classical.axiomOfChoice (r:=fun e w => H e → G.adj e w ∧ G.adj w r) fun e => ?_
    by_cases q : H e
    · obtain ⟨a,_,_,da,_,ae,_⟩ := q.2
      rcases near a e da.1 ae q.1.2 with k | ⟨w,h⟩
      · exact (notdoor da ae k).elim
      · exact ⟨w,fun _ => h⟩
    · exact ⟨e,fun k => (q k).elim⟩
  let S2 : V → Prop := fun e => H e ∧ ∃ e', H e' ∧ e' ≠ e ∧ dr e' = dr e
  let S1 : V → Prop := fun e => H e ∧ ¬ ∃ e', H e' ∧ e' ≠ e ∧ dr e' = dr e
  let W1 : V → Prop := fun w => ∃ x, Da x ∧ w = δ x
  let D1 : V → Prop := fun w => ∃ e, S1 e ∧ w = dr e
  let D2 : V → Prop := fun w => ∃ e, S2 e ∧ w = dr e
  let Dl : V → Prop := fun x => Db x ∧ ∃ e, L e ∧ G.adj x e
  let Dh2 : V → Prop := fun x => Db x ∧ ∃ e, S2 e ∧ G.adj x e
  let Dh1 : V → Prop := fun x => Db x ∧ (¬ ∃ e, L e ∧ G.adj x e) ∧ ¬ ∃ e, S2 e ∧ G.adj x e
  -- the four kinds of pairs
  have b1 : sites G Da ≤ sites G W1 := sites_inj δ (fun x h => ⟨x,h,rfl⟩) fun x y hx hy q => by
    apply Classical.byContradiction; intro ne
    have k := hδ x hx; have k' := hδ y hy
    rw [← q] at k'
    exact door_once co three fork ne hx.1 hy.1 k k'
  have b2 : sites G Dl ≤ sites G L := by
    obtain ⟨g,hg⟩ : ∃ g : V → V, ∀ x, Dl x → L (g x) ∧ G.adj x (g x) := by
      refine Classical.axiomOfChoice (r:=fun x e => Dl x → L e ∧ G.adj x e) fun x => ?_
      by_cases q : Dl x
      · obtain ⟨e,h⟩ := q.2; exact ⟨e,fun _ => h⟩
      · exact ⟨x,fun k => (q k).elim⟩
    refine sites_inj g (fun x h => (hg x h).1) fun x y hx hy q => ?_
    apply Classical.byContradiction; intro ne
    have k := hg x hx; have k' := hg y hy
    rw [← q] at k'
    exact k.1.2.1 ⟨k.1.1,x,y,ne,hx.1,hy.1,k.2,k'.2⟩
  have b3 : sites G Dh1 ≤ sites G S1 + sites G D1 := by
    have h1 : sites G Dh1 ≤ sites G (TiedIn G r B S1) := sites_mono fun x h => by
      have t := three x h.1.1
      refine ⟨by omega,by omega,fun w a => ?_⟩
      have wr : w ≠ r := fun q => pair_off co h.1.1 (q ▸ a)
      refine ⟨wr,?_⟩
      by_cases o : B w % 2 = 1
      · exact .inl o
      · have ev : B w % 2 = 0 := by omega
        have hw : H w := Classical.byContradiction fun n => h.2.1 ⟨w,⟨⟨wr,ev⟩,n,x,h.1,a⟩,a⟩
        exact .inr ⟨hw,fun k => h.2.2 ⟨w,⟨hw,k⟩,a⟩⟩
    have h2 := spread S1 fun e h => h.1.1
    have h3 : sites G S1 ≤ sites G D1 := sites_inj dr (fun e h => ⟨e,h,rfl⟩) fun e e' h h' q =>
      Classical.byContradiction fun ne => h.2 ⟨e',h'.1,fun k => ne k.symm,q.symm⟩
    omega
  have b4 : sites G Dh2 ≤ sites G S2 + sites G D2 := by
    obtain ⟨g,hg⟩ : ∃ g : V → V, ∀ x, Dh2 x → S2 (g x) ∧ G.adj x (g x) := by
      refine Classical.axiomOfChoice (r:=fun x e => Dh2 x → S2 e ∧ G.adj x e) fun x => ?_
      by_cases q : Dh2 x
      · obtain ⟨e,h⟩ := q.2; exact ⟨e,fun _ => h⟩
      · exact ⟨x,fun k => (q k).elim⟩
    rw [← times_sum (G:=G) Dh2 (fun x => dr (g x)),← times_sum (G:=G) S2 dr]
    show _ ≤ _ + total G.verts _
    rw [← total_add]
    refine total_le_total fun w _ => ?_
    rw [times_eq,times_eq]
    by_cases q : D2 w
    · rw [if_pos q]
      obtain ⟨e,he,we⟩ := id q
      obtain ⟨e',h',ne,same⟩ := he.2
      refine class_bound (G:=G) (N:=fun e x => Db x ∧ G.adj x e) ?_ (fun e h => ?_) ?_ (fun x h => ?_)
      · have k1 := sites_drop (G:=G) (p:=fun j => S2 j ∧ w = dr j) (a:=e) ⟨he,we⟩
        have k2 := sites_drop (G:=G) (p:=fun j => (S2 j ∧ w = dr j) ∧ j ≠ e) (a:=e')
          ⟨⟨⟨h',e,he.1,ne.symm,same.symm⟩,we.trans same.symm⟩,ne⟩
        omega
      · obtain ⟨a,b,ab,da,db,ae,be⟩ := h.1.1.2
        exact ⟨a,b,ab,⟨da,ae⟩,⟨db,be⟩⟩
      · intro e e' a b a' b' he he' na nb na' nb' ab ab' h1 h2 h3 h4
        have k := hdr e he.1.1; have k' := hdr e' he'.1.1
        rw [← he.2] at k; rw [← he'.2] at k'
        exact duo_apart co ab ab' h1 h2 h3 h4 na.1.1 nb.1.1 na'.1.1 nb'.1.1 na.2 nb.2 na'.2 nb'.2 k.1 k'.1 k.2
      · exact ⟨g x,⟨(hg x h.1).1,h.2⟩,h.1.1,(hg x h.1).2⟩
    · have zero : sites G (fun j => Dh2 j ∧ w = dr (g j)) = 0 := by
        apply Nat.eq_zero_of_not_pos; intro p
        obtain ⟨x,h,k⟩ := sites_some p
        exact q ⟨g x,(hg x h).1,k⟩
      omega
  have all : sites G (fun v => 2 ≤ B v) ≤ sites G (fun v => (Da v ∨ Dl v) ∨ (Dh1 v ∨ Dh2 v)) := sites_mono fun x px => by
    by_cases h1 : ∃ w, Door1 G r B x w
    · exact .inl (.inl ⟨px,h1⟩)
    by_cases h2 : ∃ e, L e ∧ G.adj x e
    · exact .inl (.inr ⟨⟨px,h1⟩,h2⟩)
    by_cases h3 : ∃ e, S2 e ∧ G.adj x e
    · exact .inr (.inr ⟨⟨px,h1⟩,h3⟩)
    · exact .inr (.inl ⟨⟨px,h1⟩,h2,h3⟩)
  have o1 := sites_or (G:=G) (fun v => Da v ∨ Dl v) (fun v => Dh1 v ∨ Dh2 v)
  have o2 := sites_or (G:=G) Da Dl
  have o3 := sites_or (G:=G) Dh1 Dh2
  -- the six kinds of even sites
  have doorW : ∀ w, W1 w → G.adj w r := fun w ⟨x,h,e⟩ => e ▸ (hδ x h).1
  have doorH : ∀ w e, H e → w = dr e → G.adj w r := fun w e h q => q ▸ (hdr e h).2
  have clash : ∀ w e, H e → w = dr e → ¬ W1 w := by
    rintro w e he we ⟨x,hx,wx⟩
    obtain ⟨a,b,ab,da,db,ae,be⟩ := he.2
    have k := hδ x hx; rw [← wx] at k
    have k' := hdr e he; rw [← we] at k'
    exact duo_single co ab da.1 db.1 hx.1 (fun q => da.2 ⟨w,q⟩) (fun q => db.2 ⟨w,q⟩) ae be k'.1 k
  have a1 := sites_apart (G:=G) (p:=W1) (q:=D1) fun w h ⟨e,he,q⟩ => clash w e he.1 q h
  have a2 := sites_apart (G:=G) (p:=fun w => W1 w ∨ D1 w) (q:=D2) fun w h ⟨e,he,q⟩ => by
    rcases h with h | ⟨e',he',q'⟩
    · exact clash w e he.1 q h
    · refine he'.2 ⟨e,he.1,fun k => ?_,q.symm.trans q'⟩
      rw [k] at he; exact he'.2 he.2
  have a3 := sites_apart (G:=G) (p:=S1) (q:=S2) fun e h h' => h.2 h'.2
  have a4 := sites_apart (G:=G) (p:=fun e => S1 e ∨ S2 e) (q:=L) fun e h h' => h'.2.1 (h.elim And.left And.left)
  have a5 := sites_apart (G:=G) (p:=fun w => (W1 w ∨ D1 w) ∨ D2 w) (q:=fun e => (S1 e ∨ S2 e) ∨ L e) fun v h h' => by
    have vr : G.adj v r := by
      rcases h with (h | ⟨e,he,q⟩) | ⟨e,he,q⟩
      · exact doorW v h
      · exact doorH v e he.1 q
      · exact doorH v e he.1 q
    have : ∃ a, Db a ∧ G.adj a v := by
      rcases h' with (h' | h') | h'
      · obtain ⟨a,_,_,da,_,ae,_⟩ := h'.1.2; exact ⟨a,da,ae⟩
      · obtain ⟨a,_,_,da,_,ae,_⟩ := h'.1.2; exact ⟨a,da,ae⟩
      · exact h'.2.2
    obtain ⟨a,da,av⟩ := this
    exact notdoor da av vr
  have evens := sites_mono (G:=G) (p:=fun v => ((W1 v ∨ D1 v) ∨ D2 v) ∨ ((S1 v ∨ S2 v) ∨ L v))
    (q:=fun v => v ≠ r ∧ B v % 2 = 0) fun v h => by
      have door : ∀ e, H e → v = dr e → v ≠ r ∧ B v % 2 = 0 := by
        intro e he q
        obtain ⟨a,b,ab,da,db,ae,be⟩ := he.2
        have k := hdr e he; rw [← q] at k
        exact ⟨adj_ne k.2,duo_door co ab da.1 db.1 ae be k.1 k.2⟩
      rcases h with ((⟨x,hx,q⟩ | ⟨e,he,q⟩) | ⟨e,he,q⟩) | ((h | h) | h)
      · have k := hδ x hx; rw [← q] at k
        exact ⟨adj_ne k.1,door_even co hx.1 k⟩
      · exact door e he.1 q
      · exact door e he.1 q
      · exact h.1.1
      · exact h.1.1
      · exact h.1
  omega

/-- A loss with seven or more donor pairs has no win of eight donor pebbles. -/
theorem costly_of_tight (up : HasRootedUpper G r 1 G.order) (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    (s : oddCount G B + pairSum G B = G.order + 1) (seven : 7 ≤ pairSum G B) : Costly G r B := by
  intro W le win
  apply Classical.byContradiction; intro few
  have split : B = addBoard W (fun v => B v - W v) := by funext v; have := le v; simp only [addBoard]; omega
  have m := congrArg (mass G) split
  rw [mass_add] at m
  have e := mass_eq_two_pairSum_add_odd G B
  have rest : Solves G (fun v => B v - W v) r := up _ (by omega)
  have two : Delivers G (addBoard W (fun v => B v - W v)) r 2 := plus_two win rest
  exact bad (solves1 (split ▸ two))

/-- **What a loss with seven or more single pairs must contain:** a fork, a far even neighbour of a pair, or a concentrated
    set of even sites. The root layer `A` is arbitrary. -/
theorem spread_split (d : Within G r) (up : HasRootedUpper G r 1 G.order) (br : B r = 0)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) (s : oddCount G B + pairSum G B = G.order + 1)
    (seven : 7 ≤ pairSum G B) (three : ∀ x, 2 ≤ B x → B x = 3) :
    Forked G r B ∨ (∃ x e, 2 ≤ B x ∧ G.adj x e ∧ B e % 2 = 0 ∧ ¬ Close G r e) ∨
      ∃ E : V → Prop, (∀ e, E e → e ≠ r ∧ B e % 2 = 0) ∧ 2 * sites G E + 1 ≤ sites G (TiedIn G r B E) := by
  classical
  apply Classical.byContradiction; intro no
  have h := spread_count d br (costly_of_tight up bad s seven) three (fun f => no (.inl f))
    (fun x e px a ev => Classical.byContradiction fun n => no (.inr (.inl ⟨x,e,px,a,ev,n⟩)))
    (fun E ev => Classical.byContradiction fun n => no (.inr (.inr ⟨E,ev,by omega⟩)))
  have pairs : sites G (fun v => 2 ≤ B v) = pairSum G B := by
    unfold sites pairSum
    refine total_congr fun v _ => ?_
    by_cases q : 2 ≤ B v
    · have := three v q; simp [q,this]
    · simp [q]; omega
  have e1 := (sites_evens (G:=G) B)
  have e2 := sites_drop (G:=G) (p:=fun v => B v % 2 = 0) (a:=r) (by rw [br])
  have e3 := sites_mono (G:=G) (p:=fun v => v ≠ r ∧ B v % 2 = 0) (q:=fun v => B v % 2 = 0 ∧ v ≠ r) fun v h => ⟨h.2,h.1⟩
  have e4 := evenCount_add_oddCount G B
  omega
end Seven
#print axioms Seven.spread_count
#print axioms Seven.spread_split
