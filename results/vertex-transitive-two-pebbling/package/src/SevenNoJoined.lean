import SevenTight

/-! # No two joined full groups
    `no_joined`: let `C` be a counterexample as in `LossCore` with eight or more pairs. Then no path of odd
    sites joins the hubs of two full groups. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B K : Board V} {l : List V}
open Ports

theorem Line.up {P : Board V} {s x : V} (L : Line G P s x) : Delivers G (addBoard P (single x 2)) s 1 := by
  induction L with
  | edge a _ => exact dmono (fun y => by simp only [addBoard]; omega) (move_one (k := 1) (G.symm a) (lone _ 2))
  | @cons P Q v y x a _ e ih =>
    refine dmono (fun z => ?_) (move_one (k := 1) (G.symm a) (delivers_plus (i := 1) (j := 1) ih (lone y 1)))
    simp only [addBoard,e]; omega

/-- The part of a line beyond one of its sites. -/
theorem Line.beyond {Q : Board V} {s x : V} (L : Line G Q s x) : ∀ t, 1 ≤ Q t →
    ∃ P, (∀ y, P y + single t 1 y ≤ Q y) ∧ Line G P t x := by
  induction L with
  | edge _ z => intro t h; have := z t; omega
  | @cons P Q v y x _ L e ih =>
    intro t h
    by_cases c : t = y
    · subst c; exact ⟨P,fun z => by have := e z; omega,L⟩
    · have := e t; simp only [single,if_neg c] at this
      obtain ⟨P',l',L'⟩ := ih t (by omega)
      exact ⟨P',fun z => by have := e z; have := l' z; omega,L'⟩

/-- The part of a line before one of its sites carries a pebble there. -/
theorem Line.before {Q : Board V} {s x : V} (L : Line G Q s x) : ∀ t, 1 ≤ Q t →
    ∃ P, (∀ y, P y + single t 1 y ≤ Q y) ∧ ∀ X, Delivers G X s 2 → Delivers G (addBoard X P) t 1 := by
  induction L with
  | edge _ z => intro t h; have := z t; omega
  | @cons P Q v y x a _ e ih =>
    intro t h
    by_cases c : t = y
    · subst c
      exact ⟨fun _ => 0,fun z => by have := e z; show 0 + single t 1 z ≤ Q z; omega,fun X d =>
        dmono (fun z => by simp [addBoard]) (move_one (k := 1) a d)⟩
    · have := e t; simp only [single,if_neg c] at this
      obtain ⟨P',l',c'⟩ := ih t (by omega)
      refine ⟨addBoard P' (single y 1),fun z => by have := e z; have := l' z; simp only [addBoard]; omega,
        fun X d => ?_⟩
      exact dmono (fun z => by simp only [addBoard]; omega)
        (c' _ (delivers_plus (i := 1) (j := 1) (move_one (k := 1) a d) (lone y 1)))

theorem Line.thru {Q : Board V} {s x : V} (L : Line G Q s x) : ∀ X, Delivers G X s 2 →
    Delivers G (addBoard X Q) x 1 := by
  induction L with
  | edge a _ => exact fun X d => dmono (fun z => by simp only [addBoard]; omega) (move_one (k := 1) a d)
  | @cons P Q v y x a _ e ih =>
    exact fun X d => dmono (fun z => by have := e z; simp only [addBoard]; omega)
      (ih _ (delivers_plus (i := 1) (j := 1) (move_one (k := 1) a d) (lone y 1)))

/-- **Four pairs around one empty site, two of them at one hub.** Then `K` wins. -/
theorem Joined.clash (j : Joined G r A B K l) {P1 P3 P4 : Board V} {x1 x2 x3 x4 s h d : V}
    (le : ∀ x, (P1 x + single x1 2 x) + single x2 2 x + (P3 x + single x3 2 x) + (P4 x + single x4 2 x) ≤ K x)
    (L1 : Line G P1 s x1) (L3 : Line G P3 s x3) (L4 : Line G P4 s x4)
    (a1 : G.adj x1 h) (a2 : G.adj x2 h) (hd : G.adj h d) (dr : G.adj d r) (kh : K h = 1)
    (n31 : x3 ≠ x1) (n41 : x4 ≠ x1) : False := by
  have x1h : ¬ h = x1 := by
    rintro rfl; have := le h; simp only [single,if_true] at this; omega
  have x2h : ¬ h = x2 := by
    rintro rfl; have := le h; simp only [single,if_true] at this; omega
  have od : K x1 % 2 = 1 := by
    have := le x1; have := j.odd x1; simp only [single,if_true] at *; omega
  -- one more pebble on the hub
  have hub : ∀ X : Board V, Delivers G X h 1 →
      (∀ x, X x + single x1 2 x + single x2 2 x + single h 1 x ≤ K x) → False := by
    intro X dX leX
    refine j.lose (dmono (fun x => ?_) (near_two dr (move_one (k := 2) hd (delivers_plus (i := 3) (j := 1)
      (delivers_plus (i := 2) (j := 1) (delivers_plus (i := 1) (j := 1) dX
        (move_one (k := 1) a1 (lone x1 2))) (move_one (k := 1) a2 (lone x2 2))) (lone h 1)))))
    have := leX x; simp only [addBoard]; omega
  -- one more pebble on the first pile
  have pile : ∀ X : Board V, Delivers G X x1 1 →
      (∀ x, X x + single x1 3 x + single x2 2 x + single h 1 x ≤ K x) → False := by
    intro X dX leX
    refine j.lose (dmono (fun x => ?_) (near_two dr (move_one (k := 2) hd (delivers_plus (i := 3) (j := 1)
      (delivers_plus (i := 2) (j := 1) (move_one (k := 2) a1 (delivers_plus (i := 1) (j := 3) dX (lone x1 3)))
        (move_one (k := 1) a2 (lone x2 2))) (lone h 1)))))
    have := leX x; simp only [addBoard]; omega
  have split3 : ∀ x, single x1 3 x = single x1 2 x + single x1 1 x := fun x => by
    by_cases e : x = x1
    · simp only [single,if_pos e]
    · simp only [single,if_neg e]
  by_cases c3 : 1 ≤ P3 h
  · obtain ⟨P,lP,L⟩ := L3.beyond h c3
    refine hub _ L.up (fun x => ?_)
    have := le x; have := lP x; simp only [addBoard]; omega
  by_cases c4 : 1 ≤ P4 h
  · obtain ⟨P,lP,L⟩ := L4.beyond h c4
    refine hub _ L.up (fun x => ?_)
    have := le x; have := lP x; simp only [addBoard]; omega
  have M := delivers_plus (i := 1) (j := 1) L3.up L4.up
  by_cases c1 : 1 ≤ P1 h
  · obtain ⟨P,lP,c⟩ := L1.before h c1
    refine hub _ (c _ M) (fun x => ?_)
    have := le x; have := lP x; simp only [addBoard]; omega
  have at_h := le h
  -- the hub is not used, so its own pebble is free
  have free : ∀ X : Board V, X h = 0 → (∀ x, X x + single x1 3 x + single x2 2 x ≤ K x) →
      ∀ x, X x + single x1 3 x + single x2 2 x + single h 1 x ≤ K x := by
    intro X z a x
    by_cases e : x = h
    · subst e; simp only [single,if_neg x1h,if_neg x2h,if_true]; omega
    · have := a x; simp only [single,if_neg e] at *; omega
  have u3 : single x3 2 h = 0 := by
    have : single x3 2 h ≤ 1 := by omega
    by_cases e : h = x3
    · simp only [single,if_pos e] at this; omega
    · simp only [single,if_neg e]
  have u4 : single x4 2 h = 0 := by
    have : single x4 2 h ≤ 1 := by omega
    by_cases e : h = x4
    · simp only [single,if_pos e] at this; omega
    · simp only [single,if_neg e]
  by_cases p3 : 1 ≤ P3 x1
  · obtain ⟨P,lP,L⟩ := L3.beyond x1 p3
    refine pile _ L.up (free _ ?_ (fun x => ?_))
    · have := lP h; simp only [addBoard]; omega
    · have := le x; have := lP x; have := split3 x; simp only [addBoard]; omega
  by_cases p4 : 1 ≤ P4 x1
  · obtain ⟨P,lP,L⟩ := L4.beyond x1 p4
    refine pile _ L.up (free _ ?_ (fun x => ?_))
    · have := lP h; simp only [addBoard]; omega
    · have := le x; have := lP x; have := split3 x; simp only [addBoard]; omega
  by_cases p1 : 1 ≤ P1 x1
  · obtain ⟨P,lP,c⟩ := L1.before x1 p1
    refine pile _ (c _ M) (free _ ?_ (fun x => ?_))
    · have := lP h; simp only [addBoard]; omega
    · have := le x; have := lP x; have := split3 x; simp only [addBoard]; omega
  · refine pile _ (L1.thru _ M) (free _ ?_ (fun x => ?_))
    · simp only [addBoard]; omega
    · have := le x
      by_cases e : x = x1
      · subst e
        have a : single x3 2 x = 0 := by simp only [single,if_neg (Ne.symm n31)]
        have b : single x4 2 x = 0 := by simp only [single,if_neg (Ne.symm n41)]
        have c : single x 2 x = 2 := by simp only [single,if_true]
        have d : single x 3 x = 3 := by simp only [single,if_true]
        have p : single x2 2 x = 0 ∨ single x2 2 x = 2 := by
          by_cases e : x = x2
          · right; simp only [single,if_pos e]
          · left; simp only [single,if_neg e]
        simp only [addBoard]; omega
      · have a : single x1 2 x = 0 := by simp only [single,if_neg e]
        have b : single x1 3 x = 0 := by simp only [single,if_neg e]
        simp only [addBoard]; omega

/-- Among the crossings with fixed trail and door choose one with the least `E`. -/
theorem Legs.least {v h e : V} {T : Board V} : ∀ n, ∀ U E, mass G E = n → Legs G r K l v U E T h e →
    ∃ U E, Legs G r K l v U E T h e ∧ ∀ U' E', Legs G r K l v U' E' T h e → mass G E ≤ mass G E' := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U E m L
    by_cases c : ∃ U' E', Legs G r K l v U' E' T h e ∧ mass G E' < n
    · obtain ⟨U',E',L',lt⟩ := c; exact ih _ lt U' E' rfl L'
    · refine ⟨U,E,L,fun U' E' L' => ?_⟩
      apply Classical.byContradiction
      intro no; exact c ⟨U',E',L',by omega⟩

theorem pairs_even {A : Board V} (ea : ∀ v, A v % 2 = 0) : mass G A = 2 * pairSum G A := by
  have e : A = addBoard (fun v => A v / 2) (fun v => A v / 2) := by
    funext v; have := ea v; simp only [addBoard]; omega
  have m := congrArg (mass G) e
  rw [mass_add] at m
  have : mass G (fun v => A v / 2) = pairSum G A := rfl
  omega

/-- **No two joined full groups.** Let `C` satisfy the hypotheses of `LossCore`, with eight or more pairs and no
    pile next to an even site, and let it fail two. Then no path of odd sites joins the hubs of two full
    groups. -/
theorem no_joined {C : Board V} {u u' w w' : V} (d : Within G r) (all : Priced G r C) (root : C r = 0)
    (cost : ∀ W, leBoard W C → Solves G W r → pairSum G C + 2 ≤ mass G W) (ff : FillFree G C)
    (fail : ¬ Delivers G C r 2) (eight : 8 ≤ pairSum G C)
    (ma : mass G A = 4) (mb : mass G B = 4) (ea : ∀ v, A v % 2 = 0) (eb : ∀ v, B v % 2 = 0)
    (da : Delivers G A u 2) (db : Delivers G B u' 2)
    (uw : G.adj u w) (wr : G.adj w r) (uw' : G.adj u' w') (wr' : G.adj w' r)
    (path : PathList G u u' l) (ul : u ∈ l) (ul' : u' ∈ l) (nd : l.Nodup) (rl : r ∉ l)
    (le : leBoard (addBoard (sg l) (addBoard A B)) C) : False := by
  classical
  have f8 := joined_only_eight d all root cost ff fail ma mb ea eb da db uw wr uw' wr' path nd rl le
  have zero : ∀ v, C v % 2 = 0 → C v = 0 := fun v h => by have := ff.1 v; omega
  have co : Costly G r C := fun W a b => by have := cost W a b; omega
  have sh := pile_shape d co ff
  have doors := doors_half d co sh
  obtain ⟨K,eK,g⟩ := joined_gate all fail eight ma mb da db uw wr uw' wr' path nd rl le
  have link := linked_of_path path (port_hub db uw' wr') A (port_hub da uw wr)
  have eC : C = addBoard (addBoard K (sg l)) (addBoard A B) := by
    funext v; have := eK v; simp only [addBoard]; omega
  have j : Joined G r A B K l := by
    refine ⟨link,nd,rl,by rwa [← eC],g.lose,g.off,fun x h => ?_⟩
    by_cases xl : x ∈ l
    · exact g.off x xl
    · have := eK x; have := sg_zero xl; have := ea x; have := eb x; have := zero x
      omega
  have CK : ∀ x, K x = 0 → x ∉ l → C x = 0 := fun x k xl => by
    have := eK x; have := sg_zero xl; have := ea x; have := eb x; have := zero x; omega
  -- at most four pairs in `K`
  have pK : pairSum G K ≤ 4 := by
    have a := pairs_add (G := G) (X := K) (Y := addBoard A B) (K := C) (fun x => by
      have := eK x; simp only [addBoard]; omega)
    have b := pairs_add (G := G) (X := A) (Y := B) (K := addBoard A B) (fun _ => Nat.le_refl _)
    have := pairs_even (G := G) ea; have := pairs_even (G := G) eb
    omega
  obtain ⟨v,vl,x0,wl0,vw0,kv,kw0⟩ := g.two
  obtain ⟨m,ml,vm,km⟩ : ∃ m ∈ l, v ≠ m ∧ Solves G (addBoard K (single m 1)) r := ⟨x0,wl0,vw0,kw0⟩
  obtain ⟨zm,em,⟨zem,zmr⟩,oz,oe,Um,Em,Tm,hm,lem,gm,tm,am,sm⟩ := j.ends_exist vl ml vm kv km
  obtain ⟨zv,ev,⟨zev,zvr⟩,oz',oe',Uv,Ev,Tv,hv,lev,gv,tv,av,sv⟩ := j.ends_exist ml vl (Ne.symm vm) km kv
  have zz : zm ≠ zv := fun e => j.ends_apart ml vl (Ne.symm vm) oz (e ▸ oz')
  -- the count of empty sites
  let Bare : V → Prop := fun s => (C s = 0 ∧ s ≠ r) ∧ ¬ G.adj s r
  have split' : sites G (Exit G r C) + sites G Bare = sites G (fun v => C v = 0 ∧ v ≠ r) := by
    unfold sites
    rw [← total_add]
    refine total_congr fun v _ => ?_
    by_cases a : G.adj v r
    · have : v ≠ r := fun e => G.irrefl _ (e ▸ a)
      simp [Exit,Bare,a,this]
    · simp [Exit,Bare,a]
  have few := few_empty all root zero
  have bareOf : ∀ s, K s = 0 → s ∉ l → s ≠ r → ¬ G.adj s r → Bare s := fun s a b c e => ⟨⟨CK s a b,c⟩,e⟩
  have bm := bareOf zm oz.1 oz.2.1 oz.2.2.1 zmr
  have bv := bareOf zv oz'.1 oz'.2.1 oz'.2.2.1 zvr
  have two := length_le_sites (G := G) (Z := Bare) (L := [zm,zv]) (by simp [zz]) (by
    intro s h
    rcases List.mem_cons.1 h with h | h
    · exact h ▸ bm
    · rw [List.mem_singleton.1 h]; exact bv)
  simp only [List.length_cons,List.length_nil] at two
  have only : ∀ a b c, Bare a → Bare b → Bare c → a ≠ b → a ≠ c → b ≠ c → False := by
    intro a b c ha hb hc ab ac bc
    have := length_le_sites (G := G) (Z := Bare) (L := [a,b,c]) (by simp [ab,ac,bc]) (by
      intro s h
      rcases List.mem_cons.1 h with h | h
      · exact h ▸ ha
      · rcases List.mem_cons.1 h with h | h
        · exact h ▸ hb
        · rw [List.mem_singleton.1 h]; exact hc)
    simp only [List.length_cons,List.length_nil] at this
    omega
  -- both crossings end at doors
  have dm : G.adj em r := Classical.byContradiction fun no =>
    only em zm zv (bareOf em oe.1 oe.2.1 oe.2.2.1 no) bm bv (Ne.symm zem)
      (fun e => j.ends_apart ml vl (Ne.symm vm) oe (e ▸ oz')) zz
  have dv : G.adj ev r := Classical.byContradiction fun no =>
    only ev zm zv (bareOf ev oe'.1 oe'.2.1 oe'.2.2.1 no) bm bv
      (fun e => j.ends_apart ml vl (Ne.symm vm) oz (e ▸ oe')) (Ne.symm zev) zz
  have legs : ∀ {a h e : V} {U E T : Board V}, (∀ x, U x + E x + T x ≤ K x) → Delivers G U a 1 →
      Stem G K a h T → G.adj e h → G.adj e r → K e = 0 → e ∉ l → e ≠ r → Solves G (addBoard E (single e 1)) r →
      ∃ U E, Legs G r K l a U E T h e := by
    intro a h e U E T le' give t eh er e0 el er' s
    obtain ⟨E1,D1,_,l1,x1,_,_⟩ := split er' (fun h => j.lose (dmono (fun x => by have := le' x; omega) h)) s
    obtain ⟨U',E',_,_,L⟩ := Legs.trim (r := r) (l := l) (K := K) (T := T) (E := E1) (fun x => by
      have := le' x; have := l1 x; simp only [addBoard] at this; omega) give x1 t eh er e0 el
    exact ⟨U',E',L⟩
  obtain ⟨Uv,Ev,Lv⟩ := legs lev gv tv av dv oe'.1 oe'.2.1 oe'.2.2.1 sv
  obtain ⟨U1,E1,L1⟩ := legs lem gm tm am dm oe.1 oe.2.1 oe.2.2.1 sm
  obtain ⟨Um,Em,Lm,least⟩ := Legs.least _ U1 E1 rfl L1
  have umm : Um m = 0 := by have := Lm.le m; have := j.off m ml; omega
  have uvv : Uv v = 0 := by have := Lv.le v; have := j.off v vl; omega
  -- the first doubled empty site of each crossing
  obtain ⟨a,ha,Sa,Xa,ta,aa,a0,al,ar,lXa,dXa⟩ := j.way_in2 vl ml vm Lv (M := Um) (R := addBoard Em Tm)
    (fun x => by have := Lm.le x; simp only [addBoard]; omega) (Lm.out Lm.arr) _ Um m _ rfl
    (fun _ => Nat.le_refl _) .nil umm Lm.give
  obtain ⟨b,hb,Sb,Xb,tb,ab,b0,bl,br,lXb,dXb⟩ := j.way_in2 ml vl (Ne.symm vm) Lm (M := Uv) (R := addBoard Ev Tv)
    (fun x => by have := Lv.le x; simp only [addBoard]; omega) (Lv.out Lv.arr) _ Uv v _ rfl
    (fun _ => Nat.le_refl _) .nil uvv Lv.give
  have notdoor : ∀ {X : Board V} {z : V}, leBoard X K → Delivers G X z 2 → ¬ G.adj z r :=
    fun lX dX a => j.lose (dmono lX (near_two a dX))
  have ba := bareOf a a0 al ar (notdoor (fun x => by have := lXa x; have := Lm.le x; omega) dXa)
  have bb := bareOf b b0 bl br (notdoor (fun x => by have := lXb x; have := Lv.le x; omega) dXb)
  have clearb := j.clear ml vl (Ne.symm vm) Lm tb
  have ab' : a ≠ b := by
    rintro rfl
    refine j.no_meet ml vl (Ne.symm vm) (X := addBoard Em Tm) (Y := Xa) (fun x => ?_) (Lm.out Lm.arr)
      (.inl (move_one (k := 1) ab dXa)) tb
    have := lXa x; have := Lm.le x; have := clearb x; have := tb.ones x
    simp only [addBoard]; omega
  -- the second doubled empty site
  have ee : Em em = 0 := by have := Lm.le em; have := Lm.e0; omega
  obtain ⟨c,Xc,c0,cl,cr,lXc,dXc⟩ := j.door_in vl ml vm Lv Lm least _ Em em _ rfl (fun _ => Nat.le_refl _) .nil
    (fun x h => by simp at h) ee Lm.arr
  have bc := bareOf c c0 cl cr (notdoor (fun x => by have := lXc x; have := Lm.le x; omega) dXc)
  have cb : c ≠ b := by
    rintro rfl
    refine j.no_meet ml vl (Ne.symm vm) (X := Um) (Y := Xc) (fun x => ?_) (.inl Lm.give)
      (.inl (move_one (k := 1) ab dXc)) tb
    have := lXc x; have := Lm.le x; have := clearb x; have := tb.ones x
    omega
  have ca : c = a := Classical.byContradiction fun n => only c a b bc ba bb n cb ab'
  subst ca
  -- four lines, one pair each
  obtain ⟨Z1,Z2,l12,d1,d2⟩ := halve dXa
  obtain ⟨Z3,Z4,l34,d3,d4⟩ := halve dXc
  have leZ : leBoard (addBoard (addBoard Z1 Z2) (addBoard Z3 Z4)) K := fun x => by
    have := l12 x; have := l34 x; have := lXa x; have := lXc x; have := Lm.le x
    simp only [addBoard] at *; omega
  have p0 := pairs_add (G := G) leZ
  have p1 := pairs_add (G := G) (X := Z1) (Y := Z2) (K := addBoard Z1 Z2) (fun _ => Nat.le_refl _)
  have p2 := pairs_add (G := G) (X := Z3) (Y := Z4) (K := addBoard Z3 Z4) (fun _ => Nat.le_refl _)
  have at_c := leZ c
  simp only [addBoard] at at_c
  have some : ∀ {Z : Board V}, Z c = 0 → Delivers G Z c 1 → 1 ≤ pairSum G Z := by
    intro Z z dZ
    obtain ⟨x,hx⟩ := needs_pair z dZ
    have := half_le (G := G) (U := Z) x; omega
  have s1 := some (by omega) d1
  have s2 := some (by omega) d2
  have s3 := some (by omega) d3
  have s4 := some (by omega) d4
  obtain ⟨x1,P1,_,L1',e1⟩ := line_of (thin_of (G := G) (by omega)) (by omega) d1
  obtain ⟨x2,P2,_,L2',e2⟩ := line_of (thin_of (G := G) (by omega)) (by omega) d2
  obtain ⟨x3,P3,_,L3',e3⟩ := line_of (thin_of (G := G) (by omega)) (by omega) d3
  obtain ⟨x4,P4,_,L4',e4⟩ := line_of (thin_of (G := G) (by omega)) (by omega) d4
  have leP : ∀ x, (P1 x + single x1 2 x) + (P2 x + single x2 2 x) + (P3 x + single x3 2 x) +
      (P4 x + single x4 2 x) ≤ K x := fun x => by
    have := leZ x; have := e1 x; have := e2 x; have := e3 x; have := e4 x
    simp only [addBoard] at *; omega
  -- a hub and a door for each pile
  have ex : ∀ x, ∃ q : V × V, 2 ≤ C x → G.adj x q.1 ∧ C q.1 = 1 ∧ G.adj q.1 q.2 ∧ Exit G r C q.2 := by
    intro x
    by_cases h : 2 ≤ C x
    · obtain ⟨o,_,s⟩ := sh x h
      obtain ⟨u,a,m⟩ := outer_nbr d o
      obtain ⟨w,b,c⟩ := m.2.2
      exact ⟨(u,w),fun _ => ⟨a,(s u a m).1,b,c,(s u a m).2 w b c⟩⟩
    · exact ⟨(r,r),fun h' => absurd h' h⟩
  let q : V → V × V := fun x => Classical.choose (ex x)
  have hq : ∀ x, 2 ≤ C x → G.adj x (q x).1 ∧ C (q x).1 = 1 ∧ G.adj (q x).1 (q x).2 ∧ Exit G r C (q x).2 :=
    fun x => Classical.choose_spec (ex x)
  have CKle : ∀ x, K x ≤ C x := fun x => by have := eK x; omega
  have at2 : ∀ {t : V}, single t 2 t = 2 := by intro t; simp only [single,if_true]
  have c1 : 2 ≤ C x1 := by have h := leP x1; have := CKle x1; rw [at2] at h; omega
  have c2 : 2 ≤ C x2 := by have h := leP x2; have := CKle x2; rw [at2] at h; omega
  have c3 : 2 ≤ C x3 := by have h := leP x3; have := CKle x3; rw [at2] at h; omega
  have c4 : 2 ≤ C x4 := by have h := leP x4; have := CKle x4; rw [at2] at h; omega
  -- two piles at one door
  have fin : ∀ (x1 x2 x3 x4 : V) (P1 P3 P4 : Board V), 2 ≤ C x1 → 2 ≤ C x2 → 2 ≤ C x3 → 2 ≤ C x4 →
      (∀ x, (P1 x + single x1 2 x) + single x2 2 x + (P3 x + single x3 2 x) + (P4 x + single x4 2 x) ≤ K x) →
      Line G P1 c x1 → Line G P3 c x3 → Line G P4 c x4 → (q x1).2 = (q x2).2 → False := by
    intro x1 x2 x3 x4 P1 P3 P4 c1 c2 c3 c4 leP L1 L3 L4 same
    obtain ⟨a1,h1,b1,o1⟩ := hq x1 c1
    obtain ⟨a2,h2,b2,_⟩ := hq x2 c2
    have one : ∀ {t : V}, G.adj t (q t).1 → ∀ {w}, G.adj (q t).1 w →
        Delivers G (addBoard (single t 2) (single (q t).1 1)) w 1 := fun a _ b =>
      move_one (k := 1) b (delivers_plus (i := 1) (j := 1) (move_one (k := 1) a (lone _ 2)) (lone _ 1))
    have hubs : (q x1).1 = (q x2).1 := by
      apply Classical.byContradiction
      intro n
      have win := near_two o1.1 (delivers_plus (i := 1) (j := 1) (one a1 b1) (one a2 (same ▸ b2)))
      have cc := co _ (fun t => by
        have := leP t; have := CKle t
        by_cases e1 : t = (q x1).1
        · have n1 : ¬ t = x1 := fun e => by rw [← e1,e] at h1; omega
          have n2 : ¬ t = x2 := fun e => by rw [← e1,e] at h1; omega
          have n3 : ¬ t = (q x2).1 := fun e => n (e1.symm.trans e)
          simp only [addBoard,single,if_neg n1,if_neg n2,if_neg n3,if_pos e1]; rw [e1]; omega
        · by_cases e2 : t = (q x2).1
          · have n1 : ¬ t = x1 := fun e => by rw [← e2,e] at h2; omega
            have n2 : ¬ t = x2 := fun e => by rw [← e2,e] at h2; omega
            simp only [addBoard,single,if_neg n1,if_neg n2,if_neg e1,if_pos e2]; rw [e2]; omega
          · simp only [addBoard] at *
            have z1 : single (q x1).1 1 t = 0 := by simp only [single,if_neg e1]
            have z2 : single (q x2).1 1 t = 0 := by simp only [single,if_neg e2]
            omega) win
      rw [mass_add,mass_add,mass_add,mass_single,mass_single,mass_single,mass_single] at cc; omega
    have a2' : G.adj x2 (q x1).1 := hubs ▸ a2
    -- a third pair at this hub is a cheap win
    have third : ∀ t, (∀ x, single x1 2 x + single x2 2 x + single t 2 x ≤ K x) → t ≠ x1 := by
      intro t leT e
      have tt : G.adj t (q x1).1 := e ▸ a1
      have win := near_two o1.1 (move_one (k := 2) b1 (delivers_plus (i := 3) (j := 1)
        (delivers_plus (i := 2) (j := 1) (delivers_plus (i := 1) (j := 1) (move_one (k := 1) a1 (lone x1 2))
          (move_one (k := 1) a2' (lone x2 2))) (move_one (k := 1) tt (lone t 2))) (lone (q x1).1 1)))
      have cc := co _ (fun y => by
        have := leT y; have := CKle y
        by_cases e1 : y = (q x1).1
        · have n1 : ¬ y = x1 := fun e => by rw [← e1,e] at h1; omega
          have n2 : ¬ y = x2 := fun e => by rw [← e1,e] at h1; omega
          have n3 : ¬ y = t := fun h => n1 (h.trans e)
          simp only [addBoard,single,if_neg n1,if_neg n2,if_neg n3,if_pos e1]; rw [e1]; omega
        · have z1 : single (q x1).1 1 y = 0 := by simp only [single,if_neg e1]
          simp only [addBoard]; omega) win
      rw [mass_add,mass_add,mass_add,mass_single,mass_single,mass_single,mass_single] at cc; omega
    -- the hub is not on the path
    have hl : (q x1).1 ∉ l := by
      intro hl
      have k1 : 2 ≤ K x1 := by have := leP x1; rw [at2] at this; omega
      have pair : Use G r (single x1 2) (q x1).1 := .inl (move_one (k := 1) a1 (lone x1 2))
      have go : ∀ {s h e : V} {U E T : Board V}, s ∈ l → s ≠ (q x1).1 → Legs G r K l s U E T h e → False := by
        intro s h e U E T sl ne L
        obtain ⟨X,uX,lX,xX⟩ := j.spare_pair L k1
        refine j.apart sl hl ne (fun x => ?_) uX pair
        have := lX x; have := L.le x
        by_cases e : x = x1
        · subst e; simp only [addBoard,single,if_true]; omega
        · simp only [addBoard,single,if_neg e]; omega
      by_cases s : v = (q x1).1
      · exact go ml (fun e => vm (s.trans e.symm)) Lm
      · exact go vl s Lv
    have kh : K (q x1).1 = 1 := by
      have := eK (q x1).1; have := sg_zero hl; have := ea (q x1).1; have := eb (q x1).1; omega
    exact j.clash leP L1 L3 L4 a1 a2' b1 o1.1 kh
      (third x3 fun x => by have := leP x; omega) (third x4 fun x => by have := leP x; omega)
  -- doors of `A` and `B`
  have sgu : ∀ {t}, t ∈ l → ∀ x, single t 1 x ≤ sg l x := by
    intro t tl x
    by_cases e : x = t
    · subst e; simp only [single,if_true]; exact List.one_le_count_iff.2 tl
    · simp only [single,if_neg e]; omega
  have cheap : ∀ {W : Board V} {w}, G.adj w r → Delivers G W w 2 → leBoard W C → mass G W ≤ 8 → False := by
    intro W w a dW lW m
    have := cost W lW (near_two a dW); omega
  have exitOf : ∀ {A : Board V} {u w}, mass G A = 4 → (∀ v, A v % 2 = 0) → Delivers G A u 2 → G.adj u w →
      G.adj w r → u ∈ l → (∀ x, A x + sg l x ≤ C x) → C w = 0 := by
    intro A u w mA evA dA uw wr ul lA
    apply Classical.byContradiction
    intro n
    have uw' : ¬ w = u := fun e => G.irrefl _ (e ▸ uw)
    refine cheap wr (delivers_plus (i := 1) (j := 1) (move_one (k := 1) uw (delivers_plus (i := 1) (j := 1)
      (dmono (fun _ => Nat.le_refl _) (by obtain ⟨F,p,q⟩ := dA; exact ⟨F,p,by omega⟩)) (lone u 1))) (lone w 1))
      (fun x => ?_) (by rw [mass_add,mass_add,mass_single,mass_single]; omega)
    have := lA x; have := sgu ul x
    by_cases e : x = w
    · subst e
      have := evA x; have := zero x
      simp only [addBoard,single,if_neg uw',if_true]; omega
    · simp only [addBoard]
      have : single w 1 x = 0 := by simp only [single,if_neg e]
      omega
  have apartOf : ∀ {A : Board V} {u w}, mass G A = 4 → (∀ v, A v % 2 = 0) → Delivers G A u 2 → G.adj u w →
      G.adj w r → u ∈ l → (∀ x, A x + sg l x + K x ≤ C x) → ∀ x, 2 ≤ K x → (q x).2 ≠ w := by
    intro A u w mA evA dA uw wr ul lA x kx e
    have cx : 2 ≤ C x := by have := CKle x; omega
    obtain ⟨a1,h1,b1,_⟩ := hq x cx
    rw [e] at b1
    have leK : ∀ y, single x 2 y ≤ K y := by
      intro y
      by_cases e : y = x
      · subst e; simp only [single,if_true]; omega
      · simp only [single,if_neg e]; omega
    by_cases hu : (q x).1 = u
    · rw [hu] at a1
      refine cheap wr (move_one (k := 2) uw (delivers_plus (i := 3) (j := 1) (delivers_plus (i := 2) (j := 1) dA
        (move_one (k := 1) a1 (lone x 2))) (lone u 1))) (fun y => ?_)
        (by rw [mass_add,mass_add,mass_single,mass_single]; omega)
      have := lA y; have := sgu ul y; have := leK y; simp only [addBoard]; omega
    · refine cheap wr (delivers_plus (i := 1) (j := 1) (move_one (k := 1) uw (delivers_plus (i := 1) (j := 1)
        (by obtain ⟨F,p,q⟩ := dA; exact ⟨F,p,by omega⟩ : Delivers G A u 1) (lone u 1)))
        (move_one (k := 1) b1 (delivers_plus (i := 1) (j := 1) (move_one (k := 1) a1 (lone x 2))
          (lone (q x).1 1)))) (fun y => ?_)
        (by rw [mass_add,mass_add,mass_add,mass_single,mass_single,mass_single]; omega)
      have := lA y; have := sgu ul y; have := leK y
      by_cases e : y = (q x).1
      · have n1 : ¬ y = u := fun h => hu (e.symm.trans h)
        have n2 : ¬ y = x := fun h => by rw [← e,h] at h1; omega
        have := evA y
        have cy : C y = 1 := e ▸ h1
        simp only [addBoard,single,if_neg n1,if_neg n2,if_pos e]; omega
      · have : single (q x).1 1 y = 0 := by simp only [single,if_neg e]
        simp only [addBoard]; omega
  have lA : ∀ x, A x + sg l x + K x ≤ C x := fun x => by have := eK x; omega
  have lB : ∀ x, B x + sg l x + K x ≤ C x := fun x => by have := eK x; omega
  have xA : Exit G r C w := ⟨wr,exitOf ma ea da uw wr ul (fun x => by have := lA x; omega)⟩
  have xB : Exit G r C w' := ⟨wr',exitOf mb eb db uw' wr' ul' (fun x => by have := lB x; omega)⟩
  have ww : w ≠ w' := by
    rintro rfl
    obtain ⟨X,Y,lX,dX,dY⟩ := halve db
    have mX := mass_mono G lX
    rw [mass_add] at mX
    obtain ⟨Z,lZ,mZ,dZ⟩ : ∃ Z, leBoard Z B ∧ mass G Z ≤ 2 ∧ Delivers G Z u' 1 := by
      by_cases c : mass G X ≤ 2
      · exact ⟨X,fun x => by have := lX x; simp only [addBoard] at this; omega,c,dX⟩
      · exact ⟨Y,fun x => by have := lX x; simp only [addBoard] at this; omega,by omega,dY⟩
    by_cases hu : u = u'
    · subst hu
      refine cheap wr (move_one (k := 2) uw (delivers_plus (i := 3) (j := 1) (delivers_plus (i := 2) (j := 1) da
        dZ) (lone u 1))) (fun y => ?_) (by rw [mass_add,mass_add,mass_single]; omega)
      have := eK y; have := sgu ul y; have := lZ y; simp only [addBoard]; omega
    · refine cheap wr (delivers_plus (i := 1) (j := 1) (move_one (k := 1) uw (delivers_plus (i := 1) (j := 1)
        (by obtain ⟨F,p,q⟩ := da; exact ⟨F,p,by omega⟩ : Delivers G A u 1) (lone u 1)))
        (move_one (k := 1) uw' (delivers_plus (i := 1) (j := 1) dZ (lone u' 1)))) (fun y => ?_)
        (by rw [mass_add,mass_add,mass_add,mass_single,mass_single]; omega)
      have := eK y; have := sgu ul y; have := sgu ul' y; have := lZ y
      have : single u 1 y + single u' 1 y ≤ sg l y := by
        by_cases e : y = u
        · have : ¬ y = u' := fun h => hu (e.symm.trans h)
          simp only [single,if_neg this] at *; omega
        · simp only [single,if_neg e] at *; omega
      simp only [addBoard]; omega
  have k1 : 2 ≤ K x1 := by have := leP x1; rw [at2] at this; omega
  have k2 : 2 ≤ K x2 := by have := leP x2; rw [at2] at this; omega
  have k3 : 2 ≤ K x3 := by have := leP x3; rw [at2] at this; omega
  have nA := apartOf ma ea da uw wr ul lA
  have nB := apartOf mb eb db uw' wr' ul' lB
  by_cases s12 : (q x1).2 = (q x2).2
  · exact fin x1 x2 x3 x4 P1 P3 P4 c1 c2 c3 c4 (fun x => by have := leP x; omega) L1' L3' L4' s12
  by_cases s13 : (q x1).2 = (q x3).2
  · exact fin x1 x3 x2 x4 P1 P2 P4 c1 c3 c2 c4 (fun x => by have := leP x; omega) L1' L2' L4' s13
  by_cases s23 : (q x2).2 = (q x3).2
  · exact fin x2 x3 x1 x4 P2 P1 P4 c2 c3 c1 c4 (fun x => by have := leP x; omega) L2' L1' L4' s23
  have five := length_le_sites (G := G) (Z := Exit G r C) (L := [w,w',(q x1).2,(q x2).2,(q x3).2]) (by
    simp [ww,s12,s13,s23,Ne.symm (nA x1 k1),Ne.symm (nA x2 k2),Ne.symm (nA x3 k3),Ne.symm (nB x1 k1),
      Ne.symm (nB x2 k2),Ne.symm (nB x3 k3)]) (by
    intro s h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h | h | h | h
    · exact h ▸ xA
    · exact h ▸ xB
    · exact h ▸ (hq x1 c1).2.2.2
    · exact h ▸ (hq x2 c2).2.2.2
    · exact h ▸ (hq x3 c3).2.2.2)
  simp only [List.length_cons,List.length_nil] at five
  omega
end Seven
#print axioms Seven.Joined.clash
#print axioms Seven.no_joined
