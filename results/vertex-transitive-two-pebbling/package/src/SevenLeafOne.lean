import SevenTrio
import SevenLeafJoined

/-! # The seven-pair leaf with at most five even sites
    `Filled C D`: `D` comes from `C` by fill moves (a pair fills an even neighbour) and by dropping one pebble of an even
    pile. Every fill uses one pair and one even site. A win on `D` costs at least nine when every filled site it uses
    counts double. So doors still get at most two pairs, and counting leaves one case: six pairs, three empty doors, three
    full groups. `trio_win` closes it.
    `one_spare`: a board of the leaf with at most five even sites that is not fill free delivers two. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

/-- `W` with one more pebble on every used site that is empty in `C`. -/
def dear (C W : Board V) : Board V := fun v => W v + if C v = 0 ∧ 1 ≤ W v then 1 else 0

structure Filled (G : Graph V) (r : V) (C D : Board V) : Prop where
  pile : ∀ v, 2 ≤ D v → 2 ≤ C v
  zero : ∀ v, D v = 0 → C v = 0
  root : D r = 0
  cost : ∀ W, leBoard W D → Solves G W r → 9 ≤ mass G (dear C W)
  up : Delivers G D r 2 → Delivers G C r 2
  num : evenCount G C + pairSum G D = evenCount G D + pairSum G C

theorem Filled.start {C : Board V} (root : C r = 0) (co : Costly G r C) : Filled G r C C := by
  refine ⟨fun _ h => h,fun _ h => h,root,fun W le s => ?_,fun h => h,rfl⟩
  have e : dear C W = W := by
    funext v; have := le v
    simp only [dear]
    by_cases h : C v = 0 ∧ 1 ≤ W v
    · omega
    · rw [if_neg h]; rfl
  rw [e]; exact co W le s

theorem Filled.cheap {C D W T : Board V} (F : Filled G r C D) (le : leBoard W D) (s : Solves G W r)
    (small : mass G T ≤ 8) (h : ∀ v, dear C W v ≤ T v) : False := by
  have := F.cost W le s
  have : mass G (dear C W) ≤ mass G T := total_le_total fun v _ => h v
  omega

theorem count_one (a : V) : total G.verts (fun v => if v = a then 1 else 0) = 1 :=
  total_ite_eq G.nodup (G.complete a) 1

theorem counts {D D' : Board V} {x y : V} (p : ∀ v, D v / 2 = D' v / 2 + if v = x then 1 else 0)
    (e : ∀ v, (if D v % 2 = 0 then 1 else 0) = (if D' v % 2 = 0 then 1 else 0) + if v = y then 1 else 0) :
    pairSum G D' + 1 = pairSum G D ∧ evenCount G D' + 1 = evenCount G D := by
  constructor
  · unfold pairSum
    rw [show total G.verts (fun v => D v / 2) = _ from total_congr fun v _ => p v,total_add,count_one]
  · unfold evenCount
    rw [show total G.verts (fun v => if D v % 2 = 0 then 1 else 0) = _ from total_congr fun v _ => e v,total_add,count_one]

/-- A board that is not fill free can be filled once more. -/
theorem Filled.next {C D : Board V} (F : Filled G r C D) (nf : ¬ FillFree G D) :
    ∃ D', Filled G r C D' ∧ pairSum G D' + 1 = pairSum G D := by
  classical
  by_cases ex : ∃ v, D v % 2 = 0 ∧ 2 ≤ D v
  · obtain ⟨v,ev,two⟩ := ex
    have vr : v ≠ r := fun e => by rw [e,F.root] at two; omega
    have le : leBoard (fun x => if x = v then D x - 1 else D x) D := fun x => by
      show (if x = v then D x - 1 else D x) ≤ D x
      split <;> omega
    have c := counts (G := G) (D := D) (D' := fun x => if x = v then D x - 1 else D x) (x := v) (y := v)
      (fun x => by
        by_cases e : x = v
        · simp only [if_pos e]; subst e; omega
        · simp only [if_neg e]; omega)
      (fun x => by
        by_cases e : x = v
        · subst e; simp only [if_true]
          rw [if_pos ev,if_neg (by omega)]
        · simp only [if_neg e]; omega)
    refine ⟨_,⟨fun x h => F.pile x (Nat.le_trans h (le x)),fun x h => ?_,?_,fun W l s => F.cost W (fun x => Nat.le_trans (l x) (le x)) s,
      fun h => F.up (delivers_mono (G := G) le h),?_⟩,c.1⟩
    · apply F.zero x
      by_cases e : x = v
      · subst e; simp only [if_true] at h; omega
      · simpa only [if_neg e] using h
    · show (if r = v then D r - 1 else D r) = 0
      rw [if_neg vr.symm]; exact F.root
    · have := F.num; have := c.1; have := c.2; omega
  have odd : ∀ v, D v = 0 ∨ D v % 2 = 1 := fun v => by
    by_cases h : D v % 2 = 0
    · exact .inl (Classical.byContradiction fun n => ex ⟨v,h,by omega⟩)
    · exact .inr (by omega)
  have fm : ∃ x y, 2 ≤ D x ∧ G.adj x y ∧ D y = 0 := by
    apply Classical.byContradiction
    intro no
    exact nf ⟨odd,fun x y a b => (odd y).resolve_left fun z => no ⟨x,y,a,b,z⟩⟩
  obtain ⟨x,y,two,a,z⟩ := fm
  have cx := F.pile x two
  have cy := F.zero y z
  have xy : x ≠ y := fun e => by rw [e] at two; omega
  have yr : y ≠ r := by
    intro e
    refine F.cheap (W := single x 2) (T := single x 2) (fun v => ?_) (near_two (e ▸ a) (lone x 2))
      (by rw [mass_single]; omega) (fun v => ?_)
    · by_cases h : v = x
      · subst h; simp only [single,if_true]; exact two
      · simp only [single,if_neg h]; omega
    · by_cases h : v = x
      · subst h; simp only [dear,single,if_true]; rw [if_neg (by omega)]; omega
      · simp only [dear,single,if_neg h]; simp
  have xr : x ≠ r := fun e => by rw [e,F.root] at two; omega
  have c := counts (G := G) (D := D) (D' := hop D x y) (x := x) (y := y)
    (fun v => by
      by_cases e : v = x
      · subst e; simp only [hop,if_true]; omega
      · by_cases e' : v = y
        · subst e'; simp only [hop,if_neg e,if_true]; omega
        · simp only [hop,if_neg e,if_neg e']; omega)
    (fun v => by
      by_cases e : v = x
      · subst e; simp only [hop,if_true,if_neg xy]
        have : (D v - 2) % 2 = D v % 2 := by omega
        rw [this]; omega
      · by_cases e' : v = y
        · subst e'; simp only [hop,if_neg e,if_true]
          rw [if_pos (by omega),if_neg (by omega)]
        · simp only [hop,if_neg e,if_neg e']; omega)
  refine ⟨hop D x y,⟨fun v h => ?_,fun v h => ?_,?_,fun W l s => ?_,fun h => F.up ?_,?_⟩,c.1⟩
  · by_cases e : v = x
    · subst e; exact cx
    · by_cases e' : v = y
      · subst e'; simp only [hop,if_neg e,if_true] at h; omega
      · simp only [hop,if_neg e,if_neg e'] at h; exact F.pile v h
  · by_cases e : v = x
    · subst e; simp only [hop,if_true] at h
      have := odd v; omega
    · by_cases e' : v = y
      · subst e'; exact cy
      · simp only [hop,if_neg e,if_neg e'] at h; exact F.zero v h
  · simp only [hop,if_neg xr.symm,if_neg yr.symm]; exact F.root
  · by_cases wy : W y = 0
    · refine F.cost W (fun v => ?_) s
      have := l v
      by_cases e : v = x
      · subst e; simp only [hop,if_true] at this; omega
      · by_cases e' : v = y
        · subst e'; omega
        · simp only [hop,if_neg e,if_neg e'] at this; exact this
    · have wy1 : W y = 1 := by
        have := l y
        simp only [hop,if_neg xy.symm,if_true] at this; omega
      let W' : Board V := fun v => if v = x then W v + 2 else if v = y then 0 else W v
      have back : hop W' x y = W := by
        funext v
        by_cases e : v = x
        · subst e; simp only [W',hop,if_true]; omega
        · by_cases e' : v = y
          · subst e'; simp only [W',hop,if_neg e,if_true]; omega
          · simp only [W',hop,if_neg e,if_neg e']
      have st : Step G W' W := back ▸ hop_step a (by simp only [W',if_true]; omega)
      have got := F.cost W' (fun v => by
        have := l v
        by_cases e : v = x
        · subst e; simp only [hop,if_true] at this; simp only [W',if_true]; omega
        · by_cases e' : v = y
          · subst e'; simp only [W',if_neg e,if_true]; omega
          · simp only [hop,if_neg e,if_neg e'] at this; simp only [W',if_neg e,if_neg e']; exact this) (Solves.of_step st s)
      have same : addBoard (dear C W') (single y 2) = addBoard (dear C W) (single x 2) := by
        funext v
        by_cases e : v = x
        · subst e
          simp only [addBoard,dear,single,W',if_true,if_neg xy]
          rw [if_neg (by omega),if_neg (by omega)]
        · by_cases e' : v = y
          · subst e'
            simp only [addBoard,dear,single,W',if_neg e,if_true]
            rw [if_neg (by omega),if_pos (by omega)]; omega
          · simp only [addBoard,dear,single,W',if_neg e,if_neg e']
      have m : mass G (addBoard (dear C W') (single y 2)) = mass G (addBoard (dear C W) (single x 2)) := by rw [same]
      rw [mass_add,mass_add,mass_single,mass_single] at m; omega
  · obtain ⟨E,p,q⟩ := h
    exact ⟨E,reach_trans (reach_step (hop_step a two)) p,q⟩
  · have := F.num; have := c.1; have := c.2; omega

/-- Fill until the board is fill free. -/
theorem Filled.finish {C : Board V} : ∀ (n : Nat) (D : Board V), pairSum G D = n → Filled G r C D →
    ∃ E, Filled G r C E ∧ FillFree G E ∧ pairSum G E ≤ n
  | n, D, h, F => by
    classical
    by_cases ff : FillFree G D
    · exact ⟨D,F,ff,Nat.le_of_eq h⟩
    · obtain ⟨D',F',e⟩ := F.next ff
      obtain ⟨E,a,b,c⟩ := Filled.finish (pairSum G D') D' rfl F'
      exact ⟨E,a,b,by omega⟩
  termination_by n => n
  decreasing_by omega

/-- Every pile of a fill-free filled board has an odd hub and an empty door. -/
theorem Filled.shape {C D : Board V} (F : Filled G r C D) (ff : FillFree G D) (d : Within G r) :
    ∃ q, HubDoor G r D q := by
  classical
  have ex : ∀ x, ∃ q : V × V, 2 ≤ D x → G.adj x q.1 ∧ D q.1 = 1 ∧ G.adj q.1 q.2 ∧ Exit G r D q.2 := by
    intro x
    by_cases two : 2 ≤ D x
    · have cx := F.pile x two
      have xr : x ≠ r := fun e => by rw [e,F.root] at two; omega
      have nr : ¬ G.adj x r := fun a => by have := ff.2 x r two a; rw [F.root] at this; omega
      have ddx : ∀ v, dear C (single x 2) v = single x 2 v := fun v => by
        by_cases h : v = x
        · subst h; simp only [dear,single,if_true]; rw [if_neg (by omega)]
        · simp only [dear,single,if_neg h]; simp
      have nm : ¬ ∃ w, G.adj x w ∧ G.adj w r := by
        rintro ⟨w,a,b⟩
        have ow := ff.2 x w two a
        have xw : x ≠ w := fun e => G.irrefl _ (e ▸ a)
        refine F.cheap (W := addBoard (single x 2) (single w 1)) (T := addBoard (single x 2) (single w 2)) (fun v => ?_)
          (near_two b (delivers_plus (i := 1) (j := 1) (move_one (k := 1) a (lone x 2)) (lone w 1)))
          (by rw [mass_add,mass_single,mass_single]; omega) (fun v => ?_)
        · by_cases h : v = x
          · subst h; simp only [addBoard,single,if_true,if_neg xw]; omega
          · by_cases h' : v = w
            · subst h'; simp only [addBoard,single,if_true,if_neg h]; omega
            · simp only [addBoard,single,if_neg h,if_neg h']; omega
        · by_cases h : v = x
          · subst h; simp only [dear,addBoard,single,if_true,if_neg xw]; rw [if_neg (by omega)]; omega
          · by_cases h' : v = w
            · subst h'; simp only [dear,addBoard,single,if_true,if_neg h]; split <;> omega
            · simp only [dear,addBoard,single,if_neg h,if_neg h']; simp
      obtain ⟨u,a,m⟩ := outer_nbr d (show Outer G r x from ⟨xr,nr,nm⟩)
      obtain ⟨w,b,c⟩ := m.2.2
      have ou := ff.2 x u two a
      have xu : x ≠ u := fun e => G.irrefl _ (e ▸ a)
      have uw : u ≠ w := fun e => G.irrefl _ (e ▸ b)
      have xw : x ≠ w := fun e => nr (e ▸ c)
      have w0 : D w = 0 := by
        apply Classical.byContradiction
        intro dw
        refine F.cheap (W := addBoard (single x 2) (addBoard (single u 1) (single w 1)))
          (T := addBoard (single x 2) (addBoard (single u 2) (single w 2))) (fun v => ?_)
          (near_two c ?_) (by rw [mass_add,mass_add,mass_single,mass_single,mass_single]; omega) (fun v => ?_)
        · by_cases h : v = x
          · subst h; simp only [addBoard,single,if_true,if_neg xw,if_neg xu]; omega
          · by_cases h' : v = u
            · subst h'; simp only [addBoard,single,if_true,if_neg h,if_neg uw]; omega
            · by_cases h'' : v = w
              · subst h''; simp only [addBoard,single,if_true,if_neg h,if_neg h']; omega
              · simp only [addBoard,single,if_neg h,if_neg h',if_neg h'']; omega
        · have g := delivers_plus (i := 1) (j := 1) (move_one (k := 1) b
            (delivers_plus (i := 1) (j := 1) (move_one (k := 1) a (lone x 2)) (lone u 1))) (lone w 1)
          exact delivers_mono (G := G) (fun v => Nat.le_of_eq (Nat.add_assoc _ _ _)) g
        · by_cases h : v = x
          · subst h; simp only [dear,addBoard,single,if_true,if_neg xw,if_neg xu]; rw [if_neg (by omega)]; omega
          · by_cases h' : v = u
            · subst h'; simp only [dear,addBoard,single,if_true,if_neg h,if_neg uw]; split <;> omega
            · by_cases h'' : v = w
              · subst h''; simp only [dear,addBoard,single,if_true,if_neg h,if_neg h']; split <;> omega
              · simp only [dear,addBoard,single,if_neg h,if_neg h',if_neg h'']; simp
      have u1 : D u = 1 := by
        apply Classical.byContradiction
        intro h
        have := ff.2 u w (by omega) b; omega
      exact ⟨(u,w),fun _ => ⟨a,u1,b,c,w0⟩⟩
    · exact ⟨(x,x),fun h => absurd h two⟩
  exact ⟨fun x => (ex x).choose,⟨fun x => (ex x).choose_spec⟩⟩

theorem Filled.same {C D : Board V} (F : Filled G r C D) {q : V → V × V} (H : HubDoor G r D q) {x y : V}
    (cx : 2 ≤ D x) (cy : 2 ≤ D y) (e : (q x).2 = (q y).2) : (q x).1 = (q y).1 := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨xh,hh,hw,door⟩ := H.pick x cx
  obtain ⟨yh,hh',hw',_⟩ := H.pick y cy
  rw [← e] at hw'
  have one : ∀ {t : V}, G.adj t (q t).1 → G.adj (q t).1 (q x).2 →
      Delivers G (addBoard (single t 2) (single (q t).1 1)) (q x).2 1 := fun a b =>
    move_one (k := 1) b (delivers_plus (i := 1) (j := 1) (move_one (k := 1) a (lone _ 2)) (lone _ 1))
  have win := near_two door.1 (delivers_plus (i := 1) (j := 1) (one xh hw) (one yh hw'))
  have xy : x ≠ y := fun e => ne (by rw [e])
  have px := F.pile x cx
  have py := F.pile y cy
  have key : ∀ t, (addBoard (addBoard (single x 2) (single (q x).1 1)) (addBoard (single y 2) (single (q y).1 1)) t ≤ D t) ∧
      dear C (addBoard (addBoard (single x 2) (single (q x).1 1)) (addBoard (single y 2) (single (q y).1 1))) t ≤
        addBoard (addBoard (single x 2) (single (q x).1 2)) (addBoard (single y 2) (single (q y).1 2)) t := by
    intro t
    by_cases e1 : t = x
    · have n1 : ¬ t = (q x).1 := fun e => by rw [← e,e1] at hh; omega
      have n2 : ¬ t = (q y).1 := fun e => by rw [← e,e1] at hh'; omega
      have n3 : ¬ t = y := fun e => xy (e1.symm.trans e)
      simp only [dear,addBoard,single,if_neg n1,if_neg n2,if_neg n3,if_pos e1]
      refine ⟨by rw [e1]; omega,?_⟩
      rw [if_neg (by rw [e1]; omega)]; omega
    · by_cases e2 : t = y
      · have n1 : ¬ t = (q x).1 := fun e => by rw [← e,e2] at hh; omega
        have n2 : ¬ t = (q y).1 := fun e => by rw [← e,e2] at hh'; omega
        simp only [dear,addBoard,single,if_neg n1,if_neg n2,if_neg e1,if_pos e2]
        refine ⟨by rw [e2]; omega,?_⟩
        rw [if_neg (by rw [e2]; omega)]; omega
      · by_cases e3 : t = (q x).1
        · have n2 : ¬ t = (q y).1 := fun e => ne (e3.symm.trans e)
          simp only [dear,addBoard,single,if_neg n2,if_neg e1,if_neg e2,if_pos e3]
          refine ⟨by rw [e3]; omega,?_⟩
          split <;> omega
        · by_cases e4 : t = (q y).1
          · simp only [dear,addBoard,single,if_neg e1,if_neg e2,if_neg e3,if_pos e4]
            refine ⟨by rw [e4]; omega,?_⟩
            split <;> omega
          · simp only [dear,addBoard,single,if_neg e1,if_neg e2,if_neg e3,if_neg e4]; simp
  exact F.cheap (fun t => (key t).1) win (by simp only [mass_add,mass_single]; omega) fun t => (key t).2

theorem Filled.few {C D : Board V} (F : Filled G r C D) {q : V → V × V} (H : HubDoor G r D q) (w : V) :
    mass G (load D q w) ≤ 2 := by
  apply Classical.byContradiction
  intro big
  obtain ⟨U,le,three,min⟩ := minimal_board (G := G) (fun U => 3 ≤ mass G U) _ (load D q w) rfl (by omega)
  obtain ⟨x,hx⟩ := some_site (G := G) (U := U) (by omega)
  have m3 : mass G U = 3 := by
    have := min x hx; have := mass_drop (G := G) hx; omega
  have info : ∀ y, 1 ≤ U y → (q y).2 = w ∧ 2 ≤ D y := fun y hy => load_at (Nat.le_trans hy (le y))
  obtain ⟨xw,cx⟩ := info x hx
  obtain ⟨_,hh,hw,door⟩ := H.pick x cx
  have g := gather_pairs (G := G) (h := (q x).1) 3 U m3 (fun y hy => by
    obtain ⟨a,b⟩ := info y hy
    exact F.same H b cx (a.trans xw.symm) ▸ (H.pick y b).1)
  have win := near_two door.1 (move_one (k := 2) hw (delivers_plus (i := 3) (j := 1) g (lone (q x).1 1)))
  have zz : U (q x).1 = 0 := by
    apply Classical.byContradiction
    intro n
    have := (info (q x).1 (by omega)).2; omega
  refine F.cheap (T := addBoard (fun y => 2 * U y) (single (q x).1 2)) (fun y => ?_) win
    (by rw [mass_add,mass_single,mass_double]; omega) (fun y => ?_)
  · have a := load_le (C := D) (q := q) (w := w) y; have b := le y
    by_cases e : y = (q x).1
    · subst e; simp only [addBoard,single,if_true]; omega
    · simp only [addBoard,single,if_neg e]; omega
  · by_cases e : y = (q x).1
    · subst e; simp only [dear,addBoard,single,if_true]; rw [zz]; split <;> omega
    · simp only [dear,addBoard,single,if_neg e]
      by_cases u : 1 ≤ U y
      · have := F.pile y (info y u).2
        rw [if_neg (by omega)]; omega
      · rw [if_neg (by omega)]; omega

theorem site_of {p : V → Prop} (h : 1 ≤ sites G p) : ∃ a, p a := by
  classical
  obtain ⟨x,hx⟩ := some_site (G := G) (U := fun v => if p v then 1 else 0) h
  by_cases e : p x
  · exact ⟨x,e⟩
  · simp only [if_neg e] at hx; omega

theorem three_sites {p : V → Prop} (h : sites G p = 3) :
    ∃ a b c, p a ∧ p b ∧ p c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ v, p v → v = a ∨ v = b ∨ v = c := by
  classical
  obtain ⟨a,ha⟩ := site_of (G := G) (p := p) (by omega)
  have h1 := sites_drop (G := G) ha
  obtain ⟨b,hb⟩ := site_of (G := G) (p := fun v => p v ∧ v ≠ a) (by omega)
  have h2 := sites_drop (G := G) (p := fun v => p v ∧ v ≠ a) hb
  obtain ⟨c,hc⟩ := site_of (G := G) (p := fun v => (p v ∧ v ≠ a) ∧ v ≠ b) (by omega)
  have h3 := sites_drop (G := G) (p := fun v => (p v ∧ v ≠ a) ∧ v ≠ b) hc
  refine ⟨a,b,c,ha,hb.1,hc.1.1,hb.2.symm,hc.1.2.symm,hc.2.symm,fun v hv => ?_⟩
  apply Classical.byContradiction
  intro no
  have h4 := sites_drop (G := G) (p := fun v => ((p v ∧ v ≠ a) ∧ v ≠ b) ∧ v ≠ c) (a := v)
    ⟨⟨⟨hv,fun e => no (.inl e)⟩,fun e => no (.inr (.inl e))⟩,fun e => no (.inr (.inr e))⟩
  omega

theorem two_units {U : Board V} (h : mass G U = 2) : ∃ a b, ∀ v, single a 1 v + single b 1 v ≤ U v := by
  obtain ⟨a,ha⟩ := some_site (G := G) (U := U) (by omega)
  have m := mass_drop (G := G) ha
  obtain ⟨b,hb⟩ := some_site (G := G) (U := drop U a) (by omega)
  refine ⟨a,b,fun v => ?_⟩
  by_cases e : v = a
  · subst e
    by_cases e' : v = b
    · subst e'; simp only [drop,if_true] at hb; simp only [single,if_true]; omega
    · simp only [single,if_true,if_neg e']; omega
  · by_cases e' : v = b
    · subst e'; simp only [drop,if_neg e] at hb; simp only [single,if_true,if_neg e]; omega
    · simp only [single,if_neg e,if_neg e']; omega

theorem load_sum {D : Board V} {q : V → V × V} : total G.verts (fun w => mass G (load D q w)) = pairSum G D :=
  (total_sort (G := G) (fun x => D x / 2) (fun x => (q x).2) G.verts).symm

theorem load_door {D : Board V} {q : V → V × V} (H : HubDoor G r D q) {w : V} (h : 1 ≤ mass G (load D q w)) :
    G.adj w r ∧ D w = 0 := by
  obtain ⟨x,hx⟩ := some_site h
  obtain ⟨xw,cx⟩ := load_at hx
  exact xw ▸ (H.pick x cx).2.2.2

theorem Filled.doors {C D : Board V} (F : Filled G r C D) {q : V → V × V} (H : HubDoor G r D q) :
    pairSum G D ≤ 2 * sites G (fun v => v ≠ r ∧ D v = 0) ∧
      ∀ d, (d ≠ r ∧ D d = 0) → pairSum G D = 2 * sites G (fun v => v ≠ r ∧ D v = 0) → mass G (load D q d) = 2 := by
  classical
  have each : ∀ w, mass G (load D q w) ≤ 2 * (if w ≠ r ∧ D w = 0 then 1 else 0) := fun w => by
    have two := F.few H w
    by_cases h : 1 ≤ mass G (load D q w)
    · obtain ⟨a,b⟩ := load_door H h
      rw [if_pos ⟨fun e => G.irrefl _ (e ▸ a),b⟩]; omega
    · omega
  have scale : total G.verts (fun w => 2 * (if w ≠ r ∧ D w = 0 then 1 else 0)) = 2 * sites G (fun v => v ≠ r ∧ D v = 0) := by
    unfold sites; rw [total_scale_left]
    exact congrArg (2 * ·) (total_congr fun v _ => by
      by_cases h : v ≠ r ∧ D v = 0
      · simp only [if_pos h]
      · simp only [if_neg h])
  constructor
  · rw [← load_sum (q := q),← scale]; exact total_le_total fun w _ => each w
  · intro d hd eq
    have two := F.few H d
    apply Classical.byContradiction
    intro ne
    have : total G.verts (fun w => mass G (load D q w) + if w = d then 1 else 0) ≤
        total G.verts (fun w => 2 * (if w ≠ r ∧ D w = 0 then 1 else 0)) := total_le_total fun w _ => by
      have e := each w
      by_cases h : w = d
      · subst h; rw [if_pos hd]; simp only [if_true]; omega
      · rw [if_neg h]; omega
    rw [total_add,load_sum,count_one,scale] at this; omega

/-- **Six pairs against three empty doors.** -/
theorem Filled.trio {C D : Board V} (F : Filled G r C D) (conn : IsKConnected G 2) (d : Within G r) (ff : FillFree G D)
    (six : pairSum G D = 6) (four : evenCount G D = 4) (pay : Pay G r) : Delivers G D r 2 := by
  classical
  obtain ⟨q,H⟩ := F.shape ff d
  have e := even_empty (G := G) F.root ff.1
  have three : sites G (fun v => v ≠ r ∧ D v = 0) = 3 := by omega
  obtain ⟨d₁,d₂,d₃,p₁,p₂,p₃,n₁₂,n₁₃,n₂₃,only⟩ := three_sites three
  have grp : ∀ z, (z ≠ r ∧ D z = 0) → ∃ g : Tri.Grp V, g.d = z ∧ g.Ok G r (fun _ => False) ∧ D g.a ≠ 0 ∧ D g.b ≠ 0 ∧ D g.h ≠ 0 ∧
      ∀ v, Tri.pr g v ≤ if (q v).2 = z then 2 * (D v / 2) else 0 := by
    intro z hz
    have two := (F.doors H).2 z hz (by omega)
    obtain ⟨a,b,le⟩ := two_units two
    have ha : 1 ≤ load D q z a := by have := le a; simp only [single,if_true] at this; omega
    have hb : 1 ≤ load D q z b := by have := le b; simp only [single,if_true] at this; omega
    obtain ⟨az,ca⟩ := load_at ha
    obtain ⟨bz,cb⟩ := load_at hb
    obtain ⟨ah,h1,hd,dr,_⟩ := H.pick a ca
    have bh := (H.pick b cb).1
    rw [← F.same H ca cb (az.trans bz.symm)] at bh
    rw [az] at hd dr
    refine ⟨⟨a,b,(q a).1,z⟩,rfl,⟨ah,bh,hd,dr,?_,?_,?_,id,id,id,id,?_,?_⟩,?_,?_,?_,fun v => ?_⟩
    · intro e; have e : a = r := e; rw [e,F.root] at ca; omega
    · intro e; have e : b = r := e; rw [e,F.root] at cb; omega
    · intro e; have e : (q a).1 = r := e; rw [e,F.root] at h1; omega
    · intro e; have e : a = z := e; rw [e,hz.2] at ca; omega
    · intro e; have e : b = z := e; rw [e,hz.2] at cb; omega
    · show D a ≠ 0; omega
    · show D b ≠ 0; omega
    · show D (q a).1 ≠ 0; omega
    · have := le v
      show single a 2 v + single b 2 v ≤ _
      rw [Tri.single_two,Tri.single_two]
      by_cases h : (q v).2 = z
      · simp only [load,if_pos h] at this; rw [if_pos h]; omega
      · simp only [load,if_neg h] at this; rw [if_neg h]; omega
  obtain ⟨g₁,e₁,o₁,a₁,b₁,h₁,l₁⟩ := grp d₁ p₁
  obtain ⟨g₂,e₂,o₂,a₂,b₂,h₂,l₂⟩ := grp d₂ p₂
  obtain ⟨g₃,e₃,o₃,a₃,b₃,h₃,l₃⟩ := grp d₃ p₃
  have t : Tri.Trio G r (fun _ => False) g₁ g₂ g₃ := by
    refine ⟨cutless_of_two conn,id,o₁,o₂,o₃,?_,?_,?_,?_,?_,?_⟩ <;>
    · constructor <;> intro e <;> simp_all
  have w := Tri.trio_win (cutless_of_two conn) t pay
  refine Can.deliver.1 (Can.more w fun v => ?_)
  have x₁ := l₁ v; have x₂ := l₂ v; have x₃ := l₃ v
  have o := ff.1 v
  have sum : Tri.pr g₁ v + Tri.pr g₂ v + Tri.pr g₃ v ≤ 2 * (D v / 2) := by
    by_cases c₁ : (q v).2 = d₁
    · rw [if_pos c₁] at x₁
      rw [if_neg fun h => n₁₂ (c₁.symm.trans h)] at x₂
      rw [if_neg fun h => n₁₃ (c₁.symm.trans h)] at x₃; omega
    · rw [if_neg c₁] at x₁
      by_cases c₂ : (q v).2 = d₂
      · rw [if_pos c₂] at x₂
        rw [if_neg fun h => n₂₃ (c₂.symm.trans h)] at x₃; omega
      · rw [if_neg c₂] at x₂
        have : (if (q v).2 = d₃ then 2 * (D v / 2) else 0) ≤ 2 * (D v / 2) := by split <;> omega
        omega
  have one : onSet (Tri.Od r (fun _ => False) g₁ g₂ g₃) v ≤ D v % 2 := by
    by_cases h : Tri.Od r (fun _ => False) g₁ g₂ g₃ v
    · have : D v ≠ 0 := fun z => by
        obtain ⟨_,vr,v1,v2,v3⟩ := h
        rcases only v ⟨vr,z⟩ with k | k | k
        · exact v1 (k.trans e₁.symm)
        · exact v2 (k.trans e₂.symm)
        · exact v3 (k.trans e₃.symm)
      simp only [onSet,if_pos h]; omega
    · simp only [onSet,if_neg h]; omega
  show onSet _ v + (Tri.pr g₁ v + Tri.pr g₂ v + Tri.pr g₃ v) ≤ D v
  omega

/-- **At most five even sites and a fill move: two wins.** -/
theorem one_spare {C : Board V} (conn : IsKConnected G 2) (d : Within G r) (seven : pairSum G C = 7) (root : C r = 0)
    (all : Priced G r C) (co : Costly G r C) (few : evenCount G C ≤ 5) (nf : ¬ FillFree G C) : Delivers G C r 2 := by
  classical
  obtain ⟨D,F,e⟩ := (Filled.start root co).next nf
  obtain ⟨E,F',ff,le⟩ := Filled.finish (pairSum G D) D rfl F
  obtain ⟨q,H⟩ := F'.shape ff d
  have a := (F'.doors H).1
  have b := even_empty (G := G) F'.root ff.1
  have n := F'.num
  refine F'.up (F'.trio conn d ff (by omega) (by omega) ?_)
  intro x y₁ y₂ y₃ y₄
  have s5 : sites G (fun v => v = r ∨ v = y₁ ∨ v = y₂ ∨ v = y₃ ∨ v = y₄) ≤ 5 := by
    have h1 := sites_or (G := G) (fun v => v = r) (fun v => v = y₁ ∨ v = y₂ ∨ v = y₃ ∨ v = y₄)
    have h2 := sites_or (G := G) (fun v => v = y₁) (fun v => v = y₂ ∨ v = y₃ ∨ v = y₄)
    have h3 := sites_or (G := G) (fun v => v = y₂) (fun v => v = y₃ ∨ v = y₄)
    have h4 := sites_or (G := G) (fun v => v = y₃) (fun v => v = y₄)
    simp only [sites_eq] at h1 h2 h3 h4; omega
  have s := barrier all (single x 3) (fun v => v = r ∨ v = y₁ ∨ v = y₂ ∨ v = y₃ ∨ v = y₄)
    (by rw [mass_single]; omega)
  have same : (fun v => (if v = r ∨ v = y₁ ∨ v = y₂ ∨ v = y₃ ∨ v = y₄ then 0 else 1) + 2 * single x 3 v) =
      fun v => (if v = r ∨ v = y₁ ∨ v = y₂ ∨ v = y₃ ∨ v = y₄ then 0 else 1) + if v = x then 6 else 0 := by
    funext v; by_cases h : v = x
    · subst h; simp only [single,if_true]
    · simp only [single,if_neg h]
  rw [← same]
  refine Eq.mp (congrArg (fun B => Solves G B r) ?_) s
  funext v
  by_cases h : v = r ∨ v = y₁ ∨ v = y₂ ∨ v = y₃ ∨ v = y₄
  · simp only [if_pos h]
  · simp only [if_neg h]

/-- Intermediate branch predicate: The leaf with the closed cases taken out: six even sites, or five even sites and no fill move. -/
def LeafLast : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (r : V), Connected G → Within G r →
    IsKConnected G 2 → ∀ C : Board V, pairSum G C = 7 → C r = 0 → Priced G r C → Costly G r C →
      (evenCount G C = 6 ∨ (evenCount G C = 5 ∧ FillFree G C)) →
      (FillFree G C → ∃ (A B : Board V) (h w h' w' : V), FullAt G r C A h w ∧ FullAt G r C B h' w' ∧
        (∀ x, A x + B x ≤ C x) ∧ Comp G C h h' ∧
        (¬ Rim G C h r → (∀ z, Rim G C h z → C z = 0 → G.adj z r) → 5 ≤ pairsOn G C (Comp G C h))) →
      ¬ EdgeMaximal (fun H => Delivers H C r 2) G

theorem leafJoined_iff_last : LeafJoined ↔ LeafLast := by
  constructor
  · intro h V _ G r c d k C seven root all co ev j
    exact h V G r c d k C seven root all co (by omega) (by omega) j
  · intro h V _ G r c d k C seven root all co hi lo j sat
    by_cases six : evenCount G C = 6
    · exact h V G r c d k C seven root all co (.inl six) j sat
    by_cases ff : FillFree G C
    · have F := Filled.start root co
      obtain ⟨q,H⟩ := F.shape ff d
      have a := (F.doors H).1
      have b := even_empty (G := G) root ff.1
      exact h V G r c d k C seven root all co (.inr ⟨by omega,ff⟩) j sat
    · exact sat.1 (one_spare k d seven root all co (by omega) ff)

theorem goal_of_last (seven : LeafLast) (six : CoreSix) : Goal := goal_of_joined (leafJoined_iff_last.2 seven) six
end Seven
#print axioms Seven.one_spare
#print axioms Seven.leafJoined_iff_last
#print axioms Seven.goal_of_last
