import SevenManyFull

/-! # Components of occupied sites
    `Comp G C u v`: `u` and `v` are joined by occupied sites of `C`.
    `reach_out`: one pile puts a pebble on any site next to its component.
    `home`: a pebble that arrives anywhere in the component of a full group wins with that group.
    `meet_three`: an empty site next to the components of three full groups gives a win inside those components.
    `two_parts`: two wins in separate parts of the board give two pebbles at the root.
    No cost, distance or connectivity is used. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

inductive Comp (G : Graph V) (C : Board V) : V → V → Prop where
  | refl {u} : 1 ≤ C u → Comp G C u u
  | step {u v w} : 1 ≤ C u → G.adj u v → Comp G C v w → Comp G C u w

namespace Comp
variable {C : Board V} {u v w : V}

theorem left (c : Comp G C u v) : 1 ≤ C u := by cases c <;> assumption

theorem right (c : Comp G C u v) : 1 ≤ C v := by induction c <;> assumption

theorem trans (a : Comp G C u v) (b : Comp G C v w) : Comp G C u w := by
  induction a with
  | refl _ => exact b
  | step p e _ ih => exact .step p e (ih b)

theorem symm (a : Comp G C u v) : Comp G C v u := by
  induction a with
  | refl p => exact .refl p
  | step p e q ih => exact ih.trans (.step q.left (G.symm e) (.refl p))
end Comp

theorem PathList.suffix {C : Board V} {u t : V} {l : List V} (p : PathList G u t l) (nd : l.Nodup)
    (on : ∀ v ∈ l, Comp G C v t) : ∀ q ∈ l, ∃ l', PathList G q t l' ∧ l'.Nodup ∧ ∀ v ∈ l', Comp G C v t := by
  induction p with
  | one u => intro q h; rw [List.mem_singleton.1 h]; exact ⟨[u],.one u,nd,on⟩
  | @cons u v t l e p ih =>
    intro q h
    rcases List.mem_cons.1 h with h | h
    · rw [h]; exact ⟨u :: l,.cons e p,nd,on⟩
    · exact ih (List.nodup_cons.1 nd).2 (fun v h => on v (List.mem_cons_of_mem _ h)) q h

/-- Joined sites are joined by a simple path. -/
theorem Comp.path {C : Board V} {u t : V} (c : Comp G C u t) :
    ∃ l, PathList G u t l ∧ l.Nodup ∧ ∀ v ∈ l, Comp G C v t := by
  induction c with
  | @refl u p => exact ⟨[u],.one u,by simp,fun v h => by rw [List.mem_singleton.1 h]; exact .refl p⟩
  | @step u v w p e q ih =>
    obtain ⟨l,a,b,c⟩ := ih
    by_cases h : u ∈ l
    · exact a.suffix b c u h
    · refine ⟨u :: l,.cons e a,List.nodup_cons.2 ⟨h,b⟩,fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with hx | hx
      · rw [hx]; exact .step p e q
      · exact c x hx

theorem sg_cons (u : V) (l : List V) (x : V) : sg (u :: l) x = single u 1 x + sg l x := by
  have := sg_split (V := V) [] l u x
  simpa [sg] using this

theorem sg_le {C : Board V} {l : List V} (nd : l.Nodup) (on : ∀ v ∈ l, 1 ≤ C v) : leBoard (sg l) C := by
  intro x
  by_cases h : x ∈ l
  · have := on x h
    have : sg l x ≤ 1 := List.nodup_iff_count.1 nd x
    omega
  · rw [sg_zero h]; omega

/-- A pebble arriving at the start of a path crosses it over the single pebbles. -/
theorem PathList.carry {u t : V} {l : List V} (p : PathList G u t l) :
    ∀ X : Board V, Delivers G X u 1 → Delivers G (addBoard X (sg l)) t 2 := by
  induction p with
  | one u =>
    intro X d
    exact dmono (fun x => by have := sg_cons u [] x; simp only [addBoard] at *; omega) (delivers_plus d (lone u 1))
  | @cons u v t l e p ih =>
    intro X d
    refine dmono (fun x => ?_) (ih _ (move_one (k := 1) e (delivers_plus (i := 1) (j := 1) d (lone u 1))))
    have := sg_cons u l x; simp only [addBoard] at *; omega

theorem PathList.pair {u t : V} {l : List V} (p : PathList G u t l) :
    Delivers G (addBoard (single u 2) (sg l)) t 2 := by
  cases p with
  | one u => exact dmono (fun x => by simp only [addBoard]; omega) (lone u 2)
  | @cons u v t l e p =>
    refine dmono (fun x => ?_) (p.carry _ (move_one (k := 1) e (lone u 2)))
    have := sg_cons u l x; simp only [addBoard] at *; omega

/-- `W` lies in `C`, inside the component of `u`. -/
structure Inside (G : Graph V) (C : Board V) (u : V) (W : Board V) : Prop where
  le : leBoard W C
  on : ∀ x, 1 ≤ W x → Comp G C u x

/-- A pile puts one pebble on any site next to its component. -/
theorem reach_out {C : Board V} (odd : ∀ v, C v = 0 ∨ C v % 2 = 1) {x t z : V} (two : 2 ≤ C x)
    (c : Comp G C x t) (e : G.adj t z) : ∃ W, Inside G C x W ∧ Delivers G W z 1 := by
  obtain ⟨l,p,nd,on⟩ := c.path
  have occ := sg_le nd fun v h => (on v h).left
  refine ⟨_,⟨fun y => ?_,fun y hy => ?_⟩,move_one (k := 1) e p.pair⟩
  · have a := occ y
    by_cases h : y = x
    · subst h
      have : sg l y ≤ 1 := List.nodup_iff_count.1 nd y
      have := odd y
      simp only [addBoard,single,if_true]; omega
    · simp only [addBoard,single,if_neg h]; omega
  · by_cases h : y = x
    · rw [h]; exact .refl (by omega)
    · by_cases m : y ∈ l
      · exact c.trans (on y m).symm
      · simp only [addBoard,single,if_neg h,sg_zero m] at hy; omega

/-- **Home.** Any arrival in the component of a full group wins with the group. -/
theorem home {C A : Board V} {h w v : V} (odd : ∀ v, C v = 0 ∨ C v % 2 = 1) (f : FullAt G r C A h w)
    (c : Comp G C h v) :
    ∃ W, Inside G C h W ∧ ∀ X, Delivers G X v 1 → Solves G (addBoard X W) r := by
  obtain ⟨l,p,nd,on⟩ := c.symm.path
  have occ := sg_le nd fun v h => (on v h).left
  refine ⟨addBoard (sg l) A,⟨fun y => ?_,fun y hy => ?_⟩,fun X d => ?_⟩
  · have a := occ y; have b := f.le y; have e := f.even y; have o := odd y
    have : sg l y ≤ 1 := List.nodup_iff_count.1 nd y
    simp only [addBoard]; omega
  · by_cases m : y ∈ l
    · exact (on y m).symm
    · have a : 1 ≤ A y := by simp only [addBoard,sg_zero m] at hy; omega
      have b := f.le y
      exact .step (by rw [f.hub]; exact Nat.le_refl _) (G.symm (f.near y a)) (.refl (by omega))
  · refine near_two f.door.1 (move_one (k := 2) f.hw (dmono (fun y => ?_)
      (delivers_plus (i := 2) (j := 2) (p.carry X d) f.two)))
    simp only [addBoard]; omega

/-- A pile of a full group. -/
theorem FullAt.pile {C A : Board V} {h w : V} (f : FullAt G r C A h w) : ∃ x, 2 ≤ C x ∧ Comp G C h x := by
  obtain ⟨x,hx⟩ := some_site (G := G) (U := A) (by have := f.four; omega)
  have a := f.le x; have b := f.even x
  exact ⟨x,by omega,.step (by rw [f.hub]; exact Nat.le_refl _) (G.symm (f.near x hx)) (.refl (by omega))⟩

/-- `z` is an empty site next to the component of `h`. -/
def Rim (G : Graph V) (C : Board V) (h z : V) : Prop := ∃ t, Comp G C h t ∧ G.adj t z

/-- Two boards inside different components fit together. -/
theorem Inside.apart {C W W' : Board V} {u u' : V} (a : Inside G C u W) (b : Inside G C u' W')
    (no : ¬ Comp G C u u') (x : V) : W x = 0 ∨ W' x = 0 := by
  by_cases h : W x = 0
  · exact .inl h
  · exact .inr (Classical.byContradiction fun h' =>
      no ((a.on x (by omega)).trans (b.on x (by omega)).symm))

/-- **Three full groups at one site win**, inside their own components. -/
theorem meet_three {C A1 A2 A3 : Board V} {h1 w1 h2 w2 h3 w3 z : V} (odd : ∀ v, C v = 0 ∨ C v % 2 = 1)
    (f1 : FullAt G r C A1 h1 w1) (f2 : FullAt G r C A2 h2 w2) (f3 : FullAt G r C A3 h3 w3)
    (n12 : ¬ Comp G C h1 h2) (n13 : ¬ Comp G C h1 h3) (n23 : ¬ Comp G C h2 h3)
    (z1 : Rim G C h1 z) (z2 : Rim G C h2 z) (z3 : Rim G C h3 z) :
    ∃ W, leBoard W C ∧ Solves G W r ∧
      ∀ x, 1 ≤ W x → Comp G C h1 x ∨ Comp G C h2 x ∨ Comp G C h3 x := by
  have one : ∀ {A : Board V} {h w : V}, FullAt G r C A h w → Rim G C h z →
      ∃ W, Inside G C h W ∧ Delivers G W z 1 := by
    intro A h w f ⟨t,c,e⟩
    obtain ⟨x,two,hx⟩ := f.pile
    obtain ⟨W,i,d⟩ := reach_out odd two (hx.symm.trans c) e
    exact ⟨W,⟨i.le,fun y hy => hx.trans (i.on y hy)⟩,d⟩
  obtain ⟨W1,i1,d1⟩ := one f1 z1
  obtain ⟨W2,i2,d2⟩ := one f2 z2
  obtain ⟨t,c,e⟩ := z3
  obtain ⟨W3,i3,win⟩ := home odd f3 c
  refine ⟨_,fun x => ?_,win _ (move_one (k := 1) (G.symm e) (delivers_plus (i := 1) (j := 1) d1 d2)),fun x hx => ?_⟩
  · have a := i1.le x; have b := i2.le x; have c := i3.le x
    have := i1.apart i2 n12 x; have := i1.apart i3 n13 x; have := i2.apart i3 n23 x
    simp only [addBoard]; omega
  · by_cases p : 1 ≤ W1 x
    · exact .inl (i1.on x p)
    · by_cases q : 1 ≤ W2 x
      · exact .inr (.inl (i2.on x q))
      · exact .inr (.inr (i3.on x (by simp only [addBoard] at hx; omega)))

/-- Two wins in separate parts of the board give two pebbles. -/
theorem two_parts {C W W' : Board V} {P Q : V → Prop} (le : leBoard W C) (le' : leBoard W' C)
    (s : Solves G W r) (s' : Solves G W' r) (p : ∀ x, 1 ≤ W x → P x) (q : ∀ x, 1 ≤ W' x → Q x)
    (no : ∀ x, P x → Q x → False) : Delivers G C r 2 :=
  two_of s s' fun x => by
    have a := le x; have b := le' x
    have : W x = 0 ∨ W' x = 0 := by
      by_cases h : W x = 0
      · exact .inl h
      · exact .inr (Classical.byContradiction fun h' => no x (p x (by omega)) (q x (by omega)))
    simp only [addBoard]; omega
end Seven
#print axioms Seven.home
#print axioms Seven.meet_three
#print axioms Seven.two_parts
