import SevenGives

/-! # Three full groups with the same empty sites
    `three_groups`: let `C` satisfy the price hypothesis, fail two and have eleven or more pairs. There are no
    three full groups in different components, with six pairs in all, such that every empty site next to one of
    the components is next to the root or next to all three, and at least one is next to all three. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

/-- The outside of `K` covers `2` at `t` and `T`. The two pebbles go home to the group of `k`, and `T` wins
    with another part of `K`. -/
theorem spend {C : Board V} (odd : ∀ v, C v = 0 ∨ C v % 2 = 1) (fail : ¬ Delivers G C r 2) {K : V → Prop}
    {D : Board V} (base : Gives G C (fun v => ¬ K v) D) {k k' t : V} {T : Board V} (fk : Host G r C k k')
    (rk : Rim G C k t) (inn : ∀ x, Comp G C k x → K x) (le : leBoard (addBoard (single t 2) T) D)
    {Q : V → Prop} {X : Board V} (gx : Gives G C Q X) (qk : ∀ x, Q x → K x)
    (qn : ∀ x, Q x → Comp G C k x → False) (s : Solves G (addBoard T X) r) : False := by
  obtain ⟨A,fa⟩ := fk.ex
  obtain ⟨y,c,e⟩ := rk
  obtain ⟨W,i,wn⟩ := Seven.home odd fa c
  have own : Gives G C (Comp G C k) W := ⟨W,W,i.le,i.on,.refl _,fun _ => Nat.le_refl _⟩
  have s1 := wn _ (move_one (k := 1) (G.symm e) (lone t 2))
  have g := ((base.mono (fun _ h => h) le).add (own.add gx fun x a b => qn x b a) fun x a b => a
    (b.elim (inn x) (qk x)))
  refine fail (g.mono (Q := fun _ => True) (fun _ _ => trivial) (T' := addBoard (addBoard (single t 2) W) (addBoard T X))
    (fun x => by simp only [addBoard]; omega) |>.deliver ?_ |>.out)
  exact delivers_plus (i := 1) (j := 1) s1 s

/-- Two groups at one empty site win with a third one. -/
theorem Host.meet {C : Board V} (odd : ∀ v, C v = 0 ∨ C v % 2 = 1) {h1 w1 h2 w2 z : V} {P : V → Prop}
    (f1 : Host G r C h1 w1) (f2 : Host G r C h2 w2) (z1 : Rim G C h1 z) (z2 : Rim G C h2 z)
    (g : Gives G C P (single z 1)) (n1 : ∀ x, P x → Comp G C h1 x → False)
    (n2 : ∀ x, P x → Comp G C h2 x → False) (n12 : ¬ Comp G C h1 h2) :
    Gives G C (fun x => (P x ∨ Comp G C h1 x) ∨ Comp G C h2 x) (single r 1) :=
  f2.home odd z2 (g.add (f1.send odd z1) n1) (by simp [addBoard,single]) fun x a b =>
    a.elim (fun a => n2 x a b) fun a => n12 (a.trans b.symm)

theorem spread {D : Board V} {t t' : V} {a b : Nat} (ne : t' ≠ t) (h : a ≤ D t) (h' : b ≤ D t') :
    leBoard (addBoard (single t a) (single t' b)) D := fun x => by
  by_cases e : x = t
  · subst e; simp only [addBoard,single,if_true,if_neg (Ne.symm ne)]; omega
  · by_cases e' : x = t'
    · subst e'; simp only [addBoard,single,if_true,if_neg e]; omega
    · simp only [addBoard,single,if_neg e,if_neg e']; omega

/-- **Three groups.** -/
theorem three_groups {C : Board V} (all : Priced G r C) (root : C r = 0)
    (odd : ∀ v, C v = 0 ∨ C v % 2 = 1) (fail : ¬ Delivers G C r 2) (eleven : 11 ≤ pairSum G C)
    {h1 h2 h3 w1 w2 w3 : V} (f1 : Host G r C h1 w1) (f2 : Host G r C h2 w2) (f3 : Host G r C h3 w3)
    (n12 : ¬ Comp G C h1 h2) (n13 : ¬ Comp G C h1 h3) (n23 : ¬ Comp G C h2 h3)
    (six : pairsOn G C (fun v => Comp G C h1 v ∨ Comp G C h2 v ∨ Comp G C h3 v) ≤ 6)
    (off : ¬ Rim G C h1 r ∧ ¬ Rim G C h2 r ∧ ¬ Rim G C h3 r) {S : V → Prop}
    (rim : ∀ t, C t = 0 → Rim G C h1 t ∨ Rim G C h2 t ∨ Rim G C h3 t → G.adj t r ∨ S t)
    (com : ∀ t, S t → Rim G C h1 t ∧ Rim G C h2 t ∧ Rim G C h3 t) {z : V} (sz : S z) : False := by
  classical
  have zero : ∀ v, C v % 2 = 0 → C v = 0 := fun v e => by have := odd v; omega
  let K : V → Prop := fun v => Comp G C h1 v ∨ Comp G C h2 v ∨ Comp G C h3 v
  have cl : OddClosed G C K := by
    refine ⟨fun v c => ?_,fun u v c e o => ?_⟩
    · rcases c with c | c | c <;> exact (comp_closed odd _).1 v c
    · rcases c with c | c | c
      · exact .inl ((comp_closed odd _).2 u v c e o)
      · exact .inr (.inl ((comp_closed odd _).2 u v c e o))
      · exact .inr (.inr ((comp_closed odd _).2 u v c e o))
  have toRim : ∀ t, Touch G K t → C t = 0 ∧ (Rim G C h1 t ∨ Rim G C h2 t ∨ Rim G C h3 t) := by
    intro t ⟨no,v,kv,e⟩
    refine ⟨zero t (Classical.byContradiction fun o => no (cl.2 v t kv e (by omega))),?_⟩
    rcases kv with c | c | c
    · exact .inl ⟨v,c,e⟩
    · exact .inr (.inl ⟨v,c,e⟩)
    · exact .inr (.inr ⟨v,c,e⟩)
  have away : ¬ Touch G K r := fun t => (toRim r t).2.elim off.1 fun h => h.elim off.2.1 off.2.2
  have n21 : ¬ Comp G C h2 h1 := fun c => n12 c.symm
  have n31 : ¬ Comp G C h3 h1 := fun c => n13 c.symm
  have n32 : ¬ Comp G C h3 h2 := fun c => n23 c.symm
  have dis : ∀ {a b : V}, ¬ Comp G C a b → ∀ x, Comp G C a x → Comp G C b x → False :=
    fun n x p q => n (p.trans q.symm)
  have i1 : ∀ x, Comp G C h1 x → K x := fun _ => .inl
  have i2 : ∀ x, Comp G C h2 x → K x := fun _ h => .inr (.inl h)
  have i3 : ∀ x, Comp G C h3 x → K x := fun _ h => .inr (.inr h)
  have win : Gives G C K (single r 1) := by
    obtain ⟨a,b,c⟩ := com z sz
    exact (f2.meet odd f3 b c (f1.send odd a) (dis n12) (dis n13) n23).mono (fun x h => by
      rcases h with (h | h) | h
      · exact i1 x h
      · exact i2 x h
      · exact i3 x h) fun _ => Nat.le_refl _
  have six' : pairsOn G C K ≤ 6 := six
  have outer : ∀ x, ¬ K x → K x → False := fun _ a b => a b
  obtain ⟨D,run,alt⟩ := outside_supply all root zero cl away (by omega)
  have base : Gives G C (fun v => ¬ K v) D :=
    ⟨_,D,fun x => by simp only [cut]; split <;> omega,
      fun x hx => Classical.byContradiction fun h => by simp only [cut,if_neg h] at hx; omega,run,
      fun _ => Nat.le_refl _⟩
  rcases alt with dr | ⟨t,tt,dt,more⟩
  · exact Gives.clash fail (base.mono (fun _ h => h) (T' := single r 1) fun x => by
      by_cases e : x = r
      · subst e; simp only [single,if_true]; omega
      · simp only [single,if_neg e]; omega) win outer
  · obtain ⟨ct,rt⟩ := toRim t tt
    rcases rim t ct rt with a | st
    · exact Gives.clash fail (base.two_at dt a) win outer
    · obtain ⟨t1,t2,t3⟩ := com t st
      rcases more with d4 | ⟨t',tt',ne,d1⟩
      · obtain ⟨A,fa⟩ := f2.ex
        obtain ⟨y,c,e⟩ := t2
        obtain ⟨W,i,wn⟩ := Seven.home odd fa c
        refine spend odd fail base (T := single t 2) f1 t1 i1 (fun x => ?_) (Q := Comp G C h2) (X := W)
          ⟨W,W,i.le,i.on,.refl _,fun _ => Nat.le_refl _⟩ i2 (dis n21)
          (wn _ (move_one (k := 1) (G.symm e) (lone t 2)))
        by_cases e : x = t
        · subst e; simp only [addBoard,single,if_true]; omega
        · simp only [addBoard,single,if_neg e]; omega
      · have le := spread (D := D) (a := 2) (b := 1) ne dt d1
        obtain ⟨ct',rt'⟩ := toRim t' tt'
        rcases rim t' ct' rt' with door | st'
        · have two : Solves G (addBoard (single t' 1) (single t' 1)) r :=
            near_two door (delivers_plus (i := 1) (j := 1) (lone t' 1) (lone t' 1))
          rcases rt' with rr | rr | rr
          · exact spend odd fail base f2 t2 i2 le (f1.send odd rr) i1 (dis n12) two
          · exact spend odd fail base f1 t1 i1 le (f2.send odd rr) i2 (dis n21) two
          · exact spend odd fail base f1 t1 i1 le (f3.send odd rr) i3 (dis n31) two
        · obtain ⟨_,s2,s3⟩ := com t' st'
          obtain ⟨A,fa⟩ := f3.ex
          obtain ⟨y,c,e⟩ := s3
          obtain ⟨W,i,wn⟩ := Seven.home odd fa c
          have own : Gives G C (Comp G C h3) W := ⟨W,W,i.le,i.on,.refl _,fun _ => Nat.le_refl _⟩
          refine spend odd fail base f1 t1 i1 le ((f2.send odd s2).add own (dis n23))
            (fun x h => h.elim (i2 x) (i3 x)) (fun x h => h.elim (dis n21 x) (dis n31 x)) ?_
          have := wn _ (move_one (k := 1) (G.symm e)
            (delivers_plus (i := 1) (j := 1) (lone t' 1) (lone t' 1)))
          exact dmono (fun x => by simp only [addBoard]; omega) this
end Seven
#print axioms Seven.three_groups
