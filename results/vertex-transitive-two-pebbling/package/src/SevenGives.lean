import SevenPatch

/-! # Parts of a board and what they can bring
    `Gives G C P T`: the pebbles of `C` on the sites `P` can be moved so that the board `T` is covered.
    Disjoint parts add up. `two_groups`: let `C` satisfy the price hypothesis, fail two and have seven or more
    pairs. Two full groups in different components, with four pairs in all, never contain a win if every
    empty site next to either component is next to the root, or is one site `z` next to both. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

def Gives (G : Graph V) (C : Board V) (P : V → Prop) (T : Board V) : Prop :=
  ∃ W D, leBoard W C ∧ (∀ x, 1 ≤ W x → P x) ∧ Reach G W D ∧ leBoard T D

namespace Gives
variable {C : Board V} {P Q : V → Prop} {T T' : Board V}

theorem mono (g : Gives G C P T) (h : ∀ x, P x → Q x) (le : leBoard T' T) : Gives G C Q T' := by
  obtain ⟨W,D,a,b,c,d⟩ := g
  exact ⟨W,D,a,fun x hx => h x (b x hx),c,fun x => Nat.le_trans (le x) (d x)⟩

theorem add (g : Gives G C P T) (g' : Gives G C Q T') (no : ∀ x, P x → Q x → False) :
    Gives G C (fun x => P x ∨ Q x) (addBoard T T') := by
  obtain ⟨W,D,a,b,c,d⟩ := g
  obtain ⟨W',D',a',b',c',d'⟩ := g'
  refine ⟨addBoard W W',addBoard D D',fun x => ?_,fun x hx => ?_,?_,fun x => ?_⟩
  · have := a x; have := a' x
    by_cases h : W x = 0
    · simp only [addBoard]; omega
    · have : W' x = 0 := Classical.byContradiction fun h' => no x (b x (by omega)) (b' x (by omega))
      simp only [addBoard]; omega
  · by_cases h : 1 ≤ W x
    · exact .inl (b x h)
    · exact .inr (b' x (by simp only [addBoard] at hx; omega))
  · refine reach_trans (reach_add_left G W c') ?_
    have e : ∀ X Y : Board V, addBoard X Y = addBoard Y X := fun X Y => by
      funext v; simp only [addBoard]; omega
    rw [e W D',e D D']; exact reach_add_left G D' c
  · have := d x; have := d' x; simp only [addBoard]; omega

/-- Play on from the covered board. -/
theorem play (g : Gives G C P T) {E : Board V} (w : Reach G T E) : Gives G C P E := by
  obtain ⟨W,D,a,b,c,d⟩ := g
  obtain ⟨F,u,l⟩ := reach_mono G d w
  exact ⟨W,F,a,b,reach_trans c u,l⟩

theorem deliver (g : Gives G C P T) {v : V} {k : Nat} (h : Delivers G T v k) : Gives G C P (single v k) := by
  obtain ⟨E,w,l⟩ := h
  exact (g.play w).mono (fun _ h => h) fun x => by
    by_cases e : x = v
    · subst e; simp only [single,if_true]; omega
    · simp only [single,if_neg e]; omega

theorem out (g : Gives G C P (single r 2)) : Delivers G C r 2 := by
  obtain ⟨W,D,a,_,c,d⟩ := g
  exact dmono a ⟨D,c,by have := d r; simpa [single] using this⟩

/-- Two wins on disjoint parts. -/
theorem clash (fail : ¬ Delivers G C r 2) (g : Gives G C P (single r 1)) (g' : Gives G C Q (single r 1))
    (no : ∀ x, P x → Q x → False) : False :=
  fail ((g.add g' no).mono (fun _ h => h) fun x => by simp only [addBoard,single]; split <;> omega).out

theorem of_solves {W : Board V} (le : leBoard W C) (on : ∀ x, 1 ≤ W x → P x) (s : Solves G W r) :
    Gives G C P (single r 1) := by
  obtain ⟨E,w,l⟩ := s
  exact ⟨W,E,le,on,w,fun x => by
    by_cases e : x = r
    · subst e; simp only [single,if_true]; omega
    · simp only [single,if_neg e]; omega⟩

theorem two_at (g : Gives G C P T) {t : V} (h : 2 ≤ T t) (e : G.adj t r) : Gives G C P (single r 1) :=
  g.deliver (move_one (k := 1) e ⟨T,.refl _,h⟩)
end Gives

/-- A full group together with its component. -/
structure Host (G : Graph V) (r : V) (C : Board V) (h w : V) : Prop where
  ex : ∃ A, FullAt G r C A h w

theorem Host.send {C : Board V} (odd : ∀ v, C v = 0 ∨ C v % 2 = 1) {h w z : V} (f : Host G r C h w)
    (rz : Rim G C h z) : Gives G C (Comp G C h) (single z 1) := by
  obtain ⟨A,f⟩ := f.ex
  obtain ⟨t,c,e⟩ := rz
  obtain ⟨x,two,hx⟩ := f.pile
  obtain ⟨W,i,E,a,b⟩ := reach_out odd two (hx.symm.trans c) e
  exact ⟨W,E,i.le,fun y hy => hx.trans (i.on y hy),a,fun y => by
    by_cases e : y = z
    · subst e; simp only [single,if_true]; omega
    · simp only [single,if_neg e]; omega⟩

/-- Two pebbles next to the component of a full group win with it. -/
theorem Host.home {C : Board V} (odd : ∀ v, C v = 0 ∨ C v % 2 = 1) {h w z : V} (f : Host G r C h w)
    (rz : Rim G C h z) {P : V → Prop} {T : Board V} (g : Gives G C P T) (two : 2 ≤ T z)
    (no : ∀ x, P x → Comp G C h x → False) :
    Gives G C (fun x => P x ∨ Comp G C h x) (single r 1) := by
  obtain ⟨A,f⟩ := f.ex
  obtain ⟨t,c,e⟩ := rz
  obtain ⟨W,i,win⟩ := Seven.home odd f c
  have own : Gives G C (Comp G C h) W := ⟨W,W,i.le,i.on,.refl _,fun _ => Nat.le_refl _⟩
  exact ((g.mono (fun _ h => h) (T' := single z 2) fun x => by
    by_cases e : x = z
    · subst e; simp only [single,if_true]; omega
    · simp only [single,if_neg e]; omega).add own no).deliver
      (win _ (move_one (k := 1) (G.symm e) (lone z 2)))

theorem comp_closed {C : Board V} (odd : ∀ v, C v = 0 ∨ C v % 2 = 1) (h : V) : OddClosed G C (Comp G C h) := by
  refine ⟨fun v c => ?_,fun u v c e o => c.trans (.step c.right e (.refl (by omega)))⟩
  have := c.right; have := odd v; omega

theorem comp_zone {C : Board V} (odd : ∀ v, C v = 0 ∨ C v % 2 = 1) (h h' : V) :
    OddClosed G C (fun v => Comp G C h v ∨ Comp G C h' v) := by
  refine ⟨fun v c => ?_,fun u v c e o => ?_⟩
  · rcases c with c | c <;> exact (comp_closed odd _).1 v c
  · rcases c with c | c
    · exact .inl ((comp_closed odd _).2 u v c e o)
    · exact .inr ((comp_closed odd _).2 u v c e o)

/-- **Two groups.** -/
theorem two_groups {C : Board V} (all : Priced G r C) (root : C r = 0)
    (odd : ∀ v, C v = 0 ∨ C v % 2 = 1) (fail : ¬ Delivers G C r 2) (seven : 7 ≤ pairSum G C)
    {h h' w w' z : V} (f : Host G r C h w) (f' : Host G r C h' w') (sep : ¬ Comp G C h h')
    (four : pairsOn G C (fun v => Comp G C h v ∨ Comp G C h' v) ≤ 4)
    (off : ¬ Rim G C h r) (off' : ¬ Rim G C h' r)
    (rim : ∀ t, Rim G C h t → C t = 0 → G.adj t r ∨ (t = z ∧ Rim G C h' z))
    (rim' : ∀ t, Rim G C h' t → C t = 0 → G.adj t r ∨ (t = z ∧ Rim G C h z))
    (win : Gives G C (fun v => Comp G C h v ∨ Comp G C h' v) (single r 1)) : False := by
  classical
  have zero : ∀ v, C v % 2 = 0 → C v = 0 := fun v e => by have := odd v; omega
  let K : V → Prop := fun v => Comp G C h v ∨ Comp G C h' v
  have cl : OddClosed G C K := comp_zone odd h h'
  have four' : pairsOn G C K ≤ 4 := four
  have toRim : ∀ t, Touch G K t → C t = 0 ∧ (Rim G C h t ∨ Rim G C h' t) := by
    intro t ⟨no,v,kv,e⟩
    refine ⟨zero t (Classical.byContradiction fun o => no (cl.2 v t kv e (by omega))),?_⟩
    rcases kv with c | c
    · exact .inl ⟨v,c,e⟩
    · exact .inr ⟨v,c,e⟩
  have away : ¬ Touch G K r := fun t => (toRim r t).2.elim off off'
  have kinds : ∀ t, Touch G K t → G.adj t r ∨ (t = z ∧ Rim G C h z ∧ Rim G C h' z) := by
    intro t tt
    obtain ⟨c,rr | rr⟩ := toRim t tt
    · rcases rim t rr c with a | ⟨a,b⟩
      · exact .inl a
      · exact .inr ⟨a,a ▸ rr,b⟩
    · rcases rim' t rr c with a | ⟨a,b⟩
      · exact .inl a
      · exact .inr ⟨a,b,a ▸ rr⟩
  have outer : ∀ x, ¬ K x → K x → False := fun _ a b => a b
  obtain ⟨D,run,alt⟩ := outside_supply all root zero cl away (by omega)
  have base : Gives G C (fun v => ¬ K v) D :=
    ⟨_,D,fun x => by simp only [cut]; split <;> omega,
      fun x hx => Classical.byContradiction fun h => by simp only [cut,if_neg h] at hx; omega,run,
      fun _ => Nat.le_refl _⟩
  have part : ∀ {T : Board V}, leBoard T D → Gives G C (fun v => ¬ K v) T := fun le => base.mono (fun _ h => h) le
  rcases alt with dr | ⟨t,tt,dt,more⟩
  · exact Gives.clash fail (part (T := single r 1) fun x => by
      by_cases e : x = r
      · subst e; simp only [single,if_true]; omega
      · simp only [single,if_neg e]; omega) win outer
  · rcases kinds t tt with a | ⟨e,rz,rz'⟩
    · exact Gives.clash fail (base.two_at dt a) win outer
    · subst e
      -- one half of the supply goes home to one group, the other half is used with the other group
      have finish : ∀ {k k' : V} {T : Board V}, Host G r C k k' → Rim G C k t →
          (∀ x, Comp G C k x → K x) → leBoard (addBoard (single t 2) T) D →
          ∀ {Q : V → Prop} {X : Board V}, Gives G C Q X → (∀ x, Q x → K x) → (∀ x, Q x → Comp G C k x → False) →
          Solves G (addBoard T X) r → False := by
        intro k k' T fk rk inn le Q X gx qk qn s
        obtain ⟨A,fa⟩ := fk.ex
        obtain ⟨y,c,e⟩ := rk
        obtain ⟨W,i,wn⟩ := Seven.home odd fa c
        have own : Gives G C (Comp G C k) W := ⟨W,W,i.le,i.on,.refl _,fun _ => Nat.le_refl _⟩
        have s1 := wn _ (move_one (k := 1) (G.symm e) (lone t 2))
        have g := ((part le).add (own.add gx fun x a b => qn x b a) fun x a b => a
          (b.elim (inn x) (qk x)))
        refine fail (g.mono (Q := fun _ => True) (fun _ _ => trivial) (T' := addBoard (addBoard (single t 2) W) (addBoard T X))
          (fun x => by simp only [addBoard]; omega) |>.deliver ?_ |>.out)
        exact delivers_plus (i := 1) (j := 1) s1 s
      have inh : ∀ x, Comp G C h x → K x := fun _ => .inl
      have inh' : ∀ x, Comp G C h' x → K x := fun _ => .inr
      have dis : ∀ x, Comp G C h' x → Comp G C h x → False := fun x a b => sep (b.trans a.symm)
      rcases more with d4 | ⟨t',tt',ne,d1⟩
      · -- four at the common site: both groups are homes
        obtain ⟨A,fa⟩ := f'.ex
        obtain ⟨y,c,e⟩ := rz'
        obtain ⟨W,i,wn⟩ := Seven.home odd fa c
        refine finish (T := single t 2) f rz inh (fun x => ?_) (Q := Comp G C h') (X := W)
          ⟨W,W,i.le,i.on,.refl _,fun _ => Nat.le_refl _⟩ inh' dis
          (wn _ (move_one (k := 1) (G.symm e) (lone t 2)))
        by_cases e : x = t
        · subst e; simp only [addBoard,single,if_true]; omega
        · simp only [addBoard,single,if_neg e]; omega
      · have door : G.adj t' r := by
          rcases kinds t' tt' with a | ⟨a,_⟩
          · exact a
          · exact absurd a ne
        have le : leBoard (addBoard (single t 2) (single t' 1)) D := fun x => by
          by_cases e : x = t
          · subst e; simp only [addBoard,single,if_true,if_neg (Ne.symm ne)]; omega
          · by_cases e' : x = t'
            · subst e'; simp only [addBoard,single,if_true,if_neg e]; omega
            · simp only [addBoard,single,if_neg e,if_neg e']; omega
        have two : Solves G (addBoard (single t' 1) (single t' 1)) r :=
          near_two door (delivers_plus (i := 1) (j := 1) (lone t' 1) (lone t' 1))
        rcases (toRim t' tt').2 with rr | rr
        · exact finish f' rz' inh' le (f.send odd rr) inh (fun x a b => dis x b a) two
        · exact finish f rz inh le (f'.send odd rr) inh' dis two
end Seven
#print axioms Seven.two_groups
