import SevenToken
import SevenOpen

/-! # Boards as resources
    `Can G A T`: the board `A` can be played to a board covering `T`. It is monotone, transitive and additive, so a play
    is written as a sum of parts. `Cutless G r S`: with the sites of `S` taken out, no site cuts anything off from `r`.
    Lemmas: a pebble walks along a joined set of odd sites (`go`), passes through a region with two ways out (`pass`),
    two pairs in such a region leave by both ways (`fork`), and either both leave by one of them or a site cuts them off
    (`two_or_cut`). Any graph; no price, cost or distance hypothesis. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

infixl:65 " ⊞ " => addBoard

def Can (G : Graph V) (A T : Board V) : Prop := ∃ E, Reach G A E ∧ leBoard T E

namespace Can
theorem of_le {A T : Board V} (h : leBoard T A) : Can G A T := ⟨A,.refl _,h⟩
theorem refl (A : Board V) : Can G A A := of_le fun _ => Nat.le_refl _
theorem trans {A B C : Board V} (h : Can G A B) (k : Can G B C) : Can G A C := by
  obtain ⟨E,p,q⟩ := h
  obtain ⟨F,p',q'⟩ := k
  obtain ⟨F',s,t⟩ := reach_mono G q p'
  exact ⟨F',reach_trans p s,fun v => Nat.le_trans (q' v) (t v)⟩
theorem add {A B C D : Board V} (h : Can G A B) (k : Can G C D) : Can G (A ⊞ C) (B ⊞ D) := by
  obtain ⟨E,p,q⟩ := h
  obtain ⟨F,p',q'⟩ := k
  exact ⟨_,reach_add G p p',fun v => Nat.add_le_add (q v) (q' v)⟩
theorem more {A B T : Board V} (h : Can G A T) (le : leBoard A B) : Can G B T := (of_le le).trans h
theorem less {A T U : Board V} (h : Can G A T) (le : leBoard U T) : Can G A U := h.trans (of_le le)
theorem left {A B : Board V} (h : Can G A B) (C : Board V) : Can G (A ⊞ C) (B ⊞ C) := h.add (refl C)
theorem deliver {A : Board V} {v : V} {k : Nat} : Can G A (single v k) ↔ Delivers G A v k := by
  constructor
  · rintro ⟨E,p,q⟩
    exact ⟨E,p,by have := q v; simpa [single] using this⟩
  · rintro ⟨E,p,q⟩
    exact ⟨E,p,fun x => by
      by_cases e : x = v
      · subst e; simpa [single] using q
      · simp [single,e]⟩
theorem move {u v : V} (h : G.adj u v) : Can G (single u 2) (single v 1) :=
  deliver.2 (move_one (k := 1) h (lone u 2))
end Can

/-- `u` and `v` are joined inside `P`. -/
inductive Join (G : Graph V) (P : V → Prop) (u : V) : V → Prop where
  | refl : P u → Join G P u u
  | tail {v w : V} : Join G P u v → G.adj v w → P w → Join G P u w

namespace Join
variable {P Q : V → Prop} {u v w : V}
theorem last (h : Join G P u v) : P v := by cases h <;> assumption
theorem first (h : Join G P u v) : P u := by
  induction h with
  | refl h => exact h
  | tail _ _ _ ih => exact ih
theorem trans (h : Join G P u v) (k : Join G P v w) : Join G P u w := by
  induction k with
  | refl _ => exact h
  | tail _ a p ih => exact .tail ih a p
theorem symm (h : Join G P u v) : Join G P v u := by
  induction h with
  | refl p => exact .refl p
  | tail j a p ih => exact ((Join.refl p).tail (G.symm a) j.last).trans ih
theorem mono (h : Join G P u v) (k : ∀ x, P x → Q x) : Join G Q u v := by
  induction h with
  | refl p => exact .refl (k _ p)
  | tail _ a p ih => exact .tail ih a (k _ p)
/-- A closed set keeps the walk. -/
theorem stay (h : Join G P u v) {X : V → Prop} (x : X u) (c : ∀ a b, X a → G.adj a b → P b → X b) : X v := by
  induction h with
  | refl _ => exact x
  | tail _ a p ih => exact c _ _ ih a p
/-- A walk that ends outside a pocket with a single entry `q` can skip the pocket. -/
theorem skip (h : Join G P u v) {U : V → Prop} {q : V} (hu : ¬ U u) (hv : ¬ U v)
    (door : ∀ a b, P a → ¬ U a → G.adj a b → U b → a = q) : Join G (fun x => P x ∧ ¬ U x) u v := by
  have : (¬ U v → Join G (fun x => P x ∧ ¬ U x) u v) ∧ (U v → Join G (fun x => P x ∧ ¬ U x) u q) := by
    clear hv
    induction h with
    | refl p => exact ⟨fun _ => .refl ⟨p,hu⟩,fun x => absurd x hu⟩
    | @tail a b j ab p ih =>
      refine ⟨fun nb => ?_,fun ub => ?_⟩
      · by_cases ua : U a
        · have := door b a p nb (G.symm ab) ua
          subst this
          exact ih.2 ua
        · exact .tail (ih.1 ua) ab ⟨p,nb⟩
      · by_cases ua : U a
        · exact ih.2 ua
        · have := door a b j.last ua ab ub
          subst this
          exact ih.1 ua
  exact this.1 hv
end Join

/-- With `S` taken out, no site cuts anything off from `r`. -/
def Cutless (G : Graph V) (r : V) (S : V → Prop) : Prop :=
  ∀ (X : V → Prop) (c : V), c ≠ r → (∃ x, X x) → ¬ X r → (∀ x, X x → ¬ S x) →
    ∃ u v, X u ∧ ¬ X v ∧ G.adj u v ∧ v ≠ c ∧ ¬ S v

theorem cutless_of_two (k : IsKConnected G 2) : Cutless G r (fun _ => False) := by
  intro X c cr ⟨x,hx⟩ nr _
  apply Classical.byContradiction
  intro no
  have key : ∀ u v, X u → G.adj u v → v ≠ c → X v := fun u v a b e =>
    Classical.byContradiction fun h => no ⟨u,v,a,h,b,e,id⟩
  have along : ∀ {L : List V} {u v : V}, (c ∈ L) → WalkAvoid G L u v → X u → X v := by
    intro L u v cl w
    induction w with
    | refl _ => exact id
    | @step u v w a b t ih =>
      intro xu
      refine ih (key _ _ xu b ?_)
      have : v ∉ L := by cases t <;> assumption
      exact fun e => this (e ▸ cl)
  by_cases xc : x = c
  · have : ∀ {u v : V}, WalkAvoid G [] u v → X u → X v := by
      intro u v w
      induction w with
      | refl _ => exact id
      | @step u v w a b t ih =>
        intro xu
        refine ih ?_
        by_cases e : v = c
        · exact e ▸ xc ▸ hx
        · exact key _ _ xu b e
    exact nr (this (k.2 [] (by simp) x r (by simp) (by simp)) hx)
  · exact nr (along (by simp) (k.2 [c] (by simp) x r (by simp [xc]) (by simp [Ne.symm cr])) hx)

/-! ### Boards from sets -/
open Classical in
theorem onSet_two {P Q O : V → Prop} (d : ∀ v, P v → Q v → False) (p : ∀ v, P v → O v) (q : ∀ v, Q v → O v) :
    leBoard (onSet P ⊞ onSet Q) (onSet O) := by
  intro v
  have := d v; have := p v; have := q v
  simp only [addBoard,onSet]
  by_cases a : P v <;> by_cases b : Q v <;> by_cases c : O v <;> simp_all

theorem onSet_mono {P O : V → Prop} (p : ∀ v, P v → O v) : leBoard (onSet P) (onSet O) := by
  intro v
  have := p v
  simp only [onSet]
  by_cases a : P v <;> by_cases c : O v <;> simp_all

theorem onSet_one {P : V → Prop} {u : V} (h : P u) : leBoard (single u 1) (onSet P) := by
  intro v
  by_cases e : v = u
  · subst e; simp [single,onSet,h]
  · simp [single,e]

/-- A neutral group: both pairs are used, the hub is odd again and the door is filled. -/
theorem neutral {a b h d : V} (ah : G.adj a h) (bh : G.adj b h) (hd : G.adj h d) :
    Can G (single a 2 ⊞ single b 2 ⊞ single h 1) (single h 1 ⊞ single d 1) := by
  have s1 := ((Can.move ah).left (single b 2)).left (single h 1)
  have s2 : Can G (single h 2 ⊞ single b 2) (single d 1 ⊞ single h 1) := (Can.move hd).add (Can.move bh)
  refine (s1.less (U := single h 2 ⊞ single b 2) ?_).trans (s2.less ?_)
  · intro v; simp only [addBoard,single]; split <;> split <;> omega
  · intro v; simp only [addBoard]; omega

section flows
open Classical

theorem units_le {B : Board V} {R : V → Prop} {a : V} (na : ¬ R a) (n : Nat) (h : 2 * n ≤ B a) :
    n ≤ total G.verts (fun v => if ¬ R v then B v / 2 else 0) := by
  refine Nat.le_trans ?_ (le_total_of_mem (G.complete a))
  simp only [na,not_false_eq_true,if_true]; omega

theorem units_two {B : Board V} {R : V → Prop} {a b : V} (ne : a ≠ b) (na : ¬ R a) (nb : ¬ R b) (ha : 2 ≤ B a)
    (hb : 2 ≤ B b) : 2 ≤ total G.verts (fun v => if ¬ R v then B v / 2 else 0) := by
  have e1 := total_ite_eq G.nodup (G.complete a) 1
  have e2 := total_ite_eq G.nodup (G.complete b) 1
  have := total_add G.verts (fun v => if v = a then 1 else 0) (fun v => if v = b then 1 else 0)
  rw [e1,e2] at this
  refine Nat.le_trans (Nat.le_of_eq this.symm) (total_le_total fun v _ => ?_)
  by_cases va : v = a
  · subst va; simp only [if_neg ne,na,not_false_eq_true,if_true]; omega
  · by_cases vb : v = b
    · subst vb; simp only [if_neg va,nb,not_false_eq_true,if_true]; omega
    · simp [va,vb]

theorem card_one {A : V → Prop} {a : V} (h : A a) : 1 ≤ card G A := by
  refine Nat.le_trans ?_ (le_total_of_mem (G.complete a)); simp [h]

theorem card_two {A : V → Prop} {a b : V} (ne : a ≠ b) (h : A a) (k : A b) : 2 ≤ card G A := by
  have := units_two (G := G) (B := fun v => if A v then 2 else 0) (R := fun _ => False) ne id id (by simp [h]) (by simp [k])
  refine Nat.le_trans this (total_le_total fun v _ => ?_)
  by_cases e : A v <;> simp [e]

/-- One pebble too many at `u` walks along odd sites and steps out. -/
theorem go {P : V → Prop} {u v w : V} (j : Join G P u v) (a : G.adj v w) (nw : ¬ P w) :
    Can G (onSet P ⊞ single u 1) (single w 1) := by
  have uw : u ≠ w := fun e => nw (e ▸ j.first)
  rcases send_or_cut (G := G) (onSet P ⊞ single u 1) w 1 (by simp [addBoard,onSet,single,nw,Ne.symm uw]) with h | ⟨R,_,far,few⟩
  · exact Can.deliver.2 h
  · exfalso
    have inR : R u := Classical.byContradiction fun nu => by
      have := units_le (G := G) (B := onSet P ⊞ single u 1) nu 1 (by simp [addBoard,onSet,single,j.first]); omega
    have : R v := j.stay inR fun x y rx xy py => Classical.byContradiction fun ny => by
      by_cases yu : y = u
      · exact ny (yu ▸ inR)
      · have := card_one (G := G) (A := OddExit G (onSet P ⊞ single u 1) R) (a := y)
          ⟨ny,by simp [addBoard,onSet,single,py,yu],x,rx,xy⟩
        omega
    exact far v this a
/-- Every way out of `U` is `q` or `d`. -/
def Exits (G : Graph V) (S U : V → Prop) (q d : V) : Prop :=
  ∀ u v, U u → G.adj u v → ¬ U v → ¬ S v → v = q ∨ v = d

theorem Exits.swap {S U : V → Prop} {q d : V} (e : Exits G S U q d) : Exits G S U d q := fun u v a b c s => (e u v a b c s).symm

/-- A region with two ways out: every site of it is joined, inside, to a neighbour of each. -/
theorem reach_exit {S U : V → Prop} {q d u : V} (two : Cutless G r S) (e : Exits G S U q d) (dr : q ≠ r) (nr : ¬ U r)
    (nS : ∀ v, U v → ¬ S v) (hu : U u) : ∃ t, Join G U u t ∧ G.adj t d := by
  obtain ⟨x,y,hx,hy,xy,yq,yS⟩ := two (Join G U u) q dr ⟨u,.refl hu⟩ (fun h => nr h.last) (fun x h => nS x h.last)
  have : ¬ U y := fun h => hy (hx.tail xy h)
  rcases e x y hx.last xy this yS with h | h
  · exact absurd h yq
  · exact ⟨x,hx,h ▸ xy⟩

/-- Two pebbles on `q` pass through the region to `d`. -/
theorem pass {S U : V → Prop} {q d : V} (two : Cutless G r S) (e : Exits G S U q d) (qr : q ≠ r) (dr : d ≠ r)
    (nr : ¬ U r) (nS : ∀ v, U v → ¬ S v) (ud : ¬ U d) (ne : ∃ u, U u) :
    Can G (onSet U ⊞ single q 2) (single d 1) := by
  obtain ⟨u,hu⟩ := ne
  obtain ⟨t,j,tq⟩ := reach_exit two e.swap dr nr nS hu
  obtain ⟨t',j',td⟩ := reach_exit two e qr nr nS j.last
  exact ((Can.refl (onSet U)).add (Can.move (G.symm tq))).trans (go j' td ud)

/-- The board of a region with two pairs. -/
noncomputable def held (U : V → Prop) (a b : V) : Board V := onSet U ⊞ (single a 2 ⊞ single b 2)

theorem held_odd {U : V → Prop} {a b v : V} : held U a b v % 2 = 1 ↔ U v := by
  simp only [held,addBoard,onSet,single]
  by_cases h : U v <;> simp [h] <;> split <;> split <;> omega

theorem held_units {U : V → Prop} {a b : V} {R : V → Prop} {n : Nat}
    (few : total G.verts (fun v => if ¬ R v then held U a b v / 2 else 0) + n ≤ 1) : (R a ∨ R b) ∧ (1 ≤ n → R a ∧ R b) := by
  have pa : 2 ≤ held U a b a := by simp only [held,addBoard,single]; simp; omega
  have pb : 2 ≤ held U a b b := by simp only [held,addBoard,single]; simp; omega
  refine ⟨Classical.byContradiction fun h => ?_,fun one => ⟨Classical.byContradiction fun h => ?_,Classical.byContradiction fun h => ?_⟩⟩
  · obtain ⟨na,nb⟩ := not_or.1 h
    by_cases e : a = b
    · subst e
      have := units_le (G := G) (B := held U a a) na 2 (by simp only [held,addBoard,single]; simp); omega
    · have := units_two (G := G) (B := held U a b) e na nb pa pb; omega
  · have := units_le (G := G) (B := held U a b) h 1 (by omega); omega
  · have := units_le (G := G) (B := held U a b) h 1 (by omega); omega

/-- **Fork.** Two pairs in a region with two ways out leave by both. -/
theorem fork_out {S U : V → Prop} {q d a b : V} (two : Cutless G r S) (e : Exits G S U q d) (qr : q ≠ r) (dr : d ≠ r)
    (nr : ¬ U r) (nS : ∀ v, U v → ¬ S v) (uq : ¬ U q) (ud : ¬ U d) (qd : q ≠ d) (ha : U a) (hb : U b) :
    Can G (held U a b) (single q 1 ⊞ single d 1) := by
  have off : ∀ t, ¬ U t → held U a b t = 0 := fun t h => by
    have ta : t ≠ a := fun e => h (e ▸ ha)
    have tb : t ≠ b := fun e => h (e ▸ hb)
    simp [held,addBoard,onSet,single,h,ta,tb]
  rcases fork_or_cut_board (G := G) (held U a b) qd (off _ uq) (off _ ud) with ⟨E,w,x,y⟩ | ⟨R,nq,nd,few⟩
  · refine ⟨E,w,fun v => ?_⟩
    simp only [addBoard,single]
    by_cases vq : v = q
    · subst vq; simpa [qd] using x
    · by_cases vd : v = d
      · subst vd; simpa [vq] using y
      · simp [vq,vd]
  · exfalso
    have in1 := (held_units (G := G) (U := U) (a := a) (b := b) (R := R) (n := 0) (by omega)).1
    have some : ∃ x, R x ∧ U x := by rcases in1 with h | h; exact ⟨a,h,ha⟩; exact ⟨b,h,hb⟩
    have sub : ∀ x, R x ∧ U x → ¬ S x := fun x h => nS x h.2
    obtain ⟨u,v,hu,hv,uv,vq,vS⟩ := two (fun x => R x ∧ U x) q qr some (fun h => nr h.2) sub
    -- a second way out, different from the first
    have key : ∀ u v, (R u ∧ U u) → ¬ (R v ∧ U v) → G.adj u v → ¬ S v →
        OddExit G (held U a b) R v ∨ (v = q ∧ ∃ u, R u ∧ G.adj u q) ∨ (v = d ∧ ∃ u, R u ∧ G.adj u d) := by
      intro u v hu hv uv vS
      by_cases h : U v
      · exact .inl ⟨fun k => hv ⟨k,h⟩,held_odd.2 h,u,hu.1,uv⟩
      · rcases e u v hu.2 uv h vS with k | k
        · exact .inr (.inl ⟨k,u,hu.1,k ▸ uv⟩)
        · exact .inr (.inr ⟨k,u,hu.1,k ▸ uv⟩)
    have vr : v ≠ r ∨ v = r := by by_cases h : v = r <;> simp [h]
    have k1 := key u v hu hv uv vS
    have vr : v ≠ r := by
      rintro rfl
      rcases k1 with h | h | h
      · exact nr (held_odd.1 h.2.1)
      · exact qr h.1.symm
      · exact dr h.1.symm
    obtain ⟨u',v',hu',hv',uv',vv,vS'⟩ := two (fun x => R x ∧ U x) v vr some (fun h => nr h.2) sub
    have k2 := key u' v' hu' hv' uv' vS'
    rcases k1 with h | h | h <;> rcases k2 with h' | h' | h'
    · have := card_two (G := G) (Ne.symm vv) h h'; omega
    · have := card_one (G := G) h; rw [if_pos h'.2] at few; omega
    · have := card_one (G := G) h; rw [if_pos h'.2] at few; omega
    · exact vq h.1
    · exact vq h.1
    · exact vq h.1
    · have := card_one (G := G) h'; rw [if_pos h.2] at few; omega
    · rw [if_pos h.2,if_pos h'.2] at few; omega
    · exact vv (h'.1.trans h.1.symm)

/-- Both pairs reach `t`, or a site `y` of the region cuts them off from it. -/
theorem two_or_cut {S U : V → Prop} {t t' a b : V} (two : Cutless G r S) (e : Exits G S U t t') (tr' : t' ≠ r)
    (nr : ¬ U r) (nS : ∀ v, U v → ¬ S v) (ut : ¬ U t) (ha : U a) (hb : U b) :
    Can G (held U a b) (single t 2) ∨ ∃ (R : V → Prop) (y : V), (∀ v, R v → U v) ∧ R a ∧ R b ∧ U y ∧ ¬ R y ∧
      (∀ u, R u → ¬ G.adj u t) ∧ ∀ u v, R u → G.adj u v → ¬ R v → ¬ S v → v = y ∨ v = t' := by
  have off : held U a b t = 0 := by
    have ta : t ≠ a := fun e => ut (e ▸ ha)
    have tb : t ≠ b := fun e => ut (e ▸ hb)
    simp [held,addBoard,onSet,single,ut,ta,tb]
  rcases send_or_cut (G := G) (held U a b) t 2 off with h | ⟨R,_,far,few⟩
  · exact .inl (Can.deliver.2 h)
  · right
    have in1 := (held_units (G := G) (U := U) (a := a) (b := b) (R := R) (n := 0) (by omega)).1
    have some : ∃ x, R x ∧ U x := by rcases in1 with h | h; exact ⟨a,h,ha⟩; exact ⟨b,h,hb⟩
    obtain ⟨u,y,hu,hy,uy,yt,yS⟩ := two (fun x => R x ∧ U x) t' tr' some (fun h => nr h.2) (fun x h => nS x h.2)
    have Uy : U y := Classical.byContradiction fun h => by
      rcases e u y hu.2 uy h yS with k | k
      · exact far u hu.1 (k ▸ uy)
      · exact yt k
    have ey : OddExit G (held U a b) R y := ⟨fun k => hy ⟨k,Uy⟩,held_odd.2 Uy,u,hu.1,uy⟩
    have c1 := card_one (G := G) ey
    have both := (held_units (G := G) (U := U) (a := a) (b := b) (R := R) (n := card G (OddExit G (held U a b) R)) (by omega)).2 c1
    refine ⟨fun x => R x ∧ U x,y,fun v h => h.2,⟨both.1,ha⟩,⟨both.2,hb⟩,Uy,hy,fun u h => far u h.1,?_⟩
    intro u v hu uv hv vS
    by_cases h : U v
    · left
      refine Classical.byContradiction fun ne => ?_
      have := card_two (G := G) ne (A := OddExit G (held U a b) R) ⟨fun k => hv ⟨k,h⟩,held_odd.2 h,u,hu.1,uv⟩ ey
      omega
    · rcases e u v hu.2 uv h vS with k | k
      · exact absurd (k ▸ uv) (far u hu.1)
      · exact .inr k
end flows
end Seven
#print axioms Seven.cutless_of_two
#print axioms Seven.fork_out
#print axioms Seven.two_or_cut
#print axioms Seven.pass
#print axioms Seven.neutral
