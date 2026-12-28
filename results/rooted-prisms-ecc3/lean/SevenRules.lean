import SevenLedger
import SevenThree

/-! # The rules of the ledger on a board
    `Stage`: the price hypothesis, no two wins, all values zero or odd, a hub and a door for every pile, at
    most two pairs per door, and full groups in different components.
    `K i` is the component of the full group with door `i`; `Tt i z`: `z` is an empty site next to it, other
    than `i`; `Dd i z`: the component alone puts two pebbles on `z`. A win is recorded with the sites it uses.
    `law_one`, `law_two`: how many empty sites one or two components touch. `many`: full groups against sites
    that are nobody's door. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

/-- `home` with a bound on what is used. -/
theorem home_tight {C A : Board V} {h w v : V} (odd : ∀ v, C v = 0 ∨ C v % 2 = 1) (f : FullAt G r C A h w)
    (c : Comp G C h v) :
    ∃ W, Inside G C h W ∧ (∀ y, W y ≤ A y + 1) ∧ ∀ X, Delivers G X v 1 → Solves G (addBoard X W) r := by
  obtain ⟨l,p,nd,on⟩ := c.symm.path
  have occ := sg_le nd fun v h => (on v h).left
  refine ⟨addBoard (sg l) A,⟨fun y => ?_,fun y hy => ?_⟩,fun y => ?_,fun X d => ?_⟩
  · have a := occ y; have b := f.le y; have e := f.even y; have o := odd y
    have : sg l y ≤ 1 := List.nodup_iff_count.1 nd y
    simp only [addBoard]; omega
  · by_cases m : y ∈ l
    · exact (on y m).symm
    · have a : 1 ≤ A y := by simp only [addBoard,sg_zero m] at hy; omega
      have b := f.le y
      exact .step (by rw [f.hub]; exact Nat.le_refl _) (G.symm (f.near y a)) (.refl (by omega))
  · have : sg l y ≤ 1 := List.nodup_iff_count.1 nd y
    simp only [addBoard]; omega
  · refine near_two f.door.1 (move_one (k := 2) f.hw (dmono (fun y => ?_)
      (delivers_plus (i := 2) (j := 2) (p.carry X d) f.two)))
    simp only [addBoard]; omega

/-- Two closed sets without a common touched site, neither of which puts two pebbles outside, stay apart. -/
theorem pair_split {C : Board V} (zero : ∀ v, C v % 2 = 0 → C v = 0) {K1 K2 : V → Prop}
    (c1 : OddClosed G C K1) (c2 : OddClosed G C K2) (dis : ∀ v, K1 v → K2 v → False)
    (cross : ∀ z, Touch G K1 z → Touch G K2 z → False)
    (o1 : ∀ z, Touch G K1 z → ¬ Delivers G (cut C K1) z 2) (o2 : ∀ z, Touch G K2 z → ¬ Delivers G (cut C K2) z 2)
    {E : Board V} (w : Reach G (cut C fun v => K1 v ∨ K2 v) E) :
    ∃ D1 D2, Reach G (cut C K1) D1 ∧ Reach G (cut C K2) D2 ∧ (∀ v, E v = D1 v + D2 v) ∧
      (∀ v, D1 v ≠ 0 → K1 v ∨ Touch G K1 v) ∧ ∀ v, D2 v ≠ 0 → K2 v ∨ Touch G K2 v := by
  classical
  induction w with
  | refl =>
    refine ⟨_,_,.refl _,.refl _,fun v => ?_,fun v h => ?_,fun v h => ?_⟩
    · by_cases a : K1 v
      · have : ¬ K2 v := fun b => dis v a b
        simp [cut,a,this]
      · by_cases b : K2 v <;> simp [cut,a,b]
    · exact .inl (Classical.byContradiction fun a => h (by simp [cut,a]))
    · exact .inl (Classical.byContradiction fun a => h (by simp [cut,a]))
  | @tail E F _ st ih =>
    obtain ⟨D1,D2,w1,w2,e,s1,s2⟩ := ih
    obtain ⟨u,v,a,two,h1,h2,h3⟩ := st
    have ne : u ≠ v := fun h => G.irrefl _ (h ▸ a)
    have odd : ∀ {t}, C t % 2 = 1 ∨ C t = 0 := fun {t} => by have := zero t; omega
    have alone : D1 u = 0 ∨ D2 u = 0 := by
      apply Classical.byContradiction
      intro h
      have m1 := s1 u fun x => h (.inl x)
      have m2 := s2 u fun x => h (.inr x)
      rcases m1 with k1 | t1
      · rcases m2 with k2 | ⟨n2,t,kt,ad⟩
        · exact dis u k1 k2
        · exact n2 (c2.2 t u kt ad (c1.1 u k1))
      · rcases m2 with k2 | t2
        · obtain ⟨n1,t,kt,ad⟩ := t1
          exact n1 (c1.2 t u kt ad (c2.1 u k2))
        · exact cross u t1 t2
    have eu := e u
    have upd : ∀ {K : V → Prop} {D : Board V}, Reach G (cut C K) D → (∀ v, D v ≠ 0 → K v ∨ Touch G K v) →
        (∀ z, Touch G K z → ¬ Delivers G (cut C K) z 2) → 2 ≤ D u →
        Reach G (cut C K) (fun x => if x = u then D u - 2 else if x = v then D v + 1 else D x) ∧
        ∀ x, (if x = u then D u - 2 else if x = v then D v + 1 else D x) ≠ 0 → K x ∨ Touch G K x := by
      intro K D w s o d
      have ku : K u := by
        rcases s u (by omega) with k | t
        · exact k
        · exact absurd ⟨D,w,d⟩ (o u t)
      refine ⟨.tail w ⟨u,v,a,d,by simp; omega,by simp [ne.symm],fun x p q => by simp [p,q]⟩,fun x hx => ?_⟩
      by_cases xu : x = u
      · exact .inl (xu ▸ ku)
      · by_cases xv : x = v
        · by_cases kv : K v
          · exact .inl (xv ▸ kv)
          · exact .inr (xv ▸ ⟨kv,u,ku,a⟩)
        · rw [if_neg xu,if_neg xv] at hx; exact s x hx
    by_cases d : 2 ≤ D1 u
    · obtain ⟨w1',s1'⟩ := upd w1 s1 o1 d
      refine ⟨_,D2,w1',w2,fun x => ?_,s1',s2⟩
      have := e x
      by_cases xu : x = u
      · subst xu; simp only [if_true]; omega
      · by_cases xv : x = v
        · subst xv; simp only [if_neg xu,if_true]; omega
        · simp only [if_neg xu,if_neg xv]; rw [h3 x xu xv]; omega
    · obtain ⟨w2',s2'⟩ := upd w2 s2 o2 (by omega)
      refine ⟨D1,_,w1,w2',fun x => ?_,s1,s2'⟩
      have := e x
      by_cases xu : x = u
      · subst xu; simp only [if_true]; omega
      · by_cases xv : x = v
        · subst xv; simp only [if_neg xu,if_true]; omega
        · simp only [if_neg xu,if_neg xv]; rw [h3 x xu xv]; omega

/-- `y` is the door of a pile. -/
def Loaded (C : Board V) (q : V → V × V) (y : V) : Prop := ∃ x, 2 ≤ C x ∧ (q x).2 = y

/-- `w` is the door of a full group. -/
def Fu (G : Graph V) (C : Board V) (q : V → V × V) (w : V) : Prop := mass G (load C q w) = 2

/-- An empty site that is nobody's door. -/
def Sp (r : V) (C : Board V) (q : V → V × V) (z : V) : Prop := (C z = 0 ∧ z ≠ r) ∧ ¬ Loaded C q z

/-- The pile `x` and its hub. -/
def Sm (q : V → V × V) (x v : V) : Prop := v = x ∨ v = (q x).1

def Tt (G : Graph V) (C : Board V) (hb : V → V) (i z : V) : Prop := Rim G C (hb i) z ∧ C z = 0 ∧ z ≠ i

def Dd (G : Graph V) (C : Board V) (hb : V → V) (i z : V) : Prop :=
  Tt G C hb i z ∧ Delivers G (cut C (Comp G C (hb i))) z 2

structure Stage (G : Graph V) (r : V) (C : Board V) (q : V → V × V) (hb : V → V) : Prop where
  all : Priced G r C
  root : C r = 0
  odd : ∀ v, C v = 0 ∨ C v % 2 = 1
  fail : ¬ Delivers G C r 2
  pick : HubDoor G r C q
  canon : ∀ x y, 2 ≤ C x → 2 ≤ C y → (q x).1 = (q y).1 → (q x).2 = (q y).2
  few : ∀ w, mass G (load C q w) ≤ 2
  full : ∀ w, Fu G C q w → FullAt G r C (fun x => 2 * load C q w x) (hb w) w
  hub : ∀ w x, Fu G C q w → 2 ≤ C x → (q x).2 = w → (q x).1 = hb w
  sep : ∀ i j, Fu G C q i → Fu G C q j → i ≠ j → ¬ Comp G C (hb i) (hb j)

namespace Stage
variable {C : Board V} {q : V → V × V} {hb : V → V} (s : Stage G r C q hb)
include s

theorem zero : ∀ v, C v % 2 = 0 → C v = 0 := fun v h => by have := s.odd v; omega

theorem host {i : V} (f : Fu G C q i) : Host G r C (hb i) i := ⟨_,s.full i f⟩

theorem apart {i j : V} (f : Fu G C q i) (g : Fu G C q j) (ne : i ≠ j) :
    ∀ x, Comp G C (hb i) x → Comp G C (hb j) x → False :=
  fun _ a b => s.sep i j f g ne (a.trans b.symm)

/-- Wins on disjoint parts are impossible. -/
theorem no {P Q : V → Prop} (g : Gives G C P (single r 1)) (g' : Gives G C Q (single r 1))
    (n : ∀ x, P x → Q x → False) : False := Gives.clash s.fail g g' n

/-- One pair to the door. -/
theorem small {x : V} (p : 2 ≤ C x) : Gives G C (Sm q x) (single (q x).2 1) := by
  obtain ⟨a,b,c,_⟩ := s.pick.pick x p
  have ne : x ≠ (q x).1 := fun e => G.irrefl x (by rw [← e] at a; exact a)
  obtain ⟨E,w,l⟩ := move_one (k := 1) c
    (delivers_plus (i := 1) (j := 1) (move_one (k := 1) a (lone x 2)) (lone (q x).1 1))
  refine ⟨_,E,fun v => ?_,fun v hv => ?_,w,fun v => ?_⟩
  · by_cases e : v = x
    · subst e; simp only [addBoard,single,if_true,if_neg ne]; omega
    · by_cases e' : v = (q x).1
      · subst e'; simp only [addBoard,single,if_true,if_neg e]; omega
      · simp only [addBoard,single,if_neg e,if_neg e']; omega
  · by_cases e : v = x
    · exact .inl e
    · by_cases e' : v = (q x).1
      · exact .inr e'
      · simp only [addBoard,single,if_neg e,if_neg e'] at hv; omega
  · by_cases e : v = (q x).2
    · subst e; simp only [single,if_true]; omega
    · simp only [single,if_neg e]; omega

theorem small_apart {x y : V} (p : 2 ≤ C x) (p' : 2 ≤ C y) (ne : (q x).2 ≠ (q y).2) :
    ∀ v, Sm q x v → Sm q y v → False := by
  have a := (s.pick.pick x p).2.1; have b := (s.pick.pick y p').2.1
  rintro v (e | e) (e' | e')
  · exact ne (by rw [← e,← e'])
  · rw [← e',e] at b; omega
  · rw [← e,e'] at a; omega
  · exact ne (s.canon x y p p' (e.symm.trans e'))

/-- The piles of a full group lie in its component. -/
theorem small_in {i x : V} (f : Fu G C q i) (p : 2 ≤ C x) (e : (q x).2 = i) :
    ∀ v, Sm q x v → Comp G C (hb i) v := by
  have F := s.full i f
  have hx : Comp G C (hb i) x :=
    .step (by rw [F.hub]; exact Nat.le_refl _) (G.symm (F.near x (by simp only [load,if_pos e]; omega)))
      (.refl (by omega))
  rintro v (h | h)
  · exact h ▸ hx
  · obtain ⟨a,b,_⟩ := s.pick.pick x p
    exact h ▸ hx.trans (.step (by omega) a (.refl (by omega)))

/-- A foreign pile in the component of a full group wins with it. -/
theorem pile_in {i x : V} (f : Fu G C q i) (p : 2 ≤ C x) (ne : (q x).2 ≠ i) (c : Comp G C (hb i) x) :
    Gives G C (Comp G C (hb i)) (single r 1) := by
  obtain ⟨a,b,_⟩ := s.pick.pick x p
  have c' : Comp G C (hb i) (q x).1 := c.trans (.step (by omega) a (.refl (by omega)))
  obtain ⟨W,i1,t,win⟩ := home_tight s.odd (s.full i f) c'
  refine Gives.of_solves (W := addBoard (single x 2) W) (fun v => ?_) (fun v hv => ?_)
    (win _ (move_one (k := 1) a (lone x 2)))
  · by_cases e : v = x
    · subst e
      have := t v; have o := s.odd v
      simp only [load,if_neg ne] at this
      simp only [addBoard,single,if_true]; omega
    · have := i1.le v; simp only [addBoard,single,if_neg e]; omega
  · by_cases e : v = x
    · exact e ▸ c
    · exact i1.on v (by simp only [addBoard,single,if_neg e] at hv; omega)

theorem small_out {i x : V} (f : Fu G C q i) (p : 2 ≤ C x) (ne : (q x).2 ≠ i)
    (n : ¬ Gives G C (Comp G C (hb i)) (single r 1)) : ∀ v, Sm q x v → Comp G C (hb i) v → False := by
  rintro v (h | h) c
  · exact n (s.pile_in f p ne (h ▸ c))
  · obtain ⟨a,b,_⟩ := s.pick.pick x p
    exact n (s.pile_in f p ne ((h ▸ c : Comp G C (hb i) (q x).1).trans
      (.step (by omega) (G.symm a) (.refl (by omega)))))

theorem root_off {i : V} (f : Fu G C q i) (n : ¬ Gives G C (Comp G C (hb i)) (single r 1)) :
    ¬ Rim G C (hb i) r := fun h => n ((s.host f).send s.odd h)

theorem two_wins {P : V → Prop} {T : Board V} {t : V} (g : Gives G C P T) (h : 2 ≤ T t) (e : G.adj t r) :
    Gives G C P (single r 1) := g.two_at h e

theorem own_comp (h : V) {z : V} {k : Nat} (d : Delivers G (cut C (Comp G C h)) z k) :
    Gives G C (Comp G C h) (single z k) := by
  classical
  obtain ⟨E,w,l⟩ := d
  refine ⟨_,E,fun v => by simp only [cut]; split <;> omega,fun v hv =>
    Classical.byContradiction fun h => by simp only [cut,if_neg h] at hv; omega,w,fun v => ?_⟩
  by_cases e : v = z
  · subst e; simp only [single,if_true]; omega
  · simp only [single,if_neg e]; omega

/-- A component next to another door. -/
theorem to_door {i x : V} (f : Fu G C q i) (p : 2 ≤ C x) (ne : (q x).2 ≠ i)
    (n : ¬ Gives G C (Comp G C (hb i)) (single r 1)) (t : Rim G C (hb i) (q x).2) :
    Gives G C (fun v => Comp G C (hb i) v ∨ Sm q x v) (single r 1) :=
  (((s.host f).send s.odd t).add (s.small p) fun v a b => s.small_out f p ne n v b a).two_at
    (t := (q x).2) (by simp [addBoard,single]) (s.pick.pick x p).2.2.2.1

/-- Two components next to one site next to the root. -/
theorem same_door {i j y : V} (f : Fu G C q i) (g : Fu G C q j) (ne : i ≠ j) (a : Rim G C (hb i) y)
    (b : Rim G C (hb j) y) (e : G.adj y r) :
    Gives G C (fun v => Comp G C (hb i) v ∨ Comp G C (hb j) v) (single r 1) :=
  (((s.host f).send s.odd a).add ((s.host g).send s.odd b) (s.apart f g ne)).two_at (t := y)
    (by simp [addBoard,single]) e

theorem at_three {i j m z : V} (f : Fu G C q i) (g : Fu G C q j) (h : Fu G C q m) (ij : i ≠ j) (im : i ≠ m)
    (jm : j ≠ m) (a : Rim G C (hb i) z) (b : Rim G C (hb j) z) (c : Rim G C (hb m) z) :
    Gives G C (fun v => (Comp G C (hb i) v ∨ Comp G C (hb j) v) ∨ Comp G C (hb m) v) (single r 1) :=
  (s.host g).meet s.odd (s.host h) b c ((s.host f).send s.odd a) (s.apart f g ij) (s.apart f h im)
    (s.sep j m g h jm)

theorem at_double {i j z : V} (f : Fu G C q i) (g : Fu G C q j) (ne : i ≠ j) (a : Dd G C hb i z)
    (b : Rim G C (hb j) z) :
    Gives G C (fun v => Comp G C (hb i) v ∨ Comp G C (hb j) v) (single r 1) :=
  (s.host g).home s.odd b (s.own_comp _ a.2) (by simp [single]) (s.apart f g ne)

theorem double_off {i z : V} (n : ¬ Gives G C (Comp G C (hb i)) (single r 1)) (d : Dd G C hb i z) :
    ¬ G.adj z r := fun e => n ((s.own_comp _ d.2).two_at (by simp [single]) e)

/-- A component without a win holds exactly the two pairs of its group. -/
theorem pairs {i : V} (f : Fu G C q i) (n : ¬ Gives G C (Comp G C (hb i)) (single r 1)) :
    pairsOn G C (Comp G C (hb i)) = 2 := by
  classical
  have e : pairsOn G C (Comp G C (hb i)) = mass G (load C q i) := by
    unfold pairsOn mass
    refine total_congr fun v _ => ?_
    by_cases p : 2 ≤ C v
    · by_cases d : (q v).2 = i
      · rw [if_pos (s.small_in f p d v (.inl rfl))]; simp only [load,if_pos d]
      · have : ¬ Comp G C (hb i) v := fun c => n (s.pile_in f p d c)
        rw [if_neg this]; simp only [load,if_neg d]
    · have : C v / 2 = 0 := by omega
      simp only [load,this]; split <;> split <;> rfl
  rw [e]; exact f

theorem touch_rim {h z : V} (t : Touch G (Comp G C h) z) : Rim G C h z ∧ C z = 0 := by
  obtain ⟨no,v,c,e⟩ := t
  refine ⟨⟨v,c,e⟩,s.zero z (Classical.byContradiction fun o => no ?_)⟩
  exact (comp_closed s.odd h).2 v z c e (by omega)

/-- What a component without a win can put outside. -/
theorem outside_one {i : V} (f : Fu G C q i) (n : ¬ Gives G C (Comp G C (hb i)) (single r 1))
    (nd : ¬ ∃ z, Dd G C hb i z) : ∀ z, Touch G (Comp G C (hb i)) z → ¬ Delivers G (cut C (Comp G C (hb i))) z 2 := by
  intro z t d
  obtain ⟨a,b⟩ := s.touch_rim t
  by_cases e : z = i
  · subst e; exact n ((s.own_comp _ d).two_at (by simp [single]) (s.full z f).door.1)
  · exact nd ⟨z,⟨a,b,e⟩,d⟩

/-- **One component.** -/
theorem law_one {i : V} (f : Fu G C q i) (n : ¬ Gives G C (Comp G C (hb i)) (single r 1))
    (nd : ¬ ∃ z, Dd G C hb i z) {k : Nat} (hk : pairSum G C = sites G (fun v => v ≠ r ∧ C v = 0) + 2 + k) :
    3 ≤ sites G (Tt G C hb i) + k := by
  have h := region_law s.all s.root s.zero (comp_closed s.odd (hb i))
    (fun t => s.root_off f n (s.touch_rim t).1) (s.outside_one f n nd)
  rw [s.pairs f n] at h
  have a : sites G (fun z => C z = 0 ∧ Touch G (Comp G C (hb i)) z) ≤
      sites G (fun z => z = i ∨ Tt G C hb i z) := sites_mono fun z ⟨a,b⟩ => by
    by_cases e : z = i
    · exact .inl e
    · exact .inr ⟨(s.touch_rim b).1,a,e⟩
  have b := sites_or (G := G) (fun z => z = i) (Tt G C hb i)
  rw [sites_eq] at b
  omega

theorem pairs_two {i j : V} (f : Fu G C q i) (g : Fu G C q j) (ne : i ≠ j)
    (n : ¬ Gives G C (Comp G C (hb i)) (single r 1)) (n' : ¬ Gives G C (Comp G C (hb j)) (single r 1)) :
    pairsOn G C (fun v => Comp G C (hb i) v ∨ Comp G C (hb j) v) = 4 := by
  classical
  have a := s.pairs f n; have b := s.pairs g n'
  have : pairsOn G C (fun v => Comp G C (hb i) v ∨ Comp G C (hb j) v) =
      pairsOn G C (Comp G C (hb i)) + pairsOn G C (Comp G C (hb j)) := by
    unfold pairsOn
    rw [← total_add]
    refine total_congr fun v _ => ?_
    by_cases p : Comp G C (hb i) v
    · have : ¬ Comp G C (hb j) v := fun c => s.apart f g ne v p c
      simp [p,this]
    · by_cases p' : Comp G C (hb j) v <;> simp [p,p']
  omega

/-- **Two components.** -/
theorem law_two {i j : V} (f : Fu G C q i) (g : Fu G C q j) (ne : i ≠ j)
    (n : ¬ Gives G C (Comp G C (hb i)) (single r 1)) (n' : ¬ Gives G C (Comp G C (hb j)) (single r 1))
    (nd : ¬ ∃ z, Dd G C hb i z) (nd' : ¬ ∃ z, Dd G C hb j z)
    (dis : ∀ z, Tt G C hb i z → Tt G C hb j z → False) (ij : ¬ Tt G C hb i j) (ji : ¬ Tt G C hb j i)
    {k : Nat} (hk : pairSum G C = sites G (fun v => v ≠ r ∧ C v = 0) + 2 + k) :
    6 ≤ sites G (Tt G C hb i) + sites G (Tt G C hb j) + k := by
  have cross : ∀ z, Touch G (Comp G C (hb i)) z → Touch G (Comp G C (hb j)) z → False := by
    intro z a b
    obtain ⟨a1,a2⟩ := s.touch_rim a
    obtain ⟨b1,_⟩ := s.touch_rim b
    by_cases e : z = i
    · subst e; exact ji ⟨b1,a2,ne⟩
    · by_cases e' : z = j
      · subst e'; exact ij ⟨a1,a2,e⟩
      · exact dis z ⟨a1,a2,e⟩ ⟨b1,a2,e'⟩
  have parts : ∀ z, Touch G (fun v => Comp G C (hb i) v ∨ Comp G C (hb j) v) z →
      Touch G (Comp G C (hb i)) z ∨ Touch G (Comp G C (hb j)) z := by
    intro z ⟨no,v,c,e⟩
    rcases c with c | c
    · exact .inl ⟨fun h => no (.inl h),v,c,e⟩
    · exact .inr ⟨fun h => no (.inr h),v,c,e⟩
  have o1 := s.outside_one f n nd
  have o2 := s.outside_one g n' nd'
  have h := region_law s.all s.root s.zero (comp_zone s.odd (hb i) (hb j))
    (fun t => (parts r t).elim (fun t => s.root_off f n (s.touch_rim t).1)
      fun t => s.root_off g n' (s.touch_rim t).1) (fun z t ⟨E,w,l⟩ => by
      obtain ⟨D1,D2,w1,w2,e,s1,s2⟩ := pair_split s.zero (comp_closed s.odd _) (comp_closed s.odd _)
        (s.apart f g ne) cross o1 o2 w
      have ez := e z
      have no1 : ¬ Comp G C (hb i) z := fun h => t.1 (.inl h)
      have no2 : ¬ Comp G C (hb j) z := fun h => t.1 (.inr h)
      by_cases d1 : D1 z = 0
      · have tz := (s2 z (by omega)).resolve_left no2
        exact o2 z tz ⟨D2,w2,by omega⟩
      · have tz := (s1 z d1).resolve_left no1
        by_cases d2 : D2 z = 0
        · exact o1 z tz ⟨D1,w1,by omega⟩
        · exact cross z tz ((s2 z d2).resolve_left no2))
  rw [s.pairs_two f g ne n n'] at h
  have a : sites G (fun z => C z = 0 ∧ Touch G (fun v => Comp G C (hb i) v ∨ Comp G C (hb j) v) z) ≤
      sites G (fun z => (z = i ∨ z = j) ∨ (Tt G C hb i z ∨ Tt G C hb j z)) := sites_mono fun z ⟨a,b⟩ => by
    by_cases e : z = i
    · exact .inl (.inl e)
    · by_cases e' : z = j
      · exact .inl (.inr e')
      · rcases parts z b with t | t
        · exact .inr (.inl ⟨(s.touch_rim t).1,a,e⟩)
        · exact .inr (.inr ⟨(s.touch_rim t).1,a,e'⟩)
  have b := sites_or (G := G) (fun z => z = i ∨ z = j) (fun z => Tt G C hb i z ∨ Tt G C hb j z)
  have c := sites_or (G := G) (fun z => z = i) (fun z => z = j)
  have d := sites_or (G := G) (Tt G C hb i) (Tt G C hb j)
  rw [sites_eq,sites_eq] at c
  omega

/-- **Full groups against sites that are nobody's door.** -/
theorem many {k : Nat} (hk : pairSum G C = sites G (fun v => v ≠ r ∧ C v = 0) + 2 + k) :
    sites G (Sp r C q) + 2 + k ≤ sites G (Fu G C q) := by
  classical
  have sum := total_sort (G := G) (fun x => C x / 2) (fun x => (q x).2) G.verts
  have bound : pairSum G C ≤ sites G (Loaded C q) + sites G (Fu G C q) := by
    unfold pairSum sites
    rw [sum,← total_add]
    refine total_le_total fun w _ => ?_
    have a := s.few w
    show mass G (load C q w) ≤ _
    by_cases one : 1 ≤ mass G (load C q w)
    · obtain ⟨x,hx⟩ := some_site one
      obtain ⟨xw,cx⟩ := load_at hx
      rw [if_pos (show Loaded C q w from ⟨x,cx,xw⟩)]
      by_cases c : Fu G C q w
      · have : mass G (load C q w) = 2 := c
        rw [if_pos c]; omega
      · have : ¬ mass G (load C q w) = 2 := c
        rw [if_neg c]; omega
    · omega
  have split' : sites G (Loaded C q) + sites G (Sp r C q) ≤ sites G (fun v => v ≠ r ∧ C v = 0) := by
    unfold sites
    rw [← total_add]
    refine total_le_total fun v _ => ?_
    by_cases a : Loaded C q v
    · obtain ⟨x,p,e⟩ := a
      have d := (s.pick.pick x p).2.2.2
      rw [e] at d
      have : v ≠ r := fun h => G.irrefl _ (h ▸ d.1)
      rw [if_pos (show Loaded C q v from ⟨x,p,e⟩),if_neg fun h => h.2 ⟨x,p,e⟩,
        if_pos (show v ≠ r ∧ C v = 0 from ⟨this,d.2⟩)]; omega
    · rw [if_neg a]
      by_cases b : C v = 0 ∧ v ≠ r
      · rw [if_pos (show Sp r C q v from ⟨b,a⟩),if_pos (show v ≠ r ∧ C v = 0 from ⟨b.2,b.1⟩)]; omega
      · rw [if_neg fun h => b h.1]; omega
  omega

/-- A touched site is spare or a door. -/
theorem kinds {i z : V} (f : Fu G C q i) (n : ¬ Gives G C (Comp G C (hb i)) (single r 1)) (t : Tt G C hb i z) :
    Sp r C q z ∨ Loaded C q z := by
  by_cases l : Loaded C q z
  · exact .inr l
  · exact .inl ⟨⟨t.2.1,fun e => s.root_off f n (e ▸ t.1)⟩,l⟩
end Stage
end Seven
#print axioms Seven.Stage.law_two
#print axioms Seven.Stage.many
