import OrbitRefill
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenCross
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}

theorem shared (xu : G.adj x u) (zu : G.adj z u) (uw : G.adj u w)
    (ne : x ≠ z) (a : 4 ≤ R x) (b : 2 ≤ R z) (c : 1 ≤ R u) :
    ∃ W, leBoard W R ∧ mass G W ≤ 7 ∧ Delivers G W w 2 := by
  let D := addBoard (single x 4) (addBoard (single z 2) (single u 1))
  refine ⟨D,?_,?_,move_one (k:=2) uw (delivers_plus (i:=2) (j:=2)
    (move_one (k:=2) xu (lone x 4)) (delivers_plus (i:=1) (j:=1)
      (move_one (k:=1) zu (lone z 2)) (lone u 1)))⟩
  · intro s
    by_cases e : s=x
    · subst s; simp [D,addBoard,single,ne,diff xu,a]
    by_cases f : s=z
    · subst s; simp [D,addBoard,single,e,diff zu,b]
    by_cases g : s=u
    · subst s; simp [D,addBoard,single,e,f,c]
    simp [D,addBoard,single,e,f,g]
  unfold D; rw [mass_add,mass_add,mass_single,mass_single,mass_single]; decide

theorem joint_or (ne : x ≠ z) (a : 3 ≤ R x) (b : 3 ≤ R z) (e : R w = 0)
    (t : Way G R x w) (s : Way G R z w)
    : (∃ W, leBoard W R ∧ mass G W ≤ 6 ∧ Delivers G W w 2) ∨
    ∃ u, G.adj x u ∧ G.adj z u ∧ G.adj u w ∧ R u = 1 := by
  obtain ⟨U,l,m,d,_,_,j⟩ := t.play a (fun f => by subst w; omega)
  obtain ⟨V',l',m',d',_,_,j'⟩ := s.play b (fun f => by subst w; omega)
  by_cases ok : leBoard (addBoard U V') R
  · exact .inl ⟨_,ok,by rw [mass_add]; omega,delivers_plus d d'⟩
  obtain ⟨u,h⟩ := Classical.not_forall.mp ok
  unfold addBoard at h
  have lu := l u
  have lv := l' u
  rcases j u (by omega) with ⟨i,i'⟩ | ⟨xu,uw,ui⟩
  · subst u
    rcases j' x (by omega) with ⟨i,_⟩ | ⟨_,_,g⟩
    · exact (ne i).elim
    omega
  rcases j' u (by omega) with ⟨i,i'⟩ | ⟨zu,_,uj⟩
  · subst u; omega
  exact .inr ⟨u,xu,zu,uw,by omega⟩

theorem joint (ne : x ≠ z) (a : 3 ≤ R x) (b : 3 ≤ R z) (e : R w = 0)
    (t : Way G R x w) (s : Way G R z w)
    (reg : ∀ u, G.adj x u → G.adj z u → R u = 1 → 4 ≤ R x) :
    ∃ W, leBoard W R ∧ mass G W ≤ 7 ∧ Delivers G W w 2 := by
  rcases joint_or ne a b e t s with ⟨W,l,m,d⟩|⟨u,xu,zu,uw,one⟩
  · exact ⟨W,l,by omega,d⟩
  exact shared xu zu uw ne (reg u xu zu one) (by omega) (by omega)

theorem avoids_gate (h : Guard G r B) (p : Packed G B) (a : Hot F B y)
    (wy : G.adj w y) {W : Board V} (l : leBoard W (rem F B y))
    (m : mass G W ≤ 3) (d : Delivers G W w 1) : ¬ G.adj w r := by
  intro wr
  obtain ⟨c,s⟩ := shot_win h p a
  have two : Delivers G (shot F B y) y 2 := by
    obtain ⟨E,t,j⟩ := s
    exact ⟨E,t,by omega⟩
  have le : leBoard (addBoard (shot F B y) W) B := by
    intro v
    have q := l v
    have u := shot_le F B y v
    unfold rem at q; unfold addBoard; omega
  have k := h.cheap _ le (near_two wr (delivers_plus (i:=1) (j:=1) (move_one (k:=1) (G.symm wy) two) d))
  rw [mass_add] at k; omega

structure Donor (F : TokenFrame G r) (B : Board V) (y v x : V) : Prop where
  hot : Hot F B v
  other : v ≠ y
  feed : Feed F v x
  large : 3 ≤ B x

theorem Donor.free (a : Hot F B y) (i : Donor F B y v x) :
    3 ≤ rem F B y x := by rw [intact a.1 i.feed i.other]; exact i.large

theorem Donor.out (a : Hot F B y) (i : Donor F B y v x) : x ≠ y :=
  fun t => TokenFrame.not_outer_of_mid a.1 (t ▸ i.feed.1)

theorem Donor.seek (diam : ∀ u, Within G u) (h : Guard G r B) (p : Packed G B) (a : Hot F B y)
    (i : Donor F B y v x) :
    ∃ w, G.adj w y ∧ rem F B y w = 0 ∧ Way G (rem F B y) x w := by
  apply route (by decide : 4 ≤ 6) (diam y) (i.out a) (wall h p a) (i.free a)
  intro u xu zero
  have n : u ≠ y := fun t => first (wall h p a) (by decide)
    (by have := i.free a; omega : 2 ≤ rem F B y x) (t ▸ xu)
  by_cases f : Feed F y u
  · exact f.edge
  rw [off n f] at zero
  have := p x i.large u xu
  omega

theorem single_owner {v' : V} (h : Guard G r B) (p : Packed G B) (a : Hot F B y)
    (i : Donor F B y v x) (j : Donor F B y v' z)
    (wy : G.adj w y) (e : rem F B y w = 0)
    (s : Way G (rem F B y) x w) (t : Way G (rem F B y) z w) : v=v' := by
  apply Classical.byContradiction; intro n
  have xz : x ≠ z := fun u => n (i.feed.2.symm.trans (by rw [u]; exact j.feed.2))
  have reg : ∀ u, G.adj x u → G.adj z u → rem F B y u = 1 → 4 ≤ rem F B y x := by
    intro u xu zu one
    have ny : u ≠ y := fun e => by subst u; simp [rem,shot] at one
    have nf : ¬ Feed F y u := fun f => no_way (wall h p a) (by decide) (i.free a) (i.out a)
      (.inr ⟨u,xu,f.edge,by omega⟩)
    rw [off ny nf] at one
    rw [intact a.1 i.feed i.other]
    have bx := i.large
    apply Nat.le_of_not_lt; intro low
    exact apart h p i.hot i.feed j.feed (Ne.symm n) j.large (by omega) zu (G.symm xu) one
  obtain ⟨W,l,m,d⟩ := joint xz (i.free a) (j.free a) e s t reg
  rcases h.cases with strong|stable
  · exact no_four strong p a l m (move_one (k:=1) wy d)
  rcases joint_or xz (i.free a) (j.free a) e s t with ⟨U,b,c,r'⟩|⟨u,xu,zu,uw,one⟩
  · exact short_four h p a b c (move_one (k:=1) wy r')
  have bx := i.free a
  obtain ⟨V',l',m',d',_⟩ := s.play bx (fun eq => by subst w; omega)
  have off := avoids_gate h p a wy l' m' d'
  obtain ⟨E,t',mE,ew,pos⟩ := feed_two xu zu uw xz bx (j.free a) (by omega)
  exact restore_forbidden h stable p a wy e off t' (by omega) ew pos

end TenCross
#print axioms TenCross.joint
#print axioms TenCross.single_owner
