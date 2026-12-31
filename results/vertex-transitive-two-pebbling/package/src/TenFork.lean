import TenDiameter
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo
namespace TenNext
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B : Board V} {x y : V}

/-- At minimum mass a pile of three or more has only occupied neighbours. -/
def Packed (G : Graph V) (B : Board V) : Prop :=
  ∀ x, 3 ≤ B x → ∀ y, G.adj x y → 1 ≤ B y

theorem minimal_failure (c : Connected G)
    (s : 2*piK G c 1 + 1 ≤ mass G B + supportSize G B)
    (bad : ¬ Delivers G B r 2) :
    ∃ C, 2*piK G c 1 + 1 ≤ mass G C + supportSize G C ∧ ¬ Delivers G C r 2 ∧ Packed G C := by
  induction hn : mass G B using Nat.strongRecOn generalizing B with
  | ind n ih =>
    by_cases ok : Packed G B
    · exact ⟨B,s,bad,ok⟩
    obtain ⟨x,t⟩ := Classical.not_forall.mp ok
    have big : 3 ≤ B x := Classical.byContradiction (fun h => t fun u => (h u).elim)
    obtain ⟨y,u⟩ := Classical.not_forall.mp (show ¬ ∀ y, G.adj x y → 1 ≤ B y from fun h => t fun _ => h)
    have e : G.adj x y := Classical.byContradiction fun h => u fun a => (h a).elim
    have ne : x ≠ y := fun a => G.irrefl _ (a ▸ e)
    have z : B y = 0 := Nat.eq_zero_of_not_pos (fun h => u fun _ => h)
    obtain ⟨C,l,a,b,o⟩ := EccTwo.push e (B:=B) (by omega)
    have m := step_mass G l
    have sc : supportSize G B + 1 = supportSize G C := by
      rw [← mass_single G y 1,support_count,support_count]
      unfold mass; rw [← total_add]
      apply total_congr
      intro v _
      by_cases i : v=x
      · subst v; simp [single,ne,show 0 < C x by omega,show 0 < B x by omega]
      by_cases j : v=y
      · subst v; simp [single,z,show C y=1 by omega]
      simp [single,j,o v i j]
    exact ih _ (show mass G C < n by omega) (B:=C) (by omega)
      (fun ⟨D,h,w⟩ => bad ⟨D,reach_head l h,w⟩) rfl

/-- An alternate middle on a length-three route, keeping the same last edge. -/
def Fork (G : Graph V) (r x y : V) : Prop :=
  ∃ u b, u ≠ y ∧ G.adj x u ∧ G.adj u b ∧ G.adj y b ∧ G.adj b r

def NoSix (G : Graph V) (r : V) (B : Board V) : Prop :=
  ∀ W, leBoard W B → Solves G W r → 7 ≤ mass G W

theorem fork_isolated (co : NoSix G r B) (packed : Packed G B)
    (ox : Outer G r x) (bx : 3 ≤ B x) (xy : G.adj x y) (f : Fork G r x y) :
    B y = 1 ∧ B x = 3 ∧ ∀ v, Outer G r v → G.adj v y → v ≠ x → B v ≤ 1 := by
  obtain ⟨u,b,ne,xu,ub,yb,br⟩ := f
  have pu := packed x bx u xu
  have py := packed x bx y xy
  have xy' : x ≠ y := fun t => G.irrefl _ (t ▸ xy)
  have xu' : x ≠ u := fun t => G.irrefl _ (t ▸ xu)
  have w := move_one (k:=1) ub (delivers_plus (i:=1) (j:=1) (move_one (k:=1) xu (lone x 2)) (lone u 1))
  have by1 : B y = 1 := by
    apply Classical.byContradiction
    intro high
    have a := near_two br (delivers_plus (i:=1) (j:=1) w (move_one (k:=1) yb (lone y 2)))
    have h := co _ (fun v => by
      by_cases p : v=x
      · subst v; simp [addBoard,single,xy',xu']; omega
      by_cases q : v=u
      · subst v; simp [addBoard,single,p,ne]; omega
      by_cases z : v=y
      · subst v; simp [addBoard,single,p,q]; omega
      simp [addBoard,single,p,q,z]) a
    rw [mass_add,mass_add,mass_single,mass_single,mass_single] at h
    omega
  have unique : ∀ v, Outer G r v → G.adj v y → (v=x → 4 ≤ B x) → B v ≤ 1 := by
    intro v ov vy h
    have vu : v ≠ u := fun e => ov.2.2 ⟨b,e.symm ▸ ub,br⟩
    have vn : v ≠ y := fun e => G.irrefl _ (e ▸ vy)
    apply Nat.le_of_not_lt
    intro pv
    have a := near_two br (delivers_plus (i:=1) (j:=1) w
      (move_one (k:=1) yb (delivers_plus (i:=1) (j:=1) (move_one (k:=1) vy (lone v 2)) (lone y 1))))
    have t := co _ (fun z => by
      by_cases i : z=x
      · subst z; simp only [addBoard,single,ite_eq_right xu',ite_eq_right xy',ite_true]
        split
        next e => have := h e.symm; omega
        next => omega
      by_cases j : z=u
      · subst z; simp [addBoard,single,i,ne,Ne.symm vu]; omega
      by_cases k : z=v
      · subst z; simp [addBoard,single,i,j,vn]; omega
      by_cases l : z=y
      · subst z; simp [addBoard,single,i,j,k,by1]
      simp [addBoard,single,i,j,k,l]) a
    rw [mass_add,mass_add,mass_add,mass_single,mass_single,mass_single,mass_single] at t
    omega
  have b3 : ¬ 4 ≤ B x := fun h => by have := unique x ox xy fun _ => h; omega
  exact ⟨by1,by omega,fun v ov vy vnx => unique v ov vy fun e => (vnx e).elim⟩

theorem light_paid (F : TokenFrame G r) {v : V} (h : Mid G r v)
    (light : ∀ u, Outer G r u → F.a u = v → B u ≤ 2) :
    B v + (if 0 < B v then 1 else 0) + loadAt F B v ≤ 2 + 2*(F.rest B v / 2) := by
  classical
  have e : loadAt F B v ≤ F.got B v := by
    apply total_le_total
    intro u _
    by_cases t : Outer G r u ∧ F.a u = v
    · have := light u t.1 t.2
      simp only [ite_eq_left t]; omega
    simp [t]
  rw [F.rest_mid B h]
  split <;> omega

theorem fork_paid (F : TokenFrame G r) (co : NoSix G r B) (packed : Packed G B)
    (f : ∀ x, Outer G r x → 3 ≤ B x → F.a x = y → Fork G r x y)
    (my : Mid G r y) :
    B y + (if 0 < B y then 1 else 0) + loadAt F B y ≤ 2 + 2*(F.rest B y / 2) := by
  classical
  by_cases ex : ∃ x, Outer G r x ∧ 3 ≤ B x ∧ F.a x = y
  · obtain ⟨x,ox,bx,ax⟩ := ex
    have xy := (F.outer x ox).1
    rw [ax] at xy
    obtain ⟨by1,b3,u⟩ := fork_isolated co packed ox bx xy (f x ox bx ax)
    have e : loadAt F B y ≤ 2 := by
      rw [← mass_single G x 2]
      apply total_le_total
      intro v _
      by_cases vx : v=x
      · subst v; simp [ox,ax,single,b3]
      by_cases t : Outer G r v ∧ F.a v = y
      · have vy := (F.outer v t.1).1
        rw [t.2] at vy
        have := u v t.1 vy vx
        simp only [ite_eq_left t]; omega
      simp [t]
    have j : 1 ≤ F.got B y := by
      unfold TokenFrame.got
      apply Nat.le_trans _ (le_total_of_mem (G.complete x))
      simp [ox,ax,b3]
    rw [F.rest_mid B my,by1]
    simp; omega
  exact light_paid F my (fun v ov av => by
    have u : ¬ 3 ≤ B v := fun h => ex ⟨v,ov,h,av⟩
    omega)
end TenNext
#print axioms TenNext.minimal_failure
#print axioms TenNext.fork_isolated
#print axioms TenNext.fork_paid
