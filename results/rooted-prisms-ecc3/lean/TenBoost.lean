import TenBase
import ZeroLoss
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Far Prepub.Prism
open Prepub.TwoFar (mark count positive)
namespace Prepub.Ten
set_option maxHeartbeats 1700000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {L : Levels G r}
  {B C : Board V} {x y z u v w g : V}

def boost (B : Board V) (u v w : V) := addBoard (addBoard (addBoard B (single u 3))
  (single v 3)) (single w 1)

structure Shared (L : Levels G r) (C : Board V) (x y z : V) : Prop where
  dx : L.d x=3
  dy : L.d y=3
  ex : G.adj x z
  ey : G.adj y z
  n : x≠y
  bx : C x=7
  byy : C y=7

theorem Shared.empty (s : Shared L C x y z) (h : NoTen L C)
    (lip : ∀ i j, G.adj i j → L.d i ≤ L.d j+1) : L.d z=3 ∧ C z=0 := by
  have d := lip x z s.ex; have := s.dx; have := L.bound z
  by_cases a : L.d z=2
  · have t := pilecap (blocked_sweep (blocked_sweep h.block s.ex (by omega))
      s.ey (by have := s.dy; omega)) z
    simp [sweep,a,Ne.symm (ne s.ex),Ne.symm (ne s.ey),Ne.symm s.n,ne s.ey,s.bx,s.byy] at t; omega
  have dz : L.d z=3 := by omega
  refine ⟨dz,?_⟩
  apply Nat.eq_zero_of_le_zero; apply Nat.le_of_not_gt; intro b
  have d := meet (show Delivers G (single x 7) x 7 from ⟨_,.refl _,by simp [single]⟩)
    (via (parcel s.ey 1) (G.symm s.ex) 1 1 (by decide))
  obtain ⟨A,j,k⟩ := d
  obtain ⟨D,a,l⟩ := delivers_of_walkLen G (B:=A) (k:=1) (L.walks x) (by rw [s.dx]; omega)
  apply h (addBoard (single x 7) (addBoard (single y (2*1)) (single z 1))) _
    (by rw [price_add,price_add,price_single,price_single,price_single]; simp [cost3,s.dx,s.dy,dz])
    ⟨_,reach_trans j a,l⟩
  intro i
  by_cases t : i=x
  · subst i; simp [addBoard,single,s.n,ne s.ex,s.bx]
  by_cases q : i=y
  · subst i; simp [addBoard,single,ne s.ey,s.byy,Ne.symm s.n]
  by_cases l : i=z
  · subst i; simp [addBoard,single,Ne.symm (ne s.ex),Ne.symm (ne s.ey)]; omega
  simp [addBoard,single,t,q,l]

theorem Shared.boosted (s : Shared L C x y z) (h : NoTen L C)
    (a : G.adj x u) (du : L.d u=2) (b : G.adj y v) (dv : L.d v=2)
    (e : G.adj z w) (dw : L.d w=2) : Caps L (boost C u v w) := by
  have xu : x≠u := ne a
  have yu : y≠u := fun t => by subst u; have := s.dy; omega
  have xv : x≠v := fun t => by subst v; have := s.dx; omega
  have yv := ne b
  have xw : x≠w := fun t => by subst w; have := s.dx; omega
  have yw : y≠w := fun t => by subst w; have := s.dy; omega
  have ax : L.d x=L.d u+1 := by rw [s.dx,du]
  have ay : L.d y=L.d v+1 := by rw [s.dy,dv]
  let D := sweep (sweep C x u) y v
  let X := sweep (sweep (reserve C x z w) x u) y v
  let Y := sweep (sweep (reserve C y z w) x u) y v
  have d : Caps L D := caps (blocked_sweep (blocked_sweep h.block a ax) b ay)
  have i : Caps L X := caps (blocked_sweep (blocked_sweep
    (h.reserve s.dx (by rw [s.bx]; decide) s.ex e dw) a ax) b ay)
  have j : Caps L Y := caps (blocked_sweep (blocked_sweep
    (h.reserve s.dy (by rw [s.byy]; decide) s.ey e dw) a ax) b ay)
  have n : v≠u := by
    intro t; subst v; have := d.mid u du
    simp [D,sweep,Ne.symm xu,Ne.symm yu,yu,Ne.symm s.n,s.bx,s.byy] at this
  have xy (l) (p : L.d l≤2) : l≠x ∧ l≠y := by
    have := s.dx; have := s.dy
    exact ⟨fun t => by subst l; omega,fun t => by subst l; omega⟩
  let H := boost C u v w
  have off (l) (p : L.d l≤2) (t : l≠w) : D l=H l := by
    obtain ⟨lx,ly⟩ := xy l p
    simp [D,H,boost,addBoard,single,sweep,lx,ly,t,Ne.symm s.n,yu,s.bx,s.byy,Ne.symm xv,n]
    by_cases a : l=v
    · subst l; simp [n]
    by_cases b : l=u <;> simp [a,b,Ne.symm n]
  have left (l) (p : L.d l≤2) (t : l≠u) : X l=H l := by
    obtain ⟨lx,ly⟩ := xy l p
    simp [X,H,boost,addBoard,single,sweep,lx,ly,t,Ne.symm s.n,yu,s.byy,reserve,yw,Ne.symm xv,n]
    by_cases a : l=v
    · subst l; simp; omega
    simp [a]
  have right (l) (p : L.d l≤2) (t : l≠v) : Y l=H l := by
    obtain ⟨lx,ly⟩ := xy l p
    simp [Y,H,boost,addBoard,single,sweep,lx,ly,t,s.n,s.bx,reserve,xw,Ne.symm yu]
    by_cases a : l=u
    · subst l; simp; omega
    simp [a]
  have wu : w≠u := by
    intro t; subst w; have k := j.mid u du
    rw [right u (by omega) (Ne.symm n)] at k
    simp [H,boost,addBoard,single,Ne.symm n] at k
  have wv : w≠v := by
    intro t; subst w; have k := i.mid v dv
    rw [left v (by omega) n] at k
    simp [H,boost,addBoard,single,n] at k
  have pair (k l : V) (p : L.d k=2) (q : L.d l=2) :
      ∃ F, Caps L F ∧ F k=H k ∧ F l=H l ∧ ∀ g, L.d g=1 → F g=H g := by
    by_cases t : k≠w ∧ l≠w
    · exact ⟨_,d,off k (by omega) t.1,off l (by omega) t.2,
        fun g m => off _ (by omega) (fun h => by subst g; omega)⟩
    by_cases m : k≠u ∧ l≠u
    · exact ⟨_,i,left k (by omega) m.1,left l (by omega) m.2,
        fun g m => left _ (by omega) (fun h => by subst g; omega)⟩
    have o : k≠v ∧ l≠v := by
      by_cases a : k=w
      · subst k; exact ⟨wv,by intro f; subst l; exact m ⟨wu,n⟩⟩
      have b := Classical.byContradiction (fun h => t ⟨a,h⟩)
      subst l; exact ⟨by intro f; subst k; exact m ⟨n,wu⟩,wv⟩
    exact ⟨_,j,right k (by omega) o.1,right l (by omega) o.2,
      fun g m => right _ (by omega) (fun h => by subst g; omega)⟩
  change Caps L H; constructor
  · intro k p; obtain ⟨F,h,l,_⟩ := pair k k p p; rw [←l]; exact h.mid k p
  · intro g m; rw [←off g (by omega) (fun h => by subst g; omega)]; exact d.gate g m
  · intro k g sk e gg; obtain ⟨F,h,l,_,o⟩ := pair k k sk.1 sk.1
    rw [←o g gg]; exact h.free k g ⟨sk.1,l.symm ▸ sk.2⟩ e gg
  intro k l g sk sl e f gg; obtain ⟨F,h,a,b,_⟩ := pair k l sk.1 sl.1
  exact h.split k l g ⟨sk.1,a.symm ▸ sk.2⟩ ⟨sl.1,b.symm ▸ sl.2⟩ e f gg
end Prepub.Ten
