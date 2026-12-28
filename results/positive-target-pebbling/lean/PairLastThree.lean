import PairTriple
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Payment
open Prepub.Demand TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {D A B C E S : Board V}
  {x y z u v w : V} {f : Nat} {c d : Cut G} {h : Connected G}

variable {a : Nat}

theorem leave_three (sel : SelectsFor G D a) (pos : 0 < mass G D)
    (wide : 2 ≤ a) (amount : 2*mass G D+a ≤ mass G A+1) :
    ∃ (x z j y : V) (W L : Board V),
      A = addBoard W (addBoard (tokens x z) (single j 1)) ∧
      D = addBoard L (single y 1) ∧ CoversDist G (scale 2 W) L := by
  induction n : mass G D using Nat.strongRecOn generalizing A D with
  | ind n ih =>
    obtain ⟨y,hy⟩ := positive_site (G:=G) (B:=D) pos
    obtain ⟨E,e,s,b⟩ := take_pile G (B:=D) (x:=y) (a:=1) hy
    by_cases zero : mass G E = 0
    · obtain ⟨x,hx⟩ := positive_site (G:=G) (B:=A) (by omega)
      obtain ⟨R,r,_,m⟩ := take_pile G (B:=A) (x:=x) (a:=1) hx
      obtain ⟨z,hz⟩ := positive_site (G:=G) (B:=R) (by omega)
      obtain ⟨T,t,_,k⟩ := take_pile G (B:=R) (x:=z) (a:=1) hz
      obtain ⟨j,hj⟩ := positive_site (G:=G) (B:=T) (by omega)
      obtain ⟨W,w,_,_⟩ := take_pile G (B:=T) (x:=j) (a:=1) hj
      refine ⟨x,z,j,y,W,E,?_,e,noDemand _ _ zero⟩
      rw [r,t,w]; funext i; simp only [tokens,addBoard]; omega
    obtain ⟨U,w,g,k⟩ := sel y hy A (by omega)
    have := minus_mass G w
    obtain ⟨x,z,j,t,W,L,a,d,o⟩ := ih (mass G E) (by omega) (A:=minus A U)
      (restricted sel s) (by omega) (by omega) rfl
    have l := coversDist_add G o (delivers_iff_coversDist_single.mp k)
    rw [←double_join] at l
    refine ⟨x,z,j,t,_,_,?_,?_,l⟩
    · have q := subtract w
      rw [a] at q; rw [←q]; funext i; simp only [addBoard]; omega
    rw [e,d]; funext i; simp only [addBoard]; omega

theorem retain_two (h : Connected G) (pos : 0 < mass G D)
    (empty : ∀ i, 0 < D i → C i = 0)
    (bound : piK G h (mass G D) + 4 ≤ 4*mass G D + mass G (spare C) + supportSize G D)
    (orig : cap G (pairs C) (spare C) D c = 2)
    (two : ∀ i, 0 < D i → ReachTwo G i)
    (sel : SelectsFor G D a) (wide : 2 ≤ a)
    (valid : Valid G (pairs C) (spare C) D 2)
    (small : 2 < mass G D) (room : 2*mass G D+a ≤ mass G (pairs C)+3) :
    CoversDist G C D := by
  obtain ⟨B,sub,mB,g⟩ := retain_sources valid (by omega)
  obtain ⟨Y,sy,my,r⟩ := retain_targets g (by omega)
  have := minus_mass G sub
  have := minus_mass G sy
  have s : leBoard (minus D Y) D := fun _ => Nat.sub_le ..
  obtain ⟨x,z,i,y,W,L,u,b,j⟩ := leave_three (A:=minus (pairs C) B)
    (restricted sel s) (by omega) wide (by omega)
  have ep : pairs C = addBoard W (addBoard B (addBoard (tokens x z) (single i 1))) := by
    have k := subtract sub
    rw [u] at k
    rw [←k]; funext i; simp only [addBoard]; omega
  have ed : D = addBoard L (addBoard Y (single y 1)) := by
    have k := subtract sy
    rw [b] at k
    rw [←k]; funext i; simp only [addBoard]; omega
  have es : leBoard (addBoard Y (single y 1)) D := by
    rw [ed]; exact fun _ => Nat.le_add_left ..
  have val := valid_more r (D:=addBoard Y (single y 1)) (fun _ => Nat.le_add_right ..)
  have k := save_three (x:=x) (z:=z) (a:=i) h pos empty bound orig two val es
    (by rw [mass_add,mass_single,my]) (by rw [ep]; intro i; unfold addBoard; omega)
  rw [ed]; refine coversDist_mono G ?_ (coversDist_add G j k)
  intro i; have q := congrFun ep i
  simp only [addBoard,scale,pairs,spare] at q ⊢; omega

end Prepub.Payment
