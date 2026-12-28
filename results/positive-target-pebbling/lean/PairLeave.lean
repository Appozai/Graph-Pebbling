import PairBarrier
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Payment
open Prepub.Demand TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {D A B C E S : Board V}
  {x y z : V} {f : Nat}

/-- Pay all but one demand using only the chosen pairs. Keep two pairs
    identified separately, even if they occupy the same vertex. -/
theorem greedy_leave (sel : SelectsFor G D 1) (pos : 0 < mass G D)
    (exactly : mass G A = 2 * mass G D) :
    ∃ (x z y : V) (W L : Board V),
      A = addBoard W (addBoard (single z 1) (single x 1)) ∧
      D = addBoard L (single y 1) ∧ CoversDist G (scale 2 W) L := by
  induction n : mass G D using Nat.strongRecOn generalizing A D with
  | ind n ih =>
    obtain ⟨y,hy⟩ := positive_site (G:=G) (B:=D) pos
    obtain ⟨E,e,s,b⟩ := take_pile G (B:=D) (x:=y) (a:=1) hy
    by_cases zero : mass G E = 0
    · obtain ⟨x,hx⟩ := positive_site (G:=G) (B:=A) (by omega)
      obtain ⟨R,r,_,m⟩ := take_pile G (B:=A) (x:=x) (a:=1) hx
      obtain ⟨z,hz⟩ := positive_site (G:=G) (B:=R) (by omega)
      obtain ⟨W,w,_,_⟩ := take_pile G (B:=R) (x:=z) (a:=1) hz
      refine ⟨x,z,y,W,E,?_,e,noDemand _ _ zero⟩
      rw [r,w]; funext i; simp [addBoard,Nat.add_assoc]
    obtain ⟨U,w,g,k⟩ := sel y hy A (by omega)
    have := minus_mass G w
    obtain ⟨x,z,t,W,L,a,d,j⟩ := ih (mass G E) (by omega) (A:=minus A U)
      (restricted sel s) (by omega) (by omega) rfl
    have l := coversDist_add G j (delivers_iff_coversDist_single.mp k)
    rw [←double_join] at l
    refine ⟨x,z,t,_,_,?_,?_,l⟩
    · have q := subtract w
      rw [a] at q; rw [←q]; funext i; simp only [addBoard]; omega
    rw [e,d]; funext i; simp only [addBoard]; omega

theorem step_then_route (edge : G.adj x y) (count : mass G E = f+1)
    (win : Valid G B (addBoard S (single y 1)) E (f+1)) :
    CoversDist G (addBoard (scale 2 (addBoard B (single x 1))) S) E := by
  have j := with_reserve (fun _ => 0) win (by intro A K _ r _; exact noDemand G _ (by omega))
  let R := addBoard (scale 2 B) S
  have l := reach_add_left G R (reach_edge_push G edge 1)
  rw [show addBoard R (single x (2*1)) = addBoard (scale 2 (addBoard B (single x 1))) S by
    funext i; by_cases q:i=x <;> simp [R,addBoard,single,scale,q] <;> omega,
    show addBoard R (single y 1) = pile B (addBoard S (single y 1)) (fun _=>0) by
      funext i; simp only [R,scale,pile,addBoard]; omega] at l
  obtain ⟨J,w,s⟩ := j
  exact ⟨_,reach_trans l w,s⟩

end Prepub.Payment
