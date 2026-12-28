import ZLBoundary
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Prism Prepub.Far
open Prepub.TwoFar (mark count positive count_sel mem_sel selected two_sel)
namespace Prepub.Zero
set_option maxHeartbeats 2000000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {L : Levels G r}
  {B : Board V} {x y z u v g : V} {Q : V → Board V} {T U : V → Prop}

def oddPart (B : Board V) : Board V := fun i => B i%2
def Trip (G : Graph V) (r : V) (D : Board V) (x : V) :=
  ∃ S, leBoard S D ∧ S x=0 ∧ Solves G (addBoard S (single x 2)) r

theorem Trip.more {D F : Board V} (h : Trip G r D x) (m : leBoard D F) : Trip G r F x := by
  obtain ⟨S,l,c,t⟩ := h; exact ⟨S,leBoard_trans l m,c,t⟩

theorem travel (s : Small L B u g) (hgate : ∀ v, G.adj v r → B v≤1) (w : WalkAvoid G [r,g] x v) (e : G.adj v r)
    (no : ∀ y, Boundary G r B y → ¬Trip G r (oddPart B) y) :
    ∃ D, leBoard D (oddPart B) ∧ Trip G r D x ∧ ∀ i, 0<D i → Trip G r D i := by
  induction w with
  | refl =>
    let D : Board V := fun _ => 0
    refine ⟨D,fun _ => Nat.zero_le _,⟨D,leBoard_refl _,rfl,?_⟩,fun _ j => (Nat.lt_irrefl _ j).elim⟩
    exact delivers_mono G (A:=single _ (2*1)) (fun i => by simp [addBoard,D]) (parcel e 1)
  | @step a b c _ edge w ih =>
    obtain ⟨D,l,t,f⟩ := ih e
    have bg : b∉[r,g] := by cases w with | refl i => exact i | step i _ _ => exact i
    simp at bg
    have bo : B b%2=1 := by
      by_cases k : B b%2=1
      · exact k
      by_cases j : G.adj b r
      · have q : B b=0 := by
          have m := hgate b j
          omega
        exact (bg.2 (s.uniq b ⟨j,q⟩)).elim
      exact (no b ⟨by omega,bg.1,j⟩ (t.more l)).elim
    let F : Board V := fun i => if i=b then 1 else D i
    have inc : leBoard D F := by
      intro i; by_cases j : i=b
      · subst i; have k := l b; simp [oddPart,bo] at k; simpa [F] using k
      simp [F,j]
    have sub : leBoard F (oddPart B) := by
      intro i; by_cases j : i=b
      · subst i; simp [F,oddPart,bo]
      simpa [F,j] using l i
    refine ⟨F,sub,?_,?_⟩
    · by_cases k : 0<D a
      · exact (f a k).more inc
      obtain ⟨S,h,zero,A,j,i⟩ := t
      have q : leBoard (addBoard S (single b 1)) F := by
        intro v; by_cases z : v=b
        · subst v; simp [addBoard,F,single,zero]
        simpa [F,addBoard,single,z] using h v
      have r0 : S a=0 := by have := h a; omega
      refine ⟨_,q,by simp [addBoard,single,r0,ne edge],?_⟩
      have p := reach_add_left G (addBoard S (single b 1)) (reach_edge_push G edge 1)
      have eq : addBoard (addBoard S (single b 1)) (single b 1) = addBoard S (single b 2) := by
        funext v; by_cases z : v=b <;> simp [addBoard,single,z,Nat.add_assoc]
      rw [eq] at p
      exact ⟨A,reach_trans p j,i⟩
    intro z m
    by_cases k : z=b
    · subst z; exact t.more inc
    exact (f z (by simpa [F,k] using m)).more inc

theorem Quiet.six (h : Quiet L B) (a : Assignment L B Q) : 7≤P G B := by
  classical
  apply Nat.le_of_not_gt; intro low
  obtain ⟨u,k⟩ := h.hot a
  obtain ⟨g,s⟩ := h.small a k (by omega)
  have n := s.six
  have all (x) (b : 2≤B x) (y) (d : Boundary G r B y) : G.adj x y := by
    have t := h.neighbors (h.deep a k s b) b
    exact same_set G t.2 (by have := s.bd; have := t.1; omega) d
  have uin : Boundary G r B u := by
    obtain ⟨x,t⟩ := pos (G:=G) (A:=Q u) (show 0<load G Q u by omega)
    exact (h.neighbors (a.legal _ _ t).2.1 (by have := a.one u x; omega)).2 u (a.legal _ _ t).2.2
  have many : 3≤count G (G.adj r) := degree h.conn r u (Ne.symm uin.2.1) (fun e => uin.2.2 (G.symm e))
  obtain ⟨v,b,nevg⟩ : ∃ v, G.adj v r ∧ v≠g := by
    obtain ⟨i,j,ij,p,q⟩ := two_sel G (G.adj r) (by omega)
    by_cases e : i=g
    · subst i; exact ⟨j,G.symm q,Ne.symm ij⟩
    exact ⟨i,G.symm p,e⟩
  have ug : u≠g := ne s.e
  have w := h.conn.2 [r,g] (by simp) u v (by simp [uin.2.1,ug]) (by simp [ne b,nevg])
  suffices ∀ y, Boundary G r B y → ¬ Trip G r (oddPart B) y by
    obtain ⟨_,l,t,_⟩ := travel s (fun _ j => h.gate j) w b this
    exact this u uin (t.more l)
  rintro y d ⟨S,l,_,D,e,t⟩
  let P0 : Board V := fun v => B v/2
  change mass G P0=6 at n
  obtain ⟨A,m,p⟩ := trim_board G P0 2 (by omega)
  let Z := fun v => P0 v-A v
  have eq : addBoard A Z=P0 := by
    funext i; have := m i; simp [addBoard,Z]; omega
  have q : mass G Z=4 := by
    have := mass_add G A Z; rw [eq] at this; omega
  have first := collect (G:=G) (u:=y) A (fun i j => all i (by
    have := m i; unfold P0 at this; omega) y d)
  have second := collect (G:=G) (u:=u) Z (fun i j => all i (by
    unfold Z P0 at j; omega) u uin)
  rw [p] at first; rw [q] at second
  obtain ⟨R,o,i⟩ := delivers_iff_coversDist_single.mp first
  have win : Solves G (addBoard S (twice A)) r := by
    have w1 := reach_add_left G S o
    have le : leBoard (addBoard S (single y 2)) (addBoard S R) :=
      fun j => Nat.add_le_add_left (i j) _
    obtain ⟨T,w2,p⟩ := reach_mono G le e
    exact ⟨T,reach_trans w1 w2,Nat.le_trans t (p r)⟩
  apply h.fail.1
  apply delivers_mono G _ (meet win (four s.du second))
  intro i; have := l i; have := m i
  simp only [addBoard,twice,Z,P0,oddPart] at *; omega
end Prepub.Zero
