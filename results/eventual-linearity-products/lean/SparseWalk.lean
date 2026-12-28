import SparseCore
open GraphPebbling.Core
namespace Prepub.Table
variable {V : Type} {G : Graph V} {F L P N : Moves V} {A : Board V}
    {x j r z c : V} [DecidableEq V]

/-- A suffix of an alternating walk transfers one unit of row sum from
    the endpoint x to its starting row r while preserving column sums. -/
structure Shift (G : Graph V) (F : Moves V) (A : Board V)
    (x j r : V) (P N : Moves V) : Prop where
  pos : Sub P (flag F)
  neg : Sub N (flag F)
  cap : leBoard (out G P) A
  col : inp G P = inp G N
  row : ∀ i, out G P i + single x 1 i = out G N i + single r 1 i
  last : 0 < N x j

structure Track (G : Graph V) (F : Moves V) (A : Board V) (x j : V) : Prop where
  empty : A x = 0
  small : ∀ i, A i ≤ 1
  path : ∀ r, 0 < A r → ∃ P N, Shift G F A x j r P N

omit [DecidableEq V] in
theorem no_depart (e : out G P x = 0) (j : V) : P x j = 0 :=
  total_eq_zero_iff.mp e j (G.complete j)

theorem add_unused (s : Sub P (flag F)) (e : out G P x = 0) (f : 0 < flag F x c) :
    Sub (plus P (arc x c 1)) (flag F) := by
  intro a b
  by_cases h : a = x ∧ b = c
  · rcases h with ⟨rfl,rfl⟩
    simpa [plus,arc,no_depart e b] using (show 1 ≤ flag F a b from f)
  simpa [plus,arc,h] using s a b

theorem Track.new_row (t : Track G F A x j) (rigid : Rigid G F)
    (a : 0 < flag F x c) (b : 0 < flag F z c) (diff : c ≠ j) (ne : z ≠ x) :
    A z = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro old
  obtain ⟨P,N,p⟩ := t.path z old
  have px : out G P x = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (p.cap x) (Nat.le_of_eq t.empty))
  have nz : out G N z = 0 := by
    have h := p.row z
    have := Nat.le_trans (p.cap z) (t.small z)
    simp only [single,ne,↓reduceIte] at h; omega
  have sp := add_unused p.pos px a
  have sn := add_unused p.neg nz b
  have q := rigid _ _ sn sp (by
    funext i; rw [out_plus,out_plus,out_arc,out_arc]; exact (p.row i).symm)
    (by funext i; rw [inp_plus,inp_plus,inp_arc,inp_arc,p.col]) x j
  have := p.last
  simp [plus,arc,Ne.symm diff,Ne.symm ne,no_depart px] at q
  omega

theorem Track.advance (t : Track G F A x j) (rigid : Rigid G F)
    (a : 0 < flag F x c) (b : 0 < flag F z c) (diff : c ≠ j) (ne : z ≠ x) :
    Track G F (addBoard A (single x 1)) z c := by
  have fresh := t.new_row rigid a b diff ne
  refine ⟨by simp [addBoard,single,fresh,ne],?_,?_⟩
  · intro i
    by_cases h : i=x
    · simp [addBoard,single,h,t.empty]
    simpa [addBoard,single,h] using t.small i
  intro r active
  by_cases h : r=x
  · subst r
    refine ⟨arc x c 1,arc z c 1,arc_sub a,arc_sub b,?_,?_,?_,by simp [arc]⟩
    · intro i; rw [out_arc]; exact Nat.le_add_left ..
    · funext i; rw [inp_arc,inp_arc]
    intro i; rw [out_arc,out_arc,Nat.add_comm]
  obtain ⟨P,N,p⟩ := t.path r (by simpa [addBoard,single,h] using active)
  have px : out G P x = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (p.cap x) (Nat.le_of_eq t.empty))
  have nz : out G N z = 0 := by
    have row := p.row z
    have := p.cap z
    simp only [single,ne,↓reduceIte] at row; omega
  refine ⟨plus P (arc x c 1),plus N (arc z c 1),add_unused p.pos px a,
    add_unused p.neg nz b,?_,?_,?_,by simp [plus,arc]⟩
  · intro i; rw [out_plus,out_arc]; exact Nat.add_le_add_right (p.cap i) _
  · funext i; rw [inp_plus,inp_plus,inp_arc,inp_arc,p.col]
  intro i; rw [out_plus,out_plus,out_arc,out_arc]
  have := p.row i; omega

theorem sparse (r : Rigid G F) : width G F ≤ 2*G.order := by
  apply Nat.le_of_not_gt
  intro large
  obtain ⟨L,h⟩ := branch large
  have walk (n : Nat) : ∃ A x j, Track G F A x j ∧ 0 < L x j ∧ mass G A = n := by
    induction n with
    | zero =>
      obtain ⟨x,j,p⟩ := h.first
      exact ⟨fun _ => 0,x,j,⟨rfl,fun _ => by decide,fun _ z => (Nat.lt_irrefl 0 z).elim⟩,
        p,total_zero_of_all_zero fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨A,x,j,t,b,m⟩ := ih
      obtain ⟨c,e,u⟩ := h.across x j b
      obtain ⟨z,f,v⟩ := h.down x c u
      have step := t.advance r (Nat.lt_of_lt_of_le u (h.sub x c))
        (Nat.lt_of_lt_of_le v (h.sub z c)) e f
      exact ⟨_,z,c,step,v,by rw [mass_add,mass_single,m]⟩
  obtain ⟨A,x,j,t,_,m⟩ := walk (G.order+1)
  have b : mass G A ≤ G.order := by
    unfold mass Graph.order
    rw [←Nat.mul_one G.verts.length,←total_const]
    exact total_le_total fun i _ => t.small i
  omega

end Prepub.Table
