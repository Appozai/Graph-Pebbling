import MoveTable
open GraphPebbling.Core
namespace Prepub.Table
variable {V : Type} {G : Graph V} {B D C : Board V} {F R P : Moves V} {u v x : V} {q k : Nat}

def Light (G : Graph V) (F : Moves V) :=
  ∀ R, Sub R F → (∀ i, out G R i = inp G R i) → ∀ u v, R u v = 0

theorem light_of_min (p : Pays G F B D) (l : Legal G F)
    (least : ∀ H, Legal G H → Pays G H B D → size G F ≤ size G H) :
    Light G F := by
  intro R s eq u v
  apply Nat.eq_zero_of_not_pos
  intro pos
  have less := smaller G s pos
  apply Nat.not_le_of_gt less
  apply least _ (legal_cut l _)
  intro i
  have := out_cut G s i
  have := inp_cut G s i
  have := eq i
  have := p i
  omega

theorem light_table (w : CoversDist G B D) :
    ∃ F, Legal G F ∧ Pays G F B D ∧ Light G F := by
  classical
  obtain ⟨E,r,e⟩ := w
  obtain ⟨F,l,p⟩ := record r
  have h : Pays G F B D := fun i => Nat.le_trans (Nat.add_le_add_left (e i) _) (p i)
  obtain ⟨n,⟨H,g,b,m⟩,least⟩ := nat_least
    (fun t => ∃ H, Legal G H ∧ Pays G H B D ∧ size G H = t) ⟨_,F,l,h,rfl⟩
  refine ⟨H,g,b,light_of_min b g ?_⟩
  intro J a c
  rw [m]
  exact Nat.le_of_not_gt fun gt => least _ gt ⟨J,a,c,rfl⟩

variable [DecidableEq V]

/-- Witness the suffix from each used departure to the current endpoint.
    It carries unit flow, ignoring the pebbling loss. -/
def Tail (G : Graph V) (P : Moves V) (v : V) :=
  ∀ u j, 0 < P u j → ∃ R, Sub R P ∧ 0 < R u j ∧
    ∀ i, out G R i + single v 1 i = inp G R i + single u 1 i

theorem clean_end (l : Light G F) (s : Sub P F) (a : Tail G P v) (w : V) :
    P v w = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro g
  obtain ⟨R,r,p,b⟩ := a v w g
  have z := l R (fun i j => Nat.le_trans (r i j) (s i j))
    (fun i => Nat.add_right_cancel (b i)) v w
  omega

theorem tail_more (a : Tail G P u) (h : 0 < k) (v : V) :
    Tail G (plus P (arc u v k)) v := by
  intro x y p
  by_cases b : x = u ∧ y = v
  · rcases b with ⟨rfl,rfl⟩
    refine ⟨arc x y 1,arc_sub p,by simp [arc],?_⟩
    intro i
    rw [out_arc,inp_arc,Nat.add_comm]
  have d : 0 < P x y := by simpa [plus,arc,b] using p
  obtain ⟨R,r,q,e⟩ := a x y d
  refine ⟨plus R (arc u v 1),?_,Nat.lt_of_lt_of_le q (Nat.le_add_right _ _),?_⟩
  · intro i j; apply Nat.add_le_add (r i j)
    unfold arc; split <;> omega
  intro i; rw [out_plus,inp_plus,out_arc,inp_arc]
  have := e i; omega

/-- A pure q-source contributes k tokens at v through a subtable. -/
def Trail (G : Graph V) (F : Moves V) (C : Board V) (q : Nat) (v : V) (k : Nat) :=
  ∃ x P, q ≤ C x ∧ Sub P F ∧ Tail G P v ∧
    ∀ i, 2*out G P i + single v k i = single x q i + inp G P i

theorem start (G : Graph V) (F : Moves V) (p : q ≤ C x) : Trail G F C q x q := by
  refine ⟨x,fun _ _ => 0,p,fun _ _ => Nat.zero_le _,?_,?_⟩
  · intro i j e; exact (Nat.lt_irrefl 0 e).elim
  intro i; simp [inp,out,total_const]

theorem extend (l : Light G F) (a : Trail G F C q u (2*k)) (h : 0 < k) (f : k ≤ F u v) :
    Trail G F C q v k := by
  obtain ⟨x,P,r,s,b,e⟩ := a
  refine ⟨x,plus P (arc u v k),r,?_,tail_more b h v,?_⟩
  · intro i j
    by_cases c : i = u ∧ j = v
    · rcases c with ⟨rfl,rfl⟩
      simpa [plus,arc,clean_end l s b j] using f
    simpa [plus,arc,c] using s i j
  intro i; rw [out_plus,inp_plus,out_arc,inp_arc]
  have w := e i
  have t : single u (2*k) i = 2*single u k i := by unfold single; split <;> simp
  omega

end Prepub.Table
