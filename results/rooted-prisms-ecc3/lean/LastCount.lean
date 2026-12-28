import LastGuard
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Far Prepub.Prism Prepub.Ten
open Prepub.TwoFar (mark count positive two_sel)
namespace Prepub.Last
set_option maxHeartbeats 1700000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {L : Levels G r}
  {B C : Board V} {x y z u v w g : V} {c : Connected G}

def near (L : Levels G r) (x : V) (k : Nat) (i : V) :=
  L.d x=3 ∧ G.adj x i ∧ L.d i=k
def fee (L : Levels G r) (x : V) := if L.d x=3 then 1 else 0

theorem depth (l : Lip L) (c : Connected G) (d : L.d x=3) :
    7+num L 3 ≤ piRooted G c r 1 := by
  have z := SmallPrice.deep_size c (far3 l d)
  have := SmallPrice.sub G (T:=fun i => L.d i=3) (U:=SmallPrice.distant G r) (fun _ t => far3 l t)
  unfold num; omega

theorem border (l : Lip L) (c : Connected G) (d : L.d x=3) :
    7+num L 2+num L 3 ≤ piRooted G c r 1+count G (near L x 2)+count G (near L x 3) := by
  classical
  let T i := (L.d i=2 ∨ L.d i=3) ∧ ¬G.adj x i
  have m := SmallPrice.barrier (T:=fun i => i=x) (U:=T) c x rfl
    (fun _ a => a ▸ far3 l d) (by
      intro i h
      have a := h.1; have := L.zero
      refine ⟨⟨fun b => by subst i; omega, fun e => by have := l i r e; omega⟩,Or.inr ?_⟩
      rintro ⟨_,rfl,k⟩; exact h.2 k)
  have j : num L 2+num L 3 ≤ count G T+count G (near L x 2)+count G (near L x 3) := by
    unfold num count mass; simp only [←total_add]
    apply total_le_total; intro i _
    by_cases e : G.adj x i <;> by_cases a : L.d i=2 <;> by_cases b : L.d i=3 <;>
      simp [T,near,mark,e,d,a,b] <;> omega
  omega

def tally (d n : Nat) := if d=3 then n/2+4 else n
def value (L : Levels G r) (B : Board V) := mass G (fun i => tally (L.d i) (B i))

theorem pass_value (dx : L.d x=3) (du : L.d u=2) (e : G.adj x u) :
    value L B = value L (sweep B x u) := by
  let A i := tally (L.d i) (B i)
  let D i := tally (L.d i) (sweep B x u i)
  have l : addBoard A (single u ((B x/2))) = addBoard D (single x ((B x/2))) := by
    funext i
    by_cases j : i=x
    · subst i; simp [A,D,addBoard,single,tally,dx,sweep,ne e] <;> omega
    by_cases b : i=u
    · subst i; simp [A,D,addBoard,single,tally,du,sweep,j]
    simp [A,D,addBoard,single,sweep,b,j]
  have m := congrArg (mass G) l; rw [mass_add,mass_add,mass_single,mass_single] at m
  exact Nat.add_right_cancel m

theorem give (h : Blocked L B) (x : V)
    (b : ∀ i, near L x 3 i → B i≤1) :
    mass G B+2*num L 3+count G (near L x 3) ≤
    value L B + count G (high L B) + count G (maxed L B) := by
  classical
  unfold num count value mass; rw [←total_scale_left]; simp only [←total_add]
  apply total_le_total; intro i _
  by_cases d : L.d i=3
  · have k := pilecap h i; rw [d] at k
    by_cases q : near L x 3 i
    · have := b _ q; simp [tally,mark,q,d]; omega
    simp [tally,d,mark,high,maxed,q]
    split <;> split <;> omega
  simp [mark,tally,high,maxed,near,d]

theorem sweep_other (h : Blocked L B) (x : V) (k : L.d x≠2) :
    ∃ C, Blocked L C ∧ C x=B x ∧ value L B=value L C ∧
      (∀ i, L.d i=3 → i≠x → C i≤1) := by
  induction j : mass G B using Nat.strongRecOn generalizing B with
  | ind n ih =>
    by_cases t : ∃ i, L.d i=3 ∧ i≠x ∧ 2≤B i
    · obtain ⟨i,d,m,a⟩ := t
      obtain ⟨u,e,r⟩ := L.down i (by omega)
      have v : L.d u=2 := by omega
      have s : x≠u := fun p => k (p ▸ v)
      obtain ⟨C,b,q,w,f⟩ := ih _ (by have := less e a; omega) (blocked_sweep h e r) rfl
      exact ⟨C,b,by simpa [sweep,s,Ne.symm m] using q,
        (pass_value d v e).trans w,f⟩
    exact ⟨B,h,rfl,rfl,fun i d m => Nat.le_of_not_gt (fun l => t ⟨_,d,m,l⟩)⟩

theorem clear_last (h : Blocked L B) (x : V)
    (d : L.d x=0 ∨ L.d x=3 ∧ B x=7) :
    ∃ C u, Blocked L C ∧ value L B=value L C ∧ (∀ i, L.d i=3 → C i≤1) ∧
      (∀ i, near L x 2 i → i≠u → C i=0) := by
  obtain ⟨C,a,m,q,w⟩ := sweep_other h x (by omega)
  rcases d with s|⟨dx,b⟩
  · exact ⟨C,r,a,q,fun i l => w i l (fun p => by subst i; omega),
      fun i t _ => by have := t.1; omega⟩
  obtain ⟨u,e,l⟩ := L.down x (by omega)
  have du : L.d u=2 := by omega
  refine ⟨_,u,blocked_sweep a e l,q.trans (pass_value dx du e),?_,?_⟩
  · intro i p
    by_cases v : i=x
    · subst i; simp [sweep,b,m]
    simpa [sweep,v,show i≠u from fun e => by subst i; omega] using w i p v
  intro i p v
  have k := p.2.2; have n := Ne.symm (ne p.2.1)
  have s := pilecap (blocked_sweep a p.2.1 (by omega)) i
  simp [sweep,n,k,m,b] at s
  simp [sweep,v,n]; omega
end Prepub.Last
