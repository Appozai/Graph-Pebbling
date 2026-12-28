import ZeroLoss
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Far
open Prepub.TwoFar (mark count positive two_sel)
namespace Prepub.SmallPrice
set_option maxHeartbeats 1700000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v g : V}
  {B : Board V} {c : Connected G} {T U : V → Prop}

def distant (G : Graph V) (r x : V) := Away G r x ∧ ¬Exit G r x
def middle (G : Graph V) (r x : V) := Away G r x ∧ Exit G r x
def hits (G : Graph V) (T : V → Prop) (u : V) := ∃ x, T x ∧ G.adj x u

omit [DecidableEq V] in
theorem sub (G : Graph V) (l : ∀ i, T i → U i) : count G T ≤ count G U := by
  classical
  apply mass_mono; intro i; by_cases j : T i <;> simp [mark,j,show T i → U i from l i] <;>
    first | simp [l i j] | omega

theorem barrier (c : Connected G) (x : V) (s : T x)
    (deep : ∀ i, T i → distant G r i) (supply : ∀ i, U i → Away G r i ∧ (T i ∨ ¬hits G T i)) :
    7+count G U ≤ piRooted G c r 1 := by
  classical
  have d := deep _ s
  let A := addBoard (single x 6) (mark U)
  have z : A r=0 := by
    have j : ¬U r := fun h => (supply _ h).1.1 rfl
    simp [A,addBoard,single,mark,Ne.symm d.1.1,j]
  let f := fun i => if T i then round 1 else if hits G T i then lin 2 else round 2
  have loss : ¬ Solves G A r := by
    apply blocked z; intro g e
    apply guard_stack A d.1 e 4 f
    · intro u v _ _ a
      by_cases t : T u
      · have m : hits G T v := ⟨_,t,a⟩
        by_cases b : T v <;> simp [f,t,b,m,rate,lin,round]
      have j : (f u).w=2 := by unfold f; split <;> (try split) <;> simp_all [round,lin]
      rw [j]; unfold f; split <;> (try split) <;> decide
    · intro u _ a
      have j : ¬T u := fun h => (deep u h).2 ⟨_,a,e⟩
      simp [f,j]; split <;> decide
    · intro i _ n
      by_cases b : U i
      · rcases (supply _ b).2 with t|t
        · simp [f,t,A,addBoard,single,n,mark,b,energy,round]
        by_cases p : T i <;> simp [f,t,p,A,addBoard,single,n,mark,b,energy,round]
      simp [energy,A,addBoard,single,n,mark,b]
    have n : g≠x := fun t => d.1.2 (t ▸ e)
    have j : ¬U g := fun h => (supply _ h).1.2 e
    by_cases t : U x <;> simp [f,s,A,addBoard,single,n,mark,t,j,energy,round]
  have := piRooted_gt_of_fail G c r 1 loss
  unfold A at this; rw [mass_add,mass_single] at this; unfold count; omega

theorem deep_size (c : Connected G) (d : distant G r x) :
    7+count G (distant G r) ≤ piRooted G c r 1 :=
  barrier c x d (fun _ t => t) (fun _ t => ⟨t.1,Or.inl t⟩)

theorem high_price (c : Connected G) (d : distant G r x) :
    8 ≤ piRooted G c r 1 := by
  have := deep_size c d
  have := (positive G (distant G r)).mpr ⟨x,d⟩; omega

theorem hit_all (c : Connected G) (d : distant G r x)
    (tight : piRooted G c r 1 ≤ 7+count G (distant G r)) (m : middle G r u) :
    hits G (distant G r) u := by
  classical
  apply Classical.byContradiction; intro no
  let U i := distant G r i ∨ i=u
  have l := barrier (U:=U) c x d (fun _ t => t) (by
    intro i j; rcases j with t|rfl
    · exact ⟨t.1,Or.inl t⟩
    exact ⟨m.1,Or.inr no⟩)
  have h : mark U = addBoard (mark (distant G r)) (single u 1) := by
    funext i; by_cases t : i=u
    · subst i; have n : ¬distant G r u := fun a => a.2 m.2
      simp [U,mark,n,addBoard,single]
    simp [U,mark,t,addBoard,single]
  unfold count at l tight; rw [h,mass_add,mass_single] at l; omega

theorem miss (c : Connected G) (d : distant G r x)
    (a : ∀ i, T i → middle G r i ∧ ¬G.adj x i) :
    8+count G T ≤ piRooted G c r 1 := by
  classical
  let U i := i=x ∨ T i
  have l := barrier (T:=fun j => j=x) (U:=U) c x rfl (fun _ e => e ▸ d) (by
    intro i j; rcases j with rfl|t
    · exact ⟨d.1,Or.inl rfl⟩
    refine ⟨(a i t).1.1,Or.inr ?_⟩
    rintro ⟨_,rfl,k⟩; exact (a i t).2 k)
  have h : mark U = addBoard (mark T) (single x 1) := by
    funext i; by_cases t : i=x
    · subst i; have n : ¬T x := fun u => d.2 (a x u).1.2
      simp [U,mark,n,addBoard,single]
    simp [U,mark,t,addBoard,single]
  unfold count at l ⊢; rw [h,mass_add,mass_single] at l; omega
end Prepub.SmallPrice
