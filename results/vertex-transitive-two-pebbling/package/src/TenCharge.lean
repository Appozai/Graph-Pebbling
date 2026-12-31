import TenBoost
import ZeroLoss
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Far Prepub.Prism
open Prepub.TwoFar (mark count positive)
namespace Prepub.Ten
set_option maxHeartbeats 1700000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {L : Levels G r}
  {B C : Board V} {x y z u v w g : V}

noncomputable def num (L : Levels G r) (k : Nat) := count G (fun i => L.d i=k)
def due (k d n : Nat) := if d=3 then (if k=1 then (n+1)/2+3 else n)
  else if d=2 then k*n else n
def charge (L : Levels G r) (k : Nat) (B : Board V) :=
  mass G (fun i => due k (L.d i) (B i))

theorem increase (k : Nat) (t : k=1 ∨ k=2) (dx : L.d x=3) (du : L.d u=2) (e : G.adj x u) :
    charge L k B = charge L k (sweep B x u) := by
  let A i := due k (L.d i) (B i)
  let D i := due k (L.d i) (sweep B x u i)
  have l : addBoard A (single u (k*(B x/2))) = addBoard D (single x (k*(B x/2))) := by
    funext i
    by_cases j : i=x
    · subst i; rcases t with rfl|rfl <;> simp [A,D,addBoard,single,due,dx,sweep,ne e] <;> omega
    by_cases b : i=u
    · subst i; simp [A,D,addBoard,single,due,du,sweep,j,Nat.mul_add]
    simp [A,D,addBoard,single,sweep,b,j]
  have m := congrArg (mass G) l; rw [mass_add,mass_add,mass_single,mass_single] at m
  exact Nat.add_right_cancel m

theorem start (h : NoTen L B) (dz : L.d z=3) (b : B z=0) (m : 2*G.order≤mass G B+2) :
    2*G.order+1≤charge L 1 B ∧ 2*G.order≤charge L 2 B+2 := by
  have j : mass G (addBoard B (single z 3)) ≤ charge L 1 B := by
    apply mass_mono; intro i
    by_cases a : i=z
    · subst i; simp [addBoard,single,due,dz,b]
    have := pilecap h.block i
    by_cases t : L.d i=3
    · rw [t] at this; simp [addBoard,single,a,due,t]; omega
    simp [addBoard,single,a,due,t]
  rw [mass_add,mass_single] at j
  refine ⟨by omega,Nat.le_trans m (Nat.add_le_add_right ?_ 2)⟩
  apply mass_mono; intro i; simp only [due,show (2:Nat)≠1 by decide,↓reduceIte]; split <;> (try split) <;> omega

omit [DecidableEq V] in
theorem Caps.room (a : Caps L B) :
    count G (site L B) ≤ num L 1 ∧ count G (site L B) ≤ num L 2 ∧
    1+num L 1+num L 2+num L 3 ≤ G.order := by
  classical
  have g : count G (site L B) ≤ num L 1 := by
    apply Zero.injection G _ _ G.adj
    · intro i t; obtain ⟨g,e,b⟩ := L.down i (by have := t.1; omega)
      exact ⟨g,by have := t.1; omega,e⟩
    exact fun _ e _ _ s t u v => a.split _ _ _ s t u v e
  have f : count G (site L B) ≤ num L 2 := by
    apply mass_mono; intro i; by_cases h : site L B i
    · simp [mark,h,h.1]
    simp [mark,h]
  refine ⟨g,f,?_⟩
  letI : DecidableEq V := Classical.typeDecidableEq _
  conv => lhs; lhs; lhs; lhs; rw [← mass_single G r 1]
  rw [
    show G.order=mass G (fun _ => 1) by simp [mass,Graph.order,total_const]]
  unfold num count mass; simp only [←total_add]
  apply total_le_total; intro i _
  by_cases b : i=r
  · subst i; simp [mark,single,L.zero]
  simp [mark,single,b]; split <;> split <;> split <;> omega

omit [DecidableEq V] in
theorem Caps.gate_sum (a : Caps L B) :
    mass G (fun i => if L.d i=1 then B i else 0)+count G (site L B) ≤ num L 1 := by
  classical
  let T i := L.d i=1 ∧ B i=0
  have g : count G (site L B) ≤ count G T := by
    apply Zero.injection G _ _ G.adj
    · intro i t; obtain ⟨g,e,b⟩ := L.down i (by have := t.1; omega)
      have d : L.d g=1 := by have := t.1; omega
      exact ⟨g,⟨d,a.free _ _ t e d⟩,e⟩
    exact fun _ p _ _ s t u v => a.split _ _ _ s t u v p.1
  apply Nat.le_trans (Nat.add_le_add_left g _)
  unfold num count mass; rw [←total_add]
  apply total_le_total; intro i _
  by_cases d : L.d i=1
  · have := a.gate _ d; simp [T,mark,d]; split <;> omega
  simp [T,mark,d]

omit [DecidableEq V] in
theorem Caps.mid_sum (a : Caps L B) :
    mass G (fun i => if L.d i=2 then B i else 0) ≤ num L 2+2*count G (site L B) := by
  classical
  unfold num count mass; rw [←total_scale_left,←total_add]
  apply total_le_total; intro i _
  by_cases d : L.d i=2
  · have := a.mid _ d; simp [site,mark,d]; split <;> omega
  simp [site,mark,d]
end Prepub.Ten
