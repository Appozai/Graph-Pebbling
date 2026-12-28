import ZLBase
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Prism Prepub.Far
namespace Prepub.Zero
set_option maxHeartbeats 1600000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {L : Levels G r}
  {B : Board V} {x y z u v : V} {Q : V → Board V}

def load (G : Graph V) (Q : V → Board V) (u : V) := mass G (Q u)
def pay (L : Levels G r) (B : Board V) (x : V) := if L.d x=3 then B x/2 else 0
def active (L : Levels G r) (B : Board V) (Q : V → Board V) (u : V) :=
  L.d u=2 ∧ 2≤B u+load G Q u
def lost (_L : Levels G r) (B : Board V) (Q : V → Board V) (u : V) :=
  if B u+load G Q u < 2 then 1 else 0

structure Assignment (L : Levels G r) (B : Board V) (Q : V → Board V) : Prop where
  legal : ∀ u x, 0<Q u x → L.d u=2 ∧ L.d x=3 ∧ G.adj x u
  all : ∀ x, mass G (fun u => Q u x) = pay L B x

structure Best (L : Levels G r) (B : Board V) (Q : V → Board V) : Prop extends Assignment L B Q where
  low : ∀ T, Assignment L B T → mass G (lost L B Q) ≤ mass G (lost L B T)

theorem choose (L : Levels G r) (B : Board V) : ∃ Q, Best L B Q := by
  classical
  have e (x) : ∃ u, L.d x=3 → L.d u=2 ∧ G.adj x u := by
    by_cases i : L.d x=3
    · obtain ⟨u,j,p⟩ := L.down x (by omega)
      exact ⟨u,fun _ => ⟨by omega,j⟩⟩
    exact ⟨r,fun t => (i t).elim⟩
  let f x := Classical.choose (e x)
  let T u x := single (f x) (pay L B x) u
  have g : Assignment L B T := by
    constructor
    · intro u x h
      by_cases i : u=f x
      · subst u
        have k : L.d x=3 := by
          apply Classical.byContradiction; intro z
          simp [T,single,pay,z] at h
        obtain ⟨l,a⟩ := Classical.choose_spec (e x) k
        exact ⟨l,k,a⟩
      simp [T,single,i] at h
    exact fun _ => mass_single _ _ _
  obtain ⟨_,⟨Q,t,rfl⟩,j⟩ := nat_least
    (fun m => ∃ Q, Assignment L B Q ∧ mass G (lost L B Q)=m) ⟨_,T,g,rfl⟩
  exact ⟨Q,t,fun R h => Nat.le_of_not_gt (fun p => j _ p ⟨R,h,rfl⟩)⟩

omit [DecidableEq V] in
theorem Assignment.one (a : Assignment L B Q) (u x) : 2*Q u x≤B x := by
  have h := at_site G (fun j => Q j x) u; rw [a.all] at h
  unfold pay at h; split at h <;> omega

theorem Assignment.two (a : Assignment L B Q) (n : u≠v) (x) :
    2*(Q u x+Q v x)≤B x := by
  have h := at_two G (fun j => Q j x) n; rw [a.all] at h
  unfold pay at h; split at h <;> omega

omit [DecidableEq V] in
theorem Assignment.site (a : Assignment L B Q) (p : 0<load G Q u) : L.d u=2 := by
  obtain ⟨x,t⟩ := pos (G:=G) (A:=Q u) p; exact (a.legal u x t).1

omit [DecidableEq V] in
theorem Assignment.total (a : Assignment L B Q) : mass G (load G Q) = mass G (pay L B) := by
  unfold load; rw [swap_sum]; exact congrArg (mass G) (funext a.all)

theorem Best.shift (a : Best L B Q) (p : load G Q u=3) (i : 0<Q u x)
    (e : G.adj x v) (d : L.d v=2) (b : B v=0) : load G Q v≠1 := by
  intro g
  have n : u≠v := fun t => by subst v; omega
  let T j := if j=u then decAt (Q u) x else if j=v then addBoard (Q v) (single x 1) else Q j
  have ok : Assignment L B T := by
    constructor
    · intro j y k
      by_cases z : j=u
      · subst j; apply a.legal
        simp only [T,↓reduceIte,decAt] at k; split at k <;> subst_vars <;> omega
      by_cases t : j=v
      · subst j
        by_cases w : y=x
        · subst y; exact ⟨d,(a.legal _ _ i).2.1,e⟩
        exact a.legal v y (by simpa [T,z,addBoard,single,w] using k)
      exact a.legal j y (by simpa [T,z,t] using k)
    intro y
    let k := if y=x then 1 else 0
    have eq : addBoard (fun j => T j y) (single u k) =
        addBoard (fun j => Q j y) (single v k) := by
      funext j
      by_cases z : j=u
      · subst j; by_cases w : y=x <;> simp [T,n,k,addBoard,decAt,single,w] <;> omega
      by_cases t : j=v
      · subst j; simp [T,z,k,addBoard,single]
      simp [T,z,t,k,addBoard,single]
    have h := congrArg (mass G) eq
    rw [mass_add,mass_add,mass_single,mass_single,a.all] at h; omega
  have l : load G T u=2 := by
    have h := mass_decAt G i; unfold load at p ⊢; simp [T]; omega
  have t : load G T v=2 := by
    unfold load at g ⊢; simp [T,Ne.symm n,mass_add,mass_single,g]
  have eq : addBoard (lost L B T) (single v 1)=lost L B Q := by
    funext j
    by_cases z : j=u
    · subst j; simp [lost,addBoard,single,l,p,n]; split <;> split <;> omega
    by_cases w : j=v
    · subst j; simp [lost,addBoard,single,t,g,b]
    have eq : load G T j=load G Q j := by simp [T,z,w,load]
    simp [lost,addBoard,single,w,eq]
  have k := a.low T ok
  have := mass_add G (lost L B T) (single v 1)
  rw [eq,mass_single] at this; omega
end Prepub.Zero
