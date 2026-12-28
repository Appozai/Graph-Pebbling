import WeightStrategy
open GraphPebbling.Core
namespace Prepub.Weight
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {w C : Board V} {r : V}

def Below (w C : Board V) (u : V) :=
  ∀ x, 0 < w x → w x < w u → C x ≤ 1

def Stable (w C : Board V) := ∀ x, 0 < w x → C x ≤ 1

/-- Any upward sweep preserves parity at sites below which all positive levels are stable. -/
theorem normalize (s : Strategy G r w) (h : ¬ Solves G C r) :
    ∃ B, Reach G C B ∧ wt G w B = wt G w C ∧ Stable w B ∧
      ∀ u, Below w C u → B u % 2 = C u % 2 := by
  induction hn : mass G C using Nat.strongRecOn generalizing C with
  | ind n ih =>
    by_cases m : ∃ x, 0 < w x ∧ 2 ≤ C x
    · obtain ⟨x,p,b⟩ := m
      obtain ⟨y,e,a⟩ := s.parent x p
      let B := fun z => if z=x then C x-2 else if z=y then C y+1 else C z
      have ne : x ≠ y := fun t => G.irrefl x (t ▸ e)
      have c : B x+2=C x := by simp [B]; omega
      have d : B y=C y+1 := by simp [B,Ne.symm ne]
      have f : ∀ v, v ≠ x → v ≠ y → B v=C v := by intro v i j; simp [B,i,j]
      have l : Step G C B := ⟨x,y,e,b,c,d,f⟩
      have mm := step_mass G l
      have fail : ¬ Solves G B r := by
        rintro ⟨F,k,q⟩; exact h ⟨F,reach_head l k,q⟩
      have eq : w y=2*w x := a.resolve_left (fun t =>
        fail ⟨_,.refl _,by rw [← t,d]; omega⟩)
      obtain ⟨D,t,u,v,k⟩ := ih _ (show mass G B < n by omega) fail rfl
      refine ⟨D,reach_head l t,u.trans (weight_step c d f ne eq),v,?_⟩
      intro z low
      have g : w z ≤ w x := Nat.le_of_not_gt (fun i => by have := low x p i; omega)
      rw [k z (by
        intro j j0 j1
        rw [f j (by rintro rfl; omega) (by rintro rfl; omega)]
        exact low j j0 j1)]
      by_cases i : z=x
      · subst z; omega
      rw [f z i (by rintro rfl; omega)]
    exact ⟨C,.refl _,rfl,fun x p => Nat.le_of_not_gt (fun b => m ⟨x,p,b⟩),fun _ _ => rfl⟩

structure Fork (V : Type) where
  left : V
  right : V
  reserve : Board V

def Usable (G : Graph V) (w : Board V) (f : Fork V) : Prop :=
  f.left ≠ f.right ∧ 1 < w f.left ∧ w f.right = w f.left ∧
  wt G w f.reserve = w f.left ∧
  (∀ x, w x = 1 → f.reserve x % 2 = 0) ∧
  Reach G f.reserve (single f.left 1) ∧ Reach G f.reserve (single f.right 1)

def Before (w : Board V) (x : V) (f : Fork V) :=
  w x ≤ w f.left ∧ x ≠ f.left ∧ x ≠ f.right

/-- Leaf elimination within a level, in increasing order of the levels. -/
def Ordered (G : Graph V) (w : Board V) : List (Fork V) → Prop
  | [] => True
  | f::fs => Usable G w f ∧ (∀ g ∈ fs, Before w f.left g) ∧ Ordered G w fs

def funds (fs : List (Fork V)) : Board V := fun z => total fs (fun f => f.reserve z)

omit [DecidableEq V] in
theorem wt_add (G : Graph V) (w B D : Board V) :
    wt G w (addBoard B D) = wt G w B + wt G w D := by
  unfold wt mass addBoard; simp only [Nat.mul_add,total_add]

theorem wt_one (G : Graph V) (w : Board V) (x : V) :
    wt G w (single x 1) = w x := by
  have a : (fun z => w z * single x 1 z) = single x (w x) := by
    funext z; by_cases e : z=x <;> simp [single,e]
  unfold wt; rw [a,mass_single]

/-- Every ordered family of fully funded switches has a common legal sweep.
The choices made at one level do not constrain the parities forced higher up. -/
theorem realize (s : Strategy G r w) {fs : List (Fork V)} (order : Ordered G w fs)
    (h : ¬ Solves G (addBoard C (funds fs)) r) :
    ∃ B, Reach G (addBoard C (funds fs)) B ∧
      wt G w B = wt G w (addBoard C (funds fs)) ∧ Stable w B ∧
      (∀ f ∈ fs, B f.left = 0) ∧
      ∀ u, Below w C u → (∀ f ∈ fs, Before w u f) → B u % 2 = C u % 2 := by
  induction fs generalizing C with
  | nil =>
    have z : addBoard C (funds []) = C := by funext x; simp [funds,addBoard]
    rw [z] at h ⊢
    obtain ⟨B,t,e,b,j⟩ := normalize s h
    exact ⟨B,t,e,b,by simp,fun u low _ => j u low⟩
  | cons f fs ih =>
    obtain ⟨⟨ne,pos,eq,cost,_,left,right⟩,prior,tail⟩ := order
    have free : ¬ Solves G C r := fun k => h (solves_mono G (fun x => Nat.le_add_right _ _) k)
    obtain ⟨A,go,pay,st,par⟩ := normalize s free
    let x := if A f.left = 0 then f.right else f.left
    have pick : x=f.left ∨ x=f.right := by unfold x; split <;> simp
    have wx : w x=w f.left := by rcases pick with e|e <;> rw [e] <;> first | rfl | exact eq
    have send : Reach G f.reserve (single x 1) := by
      rcases pick with e|e
      · rw [e]; exact left
      rw [e]; exact right
    let D := addBoard A (single x 1)
    have recast : addBoard C (funds (f::fs)) = addBoard (addBoard C f.reserve) (funds fs) := by
      funext v; simp [addBoard,funds,Nat.add_assoc]
    have first : Reach G (addBoard C (funds (f::fs))) (addBoard D (funds fs)) := by
      rw [recast]; exact reach_add_right G _ (reach_add G go send)
    have same : wt G w (addBoard D (funds fs)) = wt G w (addBoard C (funds (f::fs))) := by
      rw [recast]; simp only [D,wt_add,wt_one,pay,cost,wx]
    have low (u : V) (l : w u ≤ w f.left) : Below w D u := by
      intro v vp lt
      have j : v ≠ x := by rintro rfl; omega
      simpa [D,addBoard,single,j] using st v vp
    have even : D f.left % 2 = 0 := by
      have := st f.left (by omega)
      by_cases z : A f.left = 0
      · simp [D,addBoard,single,x,z,ne]
      simp [D,addBoard,single,x,z]; omega
    obtain ⟨B,t,k,b,holes,keep⟩ := ih tail (C:=D) (by
      rintro ⟨E,j,q⟩; exact h ⟨_,reach_trans first j,q⟩)
    refine ⟨B,reach_trans first t,k.trans same,b,?_,?_⟩
    · intro g j
      rcases List.mem_cons.mp j with rfl|j
      · have := keep g.left (low _ (Nat.le_refl _)) prior
        have := b g.left (by omega)
        omega
      exact holes g j
    intro u earlier e
    obtain ⟨a,p,q⟩ := e f (by simp)
    have notx : u ≠ x := by rcases pick with i|i <;> simp [i,p,q]
    rw [keep u (low _ a) (fun g j => e g (.tail _ j))]
    simpa [D,addBoard,single,notx] using par u earlier

end Prepub.Weight
