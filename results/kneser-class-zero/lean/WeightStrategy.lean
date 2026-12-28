import PebblingCore
open GraphPebbling.Core
namespace Prepub.Weight
set_option maxHeartbeats 1600000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {w : Board V}

structure Strategy (G : Graph V) (r : V) (w : Board V) : Prop where
  parent : ∀ x, 1 ≤ w x → ∃ y, G.adj x y ∧ (y=r ∨ w y=2*w x)
  choice : ∀ x, w x=1 → ∃ y z, y ≠ z ∧ G.adj x y ∧ G.adj x z ∧ w y=2 ∧ w z=2

def wt (G : Graph V) (w B : Board V) := mass G (fun x => w x * B x)

omit [DecidableEq V] in
theorem weight_step {C B : Board V} {x y : V}
    (a : B x + 2 = C x) (b : B y = C y + 1) (o : ∀ v, v ≠ x → v ≠ y → B v = C v)
    (ne : x ≠ y) (eq : w y=2*w x) : wt G w B = wt G w C := by
  classical
  have e : addBoard (fun v => w v * B v) (single x (w y)) =
      addBoard (fun v => w v * C v) (single y (w y)) := by
    funext z
    by_cases h : z=x
    · subst z; simp [addBoard,single,ne,← a,Nat.mul_add,eq,Nat.mul_comm]
    by_cases j : z=y
    · subst z; simp [addBoard,single,h,b,Nat.mul_add]
    simp [addBoard,single,h,j,o _ h j]
  have l := congrArg (mass G) e
  rw [mass_add,mass_add,mass_single,mass_single] at l
  exact Nat.add_right_cancel l

def Tight (G : Graph V) (w C : Board V) : Prop :=
  wt G w C ≤ mass G w ∧ (wt G w C = mass G w →
    ∀ v, (w v=1 → C v=1) ∧ (w v=2 → C v % 2=1))

theorem cap (s : Strategy G r w) (C : Board V) (h : ¬ Solves G C r) : Tight G w C := by
  induction hn : mass G C using Nat.strongRecOn generalizing C with
  | ind n ih =>
    by_cases u : ∃ x, 1 ≤ w x ∧ 2 ≤ C x
    · obtain ⟨x,p,b⟩ := u
      have move (y : V) (e : G.adj x y) (a : y=r ∨ w y = 2*w x) :
          ∃ B, B x+2=C x ∧ B y=C y+1 ∧ (∀ v, v ≠ x → v ≠ y → B v=C v) ∧
            w y=2*w x ∧ wt G w B=wt G w C ∧ Tight G w B := by
        let B := fun v => if v=x then C x-2 else if v=y then C y+1 else C v
        have ne : x ≠ y := fun t => G.irrefl x (t ▸ e)
        have c : B x+2=C x := by simp [B]; omega
        have d : B y=C y+1 := by simp [B,Ne.symm ne]
        have f : ∀ v, v ≠ x → v ≠ y → B v=C v := by intro v i j; simp [B,i,j]
        have l : Step G C B := ⟨x,y,e,b,c,d,f⟩
        have m := step_mass G l
        have fail : ¬ Solves G B r := by
          rintro ⟨F,k,q⟩; exact h ⟨F,reach_head l k,q⟩
        have eq : w y=2*w x := a.resolve_left (fun t =>
          fail ⟨_,.refl _,by rw [← t,d]; omega⟩)
        exact ⟨_,c,d,f,eq,weight_step c d f ne eq,ih _ (by omega) _ fail rfl⟩
      obtain ⟨y,e,a⟩ := s.parent x p
      obtain ⟨B,c,d,f,q,t,i⟩ := move y e a
      refine ⟨by have := i.1; omega,?_⟩
      intro m
      by_cases one : w x=1
      · obtain ⟨j,k,ne,rj,rk,wj,wk⟩ := s.choice x one
        obtain ⟨D,_,dj,_,_,td,hd⟩ := move j rj (.inr (by omega))
        obtain ⟨E,_,_,ek,_,te,he⟩ := move k rk (.inr (by omega))
        have := (hd.2 (td.trans m) j).2 wj
        have := (he.2 (te.trans m) j).2 wj
        have := ek j (fun h => by subst j; omega) ne
        omega
      intro v
      have := i.2 (t.trans m) v
      by_cases z : v=x
      · subst v; omega
      by_cases j : v=y
      · subst v; omega
      have := f v z j
      omega
    have sub : leBoard (fun v => w v*C v) w := by
      intro v; by_cases z : w v=0
      · simp [z]
      have k : C v ≤ 1 := Nat.le_of_not_gt (fun p => u ⟨v,by omega,p⟩)
      simpa using Nat.mul_le_mul_left (w v) k
    refine ⟨mass_mono G sub,?_⟩
    intro a v
    have k (p : 1 ≤ w v) : C v=1 := by
      have q : C v ≤ 1 := Nat.le_of_not_gt (fun j => u ⟨v,p,j⟩)
      by_cases z : C v=0
      · have l : leBoard (addBoard (fun i => w i*C i) (single v 1)) w := by
          intro i; by_cases eq : i=v
          · subst i; simp [addBoard,single,z,p]
          simpa [addBoard,single,eq] using sub i
        have t := mass_mono G l
        rw [mass_add,mass_single] at t
        unfold wt at a; omega
      omega
    exact ⟨fun i => k (by omega),fun i => by rw [k (by omega)]⟩

#print axioms cap
end Prepub.Weight
