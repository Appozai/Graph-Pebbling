import TreePlain
open GraphPebbling.Core
namespace Prepub.Tree
set_option maxHeartbeats 1800000
open scoped Classical
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} (T : Rooting G r)
variable {t : Nat} {A f : Board V} {C : Board2 V} {i : Bool}

def Branch (x : V) := ∃ y, y ≠ r ∧ T.up y = x
noncomputable def tip : Board V := fun x => if Branch T x then 0 else 1
noncomputable def leaves := mass G (tip T)
noncomputable def bonus : Board V := addBoard (single r 1) (tip T)

omit [DecidableEq V] in
theorem root_branch (hc : Connected G) (n : 2 ≤ G.order) : Branch T r := by
  classical
  have u : ∃ y, y ≠ r := by
    apply Classical.byContradiction
    intro no
    have v : leBoard (fun _ => 1) (single r 1) := by
      intro x; have e : x=r := Classical.byContradiction (fun p => no ⟨x,p⟩)
      simp [single,e]
    have m := mass_mono G v
    rw [mass_single] at m
    unfold mass at m
    rw [total_const] at m
    unfold Graph.order at n
    omega
  obtain ⟨y,p⟩ := u
  obtain ⟨d,a⟩ := hc r y
  cases a with
  | refl => contradiction
  | @step _ x _ _ e _ =>
    rcases T.sides _ _ e with q|q
    · exact False.elim (q.1 rfl)
    exact ⟨x,q⟩

theorem leaf_zero {x : V} (p : ¬ Branch T x) (f : Board V) :
    incoming T f x = 0 := by
  apply total_zero_of_all_zero
  intro v _
  have no : ¬ (v ≠ r ∧ T.up v=x) := fun e => p ⟨v,e⟩
  simp [no]

theorem bonus_mass : mass G (bonus T) = 1 + leaves T := by
  unfold bonus leaves; rw [mass_add,mass_single]

/-- Each leaf twin and the root twin accept one free singleton. -/
theorem from_plain (br : Branch T r) (h : ¬ Delivers G A r t) (i : Bool) :
    ¬ Delivers (Strong G edge2) (pack A (bonus T) i) (r,i) t := by
  obtain ⟨f,p⟩ := plain_exists T h
  apply sealed_fails T
  refine ⟨f,p.1,fun x => ?_⟩
  have q := p.2 x
  by_cases e : x=r
  · subst x; simpa [Slot,bonus,addBoard,single,tip,br] using q
  simp only [Slot,pack_a,pack_b,e,↓reduceIte] at q ⊢
  by_cases b : Branch T x
  · simp [bonus,addBoard,single,e,tip,b]; omega
  rw [leaf_zero T b] at q
  simp [bonus,addBoard,single,e,tip,b,leaf_zero T b]; omega

/-- A simultaneous way to spend each internal vertex's spare allowance:
assign its required adjustment to one child. Every unit has one source. -/
theorem distribute (f d : Board V) (supported : ∀ x, 0 < d x → Branch T x) :
    ∃ b : Board V, b r=0 ∧ mass G b = mass G d ∧
      ∀ x, incoming T (addBoard f b) x = incoming T f x + d x := by
  induction hn : mass G d using Nat.strongRecOn generalizing d with
  | ind n ih =>
    by_cases a : ∃ v, 0 < d v
    · obtain ⟨v,p⟩ := a
      obtain ⟨x,nr,u⟩ := supported _ p
      let d' := fun z => d z - single v 1 z
      have de : addBoard d' (single v 1) = d := by
        funext z; by_cases e : z=v
        · subst z; simp [d',addBoard,single]; omega
        simp [d',addBoard,single,e]
      have shrink : mass G d' + 1 = mass G d := by
        simpa only [mass_add,mass_single] using congrArg (mass G) de
      obtain ⟨b,root,m,h⟩ := ih _ (show mass G d' < n by omega) (d:=d')
        (by intro j k; exact supported _ (Nat.lt_of_lt_of_le k (Nat.sub_le _ _))) rfl
      let b' := addBoard b (single x 1)
      refine ⟨b',by simp [b',addBoard,single,Ne.symm nr,root],by rw [mass_add,mass_single,m,shrink,hn],?_⟩
      intro z
      have inc : addBoard f b' x = addBoard f b x+1 := by simp [b',addBoard,single,Nat.add_assoc]
      have other (y) (e : y ≠ x) : addBoard f b' y = addBoard f b y := by
        simp [b',addBoard,single,e]
      rw [incoming_edit T nr inc other,h,u,Nat.add_assoc]
      exact congrArg (fun j => incoming T f z + j) (congrFun de z)
    have z (v) : d v = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt (fun p => a ⟨v,p⟩))
    exact ⟨d,z r,hn,fun x => by
      rw [show addBoard f d = f by funext v; simp [addBoard,z],z,Nat.add_zero]⟩

/-- Nonroot branch with zero incoming traffic can hide one extra singleton.
The root can hide one for every unused unit of its budget. -/
noncomputable def rebate (t : Nat) (f : Board V) : Board V := fun x =>
  if x=r then t-1-incoming T f x
  else if Branch T x ∧ incoming T f x=0 then 1 else 0

theorem compare_local (br : Branch T r) (s : Safe T i t C f) (x : V) :
    let d := rebate T t f x
    let cap := if x=r then t-1 else 2*f x+1
    incoming T f x + d ≤ cap ∧
    C (x,i) + C (x,!i) + incoming T f x ≤ cap + bonus T x + d := by
  have q := s.2 x
  by_cases e : x=r
  · subst x
    simp [Slot,bonus,addBoard,single,tip,br,rebate] at q ⊢
    omega
  simp only [Slot,e,↓reduceIte] at q
  by_cases b : Branch T x
  · simp [e,b,rebate,bonus,tip,addBoard,single]
    split at q <;> split <;> omega
  simp [e,b,rebate,bonus,tip,addBoard,single]
  have := leaf_zero T b f
  omega
end Prepub.Tree
