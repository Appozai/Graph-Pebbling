import CloneGraph
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Clone
open Prepub.Demand Prepub.Payment TargetSaving
variable {V : Type} {G : Graph V} {x y z : V} {B C D : Board V}
    {U W : Board (Option V)} {k t : Nat}

variable [DecidableEq V]

def flip (x : V) : Option V → Option V
  | none => some x
  | some i => if i=x then none else some i

theorem twice (x : V) (a : Option V) : flip x (flip x a) = a := by
  cases a with
  | none => simp [flip]
  | some i => by_cases e:i=x <;> simp [flip,e]

theorem fixed (x : V) (a : Option V) : fold x (flip x a) = fold x a := by
  cases a with
  | none => rfl
  | some i => by_cases e:i=x <;> simp [flip,e,fold]

theorem flip_adj {a b : Option V} (p : (graph G x).adj a b) :
    (graph G x).adj (flip x a) (flip x b) := by
  refine ⟨fun e => p.1 (by simpa only [twice] using congrArg (flip x) e),?_⟩
  rw [fixed,fixed]; exact p.2

def swap (G : Graph V) (x : V) : GraphIso (graph G x) (graph G x) :=
  ⟨flip x,flip x,twice x,twice x,flip_adj,flip_adj⟩

/-- Pairs parked at a new copy can take every first step that the
    original source takes towards a different destination. -/
theorem external (ne : x ≠ y) (win : Delivers G (addBoard C (single x (2*k))) y t) :
    Delivers (graph G x) (extend C (2*k)) (some y) t := by
  induction k generalizing C with
  | zero =>
    rw [show addBoard C (single x (2*0)) = C by funext i; simp [single,addBoard]] at win
    obtain ⟨_,r,p⟩ := win
    exact ⟨_,lift_reach x 0 r,p⟩
  | succ k ih =>
    rw [show addBoard C (single x (2*k.succ)) =
      addBoard (addBoard C (single x (2*k))) (single x 2) by
        funext i; by_cases e:i=x <;> simp [single,addBoard,e,Nat.mul_succ,Nat.add_assoc]] at win
    rcases first_pair ne win with q|⟨v,e,q⟩
    · apply delivers_mono _ _ (ih q)
      intro i; cases i <;> simp [extend] <;> omega
    rw [show addBoard (addBoard C (single x (2*k))) (single v 1) =
      addBoard (addBoard C (single v 1)) (single x (2*k)) by
        funext i; unfold addBoard; omega] at q
    obtain ⟨B,r,p⟩ := ih q
    refine ⟨B,reach_head ?_ r,p⟩
    have a : (graph G x).adj none (some v) := ⟨by simp,.inr e⟩
    refine ⟨_,_,a,by simp [extend]; omega,by simp [extend]; omega,
      by simp [extend,addBoard,single],?_⟩
    intro i n m
    cases i with
    | none => exact False.elim (n rfl)
    | some i => simp [extend,addBoard,single,show i ≠ v from fun u => m (congrArg some u)]

theorem internal (h : Connected G) (ord : 2 ≤ G.order)
    (money : piRooted G h x t ≤ mass G C + 2*k) :
    Delivers (graph G x) (extend C (2*k)) (some x) t := by
  induction k generalizing t C with
  | zero =>
    obtain ⟨_,r,p⟩ := (piRooted_spec G h x t).1 C (by omega)
    exact ⟨_,lift_reach x 0 r,p⟩
  | succ k ih =>
    by_cases z : t = 0
    · exact ⟨_,.refl _,by omega⟩
    have e := copy_edge G x
    have s : Step (graph G x) (extend C (2*k.succ)) (extend (addBoard C (single x 1)) (2*k)) := by
      refine ⟨_,_,e,by simp [extend]; omega,by simp [extend]; omega,
        by simp [extend,addBoard,single],?_⟩
      intro i n m
      cases i with
      | none => exact False.elim (n rfl)
      | some i => simp [extend,addBoard,single,show i ≠ x from fun u => m (congrArg some u)]
    by_cases one : t = 1
    · exact ⟨_,reach_step s,by simp [one,extend,addBoard,single]⟩
    have a := piRooted_add_two_gap G h ord x (t-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at a
    obtain ⟨F,r,p⟩ := ih (C:=C) (t:=t-1) (by omega)
    have q := reach_add_right _ (single (some x) 1) r
    rw [show addBoard (extend C (2*k)) (single (some x) 1) =
      extend (addBoard C (single x 1)) (2*k) by
        funext i; cases i <;> simp [extend,addBoard,single]] at q
    exact ⟨_,reach_head s q,by simp [addBoard,single]; omega⟩

theorem old_root (h : Connected G) (ord : 2 ≤ G.order)
    (money : piRooted G h y t + 1 ≤ mass (graph G x) U) :
    Delivers (graph G x) U (some y) t := by
  let C := fun i => U (some i)
  let k := U none / 2
  have m : piRooted G h y t ≤ mass G C + 2*k := by
    rw [measure] at money; unfold C k; omega
  have s : leBoard (extend C (2*k)) U := by
    intro i; cases i <;> simp [extend,C,k] <;> omega
  apply delivers_mono _ s
  by_cases eq : x=y
  · subst y; exact internal h ord m
  exact external eq ((piRooted_spec G h y _).1 _ (by rw [mass_add,mass_single]; exact m))

theorem copy_root (h : Connected G) (ord : 2 ≤ G.order)
    (money : piRooted G h x t + 1 ≤ mass (graph G x) U) :
    Delivers (graph G x) U none t := by
  let e := swap G x
  have w := old_root (x:=x) (y:=x) (U:=e.mapBoard U) (t:=t) h ord
    (by rw [e.mapBoard_mass]; exact money)
  have a : e.mapBoard (e.mapBoard U) = U := by
    funext i; exact congrArg U (twice x i)
  have b := e.map_delivers w
  rw [a,show e.toFun (some x) = none by simp [e,swap,flip]] at b
  exact b

theorem price (h : Connected G) (ord : 2 ≤ G.order) (x : V) (t : Nat) :
    piK (graph G x) (connected h x) t ≤ piK G h t + 1 := by
  apply piK_le_of_upper
  intro a U m
  cases a with
  | none => exact copy_root h ord (by have := piRooted_le_piK G h x t; omega)
  | some i => exact old_root h ord (by have := piRooted_le_piK G h i t; omega)

end Prepub.Clone
