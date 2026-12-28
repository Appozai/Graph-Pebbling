import TreeTransfer
open GraphPebbling.Core
namespace Prepub.Tree
set_option maxHeartbeats 1800000
open scoped Classical
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} (T : Rooting G r)
variable {t : Nat} {C : Board2 V} {i : Bool}

/-- Compress any losing product stock into a losing ordinary stock,
losing at most one unit at each leaf and one at the root. -/
theorem to_plain (br : Branch T r) (h : ¬ Delivers (Strong G edge2) C (r,i) t) :
    ∃ A, (¬ Delivers G A r t) ∧ mass (Strong G edge2) C ≤ mass G A + leaves T + 1 := by
  obtain ⟨f,s⟩ := fails_sealed T h
  let d := rebate T t f
  have pos : 0 < t := by have q := stuck h; omega
  have sup (x : V) (p : 0 < d x) : Branch T x := by
    by_cases e : x=r
    · subst x; exact br
    by_cases b : Branch T x
    · exact b
    simp [d,rebate,e,b] at p
  obtain ⟨b,b0,mb,ed⟩ := distribute T f d sup
  let cap := fun x => if x=r then t-1 else 2*f x+1
  let A := fun x => cap x - (incoming T f x + d x) + 2*b x
  have q (x : V) : incoming T f x + d x ≤ cap x ∧
      C (x,i) + C (x,!i) + incoming T f x ≤ cap x + bonus T x + d x :=
    compare_local T br s x
  have p : Plain T t A (addBoard f b) := by
    refine ⟨by simp [addBoard,b0,s.1],fun x => ?_⟩
    have := (q x).1
    rw [ed x]; split
    · rename_i e; subst x; simp [A,cap,b0] at this ⊢; omega
    rename_i e; simp [A,cap,e,addBoard] at this ⊢; omega
  refine ⟨A,plain_fails T p,?_⟩
  have le : leBoard (addBoard (fun x => C (x,i)+C (x,!i)) (fun x => 2*b x))
      (addBoard (addBoard A (bonus T)) (fun x => 2*d x)) := by
    intro x
    have := q x
    simp only [addBoard,A]; omega
  have all := mass_mono G le
  have scale (u : Board V) : mass G (fun x => 2*u x) = 2*mass G u :=
    total_scale_left _ _ _
  rw [mass_add,mass_add,mass_add,scale,scale,mb,bonus_mass] at all
  rw [two_mass _ _ i]
  omega

include T in
theorem positive (hc : Connected G) (pos : 1 ≤ t) : 0 < piRooted G hc r t := by
  have p : Plain T t (fun _ => 0) (fun _ => 0) := by
    refine ⟨rfl,fun v => ?_⟩
    simp only [incoming_zero,Nat.add_zero]; split <;> omega
  have e := piRooted_gt_of_fail G hc r t (plain_fails T p)
  omega

/-- The rooted formula holds at every positive demand, with the same additive
correction for every demand. The Bool coordinate selects either site. -/
theorem exact (hc : Connected G) (n : 2 ≤ G.order) (i : Bool)
    (t : Nat) (pos : 1 ≤ t) :
    piRooted (Strong G edge2) (sc hc ec) (r,i) t =
      piRooted G hc r t + leaves T + 1 := by
  have br := root_branch T hc n
  apply Nat.le_antisymm
  · apply piRooted_le_of_upper
    intro C massC
    apply Classical.byContradiction
    intro h
    obtain ⟨A,u,m⟩ := to_plain T br h
    have := piRooted_gt_of_fail G hc r t u
    omega
  have pp := positive T hc pos
  obtain ⟨A,m,h⟩ := (piRooted_spec G hc r t).2 pp
  have := piRooted_gt_of_fail _ (sc hc ec) _ t (from_plain T br h i)
  rw [pack_mass,bonus_mass,m] at this
  omega

include T in
theorem increments (hc : Connected G) (n : 2 ≤ G.order) (i : Bool)
    (t : Nat) (pos : 1 ≤ t) :
    piRooted (Strong G edge2) (sc hc ec) (r,i) (t+1) -
      piRooted (Strong G edge2) (sc hc ec) (r,i) t =
        piRooted G hc r (t+1) - piRooted G hc r t := by
  rw [exact T hc n i (t+1) (by omega),exact T hc n i t pos]; omega

end Prepub.Tree
