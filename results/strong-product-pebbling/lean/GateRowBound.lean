import GateRow
open GraphPebbling.Core GraphPebbling.PaperD
namespace Prepub.GateRow
open Diagonal Charge
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {G : Graph V} {H : Graph W} {r x z : V} {s i j : W}
  {C D : Board (V × W)} {U Y : Board W} {F : V → Bool}

theorem clear_bound (b : Connected H) (h : Near G z r)
    (n : F z = false) (gate : ∀ x, F x = true → G.adj x z)
    (bad : Miss (Strong G H) C (r,s)) (c : Clear H s F C) :
    mass H (score G F z C) + 1 ≤ piRooted H b s 1 + C (z,s) := by
  let L := score G F z C
  let M := fun i => if i=s then 0 else L i
  have z0 : L s = C (z,s) := by
    have a : mass G (pairs G F C s) = 0 := by
      apply total_zero_of_all_zero
      intro x _
      unfold pairs
      split
      · next w => have := c x s w (.inl rfl); omega
      rfl
    simp [L,score,a]
  have eq : L = addBoard M (single s (C (z,s))) := by
    funext i; by_cases u : i=s <;> simp [M,addBoard,single,u,z0]
  have fail : ¬ Solves H M s := by
    rintro ⟨Z,p,u⟩
    have t : Z s = 0 ∧ ∃ E, Miss (Strong G H) E (r,s) ∧ Clear H s F E ∧
        leBoard Z (score G F z E) := by
      clear u
      induction p with
      | refl => exact ⟨by simp [M],C,bad,c,by intro i; unfold M L; split <;> omega⟩
      | tail _ e ih =>
          obtain ⟨a,_,m,w,l⟩ := ih
          exact exchange h n gate m w l a e
    omega
  have u := piRooted_gt_of_fail H b s 1 fail
  change mass H L + 1 ≤ _
  rw [eq,mass_add,mass_single]; omega

theorem small (h : Near G z r) (bad : Miss (Strong G H) C (r,s)) :
    C (z,s) ≤ 1 := by
  apply Nat.le_of_not_gt; intro p
  exact (lift_near h (show Near H s s from .inl rfl)).elim (far bad p).1 (far bad p).2

theorem aim (e : G.adj x z) (a : Near H i j)
    (bad : Miss (Strong G H) (addBoard (single (x,i) 2) D) (r,s)) :
    Miss (Strong G H) (addBoard (single (z,j) 1) D) (r,s) := by
  have u : (Strong G H).adj (x,i) (z,j) :=
    (lift_near (.inr e) a).resolve_left (fun q =>
      G.irrefl x (by have : x=z := congrArg Prod.fst q; rwa [← this] at e))
  rintro ⟨_,w,v⟩
  exact bad ⟨_,reach_trans (reach_add_right _ _ (reach_edge_push _ u 1)) w,v⟩

theorem exception (h : Near G z r) (gate : ∀ x, F x = true → G.adj x z)
    (p : F x = true) (a : Near H i s)
    (bad : Miss (Strong G H) (addBoard (single (x,i) 2) D) (r,s)) :
    D (z,s) = 0 ∧ Clear H s F D := by
  have w := aim (gate x p) a bad
  have u := small h w
  simp [addBoard,single] at u
  refine ⟨by omega,?_⟩
  intro y j q v
  apply Nat.le_of_not_gt
  intro k
  obtain ⟨E,rfl⟩ := extract k
  rw [show addBoard (single (z,s) 1) (addBoard (single (y,j) 2) E) =
       addBoard (single (y,j) 2) (addBoard (single (z,s) 1) E)
       from funext fun _ => Nat.add_left_comm ..] at w
  have t := small h (aim (gate y q) v w)
  simp [addBoard,single] at t
  omega

theorem bound (b : Connected H) (ord : 2 ≤ H.order) (h : Near G z r)
    (n : F z = false) (gate : ∀ x, F x = true → G.adj x z)
    (bad : Miss (Strong G H) C (r,s)) :
    mass H (score G F z C) + (if z=r then 1 else 0) ≤ piRooted H b s 1 := by
  by_cases a : ∃ x i, F x = true ∧ Near H i s ∧ 2 ≤ C (x,i)
  · obtain ⟨x,i,p,k,m⟩ := a
    have ne : z ≠ r := by
      intro e; subst z
      exact (lift_near (.inr (gate x p)) k).elim (far bad m).1 (far bad m).2
    obtain ⟨D,rfl⟩ := extract m
    obtain ⟨l,c⟩ := exception h gate p k bad
    have opt : ∃ j, j ≠ s ∧ Near H i j := by
      by_cases u : i=s
      · subst i
        obtain ⟨y,t,e,_⟩ := alternate b ord s s (.inl rfl)
        exact ⟨_,t,e⟩
      exact ⟨i,u,.inl rfl⟩
    obtain ⟨j,d,e⟩ := opt
    have q : Clear H s F (addBoard (single (z,j) 1) D) := by
      intro y v t w
      have yz : y ≠ z := by rintro rfl; simp [n] at t
      simpa [addBoard,single,yz] using c y v t w
    have v := clear_bound b h n gate (aim (gate x p) e bad) q
    rw [shift G z n,mass_add,mass_single] at v
    simp [addBoard,single,Ne.symm d,l] at v
    rw [add_pair G z n i D (.inr p),mass_add,mass_single,ite_eq_right ne]
    omega
  have c : Clear H s F C := fun x i p e =>
    Nat.le_of_not_gt (fun k => a ⟨x,i,p,e,k⟩)
  have v := clear_bound b h n gate bad c
  have t := small h bad
  split
  · next e => subst z; have := zero bad; omega
  omega

end Prepub.GateRow
