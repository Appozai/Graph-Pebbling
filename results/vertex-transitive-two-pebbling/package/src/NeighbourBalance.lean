import NeighbourCharge
open GraphPebbling.Core
namespace Prepub.Charge
open scoped Classical
set_option maxHeartbeats 2300000
variable {V : Type} [DecidableEq V] {G : Graph V} {B : Board V} {r x y z : V}

omit [DecidableEq V] in
theorem swap_sums (G : Graph V) (c : V → V → Nat) :
    mass G (fun i => mass G (c i)) = mass G (fun j => mass G (fun i => c i j)) := by
  suffices ∀ xs, total xs (fun i => mass G (c i)) = mass G (fun j => total xs (fun i => c i j)) from this _
  intro xs; induction xs with
  | nil => exact (total_zero_of_all_zero (fun _ _ => rfl)).symm
  | cons i xs ih =>
    rw [total_cons,ih]
    exact (mass_add G _ _).symm

theorem total_tight {A D : Board V} (le : leBoard A D) (eq : mass G D ≤ mass G A) (x : V) :
    A x = D x := by
  have v := le x
  apply Nat.le_antisymm v; apply Nat.le_of_not_gt; intro t
  have p : leBoard (addBoard A (single x 1)) D := by
    intro y; by_cases q : y=x
    · subst y; simp [addBoard,single]; omega
    simpa [addBoard,single,q] using le y
  have := mass_mono G p; rw [mass_add,mass_single] at this;omega

theorem two_cells {i u v : V} (a : Ask G B r x i u) (b : Ask G B r x i v) (n : u ≠ v) :
    2 ≤ mass G (cell G B r x i) := by
  have p : leBoard (addBoard (single u 1) (single v 1)) (cell G B r x i) := by
    intro z
    by_cases s : z=u
    · subst z; simp [addBoard,single,n,cell,a]
    by_cases t : z=v
    · subst z; simp [addBoard,single,s,cell,b]
    simp [addBoard,single,s,t]
  have := mass_mono G p; rw [mass_add,mass_single,mass_single] at this; exact this

noncomputable def invoice (G : Graph V) (B : Board V) (r x i : V) :=
  occ B i + mass G (cell G B r x i) + single x 1 i
noncomputable def receipts (G : Graph V) (B : Board V) (r x j : V) :=
  occ B j + mass G (fun i => cell G B r x i j) + single r 1 j

theorem bill_le (d : Dia G) (h : Miss G B r) (a : Pivot B x) :
    leBoard B (invoice G B r x) := by
  intro i
  unfold invoice
  by_cases k : 2 ≤ B i
  · have f := far h k
    obtain ⟨u,t,s⟩ := d _ _ f.1 f.2
    have e : Ask G B r x i u := .inl ⟨k,s,t⟩
    have w : 1 ≤ mass G (cell G B r x i) := by
      have := le_total_of_mem (f:=cell G B r x i) (G.complete u)
      simp only [cell,e,↓reduceIte] at this
      exact this
    have q : occ B i=1 := by simp [occ,show B i ≠ 0 by omega]
    have l := limit d h i
    by_cases p : B i=3
    · by_cases n : i=x
      · rw [show single x 1 i=1 by simp [single,n]];omega
      have z := a i p
      obtain ⟨v,b,c⟩ := d i x n (no_edge d h z k)
      have uv : u ≠ v := by
        rintro rfl
        exact n (exclusive h k (show 2 ≤ B x by omega) ⟨s,t⟩ ⟨s,c⟩)
      have := two_cells e (.inr ⟨p,n,c,b⟩) uv
      omega
    omega
  unfold occ;split <;> omega

theorem receipt_le (d : Dia G) (h : Miss G B r) (a : Pivot B x) :
    leBoard (receipts G B r x) (fun _ => 1) := by
  intro j; unfold receipts
  by_cases k : ∃ i, Ask G B r x i j
  · obtain ⟨i,p⟩ := k
    have l : leBoard (fun t => cell G B r x t j) (single i 1) := by
      intro t
      by_cases q : Ask G B r x t j
      · have n := no_share d h a q p
        subst t; simp [cell,p,single]
      simp [cell,q]
    have m := mass_mono G l; rw [mass_single] at m
    obtain ⟨z,n⟩ := vacant d h a p
    simpa [occ,single,z,n] using m
  have z : mass G (fun i => cell G B r x i j)=0 :=
    total_zero_of_all_zero (fun i _ => by simp [cell,show ¬Ask G B r x i j from fun e => k ⟨i,e⟩])
  by_cases v : j=r
  · subst j;simp [occ,z,zero h,single]
  simp [z,single,v];unfold occ;split <;> omega

theorem balance (d : Dia G) (h : Miss G B r) (m : G.order ≤ mass G B) (a : Pivot B x) :
    (∀ i, B i=invoice G B r x i) ∧ (∀ j, receipts G B r x j=1) := by
  have eq : mass G (invoice G B r x) = mass G (receipts G B r x) := by
    change mass G (addBoard (addBoard (occ B) (fun i => mass G (cell G B r x i))) (single x 1)) =
      mass G (addBoard (addBoard (occ B) (fun j => mass G (fun i => cell G B r x i j))) (single r 1))
    simp only [mass_add,mass_single];rw [swap_sums G (cell G B r x)]
  have g : mass G (fun _ => 1)=G.order := by unfold mass Graph.order;rw [total_const,Nat.mul_one]
  have u := bill_le d h a;have v := receipt_le d h a
  have := mass_mono G u;have := mass_mono G v
  exact ⟨total_tight (G:=G) u (by omega),total_tight (G:=G) v (by omega)⟩

structure Full (G : Graph V) (B : Board V) (r : V) : Prop where
  diameter : Dia G
  loss : Miss G B r
  enough : G.order ≤ mass G B

theorem exists_three (p : Full G B r) : ∃ x, B x=3 := by
  apply Classical.byContradiction; intro k
  have a : Pivot B r := fun i n => False.elim (k ⟨i,n⟩)
  have t := (balance p.diameter p.loss p.enough a).1 r
  simp [invoice,single,zero p.loss] at t

theorem narrow (p : Full G B r) (k : 2 ≤ B x) : ¬ Rich G r x := by
  rintro ⟨u,v,n,f,g⟩
  obtain ⟨z,a⟩ := exists_three p
  have q := two_cells (x:=z) (.inl ⟨k,f⟩) (.inl ⟨k,g⟩) n
  by_cases b : B x=3
  · have t := (balance p.diameter p.loss p.enough (x:=x) (fun _ _ => b)).1 x
    have j := two_cells (x:=x) (.inl ⟨k,f⟩) (.inl ⟨k,g⟩) n
    simp [invoice,occ,single,b] at t;omega
  have t := (balance p.diameter p.loss p.enough (x:=z) (fun _ _ => a)).1 x
  have := limit p.diameter p.loss x
  simp [invoice,occ,show B x ≠ 0 by omega] at t;omega
end Prepub.Charge
