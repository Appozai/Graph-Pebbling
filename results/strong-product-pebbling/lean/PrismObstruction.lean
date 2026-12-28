import PaperD_TwoPebbling
import SolePile

open GraphPebbling.Core GraphPebbling.PaperD
namespace PrismObstruction
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {p : Nat}
variable {C : Board (V × Fin 2)}

theorem edge_connected : Connected K2Graph := by
  intro i j
  by_cases e : i = j
  · subst j; exact ⟨0,.refl _⟩
  exact ⟨1,.step e (.refl _)⟩

theorem receive {E : Board V} (w : Reach G (fibre C 1) E)
    (p : Solves G (addBoard (fibre C 0) (halfFloor E)) r) :
    Solves (Cart G K2Graph) C (r,0) := by
  obtain ⟨X,u,h1,h0⟩ := reach_lift_fibre G K2Graph 1 w C rfl
  obtain ⟨Y,v,l,_⟩ := reach_sweep_fibre G K2Graph
    (show K2Graph.adj 1 0 from (show (1 : Fin 2) ≠ 0 by decide)) X
  rw [h1,h0 0 (by decide)] at l
  obtain ⟨Z,g,f⟩ := solves_mono G l p
  obtain ⟨T,t,b,_⟩ := reach_lift_fibre G K2Graph 0 g Y rfl
  refine ⟨T,reach_trans u (reach_trans v t),?_⟩
  change 1 ≤ fibre T 0 r
  rwa [b]

theorem cross (p : Delivers G (fibre C 1) r 2) :
    Solves (Cart G K2Graph) C (r,0) := by
  obtain ⟨X,w,h⟩ := p
  obtain ⟨Y,t,e,_⟩ := reach_lift_fibre G K2Graph 1 w C rfl
  apply SolePile.step_from_two (u:=(r,1))
    (Or.inl ⟨rfl,show (1 : Fin 2) ≠ 0 by decide⟩)
  exact ⟨Y,t,show 2 ≤ fibre Y 1 r by rwa [e]⟩

/-- In particular, even unrestricted rearrangement on the donor before
    transferring every available pair cannot repair this receiver. -/
structure Blocked (G : Graph V) (r : V) (p : Nat) (C : Board (V × Fin 2)) : Prop where
  total : mass G (fibre C 0) + mass G (fibre C 1) = 2*p
  empty : fibre C 0 r = 0
  failure : IsOdd2PPFailure G r p (fibre C 1)
  stuck : ∀ E, Reach G (fibre C 1) E →
    ¬ Solves G (addBoard (fibre C 0) (halfFloor E)) r

theorem blocked (up : HasRootedUpper G r 1 p)
    (size : mass (Cart G K2Graph) C = 2*p) (loss : ¬ Solves (Cart G K2Graph) C (r,0)) :
    Blocked G r p C := by
  rw [mass_cart_K2] at size
  have stuck : ∀ E, Reach G (fibre C 1) E →
      ¬ Solves G (addBoard (fibre C 0) (halfFloor E)) r :=
    fun _ w h => loss (receive w h)
  refine ⟨size,?_,⟨fun h => loss (cross h),?_⟩,stuck⟩
  · by_cases h : 1 ≤ C (r,0)
    · exact (loss ⟨C,.refl _,h⟩).elim
    change C (r,0) = 0
    omega
  have low : mass G (addBoard (fibre C 0) (halfFloor (fibre C 1))) < p := by
    apply Nat.lt_of_not_ge
    intro h
    exact stuck _ (.refl _) (up _ h)
  rw [mass_add] at low
  have a : mass G (halfFloor (fibre C 1)) = pairSum G (fibre C 1) := rfl
  have b := mass_eq_two_pairSum_add_odd G (fibre C 1)
  omega

theorem Blocked.no_pzl (b : Blocked G r p C) : ¬ HasPZL2PP G r p := by
  intro h
  obtain ⟨E,w,q⟩ := h _ _ b.failure b.empty b.total
  exact b.stuck E (zeroLossReach_to_reach w) q

theorem consequences (c : Connected G) (up : HasRootedUpper G r 1 p)
    (size : mass (Cart G K2Graph) C = 2*p)
    (loss : ¬ Solves (Cart G K2Graph) C (r,0)) :
    2*p < piRooted (Cart G K2Graph) (Cart_connected c edge_connected) (r,0) 1 ∧
    ¬ HasZL2PP G r p ∧ ¬ HasPZL2PP G r p ∧ (∀ k, ¬ HasKStepPZL2PP G r p k) ∧
    ¬ HasRootedOddTPP G r p 2 ∧ ¬ HasRootedStdTPP G r p 2 := by
  have f := (blocked up size loss).failure
  have h := thm_pzl_hierarchy G c r p (piRooted_le_of_upper _ c r 1 up)
  have n := (blocked up size loss).no_pzl
  have a := piRooted_gt_of_fail _ (Cart_connected c edge_connected) (r,0) 1 (B:=C) loss
  rw [size] at a
  exact ⟨a,fun z => loss (h.2.2.2 z C (Nat.le_of_eq size.symm)),n,fun k w => n (h.2.1 k w),
    fun o => f.1 (o _ f.2), fun o => f.1 (o _ (Nat.le_trans f.2
      (by have := odd_le_support G (fibre C 1); omega)))⟩
end PrismObstruction
