import VertexObstruction
import CartesianOutput
import StrongProduct
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.VertexCut
open Prepub.Table
variable {V : Type} [DecidableEq V] {G : Graph V} {B D X : Board V} {F : Moves V}
set_option maxHeartbeats 1500000

open Prepub.Demand GraphPebbling.PaperD GraphPebbling.PaperE
variable {W : Type} [DecidableEq W] {J : Graph W} {r : V} {s : W}
  {C : Board (V × W)} {m : Nat}

theorem root_test (p : 0 < m) (w : Delivers G (scale m B) r m) :
    Obstruction G B (single r 1) m ↔ ¬ Solves G B r := by
  have e : scale m (single r 1) = single r m := by
    funext i; by_cases a : i=r <;> simp [scale,single,a]
  have a : CoversDist G (scale m B) (scale m (single r 1)) := by
    rw [e]; exact delivers_iff_coversDist_single.mp w
  rw [obstruction_iff p a,← delivers_iff_coversDist_single]
  rfl

theorem amplified (g : Connected G) (j : Connected J)
    (first : piRooted G g r 1 ≤ m)
    (cash : m * piRooted J j s 1 ≤ mass (Cart G J) C) :
    Delivers (Cart G J) (scale m C) (r,s) m := by
  let Y := fun i => mass G (fibre C i)
  have localWin (i : W) : Delivers G (fibre (scale m C) i) r (Y i) := by
    apply (piRooted_spec G g r _).1
    change _ ≤ mass G (scale m (fibre C i))
    rw [scale_mass,Nat.mul_comm]
    exact Nat.le_trans (piRooted_mul_le G g r _) (Nat.mul_le_mul_left (Y i) first)
  obtain ⟨E,path,l⟩ := Cartesian.together G J r localWin
  have p : Delivers J Y s m := by
    apply (piRooted_spec J j s m).1
    rw [mass_cart_eq_sum_fibres] at cash
    exact Nat.le_trans (piRooted_mul_le J j s _) cash
  obtain ⟨Z,a,z⟩ := delivers_lift_fibre_right G J r s m E (delivers_mono J l p)
  exact ⟨Z,reach_trans path a,z⟩

theorem cartesian (g : Connected G) (j : Connected J)
    (cash : piRooted G g r 1 * piRooted J j s 1 ≤ mass (Cart G J) C) :
    Obstruction (Cart G J) C (single (r,s) 1) (piRooted G g r 1) ↔
    ¬ Solves (Cart G J) C (r,s) :=
  root_test (Nat.lt_of_lt_of_le (List.length_pos_of_mem (G.complete r))
      (piRooted_ge_order G g r)) (amplified g j (Nat.le_refl _) cash)

theorem strong (g : Connected G) (j : Connected J)
    (cash : piRooted G g r 1 * piRooted J j s 1 ≤ mass (Strong G J) C) :
    Obstruction (Strong G J) C (single (r,s) 1) (piRooted G g r 1) ↔
    ¬ Solves (Strong G J) C (r,s) := by
  apply root_test (Nat.lt_of_lt_of_le (List.length_pos_of_mem (G.complete r))
      (piRooted_ge_order G g r))
  obtain ⟨E,path,l⟩ := amplified (C:=C) g j (Nat.le_refl _) cash
  refine ⟨E,?_,l⟩
  clear l
  induction path with
  | refl => exact .refl _
  | tail _ t ih =>
    obtain ⟨x,y,e,a,b,c,d⟩ := t
    exact .tail ih ⟨x,y,.inl e,a,b,c,d⟩

/-- At the prism budget the common scale is just two. The extra
    copy of the receiver may be left completely untouched. -/
theorem prism (g : Connected G) (A : Board (V × Fin 2))
    (cash : 2*piRooted G g r 1 ≤ mass (Cart G K2Graph) A) :
    Obstruction (Cart G K2Graph) A (single (r,0) 1) 2 ↔
    ¬ Solves (Cart G K2Graph) A (r,0) := by
  apply root_test (by decide)
  obtain ⟨E,p,l,_⟩ := reach_sweep_fibre G K2Graph (i:=1) (j:=0)
    (show (1 : Fin 2) ≠ 0 by decide) (scale 2 A)
  have a : leBoard (addBoard (fibre A 0) (fibre A 1)) (fibre E 0) := by
    intro x
    have q := l x
    simp only [addBoard,fibre,halfFloor,scale] at q ⊢
    omega
  have w : Delivers G (fibre E 0) r 2 := by
    apply (piRooted_spec G g r 2).1
    have u := mass_mono G a
    rw [mass_add] at u
    rw [mass_cart_K2] at cash
    have := piRooted_mul_le G g r 2
    omega
  obtain ⟨Z,t,z⟩ := w
  obtain ⟨L,v,e,_⟩ := reach_lift_fibre G K2Graph 0 t E rfl
  exact ⟨L,reach_trans p v,show 2 ≤ fibre L 0 r by rwa [e]⟩

end Prepub.VertexCut
