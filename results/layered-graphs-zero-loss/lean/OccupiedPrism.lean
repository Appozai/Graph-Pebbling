import OccupiedDepth
import PairWeight
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks Attach
namespace Occupied
set_option maxHeartbeats 1900000
variable {D l t : Nat} {s : Fin (D-3) → Nat} {J : Graph (Y s l t)}

theorem pzl (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (hl : l ≤ M D) : HasPZL2PP (H s l) .v0 (cost s l) := by
  have c : Connected (H s l) := lambda_connected D _ _ _ hD hs (Nat.one_le_pow _ _ (by decide))
  have u := upper hD hs star hl
  have v := steps hD hs star hl (Nat.le_refl _) (q:=cost s l-8*M D) (by unfold cost; omega)
  exact (thm_pzl_hierarchy _ c .v0 _ (piRooted_le_of_upper _ c _ _ u)).2.1 _ v

theorem side_pzl (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (hl : l ≤ M D) (e : Ext J) : HasPZL2PP J (.inl .v0) (cost s l+t) := by
  have c := conn hD hs e
  have u := side_upper hD hs star hl e
  have v := side_steps hD hs star hl (Nat.le_refl _) (q:=cost s l-8*M D) (by unfold cost; omega) e
  exact (thm_pzl_hierarchy _ c _ _ (piRooted_le_of_upper _ c _ _ u)).2.1 _ v

theorem edge_connected : Connected K2Graph := by
  intro x y; by_cases h : x=y
  · subst y; exact ⟨0,.refl _⟩
  exact ⟨1,.step h (.refl _)⟩

theorem prism (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s) (hl : l ≤ M D) :
    HasExactRootedPrice (Cart (H s l) K2Graph) (.v0,0) 1 (2*cost s l) := by
  have c : Connected (H s l) := lambda_connected D _ _ _ hD hs (Nat.one_le_pow _ _ (by decide))
  have cc := Cart_connected c edge_connected
  have u := prism_upper c (upper hD hs star hl) (pzl hD hs star hl)
  have a := piRooted_le_of_upper _ cc (.v0,0) 1 u
  have b := piRooted_ge_order _ cc (.v0,0)
  rw [Cart_order,show K2Graph.order = 2 by rfl] at b
  have d := PairWeight.product_lower (H s l) K2Graph cc .v0 .vx 0 1 (by decide) (fun _ => false)
    D lambdaLayer rfl rfl rfl rfl (fun e => (lambdaLayer_adj_diff hD e).2)
    (by simp) 1 (by decide)
  rw [Nat.one_mul,Nat.pow_succ,Parity.pow8 hD] at d
  have eq : piRooted _ cc (.v0,0) 1 = 2*cost s l := by unfold cost at *; omega
  rw [←eq]; exact piRooted_spec _ cc _ _

def height (mask : Fin t → Bool) : Y s l t → Nat
  | .inl x => lambdaLayer x
  | .inr w => if mask w then 1 else 0

def marked : Y s l t → Bool
  | .inl _ => false
  | .inr _ => true

theorem rim (mask : Fin t → Bool) (x : X s l) (w : Fin t)
    (adj : (extend l s mask).adj (.inl x) (.inr w)) :
    height mask (.inl x) = height (s:=s) (l:=l) mask (.inr w) := by
  cases h : mask w
  · have q : x = .v0 := by simpa [extend,h] using adj
    simp [height,lambdaLayer,q,h]
  simpa [extend,height,h] using adj

theorem extended_prism (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    (hl : l ≤ M D) (mask : Fin t → Bool) :
    HasExactRootedPrice (Cart (extend l s mask) K2Graph) (.inl .v0,0) 1 (2*(cost s l+t)) := by
  let L := extend l s mask
  have e := extended l s mask
  have c := conn hD hs e
  have cc := Cart_connected c edge_connected
  have u := prism_upper c (side_upper hD hs star hl e) (side_pzl hD hs star hl e)
  have a := piRooted_le_of_upper _ cc (.inl .v0,0) 1 u
  have b := piRooted_ge_order _ cc (.inl .v0,0)
  rw [Cart_order,show K2Graph.order = 2 by rfl,full_size] at b
  have flat {x y : Y s l t} (g : L.adj x y) (m : marked x=true ∨ marked y=true) :
      height mask x=height mask y := by
    cases x with
    | inl v =>
      cases y with
      | inl u => simp [marked] at m
      | inr w => exact rim mask v w g
    | inr w =>
      cases y with
      | inl v => exact (rim mask v w (L.symm g)).symm
      | inr w => exact False.elim g
  have slope {x y : Y s l t} (g : L.adj x y) : height mask x ≤ height mask y + 1 := by
    by_cases m : marked x=true ∨ marked y=true
    · rw [flat g m]; omega
    cases x <;> cases y <;> simp [marked] at m
    exact (lambdaLayer_adj_diff hD g).2
  have n : mass L (PairWeight.singles marked) = t := by
    rw [sum_split]
    change mass (H s l) (fun _ => 0) + total (ids t) (fun _ => 1) = _
    simp [mass,total_const,ids]
  have d := PairWeight.product_lower L K2Graph cc (.inl .v0) (.inl .vx) 0 1 (by decide)
    marked D (height mask) rfl rfl rfl rfl slope flat 1 (by decide)
  rw [Nat.one_mul,Nat.pow_succ,Parity.pow8 hD,n,show K2Graph.order = 2 by rfl] at d
  unfold L at d
  have eq : piRooted _ cc (.inl .v0,0) 1 = 2*(cost s l+t) := by unfold cost at *; omega
  rw [←eq]; exact piRooted_spec _ cc _ _
end Occupied
