import SiteAll
open GraphPebbling.Core GraphPebbling.PaperD LayerMoves ArmCount
namespace WideAll.AllSites
set_option maxHeartbeats 2000000
variable {D : Nat} {spec : Profile D}
variable {r x : V spec} {B C : Board (V spec)} {i : I D} {y : Nat}

def flip (x : Fin 2) : Fin 2 := if x=0 then 1 else 0
theorem flip_flip : ∀ b, flip (flip b) = b := by decide

def reflect {α : Type} (J : Graph α) :
    GraphIso (Cart J K2Graph) (Cart J K2Graph) := by
  let f (p : α × Fin 2) := (p.1,flip p.2)
  have inv (p) : f (f p) = p := by simp [f,flip_flip]
  have a {p q} (e : (Cart J K2Graph).adj p q) : (Cart J K2Graph).adj (f p) (f q) := by
    rcases e with ⟨h,g⟩ | ⟨h,g⟩
    · refine .inl ⟨h,?_⟩
      change flip p.2 ≠ flip q.2
      intro eq
      exact g (by simpa only [flip_flip] using congrArg flip eq)
    exact .inr ⟨congrArg flip h,g⟩
  exact ⟨f,f,inv,inv,a,a⟩

theorem other_side {α : Type} [DecidableEq α] {J : Graph α} {v : α} {k p : Nat}
    (u : HasRootedUpper (Cart J K2Graph) (v,0) k p) (b : Fin 2) :
    HasRootedUpper (Cart J K2Graph) (v,b) k p := by
  by_cases h : b=0
  · subst b; exact u
  have e : b=1 := by omega
  subst b; intro B n
  let a := reflect J
  have w := a.map_delivers (u (a.symm.mapBoard B) (by rw [a.symm.mapBoard_mass]; exact n))
  have q : a.mapBoard (a.symm.mapBoard B) = B := by
    funext x; change B (a.toFun (a.invFun x)) = B x
    rw [a.right_inv]
  rw [q] at w
  exact w

theorem prism_of_pzl {α : Type} [DecidableEq α] {J : Graph α}
    (c : Connected J) (r₀ : α) (price : ∀ v, piRooted J c v 1 = J.order)
    (pzl : ∀ v, HasPZL2PP J v (piRooted J c v 1)) :
    HasExactGlobalKPrice (Cart J K2Graph) 1 (2*J.order) ∧
    ∀ x, HasExactRootedPrice (Cart J K2Graph) x 1 (2*J.order) := by
  have cc := Cart_connected c Occupied.edge_connected
  have u : HasGlobalKUpper (Cart J K2Graph) 1 (2*J.order) := by
    rintro ⟨v,b⟩
    have h := Attach.prism_upper c (piRooted_spec _ c v 1).1 (pzl v)
    rw [price v] at h
    exact other_side h b
  have size : (Cart J K2Graph).order = 2*J.order := by
    rw [Cart_order,show K2Graph.order = 2 by rfl,Nat.mul_comm]
  have lo := piRooted_ge_order _ cc (r₀,0)
  rw [size] at lo
  have eq := Nat.le_antisymm (piK_le_of_upper _ cc _ u) (Nat.le_trans lo (piRooted_le_piK _ cc _ _))
  refine ⟨eq ▸ piK_spec _ cc 1,fun x => ?_⟩
  have high := u x
  rw [←size] at high ⊢
  exact Attach.exact_order cc high

theorem prism (hD : 4 ≤ D) (spec : Profile D) :
    HasExactGlobalKPrice (Cart (G spec) K2Graph) 1 (2*(G spec).order) ∧
    ∀ x, HasExactRootedPrice (Cart (G spec) K2Graph) x 1 (2*(G spec).order) :=
  prism_of_pzl (conn spec hD) .v0 (class_zero hD).2 (full hD)

theorem standard (hD : 4 ≤ D) :
    (∀ r, HasPZL2PP (LambdaStd D) r (2^D)) ∧
    (∀ k, (∀ r, HasKStepPZL2PP (LambdaStd D) r (2^D) k) ↔ 2^(D-3) ≤ k) ∧
    HasExactGlobalKPrice (Cart (LambdaStd D) K2Graph) 1 (2^(D+1)) ∧
    ∀ x, HasExactRootedPrice (Cart (LambdaStd D) K2Graph) x 1 (2^(D+1)) := by
  let a : Profile D := ⟨stdWidths D,Attach.std_wide,stdWidths_starCond D⟩
  have size : (G a).order = 2^D := by rw [order]; exact Attach.standard_size hD
  have dep : depth a = m D := by unfold depth; rw [size,Parity.pow8 hD]; simp [m,Blocks.M]
  refine ⟨fun r => ?_,fun k => ?_,?_⟩
  · have h := full (spec:=a) hD r
    rw [(class_zero hD).2,size] at h
    exact h
  · have h := uniform hD a k
    rw [size,dep] at h
    exact h
  have h := prism hD a
  rw [size,Nat.mul_comm,←Nat.pow_succ] at h
  exact h
end WideAll.AllSites
