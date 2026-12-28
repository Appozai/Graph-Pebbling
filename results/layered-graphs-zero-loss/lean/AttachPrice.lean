import AttachBounds
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks
namespace Attach
set_option maxHeartbeats 1300000
variable {D l t : Nat} {s : Fin (D-3) → Nat} {J : Graph (Y s l t)}

theorem conn (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (e : Ext J) : Connected J := by
  have core (x : X s l) : ∃ d, WalkLen J (.inl x) (.inl .v0) d := by
    have lift {a b : X s l} {d : Nat} (h : WalkLen (H s l) a b d) : WalkLen J (.inl a) (.inl b) d := by
      induction h with
      | refl => exact .refl _
      | step g _ ih => exact .step (e.edges g) ih
    obtain ⟨d,w⟩ := lambda_connected D s (M D) l hD hs (Nat.one_le_pow _ _ (by decide)) x .v0
    exact ⟨d,lift w⟩
  have toRoot (x : Y s l t) : ∃ d, WalkLen J x (.inl .v0) d := by
    cases x with
    | inl x => exact core x
    | inr w =>
      rcases e.touch w with a|a
      · exact ⟨1,.step a (.refl _)⟩
      let j : Fin (D-3) := ⟨0,by omega⟩
      let i : Fin (s j) := ⟨0,by have := hs j; omega⟩
      obtain ⟨d,b⟩ := core (.up j i)
      exact ⟨d+1,.step (a j i rfl) b⟩
  intro u v
  obtain ⟨_,a⟩ := toRoot u
  obtain ⟨_,b⟩ := toRoot v
  exact ⟨_,walkLen_trans a (walkLen_symm b)⟩

theorem prism_upper {V : Type} [DecidableEq V] {G : Graph V} {r : V} {p : Nat}
    (c : Connected G) (u : HasRootedUpper G r 1 p) (z : HasPZL2PP G r p) :
    HasRootedUpper (Cart G K2Graph) (r,0) 1 (2*p) := by
  have h := (thm_pzl_hierarchy G c r p (piRooted_le_of_upper G c r 1 u)).2.2
  exact h.2 (h.1 z)

theorem exact_order {V : Type} [DecidableEq V] {G : Graph V} {r : V}
    (c : Connected G) (u : HasRootedUpper G r 1 G.order) :
    HasExactRootedPrice G r 1 G.order := by
  have h := Nat.le_antisymm (piRooted_le_of_upper G c r 1 u) (piRooted_ge_order G c r)
  rw [←h]
  exact piRooted_spec G c r 1

theorem exact_prism {V : Type} [DecidableEq V] {G : Graph V} {r : V}
    (c : Connected G) (u : HasRootedUpper G r 1 G.order) (z : HasPZL2PP G r G.order) :
    HasExactRootedPrice (Cart G K2Graph) (r,0) 1 (2*G.order) := by
  have k : Connected K2Graph := by
    intro u v
    by_cases a : u = v
    · subst v; exact ⟨0,.refl _⟩
    exact ⟨1,.step a (.refl _)⟩
  have eq : 2*G.order = (Cart G K2Graph).order := by
    rw [Cart_order,show K2Graph.order = 2 by rfl,Nat.mul_comm]
  have p := prism_upper c u z
  rw [eq] at p ⊢
  exact exact_order (Cart_connected c k) p

theorem canonical (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s)
    {J : Graph (Y s (M D) t)} (e : Ext J) :
    Connected J ∧ J.order = price s + t ∧
    HasExactRootedPrice J (.inl .v0) 1 J.order ∧
    HasKStepPZL2PP J (.inl .v0) J.order (2*M D) ∧
    HasPZL2PP J (.inl .v0) J.order ∧
    HasExactRootedPrice (Cart J K2Graph) (.inl .v0,0) 1 (2*J.order) := by
  have size : J.order = price s+t := by
    rw [full_size]; unfold H G price; rw [lambda_order]; omega
  obtain ⟨u,k,h,_⟩ := general hD hs star (Nat.le_refl _) e
  rw [←size] at u k h
  have c := conn hD hs e
  exact ⟨c,size,exact_order c u,k,h,exact_prism c u h⟩

/-- These graphs add independent vertices, each either pendant at the
root or adjacent to all of the first layer, as chosen by the mask. -/
def family (s : Fin (D-3) → Nat) (mask : Fin t → Bool) : Graph (Y s (M D) t) where
  verts := (H s (M D)).verts.map Sum.inl ++ (ids t).map Sum.inr
  nodup := sum_nd _ _ _
  complete := sum_all _ _ _
  adj := fun x y => match x,y with
    | .inl a, .inl b => (H s (M D)).adj a b
    | .inr _, .inr _ => False
    | .inr w, .inl a | .inl a, .inr w =>
      if mask w then lambdaLayer a = 1 else a = .v0
  irrefl := by
    rintro (x|w)
    · exact (H s (M D)).irrefl x
    exact id
  symm := by
    rintro (x|w) (y|u) h
    · exact (H s (M D)).symm h
    all_goals exact h

theorem extended (s : Fin (D-3) → Nat) (mask : Fin t → Bool) : Ext (family s mask) := by
  refine ⟨fun h => h,?_⟩
  intro w
  cases h : mask w
  · left; simp [family,h]
  right; intro j a hj; simp [family,h,lambdaLayer,hj]

theorem standard_size (hD : 4 ≤ D) : price (stdWidths D) = 2^D := by
  have h := sumUp_stdWidths D hD
  rw [show D-2=D-3+1 by omega,Nat.pow_succ] at h
  have a : 2^D = 8*M D := by
    rw [show 8*M D = 2^(D-3)*2^3 from Nat.mul_comm _ _,←Nat.pow_add,Nat.sub_add_cancel (by omega : 3 ≤ D)]
  unfold price; unfold M at *; omega

theorem std_wide (j : Fin (D-3)) : 2 ≤ stdWidths D j :=
  Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ j.val+1 by omega)

theorem wave_three (D : Nat) (hD : 4 ≤ D) (mask : Fin t → Bool) :
    let J := family (stdWidths D) mask
    Connected J ∧ J.order = 2^D+t ∧
    HasExactRootedPrice J (.inl .v0) 1 (2^D+t) ∧
    HasKStepPZL2PP J (.inl .v0) (2^D+t) (2*2^(D-3)) ∧
    HasPZL2PP J (.inl .v0) (2^D+t) ∧
    HasExactRootedPrice (Cart J K2Graph) (.inl .v0,0) 1 (2*(2^D+t)) := by
  intro J
  obtain ⟨c,size,u,k,z,p⟩ := canonical hD std_wide (stdWidths_starCond D) (extended _ mask)
  rw [standard_size hD] at size
  rw [size] at u k z p
  exact ⟨c,size,u,k,z,p⟩
end Attach
