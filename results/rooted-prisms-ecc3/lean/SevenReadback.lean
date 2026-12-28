import SevenGoalAudit

open GraphPebbling.Core GraphPebbling.PaperD
namespace SevenReadback
set_option autoImplicit false

/-- A test stated without any project reduction, price function or connectivity predicate.
    Every valid one-pebble budget at r doubles to a valid prism budget at (r,0). -/
def Boards : Prop :=
  ∀ (V : Type) (G : Graph V) (r : V),
    3 ≤ G.verts.length →
    (∀ v, ∃ k, k ≤ 3 ∧ WalkLen G v r k) →
    (∀ z u v : V, u ≠ z → v ≠ z → WalkAvoid G [z] u v) →
    ∀ p : Nat, (∀ B : V → Nat, p ≤ mass G B → ∃ E, Reach G B E ∧ 1 ≤ E r) →
    ∀ C : V × Fin 2 → Nat, 2*p ≤ mass (Cart G K2Graph) C →
      ∃ D, Reach (Cart G K2Graph) C D ∧ 1 ≤ D (r,0)

theorem equivalent : Seven.Goal ↔ Boards := by
  constructor
  · intro h V G r n rad del p base C stock
    classical
    have c : Connected G := by
      intro u v
      obtain ⟨a, _, au⟩ := rad u
      obtain ⟨b, _, bv⟩ := rad v
      exact ⟨a+b, walkLen_trans au (walkLen_symm bv)⟩
    have k : IsKConnected G 2 := by
      refine ⟨n, ?_⟩
      intro s len u v hu hv
      cases s with
      | nil =>
        obtain ⟨d,t⟩ := c u v
        clear hu hv
        induction t with
        | refl => exact .refl (by simp)
        | step a _ ih => exact .step (by simp) a ih
      | cons z s =>
        cases s with
        | nil => exact del z u v (by simpa using hu) (by simpa using hv)
        | cons => simp at len; omega
    have g := h V G c r rad k
    have pb := piRooted_le_of_upper G c r 1 (P := p) base
    exact (piRooted_spec _ (Cart_connected c PrismObstruction.edge_connected) (r,0) 1).1 C
      (Nat.le_trans g (Nat.le_trans (Nat.mul_le_mul_left 2 pb) stock))
  · intro h V _ G c r rad k
    apply piRooted_le_of_upper
    exact h V G r k.1 rad (fun z u v uz vz =>
      k.2 [z] (by simp) u v (by simpa using uz) (by simpa using vz))
      _ (piRooted_spec G c r 1).1

theorem all_boards : Boards := equivalent.mp Seven.goal_holds

theorem prism_edges {V : Type} (G : Graph V) (x y : V) (i j : Fin 2) :
    (Cart G K2Graph).adj (x,i) (y,j) ↔ (x = y ∧ i ≠ j) ∨ (i = j ∧ G.adj x y) := Iff.rfl

end SevenReadback

#print SevenReadback.Boards
#print Seven.goal_holds
#print Seven.goal_unfolded
#print GraphPebbling.Core.Step
#print GraphPebbling.Core.Reach
#print GraphPebbling.Core.WalkLen
#print GraphPebbling.PaperD.WalkAvoid
#print GraphPebbling.Core.mass
#print GraphPebbling.Core.total
#print GraphPebbling.Core.piRooted
#print GraphPebbling.Core.HasExactRootedPrice
#print GraphPebbling.Core.HasRootedUpper
#print GraphPebbling.Core.Delivers
#print axioms SevenReadback.equivalent
#print axioms SevenReadback.all_boards
#print axioms SevenReadback.prism_edges
#print axioms Seven.goal_holds
#print axioms Seven.goal_unfolded
#print axioms Seven.goal_iff_tight
#print axioms Seven.manyTight_of_leafSix
#print axioms Seven.leafSix_of_six
#print axioms Seven.sixSpare_holds
#print axioms Seven.sixFull_holds
#print axioms Seven.Sext.All.closed
