import LayerScore
open GraphPebbling.Core GraphPebbling.PaperD BlockCost Blocks
namespace Sharp
set_option maxHeartbeats 1400000
variable {D l : Nat} {s : Fin (D-3) → Nat}

theorem linear {V : Type} [DecidableEq V] {G : Graph V} {r : V}
    (c : Connected G) (u : HasRootedUpper G r 1 (2^D)) (x : V) (f : V → Nat)
    (b : ∀ y, f y ≤ D) (a : ∀ {y z}, G.adj y z → f y ≤ f z+1)
    (lo : f r = 0) (hi : f x = D) (k : Nat) :
    HasExactRootedPrice G r k (k*2^D) := by
  have eq : piRooted G c r k = k*2^D := by
    apply Nat.le_antisymm
    · exact Nat.le_trans (piRooted_mul_le G c r k)
        (Nat.mul_le_mul_left _ (piRooted_le_of_upper G c r 1 u))
    let n := piRooted G c r k
    obtain ⟨E,p,h⟩ := (piRooted_spec G c r k).1 (single x n) (by rw [mass_single]; exact Nat.le_refl _)
    have w := dyadic_potential_reach G D f b a p
    have same : (fun y => single x n y * 2^(D-f y)) = single x n := by
      funext y; by_cases e : y=x <;> simp [single,e,hi]
    rw [same] at w
    have z := Nat.le_trans (le_total_of_mem (f:=fun y => E y * 2^(D-f y)) (G.complete r)) w
    rw [lo,Nat.sub_zero] at z
    change E r * 2^D ≤ mass G (single x n) at z
    rw [mass_single] at z
    exact Nat.le_trans (Nat.mul_le_mul_right _ h) z
  rw [←eq]; exact piRooted_spec G c r k

theorem standard (hD : 4 ≤ D) (hl : l ≤ M D) :
    let G := H (stdWidths D) l
    MaxFailedScore G .v0 (2*(2^D+l)) ∧
    (∀ k, HasExactRootedPrice G .v0 k (k*2^D)) ∧
    (∀ k, HasExactRootedPrice (Cart G K2Graph) (.v0,0) k (k*2^(D+1))) := by
  intro G
  have s := Attach.standard_size hD
  have star := stdWidths_starCond D
  have wide := Attach.std_wide (D:=D)
  have e : 2^D = 8*M D := by
    rw [show 8*M D = 2^(D-3)*2^3 from Nat.mul_comm _ _,←Nat.pow_add,Nat.sub_add_cancel (by omega : 3 ≤ D)]
  constructor
  · constructor
    · intro B fail
      rw [mass_add_odd_eq_two_ceilHalf]
      have g := cap hD wide star hl B fail
      rw [s,←e] at g
      exact Nat.mul_le_mul_left _ (Nat.le_trans g (by omega))
    obtain ⟨B,f,g⟩ := witness hD wide hl
    refine ⟨B,f,?_⟩
    rw [mass_add_odd_eq_two_ceilHalf,e,g]
  have c : Connected G := lambda_connected D _ _ _ hD wide (Nat.one_le_pow _ _ (by decide))
  have bound (x : X (stdWidths D) l) : lambdaLayer x ≤ D := by
    cases x <;> simp [lambdaLayer] <;> omega
  have u : HasRootedUpper G .v0 1 (2^D) := by
    intro B b
    obtain ⟨C,le,h⟩ := trim_board G B (2^D) b
    exact solves_mono G le (receivers hD wide star hl C 0 (by rw [Nat.add_zero,s];exact h) (Nat.zero_le _))
  constructor
  · exact linear c u .vx lambdaLayer bound (fun g => (lambdaLayer_adj_diff hD g).2) rfl rfl
  have pzl : HasPZL2PP G .v0 (2^D) := by
    rw [←s]; exact (all_donors hD wide star hl).2
  have up := Attach.prism_upper c u pzl
  rw [Nat.mul_comm,←Nat.pow_succ] at up
  have cc : Connected K2Graph := by
    intro x y; by_cases h : x=y
    · subst y; exact ⟨0,.refl _⟩
    exact ⟨1,.step h (.refl _)⟩
  let f : X (stdWidths D) l × Fin 2 → Nat := fun x => lambdaLayer x.1 + x.2.val
  have height (x) : f x ≤ D+1 := by have := bound x.1; unfold f; omega
  have lip {x y} (a : (Cart G K2Graph).adj x y) : f x ≤ f y+1 := by
    unfold f
    rcases a with ⟨eq,_⟩|⟨eq,adj⟩
    · rw [eq]; omega
    rw [eq]; have := (lambdaLayer_adj_diff hD adj).2; omega
  exact linear (Cart_connected c cc) up (.vx,1) f height lip rfl rfl

theorem trunc (D t : Nat) (hD : 4 ≤ D) :
    MaxFailedScore (LambdaTrunc D t) .v0 (2*(2^D+(M D-t))) ∧
    (∀ k, HasExactRootedPrice (LambdaTrunc D t) .v0 k (k*2^D)) ∧
    (∀ k, HasExactRootedPrice (Cart (LambdaTrunc D t) K2Graph) (.v0,0) k (k*2^(D+1))) :=
  standard hD (Nat.sub_le _ _)

theorem prism (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (star : StarWidthCond D s) :
    HasExactRootedPrice (Cart (LambdaCanon D s) K2Graph) (.v0,0) 1 (2*(LambdaCanon D s).order) :=
  Attach.exact_prism (lambda_connected D _ _ _ hD hs (Nat.one_le_pow _ _ (by decide)))
    (thm_lambda_canon_class0 D s hD hs star).1 (Blocks.canonical hD hs star).2
end Sharp
