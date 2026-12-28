import TwoPebbling
open GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
namespace Prepub
variable {V U : Type} [DecidableEq V] [DecidableEq U] {G : Graph V}
  {ground : Graph U} {j : Nat}

/-- The ground graph supplies only the list of elements. A set is its 0/1 incidence board. -/
structure KneserSets (G : Graph V) (ground : Graph U) (j : Nat) where
  set : V → Board U
  bit : ∀ x i, set x i ≤ 1
  size : ∀ x, mass ground (set x) = j
  full : ∀ B : Board U, (∀ i, B i ≤ 1) → mass ground B = j → ∃ x, set x = B
  inj : ∀ x y, set x = set y → x = y
  edge : ∀ x y, G.adj x y ↔ ∀ i, set x i = 0 ∨ set y i = 0

omit [DecidableEq V] in
theorem kneser_shared (K : KneserSets G ground j) (size : 4*j ≤ ground.order+2) :
    Shared G := by
  intro r x y hx hy
  have meet (a : V) (h : ¬ Near G a r) : ∃ i, K.set a i = 1 ∧ K.set r i = 1 := by
    apply Classical.byContradiction; intro no
    apply h; right; apply (K.edge a r).mpr
    intro i; have := K.bit a i; have := K.bit r i
    by_cases t : K.set a i = 0
    · exact .inl t
    right; exact Nat.eq_zero_of_le_zero (Nat.le_of_not_gt (fun q => no ⟨i,by omega,by omega⟩))
  obtain ⟨i,xi,ri⟩ := meet x hx
  obtain ⟨l,yl,rl⟩ := meet y hy
  let B : Board U := fun v => 1 - (K.set x v + K.set y v + K.set r v)
  have sub : leBoard (addBoard (addBoard (fun _ => 1) (single i 1)) (single l 1))
      (addBoard (addBoard (addBoard (K.set x) (K.set y)) (K.set r)) B) := by
    intro v
    simp only [addBoard,single,B]
    split <;> split <;> subst_vars <;> omega
  have w := mass_mono ground sub
  simp only [mass_add,mass_single,K.size] at w
  have m : mass ground (fun _ => 1) = ground.order := by
    unfold mass Graph.order; rw [total_const,Nat.mul_one]
  obtain ⟨D,d,e⟩ := trim_board ground B j (by omega)
  obtain ⟨z,hz⟩ := K.full D (fun v => by have := d v; unfold B at this; omega) e
  refine ⟨z,(K.edge _ _).mpr ?_,(K.edge _ _).mpr ?_,(K.edge _ _).mpr ?_⟩ <;>
    intro v <;> rw [hz] <;> have := d v <;> unfold B at this <;> omega

theorem kneser_targets (K : KneserSets G ground j) (size : 4*j ≤ ground.order+2)
    (c : Connected G) (n : 2 ≤ G.order) (D : Board V) (p : 1 ≤ mass G D) :
    piDist G c D + supportSize G D ≤ piK G c (mass G D) + 1 :=
  strong_target c n (kneser_shared K size) D p

theorem kneser_two (K : KneserSets G ground j) (size : 4*j ≤ ground.order+2)
    (c : Connected G) : HasGlobal2PP G c := shared_two c (kneser_shared K size)

omit [DecidableEq V] in
theorem dense_ecc {k : Nat} (m : sparseComplement G k) (n : 2*k < G.order) (r : V) :
    HasRootEccAtMostTwo G r := by
  intro u
  by_cases e : u = r
  · exact .inl e
  right
  by_cases a : G.adj u r
  · exact .inl a
  right; apply Classical.byContradiction; intro no
  obtain ⟨f,b,fr⟩ := m r
  obtain ⟨g,d,gu⟩ := m u
  have sub : leBoard (fun _ => 1) (addBoard f g) := by
    intro v
    change 1 ≤ f v + g v
    by_cases q : v = r
    · subst v; have := gu r e a; omega
    by_cases h : G.adj v r
    · have t : u ≠ v := fun p => a (p ▸ h)
      have := gu v t (fun z => no ⟨v,z,h⟩); omega
    have := fr v (Ne.symm q) (fun z => h (G.symm z)); omega
  have t := mass_mono G sub
  rw [mass_add] at t
  have h : mass G (fun _ => 1) = G.order := by unfold mass Graph.order; rw [total_const,Nat.mul_one]
  omega

theorem four_global_large (c : Connected G) (m : sparseComplement G 4) (n : 9 ≤ G.order) :
    (∀ r, HasRootedOdd2PP G c r) ∧ HasGlobalOdd2PP G c := by
  have odd (r : V) := thm_ecc_le_2_rooted_odd2pp G c r (dense_ecc m n r)
  refine ⟨odd,?_⟩
  intro r B h
  apply odd r B
  have := piRooted_le_piK G c r 1
  omega

#print axioms kneser_targets
#print axioms kneser_two
#print axioms four_global_large
end Prepub
