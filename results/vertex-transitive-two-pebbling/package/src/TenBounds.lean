import TenGates
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo
namespace TenNext
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B : Board V}

/-- Either there are at most six empty sites and at most thirteen pairs,
    or every admissible gate set must absorb both price excess and even-pile deficit. -/
theorem split_failure (c : Connected G) (d : Within G r) {κ : Nat} (k : IsKConnected G κ)
    (s : 2*piK G c 1 + 1 ≤ mass G B + supportSize G B)
    (bad : ¬ Delivers G B r 2) :
    κ ≤ zeroCount G B ∧ 3 ≤ pairSum G B ∧
    ((zeroCount G B + (piK G c 1 - G.order) ≤ 6 ∧
      pairSum G B ≤ zeroCount G B + (piRooted G c r 1 - G.order) + 7 ∧
      pairSum G B ≤ 13) ∨
     (Costly G r B ∧ ∀ Q, Cover G r Q →
        2 * (piK G c 1 - G.order) + 3 + evenPileCount G B ≤ 2 * sites G Q)) := by
  obtain ⟨holes,pairs⟩ := ordinary_holes c k s bad
  refine ⟨holes,pairs,?_⟩
  have p := piRooted_le_piK G c r 1
  have n := piRooted_ge_order G c r
  have o := odd_zero_evenPile_sum G B
  have m := mass_eq_two_pairSum_add_odd G B
  have u := support_zero_sum G B
  by_cases big : piRooted G c r 1 + 8 ≤ mass G B
  · have co := costly_of_big (piRooted_spec G c r 1).1 big bad
    exact .inr ⟨co,fun Q h => by have := gate_account d Q h co; omega⟩
  have e : evenPileCount G B ≤ pairSum G B := by
    unfold evenPileCount pairSum
    rw [filter_len_eq_total_prop]
    apply total_le_total
    intro v _
    split <;> omega
  exact .inl (by omega)

/-- Under sufficient connectivity, both a positive even pile and a large gate
    cover are necessary. The bound holds for the ordinary support score. -/
theorem remaining (c : Connected G) (d : Within G r) {κ : Nat} (k : IsKConnected G κ)
    (high : 7 ≤ κ) (s : 2*piK G c 1 + 1 ≤ mass G B + supportSize G B)
    (bad : ¬ Delivers G B r 2) :
    κ ≤ zeroCount G B ∧ κ + 1 ≤ pairSum G B ∧
    pairSum G B + oddCount G B ≤ piRooted G c r 1 ∧
    2*(piK G c 1 - (pairSum G B + oddCount G B)) + 1 ≤ evenPileCount G B ∧
    ∀ Q, Cover G r Q → 2 * (piK G c 1 - G.order) + 3 + evenPileCount G B ≤ 2 * sites G Q := by
  obtain ⟨z,_,a⟩ := split_failure c d k s bad
  have n := piRooted_ge_order G c r
  have p := piRooted_le_piK G c r 1
  have o := odd_zero_evenPile_sum G B
  have m := mass_eq_two_pairSum_add_odd G B
  have u := support_zero_sum G B
  have k2 : IsKConnected G 2 := ⟨by have := k.1; omega,fun S l => k.2 S (by omega)⟩
  rcases SevenToTen.failure c d k2 s bad with small | ⟨lo,hi⟩
  · omega
  rcases a with small | ⟨_,gate⟩
  · omega
  exact ⟨z,by omega,lo,hi,gate⟩

theorem covered (c : Connected G) (d : Within G r) {κ : Nat} (k : IsKConnected G κ)
    (high : 7 ≤ κ + (piK G c 1 - G.order))
    (Q : V → Prop) (h : Cover G r Q)
    (few : sites G Q ≤ piK G c 1 - G.order + 1) :
    HasRootedStdTPP G r (piK G c 1) 2 := by
  intro B s
  apply Classical.byContradiction
  intro bad
  obtain ⟨z,_,a⟩ := split_failure c d k s bad
  rcases a with small | ⟨_,gate⟩
  · omega
  have := gate Q h
  omega

theorem transitive (c : Connected G) (tr : TransitiveAt G r)
    (d : Within G r) {κ : Nat} (k : IsKConnected G κ)
    (high : 7 ≤ κ + (piK G c 1 - G.order))
    (Q : V → Prop) (h : Cover G r Q)
    (few : sites G Q ≤ piK G c 1 - G.order + 1) :
    HasGlobal2PP G c :=
  (one_root_iff c r tr).mpr (covered c d k high Q h few)

theorem double_routes (c : Connected G) (tr : TransitiveAt G r)
    (d : Within G r) (k : IsKConnected G 7)
    (paths : ∀ x, Outer G r x → ∃ y b t, G.adj x y ∧ Mid G r y ∧
      G.adj y b ∧ G.adj b r ∧ G.adj y t ∧ G.adj t r ∧ b ≠ t) :
    HasGlobal2PP G c := by
  apply transitive c tr d k (by omega) (fun v => v=r) _ (by rw [sites_eq]; omega)
  intro x o
  obtain ⟨y,b,t,e,m,u,v,w,z,ne⟩ := paths x o
  exact ⟨y,e,m,fun _ _ _ uniq => (ne ((uniq b u v).trans (uniq t w z).symm)).elim⟩
end TenNext
#check TenNext.split_failure
#check TenNext.remaining
#check TenNext.transitive
#check TenNext.double_routes
#print axioms TenNext.split_failure
#print axioms TenNext.remaining
#print axioms TenNext.transitive
#print axioms TenNext.double_routes
