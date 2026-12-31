import TenPacking
import TenCredit
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo
namespace TenNext
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B : Board V} {D k : Nat}

def threshold (D : Nat) : Nat :=
  let q := 2 * 2^D - 1
  (q+q)*q

/-- A universal necessary bound on the connectivity of a counterexample. -/
theorem connectivity_limit (c : Connected G) (conn : IsKConnected G k)
    (rad : ∀ v, ∃ d, d ≤ D ∧ WalkLen G v r d)
    (s : 2*piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2) :
    k < threshold D := by
  have p := piRooted_le_piK G c r 1
  have n := piRooted_ge_order G c r
  have o := odd_zero_evenPile_sum G B
  have m := mass_eq_two_pairSum_add_odd G B
  have u := support_zero_sum G B
  have h := (ordinary_holes c conn s bad).1
  have above : zeroCount G B < pairSum G B := by omega
  let q := 2 * 2^D - 1
  have pos : 0 < q := by
    have : 0 < 2^D := Nat.pow_pos (by decide)
    unfold q; omega
  by_cases many : q < pairSum G B
  · exact global_necessary conn (limited_of_failure rad bad) above many pos
  have tq : q ≤ threshold D := by
    change q ≤ (q+q)*q
    have a := Nat.mul_le_mul_right q (show 1 ≤ q+q by omega)
    rw [Nat.one_mul] at a
    exact a
  omega

theorem high_connectivity (c : Connected G) (conn : IsKConnected G (threshold D))
    (diam : ∀ x y, ∃ d, d ≤ D ∧ WalkLen G x y d) :
    HasGlobal2PP G c := by
  intro r B s
  exact Classical.byContradiction fun bad =>
    Nat.lt_irrefl _ (connectivity_limit c conn (fun x => diam x r) s bad)

theorem width_le_order (G : Graph V) (x : V) : TenAtoms.width G x ≤ G.order := by
  rw [← Seven.total_one (G:=G)]
  apply total_le_total
  intro v _
  split <;> omega

/-- For all diameters, a single root and closed degree suffice on transitive graphs. -/
theorem high_degree (c : Connected G) (tr : TransitiveAt G r)
    (rad : ∀ v, ∃ d, d ≤ D ∧ WalkLen G v r d)
    (high : 3 * threshold D ≤ 2 * TenAtoms.width G r + 2) :
    HasGlobal2PP G c := by
  apply (one_root_iff c r tr).mpr
  intro B s
  apply Classical.byContradiction
  intro bad
  by_cases n : threshold D + 1 ≤ G.order
  · exact Nat.lt_irrefl _ (connectivity_limit c (TenAtoms.connected_of_width c tr n high) rad s bad)
  have t := width_le_order G r
  have small : G.order ≤ 2 := by omega
  have rad2 : HasRootEccAtMostTwo G r := by
    intro v
    by_cases e : v = r
    · exact .inl e
    right; left
    have a : ∀ w, w ≠ r → w = v := by
      intro w wr
      apply Classical.byContradiction
      intro wv
      have h : leBoard (addBoard (single r 1) (addBoard (single v 1) (single w 1))) (fun _ => 1) := by
        intro y
        simp only [addBoard,single]
        split <;> split <;> split <;> first | omega | grind
      have b := mass_mono G h
      rw [mass_add,mass_add,mass_single,mass_single,mass_single,show mass G (fun _ => 1) = G.order from Seven.total_one] at b
      omega
    obtain ⟨_,path⟩ := c v r
    cases path with
    | refl => exact (e rfl).elim
    | @step _ w _ _ vw _ =>
      by_cases h : w=r
      · exact h ▸ vw
      exact (G.irrefl v (a w h ▸ vw)).elim
  have p := piRooted_le_piK G c r 1
  exact bad (rooted_standard c rad2 B (by omega))

theorem degree_nine (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (degree : 10 ≤ TenAtoms.width G r) (Q : V → Prop) (h : Cover G r Q)
    (few : sites G Q ≤ piK G c 1 - G.order + 1) : HasGlobal2PP G c := by
  have a := width_le_order G r
  have k : IsKConnected G 7 := TenAtoms.connected_of_width c tr (by omega) (by omega)
  exact transitive c tr d k (by omega) Q h few

theorem degree_nine_remaining (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (degree : 10 ≤ TenAtoms.width G r) (s : 2*piK G c 1 + 1 ≤ mass G B + supportSize G B)
    (bad : ¬ Delivers G B r 2) :
    7 ≤ zeroCount G B ∧ 8 ≤ pairSum G B ∧
    pairSum G B + oddCount G B ≤ piRooted G c r 1 ∧
    2*(piK G c 1 - (pairSum G B + oddCount G B)) + 1 ≤ evenPileCount G B ∧
    ∀ Q, Cover G r Q → 2 * (piK G c 1 - G.order) + 3 + evenPileCount G B ≤ 2 * sites G Q := by
  have a := width_le_order G r
  have k : IsKConnected G 7 := TenAtoms.connected_of_width c tr (by omega) (by omega)
  exact remaining c d k (by decide) s bad
end TenNext
#check TenNext.high_connectivity
#check TenNext.high_degree
#check TenNext.degree_nine
#check TenNext.degree_nine_remaining
#print axioms TenNext.connectivity_limit
#print axioms TenNext.high_connectivity
#print axioms TenNext.high_degree
#print axioms TenNext.degree_nine
#print axioms TenNext.degree_nine_remaining
