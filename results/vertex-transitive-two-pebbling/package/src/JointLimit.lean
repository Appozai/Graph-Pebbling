import RepeatAccount
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenJoint
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B C N : Board V} {D k q m : Nat}

def cutoff (D : Nat) := (2*2^D - 1) * (2*2^D - 1)

theorem connectivity_limit (c : Connected G) (conn : IsKConnected G k)
    (rad : ∀ v, ∃ d, d ≤ D ∧ WalkLen G v r d)
    (s : 2*piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2) :
    k < cutoff D := by
  let q := 2 * 2^D - 1
  have pos : 0 < q := by
    have : 0 < 2^D := Nat.pow_pos (by decide)
    unfold q; omega
  by_cases big : 2 ≤ q
  case neg =>
    have rad2 : HasRootEccAtMostTwo G r := by
      have zero : D = 0 := by
        by_cases h : 1 ≤ D
        · have := Nat.pow_le_pow_right (by decide : 0 < 2) h
          unfold q at big; omega
        omega
      intro v
      obtain ⟨d,h,path⟩ := rad v
      cases path with
      | refl => exact .inl rfl
      | step => omega
    have p := piRooted_le_piK G c r 1
    exact (bad (rooted_standard c rad2 B (by omega))).elim
  by_cases many : q < pairSum G B
  · exact repeat_limit c conn (limited_of_failure rad bad) many big s r
  have p := piRooted_le_piK G c r 1
  have n := piRooted_ge_order G c r
  have o := odd_zero_evenPile_sum G B
  have m := mass_eq_two_pairSum_add_odd G B
  have u := support_zero_sum G B
  have h := (ordinary_holes c conn s bad).1
  have l := Nat.mul_le_mul_right q pos
  rw [Nat.one_mul] at l
  change k < q*q
  omega

theorem joint_conn (c : Connected G) (conn : IsKConnected G (cutoff D))
    (diam : ∀ x y, ∃ d, d ≤ D ∧ WalkLen G x y d) :
    HasGlobal2PP G c := by
  intro r B s
  exact Classical.byContradiction fun bad =>
    Nat.lt_irrefl _ (connectivity_limit c conn (fun x => diam x r) s bad)

/-- For all diameters, a single root and closed degree suffice on transitive graphs. -/
theorem joint_degree (c : Connected G) (tr : TransitiveAt G r)
    (rad : ∀ v, ∃ d, d ≤ D ∧ WalkLen G v r d)
    (high : 3 * cutoff D ≤ 2 * TenAtoms.width G r + 2) :
    HasGlobal2PP G c := by
  apply (one_root_iff c r tr).mpr
  intro B s
  apply Classical.byContradiction
  intro bad
  by_cases n : cutoff D + 1 ≤ G.order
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


end TenJoint
#check TenJoint.connectivity_limit
#check TenJoint.joint_conn
#check TenJoint.joint_degree
#print axioms TenJoint.connectivity_limit
#print axioms TenJoint.joint_conn
#print axioms TenJoint.joint_degree
