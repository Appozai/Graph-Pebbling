import TenSix
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo
namespace TenNext
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- Filters on a board, without assuming that the board actually fails. -/
structure Candidate (G : Graph V) (c : Connected G) (r : V) (B : Board V) : Prop where
  score : 2*piK G c 1 + 1 ≤ mass G B + supportSize G B
  packed : Packed G B
  empty : B r = 0
  far : ¬ HasRootEccAtMostTwo G r
  cuts : ∀ k : Nat, k + 1 ≤ G.order → 3*k ≤ 2*TenAtoms.width G r + 2 →
    k ≤ zeroCount G B ∧ 3 ≤ pairSum G B
  balls : ∀ (x : V) (t u : Nat), t+u+1 ≤ Demand.d c x r →
    2^(t+u+1) + G.order ≤ piRooted G c r 1 + TenSym.volume c r t + TenSym.volume c r u
  degree : ∀ D : Nat, (∀ v, ∃ d, d ≤ D ∧ WalkLen G v r d) →
    2 * TenAtoms.width G r + 2 < 3 * threshold D
  wide : Within G r → Wide G r → TenAtoms.width G r ≤ 6
  near : Within G r → 10 ≤ TenAtoms.width G r →
    7 ≤ zeroCount G B ∧ 8 ≤ pairSum G B ∧
    pairSum G B + oddCount G B ≤ piRooted G c r 1 ∧
    2*(piK G c 1 - (pairSum G B + oddCount G B)) + 1 ≤ evenPileCount G B ∧
    (∀ Q, Cover G r Q → 2 * (piK G c 1 - G.order) + 3 + evenPileCount G B ≤ 2 * sites G Q) ∧
    (∀ Q, FlexCover G r Q → piK G c 1 - G.order + 2 ≤ sites G Q)

/-- Exact one-root reduction for every finite connected vertex-transitive graph. -/
theorem reduction (c : Connected G) (tr : TransitiveAt G r) :
    HasGlobal2PP G c ↔ ∀ B, Candidate G c r B → Delivers G B r 2 := by
  refine ⟨fun h B b => h r B b.score,?_⟩
  intro h
  apply (one_root_iff c r tr).mpr
  intro B s
  apply Classical.byContradiction
  intro bad
  obtain ⟨C,sc,no,pack⟩ := minimal_failure c s bad
  have p := piRooted_le_piK G c r 1
  refine no (h C ⟨sc,pack,root_empty c sc no,fun rad => no (rooted_standard c rad C (by omega)),
    fun _ n d => ordinary_holes c (TenAtoms.connected_of_width c tr n d) sc no,
    fun _ _ _ a => TenSym.vt_price c tr a,?_,?_,?_⟩)
  · intro D rad
    exact Nat.lt_of_not_ge fun deg => no (high_degree c tr rad deg r C sc)
  · intro d w
    exact Nat.le_of_not_lt fun deg => no (degree_six c tr d w deg r C sc)
  · intro d k
    obtain ⟨z,a,b,e,l⟩ := degree_nine_remaining c tr d k sc no
    refine ⟨z,a,b,e,l,?_⟩
    intro Q f
    exact Nat.le_of_not_lt fun small => no (flexible_nine c tr d k Q f (by omega) r C sc)
end TenNext
#print GraphPebbling.PaperD.HasGlobal2PP
#print Prepub.EccTwo.TransitiveAt
#print TenNext.threshold
#print TenNext.Candidate
#check TenNext.reduction
#print axioms TenAtoms.connected_of_width
#print axioms TenSym.vt_price
#print axioms TenNext.reduction
