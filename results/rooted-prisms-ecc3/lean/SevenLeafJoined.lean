import SevenBarrier

/-! # Intermediate reduction of the seven-pair leaf
    `LeafJoined` is `LeafSeven` with one more hypothesis: when no fill move is left, the board has two disjoint
    full groups in one odd component, and that component holds at least five pairs if it is not next to the
    root and all its empty neighbours are doors. The two statements are equivalent. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
open Ports

/-- Intermediate branch predicate (closed downstream). -/
def LeafJoined : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (r : V), Connected G → Within G r →
    IsKConnected G 2 → ∀ C : Board V, pairSum G C = 7 → C r = 0 → Priced G r C → Costly G r C →
      evenCount G C ≤ 6 → 3 ≤ evenCount G C →
      (FillFree G C → ∃ (A B : Board V) (h w h' w' : V), FullAt G r C A h w ∧ FullAt G r C B h' w' ∧
        (∀ x, A x + B x ≤ C x) ∧ Comp G C h h' ∧
        (¬ Rim G C h r → (∀ z, Rim G C h z → C z = 0 → G.adj z r) → 5 ≤ pairsOn G C (Comp G C h))) →
      ¬ EdgeMaximal (fun H => Delivers H C r 2) G

theorem leafSeven_iff_joined : LeafSeven ↔ LeafJoined := by
  constructor
  · intro h V _ G r c d k C f root all co hi lo _
    exact h V G r c d k C f root all co hi lo
  · intro h V _ G r c d k C f root all co hi lo sat
    refine h V G r c d k C f root all co hi lo (fun ff => ?_) sat
    obtain ⟨A,B,x,w,x',w',a,b,le,cc⟩ := seven_joined k d f root all co ff lo sat.1
    exact ⟨A,B,x,w,x',w',a,b,le,cc,fun off doors =>
      joined_five (Nat.le_of_eq f.symm) root all ff.1 sat.1 a b le cc off doors⟩

/-- Intermediate reduction target for the rooted prism theorem on this route. -/
theorem goal_of_joined (seven : LeafJoined) (six : CoreSix) : Goal :=
  goal_of_two (leafSeven_iff_joined.2 seven) six
end Seven
#print axioms Seven.leafSeven_iff_joined
#print axioms Seven.goal_of_joined
