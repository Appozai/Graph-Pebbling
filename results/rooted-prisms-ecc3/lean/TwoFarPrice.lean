import TwoFarCount
open GraphPebbling.Core Prepub.Far
namespace Prepub.TwoFar
set_option maxHeartbeats 1000000
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y : V}
local notation "aX" => A G r x y
local notation "aY" => A G r y x
local notation "aJ" => J G r x y
local notation "E" => edge G x y

noncomputable def filled (G : Graph V) (r x y : V) (m n : Nat) :=
  addBoard (addBoard (free G r x y m n) (single x m)) (single y n)

theorem maximal (p : Pair G r x y) (B : Board V) (l : Safe G r x y B) :
    leBoard B (filled G r x y (B x) (B y)) := by
  classical
  intro g
  by_cases t : g=r
  · subst g; rw [l.1]; exact Nat.zero_le _
  by_cases e : G.adj g r
  · have h := l.2 g e
    unfold filled addBoard free mark single
    simp only [e,true_and]
    split <;> omega
  rcases p.full _ ⟨t,e⟩ with i|i <;> subst g <;> simp [filled,addBoard,single] <;> omega

theorem avoids (p : Pair G r x y) (m n : Nat) (l : legal E aX aY aJ m n) :
    ¬ Solves G (filled G r x y m n) r := by
  classical
  apply TwoFar.blocked p
  constructor
  · simp [filled,addBoard,free,mark,G.irrefl,single,Ne.symm p.first.1,Ne.symm p.second.1]
  intro g e
  have gx : g≠x := fun i => p.first.2 (i ▸ e)
  have gy : g≠y := fun i => p.second.2 (i ▸ e)
  have v := allowed.mp l g e
  simp [filled,addBoard,free,mark,e,single,gx,gy,p.distinct,Ne.symm p.distinct,p.first.2,p.second.2]
  split <;> omega

theorem price (p : Pair G r x y) (con : Connected G) :
    piRooted G con r 1 = G.order + excess E aX aY aJ := by
  have link := linked_graph p con
  have eq (m n : Nat) :
      mass G (filled G r x y m n) + cost E aX aY aJ m n+3 = G.order + m+n := by
    unfold filled
    rw [mass_add,mass_add,mass_single,mass_single]
    have := balance p m n; omega
  apply Nat.le_antisymm
  · apply piRooted_le_of_upper
    intro B u; apply Classical.byContradiction; intro loss
    have l := safe p loss
    have k : legal E aX aY aJ (B x) (B y) := allowed.mpr (by
      intro g e; have := l.2 g e; omega)
    have := ceiling _ _ _ _ _ _ link k
    have := mass_mono G (maximal p B l)
    have := eq (B x) (B y); omega
  obtain ⟨m,n,l,t⟩ := witness _ _ _ _ link
  have := piRooted_gt_of_fail G con r 1 (avoids p m n l)
  have := eq m n; omega

#print axioms price
end Prepub.TwoFar
