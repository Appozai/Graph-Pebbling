import GateResult
import SevenSwitch
import SevenParity
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenBridge
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}
open TenAtoms TenCross
variable {m a k n : Nat} {A C : V → Prop}


def clearPile (B : Board V) (v : V) : Board V := fun u => if u = v then 0 else B u
def Blocked (G : Graph V) (r : V) (B : Board V) (v : V) : Prop :=
  v ≠ r ∧ B v % 2 = 0 ∧ ¬ Solves G (clearPile B v) v

variable {f : Arcs V}

-- The first violation of the original balances has only solvent predecessors.
theorem first_bad (src : Sourced G f) (P : V → Prop) (h : P x) :
    ∃ v, P v ∧ ∀ u, PathTo f u v → ¬ P u := by
  obtain ⟨v,p,lo⟩ := TenAtoms.least P (fun b => sites G (fun a => PathTo f a b)) x h
  refine ⟨v,p,?_⟩
  intro u uv pu
  have inc : sites G (fun a => PathTo f a u) ≤ sites G (fun a => PathTo f a v ∧ a ≠ u) := by
    apply sites_mono
    intro a au
    exact ⟨au.trans uv, fun e => PathTo.irrefl src (e ▸ au : PathTo f u u)⟩
  have drop := sites_drop (G:=G) (a:=u) (p:=fun a => PathTo f a v) uv
  have l := lo u pu
  omega

-- An arrival whose strict predecessors are affordable works even after
-- deleting the entire receiving pile, including any of its earlier moves.
theorem outside (src : Sourced G f) (edge : ∀ a b, 0 < f a b → G.adj a b)
    (pos : 0 < into G f v)
    (paid : ∀ u, PathTo f u v → 2*outOf G f u ≤ B u + into G f u) :
    Solves G (clearPile B v) v := by
  classical
  let t : Arcs V := fun a b => if PathTo f a v then f a b else 0
  have le : ∀ a b, t a b ≤ f a b := by intro a b; unfold t; split <;> omega
  have src' : Sourced G t := fun g l => src g (fun a b => Nat.le_trans (l a b) (le a b))
  have inc (u : V) (h : u = v ∨ PathTo f u v) : into G t u = into G f u := by
    apply total_congr
    intro a _
    by_cases pos : 0 < f a u
    · have path : PathTo f a v := by
        rcases h with e|path
        · subst u; exact .edge pos
        exact .step pos path
      simp [t,path]
    have := le a u
    omega
  apply flow_solves _ src'
  refine ⟨fun a b p => edge a b (Nat.lt_of_lt_of_le p (le a b)),?_,?_,?_⟩
  · intro b
    simp [t,show ¬ PathTo f v v from PathTo.irrefl src]
  · rw [inc v (.inl rfl)]; omega
  intro u ne
  by_cases uv : PathTo f u v
  · have out : outOf G t u = outOf G f u := total_congr fun _ _ => ite_eq_left uv
    rw [inc u (.inr uv),out,clearPile,ite_eq_right ne]
    exact paid u uv
  have zero : outOf G t u = 0 := total_zero_of_all_zero fun _ _ => ite_eq_right uv
  rw [zero]; omega

theorem remove_padding (win : Solves G (topUp B (Blocked G r B)) r) : Solves G B r := by
  classical
  obtain ⟨f,fl,src⟩ := sourced_flow win
  have paid (u : V) : 2 * outOf G f u ≤ topUp B (Blocked G r B) u + into G f u := by
    by_cases e : u = r
    · subst u
      have z : outOf G f r = 0 := total_zero_of_all_zero fun b _ => fl.stop b
      rw [z]; omega
    exact fl.bal u e
  apply flow_solves _ src
  refine ⟨fl.adj,fl.stop,?_,?_⟩
  · have z : ¬ Blocked G r B r := fun h => h.1 rfl
    simpa [topUp,z] using fl.hit
  intro x _
  apply Classical.byContradiction
  intro bad
  obtain ⟨v,h,first⟩ := first_bad src (fun u => ¬ 2*outOf G f u ≤ B u + into G f u) bad
  have big := paid v
  by_cases b : Blocked G r B v
  · rw [topUp,ite_eq_left b] at big
    have even := b.2.1
    exact b.2.2 (outside src fl.adj (by omega) fun u p => Classical.byContradiction (first u p))
  rw [topUp,ite_eq_right b] at big
  exact h big

end TenBridge
#print axioms TenBridge.first_bad
#print axioms TenBridge.outside
#print axioms TenBridge.remove_padding
