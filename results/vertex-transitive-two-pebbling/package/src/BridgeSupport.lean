import BridgeResult
import SevenGuard
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenBridge
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}
open TenAtoms TenCross
variable {m a k n : Nat} {A C : V → Prop}


-- Local potential depends on both the initial and current pile.
def bonus (s t : Nat) := if 3 ≤ s then 2 else if t = 0 then min s 1 else max 2 t
def value (B R : Board V) : Board V := fun x => R x + bonus (B x) (R x)

theorem sender (s t : Nat) :
    bonus s t + (if 3 ≤ s then 0 else 1) ≤ bonus s (t+2) := by
  unfold bonus; split <;> (repeat' split) <;> omega

theorem receiver (s t : Nat) :
    bonus s (t+1) ≤ bonus s t + (if s = 0 then 2 else 1) := by
  unfold bonus; split <;> (repeat' split) <;> omega

theorem potential (p : Packed G B) (play : Reach G B R) :
    mass G (value B R) ≤ mass G (value B B) := by
  induction play with
  | refl => exact Nat.le_refl _
  | @tail T E _ step ih =>
    obtain ⟨u,v,uv,_,hu,hv,other⟩ := step
    refine Nat.le_trans ?_ ih
    apply Seven.total_two (diff uv)
    · intro a au av; simp [value,other a au av]
    unfold value
    rw [← hu,hv]
    have hs := sender (B u) (E u)
    have hr := receiver (B v) (T v)
    have h := fun b => p u b v uv
    split at hs <;> split at hr <;> omega

-- Every net increase in occupied vertices costs at least two moves on average.
theorem support_cost (p : Packed G B) (play : Reach G B R) :
    mass G R + 2 * supportSize G R ≤ mass G B + 2 * supportSize G B := by
  have l (T : Board V) : mass G T + 2 * supportSize G T =
      mass G (fun v => T v + 2*(if 0 < T v then 1 else 0)) := by
    rw [support_count]; unfold mass; rw [total_add,total_scale_left]
  rw [l,l]
  refine Nat.le_trans ?_ (Nat.le_trans (potential p play) ?_)
  · apply mass_mono
    intro v
    simp only [value,bonus]
    (repeat' split) <;> omega
  apply mass_mono
  intro v
  simp only [value,bonus]
  (repeat' split) <;> omega

theorem stable_six (c : Connected G) (conn : IsKConnected G k)
    (p : Packed G B) (bad : ¬ Delivers G B r 2) (six : 6 ≤ k) (zero : zeroCount G B = k)
    (money : piRooted G c r 1 + 7 ≤ mass G B) : Stable G B := by
  intro E q cost
  have fail : ¬ Delivers G E r 2 := fun ⟨D,s,h⟩ => bad ⟨D,reach_trans q s,h⟩
  have root : E r = 0 := by
    apply Nat.eq_zero_of_not_pos; intro h
    have l : leBoard (single r 1) E := by
      intro v; by_cases e : v=r <;> simp [single,e] <;> omega
    have t := cheap_forbidden c fail _ l (lone r 1)
    rw [mass_single] at t; omega
  have a := support_cost p q
  have b := support_zero_sum G B
  have d := support_zero_sum G E
  have e := mass_eq_two_pairSum_add_odd G E
  have f := odd_zero_evenPile_sum G E
  have g := piRooted_ge_order G c r
  have j := holes_of_two conn root (by omega) fail
  omega

-- One deficit bound covers all the remaining transitive degrees at least six.
theorem six_to_nine (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (deg : k + 1 = width G r) (six : 6 ≤ k) (no : ¬ HasGlobal2PP G c) :
    k ≤ 9 ∧ IsKConnected G k ∧ G.order ≤ 658 ∧
    ∃ B a, Packed G B ∧ 2*piK G c 1 + 1 ≤ mass G B + supportSize G B ∧
      ¬ Delivers G B r 2 ∧ Test G c r B a ∧ k ≤ zeroCount G B ∧
      a + zeroCount G B + (piK G c 1 - G.order) ≤ 11 ∧
      a + k + (piK G c 1 - G.order) ≤ 10 := by
  obtain ⟨hi,conn,size,B,a,p,t,f,u,low,b,_⟩ := six_up c tr d deg six no
  refine ⟨hi,conn,size,B,a,p,t,f,u,low,b,?_⟩
  by_cases more : k < zeroCount G B
  · omega
  have := piRooted_le_piK G c r 1
  have := piRooted_ge_order G c r
  have := support_zero_sum G B
  have stable := stable_six c conn p f six (by omega) (by omega)
  apply Nat.le_of_not_lt; intro large
  have h : Guard G r B := by
    refine ⟨?_,.inr stable⟩
    intro W l w
    have := u.lower W l w
    omega
  have := guard_ceiling h p (all_centers tr d)
  omega

end TenBridge
#print axioms TenBridge.potential
#print axioms TenBridge.support_cost
#print axioms TenBridge.stable_six
#print axioms TenBridge.six_to_nine
