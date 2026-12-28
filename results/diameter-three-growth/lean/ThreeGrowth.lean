import ThreeUpper
import ThreeLower
open GraphPebbling.Core
namespace TriGrowth

/-- Telescoping in contrapositive form, independent of the graph. -/
theorem jump {f : Nat → Nat} {n : Nat} (h : f 1 + 8*n < f (n+1)) :
    ∃ t, 1 ≤ t ∧ t ≤ n ∧ f t + 9 ≤ f (t+1) := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    by_cases big : f (n+1) + 9 ≤ f (n+1+1)
    · exact ⟨n+1,by omega,Nat.le_refl _,big⟩
    obtain ⟨t,h1,h2,h3⟩ := ih (by omega)
    exact ⟨t,h1,by omega,h3⟩

theorem family {k : Nat} (hk : 1 ≤ k) :
    HasDiam (TkGraph k) 3 ∧ (TkGraph k).order = 4*k+2 ∧
      piK (TkGraph k) (connected hk) 1 ≤ 4*k+57 ∧
      7*k < piK (TkGraph k) (connected hk) (k/3+1) :=
  ⟨diameter hk,TkGraph_order k,upper hk,lower hk⟩

theorem concrete :
    let G := TkGraph 171
    let hc := connected (k:=171) (by decide)
    G.order = 686 ∧ HasDiam G 3 ∧
    piK G hc 1 ≤ 741 ∧ 1198 ≤ piK G hc 58 ∧
    piK G hc 1 + 8*57 < piK G hc 58 ∧
    ∃ t, 1 ≤ t ∧ t ≤ 57 ∧ piK G hc t + 9 ≤ piK G hc (t+1) := by
  let hk : 1 ≤ 171 := by decide
  have h : piK (TkGraph 171) (connected hk) 1 + 8*57 <
      piK (TkGraph 171) (connected hk) 58 := by
    have a : piK (TkGraph 171) (connected hk) 1 ≤ 741 := upper hk
    have b : 1198 ≤ piK (TkGraph 171) (connected hk) 58 := lower hk
    omega
  exact ⟨TkGraph_order _,diameter hk,upper hk,lower hk,h,jump (n:=57) h⟩

theorem unbounded (R : Nat) :
    ∃ (V : Type) (_ : DecidableEq V) (G : Graph V) (hc : Connected G) (t : Nat),
      HasDiam G 3 ∧ 1 ≤ t ∧ piK G hc 1 + 8*(t-1) + R < piK G hc t := by
  let k := 3*(57+R)
  have hk : 1 ≤ k := by unfold k; omega
  refine ⟨TkVert k,inferInstance,TkGraph k,connected hk,k/3+1,diameter hk,by omega,?_⟩
  have a := upper hk
  have b := lower hk
  have e : k = 3*(57+R) := rfl
  omega

def Increment : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (hc : Connected G), HasDiam G 3 →
    ∀ t : Nat, 1 ≤ t → piK G hc (t+1) ≤ piK G hc t + 8

def Affine : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (hc : Connected G), HasDiam G 3 →
    ∀ t : Nat, 1 ≤ t → piK G hc t ≤ piK G hc 1 + 8*(t-1)

theorem refutes_increment : ¬ Increment := by
  intro h
  obtain ⟨_,hd,_,_,_,t,ht,_,big⟩ := concrete
  have := h _ _ (connected (k:=171) (by decide)) hd t ht
  omega

theorem refutes_affine : ¬ Affine := by
  intro h
  obtain ⟨V,inst,G,hc,t,d,p,b⟩ := unbounded 0
  have := h V G hc d t p
  omega
end TriGrowth
