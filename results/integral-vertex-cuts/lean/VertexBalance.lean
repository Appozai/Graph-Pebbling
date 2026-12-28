import Play
import MoveTable
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.VertexCut
open Prepub.Table
variable {V : Type} [DecidableEq V] {G : Graph V} {B D X : Board V} {F : Moves V}
set_option maxHeartbeats 1500000

def inner (c : Cut G) (i : V) := !(c.b i)

def Budget (G : Graph V) (B D X : Board V) : Prop :=
  (∀ i, B i ≤ 2*X i + D i) ∧
  ∀ c : Cut G, part G (inner c) (addBoard D X) ≤
              part G (inner c) B + part G (mid G c) X

def base (B D : Board V) : Board V := fun i => (B i - D i + 1) / 2

def witness (G : Graph V) (B D : Board V) (F : Moves V) : Board V :=
  fun i => max (base B D i) (out G F i)

omit [DecidableEq V] in
theorem count_in (a : Legal G F) (c : Cut G) :
    part G (inner c) (inp G F) ≤ part G (outside G c) (out G F) := by
  let R := fun i j => if inner c j then F i j else 0
  have b : part G (inner c) (inp G F) = mass G (inp G R) := by
    apply total_congr
    intro j _
    cases e : inner c j <;> simp [R,e,inp,total_const]
  rw [b,sum_in]
  apply mass_mono
  intro i
  cases e : c.a i with
  | true =>
    have z : out G R i = 0 := by
      apply total_zero_of_all_zero
      intro j _
      by_cases b : 0 < F i j
      · have := c.closed i j e (.inr (a i j b))
        simp [R,inner,this]
      simp [R,show F i j = 0 by omega]
    simp [z]
  | false =>
    simp only [outside,e,Bool.not_false,↓reduceIte]
    apply total_le_total
    intro j _
    unfold R; split <;> omega

omit [DecidableEq V] in
theorem balance (p : Pays G F B D) (i : V) :
    B i ≤ 2*witness G B D F i + D i ∧
    D i + witness G B D F i + out G F i ≤ B i + inp G F i := by
  have := p i
  unfold witness base
  omega

omit [DecidableEq V] in
theorem from_table (a : Legal G F) (p : Pays G F B D) : Budget G B D (witness G B D F) := by
  refine ⟨fun i => (balance p i).1,?_⟩
  intro c
  have u : part G (inner c) (addBoard D (witness G B D F)) + part G (inner c) (out G F) ≤
      part G (inner c) B + part G (inner c) (inp G F) := by
    unfold part mass
    rw [← total_add,← total_add]
    apply total_le_total
    intro i _
    cases e : inner c i <;> simp [addBoard,(balance p i).2]
  have v : part G (outside G c) (out G F) ≤
      part G (inner c) (out G F) + part G (mid G c) (witness G B D F) := by
    unfold part mass
    rw [← total_add]
    apply total_le_total
    intro i _
    cases e : c.a i <;> cases f : c.b i <;> simp [outside,mid,inner,witness,e,f] <;> omega
  have := count_in a c
  omega

theorem necessary (w : CoversDist G B D) : ∃ X, Budget G B D X := by
  obtain ⟨E,r,e⟩ := w
  obtain ⟨F,a,p⟩ := record r
  have m : Pays G F B D := by
    intro i
    have := p i
    have := e i
    omega
  exact ⟨_,from_table a m⟩

omit [DecidableEq V] in
theorem whole (h : Budget G B D X) : mass G D + mass G X ≤ mass G B := by
  have z : mass G (fun _ => 0) = 0 := total_zero_of_all_zero (by simp)
  have i := h.2 ⟨fun _ => false,fun _ => false,by simp⟩
  simpa [part,inner,mid,z,mass_add] using i

end Prepub.VertexCut
