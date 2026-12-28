import Routing
import ZeroLift
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
namespace Prepub.CrossingCut
variable {V : Type} [DecidableEq V] {G : Graph V} {B E T : Board V} {x y : V} {k : Nat}
set_option maxHeartbeats 1600000

def rems (B : Board V) : Board V := fun v => B v % 2

def load (c : Cut G) (T : Board V) := part G (outside G c) T
def bound (c : Cut G) (B : Board V) :=
  load c (halfFloor B) + part G (mid G c) (rems B)

def Fits (G : Graph V) (B T : Board V) (k : Nat) :=
  ∀ c : Cut G, load c T ≤ bound c B + k

def Supplied (G : Graph V) (B T : Board V) (k : Nat) :=
  ∃ E Z, ZeroLossReach G B E ∧ mass G Z ≤ k ∧ leBoard T (addBoard (halfFloor E) Z)

omit [DecidableEq V] in
theorem load_add (c : Cut G) (D F : Board V) :
    load c (addBoard D F) = load c D + load c F := by
  unfold load part mass; rw [← total_add]
  apply total_congr
  intro i _
  unfold addBoard; split <;> simp

omit [DecidableEq V] in
theorem load_le (c : Cut G) (D : Board V) : load c D ≤ mass G D := by
  apply mass_mono
  intro z; dsimp only; split <;> omega

omit [DecidableEq V] in
theorem load_mono (c : Cut G) (l : leBoard T B) : load c T ≤ load c B := by
  apply mass_mono
  intro z; have := l z; dsimp only; split <;> omega

omit [DecidableEq V] in
theorem all_sites (h : Fits G B T k) : mass G T ≤ mass G (halfFloor B) + k := by
  have z : mass G (fun _ => 0) = 0 := total_zero_of_all_zero (by simp)
  have a := h ⟨fun _ => false,fun _ => false,by simp⟩
  simpa [load,bound,part,outside,mid,z] using a

omit [DecidableEq V] in
theorem merge (c d : Cut G) (T : Board V) :
    load (unionCut G c d) T + load (interCut G c d) T = load c T + load d T := by
  unfold load part mass; rw [← total_add,← total_add]
  apply total_congr
  intro z _
  cases i : c.a z <;> cases j : d.a z <;> simp [outside,unionCut,interCut,i,j]

omit [DecidableEq V] in
theorem diminish (c d : Cut G) (B : Board V) :
    bound (unionCut G c d) B + bound (interCut G c d) B ≤ bound c B + bound d B := by
  have z : mass G (fun _ => 0) = 0 := total_zero_of_all_zero (by simp)
  simpa [cap,bound,load,part,z] using submod G (halfFloor B) (rems B) (fun _ => 0) c d

/-- Exact loss at a cut. A source on its counted side loses one unit
unless the destination is in the interior of that same side. -/
theorem flux (c : Cut G) (a : G.adj x y) (hx : 2 ≤ B x) (hy : B y % 2 = 1)
    (u : E x + 2 = B x) (v : E y = B y + 1)
    (w : ∀ i, i ≠ x → i ≠ y → E i = B i) :
    bound c E + (if c.a x = false ∧ c.b y = true then 1 else 0) = bound c B := by
  have n : x ≠ y := fun e => G.irrefl _ (e ▸ a)
  have q : halfFloor E = addBoard (decAt (halfFloor B) x) (single y 1) := by
    funext i
    by_cases h : i=x
    · subst i; simp [halfFloor,addBoard,decAt,single,n]; omega
    by_cases l : i=y
    · subst i; simp [halfFloor,addBoard,decAt,single,Ne.symm n]; omega
    simp [halfFloor,addBoard,decAt,single,h,l,w i h l]
  have s : rems E = decAt (rems B) y := by
    funext i
    by_cases h : i=x
    · subst i; simp [rems,decAt,n]; omega
    by_cases l : i=y
    · subst i; simp [rems,decAt]; omega
    simp [rems,decAt,l,w i h l]
  have i := part_dec G (outside G c) (x:=x) (C:=halfFloor B) (by unfold halfFloor; omega)
  have j := part_dec G (mid G c) (x:=y) (C:=rems B) (by unfold rems; omega)
  unfold bound load
  rw [q,s,part_inc]
  have p := fun hx => c.closed x y hx (.inr a)
  have t := fun hy => c.closed y y hy (.inl rfl)
  cases f : c.a x <;> cases g : c.a y <;> cases h : c.b y <;>
    simp [outside,mid,f,g,h] at i j p t ⊢ <;> omega

theorem limit (h : ZeroLossReach G B E) (c : Cut G) : bound c E ≤ bound c B := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ s ih =>
    obtain ⟨_,_,a,l,o,u,v,w⟩ := s
    have := flux c a l o u v w
    omega

theorem necessary (h : Supplied G B T k) : Fits G B T k := by
  obtain ⟨D,Z,path,size,dom⟩ := h
  intro c
  have a := load_mono c dom
  rw [load_add] at a
  have b := limit path c
  have d := load_le c Z
  unfold bound at *
  omega
end Prepub.CrossingCut
