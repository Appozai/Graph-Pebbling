import PebblingCore
open GraphPebbling.Core

namespace Prepub
variable {V : Type} [DecidableEq V] {G : Graph V}

/-- A static site tariff bounds every incoming gain and every outgoing cost. -/
theorem tariff (G : Graph V) (f : V → Nat → Nat) (cost : V → Nat)
    (edge : ∀ u v, G.adj u v → ∀ j, f v (j+1) ≤ f v j + cost u)
    (pay : ∀ u j, f u j + cost u ≤ f u (j+2))
    {A B : Board V} (h : Reach G A B) :
    total G.verts (fun x => f x (B x)) ≤ total G.verts (fun x => f x (A x)) := by
  induction h with
  | refl => exact Nat.le_refl _
  | @tail Y Z _ hs ih =>
    apply Nat.le_trans _ ih
    obtain ⟨u,v,e,_,hu,hv,ho⟩ := hs
    have ne : u ≠ v := fun h => G.irrefl u (h ▸ e)
    have aux : leBoard
        (addBoard (fun x => f x (Z x)) (single u (cost u)))
        (addBoard (fun x => f x (Y x)) (single v (cost u))) := by
      intro x
      by_cases a : x = u
      · subst x; simp [addBoard,single,ne,← hu, pay]
      by_cases b : x = v
      · subst x; simp [addBoard,single,a,hv,edge u v e]
      simp [addBoard,single,a,b,ho x a b]
    have k := mass_mono G aux
    rw [mass_add,mass_add,mass_single,mass_single] at k
    exact Nat.le_of_add_le_add_right k

def sweep (B : Board V) (u v : V) : Board V :=
  fun x => if x = u then B u % 2 else if x = v then B v + B u / 2 else B x

theorem sweep_reach (B : Board V) {u v : V} (e : G.adj u v) :
    Reach G B (sweep B u v) := by
  have ne : u ≠ v := fun h => G.irrefl u (h ▸ e)
  let D := fun x => if x = u then B u % 2 else B x
  have a : B = addBoard D (single u (2 * (B u / 2))) := by
    funext x; simp only [D,addBoard,single]; split <;> first | subst x; omega | omega
  have b : sweep B u v = addBoard D (single v (B u / 2)) := by
    funext x; by_cases hx : x = u
    · subst x; simp [D,sweep,addBoard,single,ne]
    simp only [D,sweep,addBoard,single,hx,↓reduceIte]; split
    · subst x; rfl
    · omega
  rw [b]; conv => lhs; rw [a]
  exact reach_add_left G D (reach_edge_push G e _)

end Prepub
