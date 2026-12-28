import PrismBase
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Far
namespace Prepub.Prism
set_option maxHeartbeats 1600000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {L : Levels G r}
  {C F : Board V} {x y z : V}

def bill (d n : Nat) := if d=3 then n else if d=2 then n+n/2 else 2*n
def account (L : Levels G r) (C : Board V) := mass G (fun v => bill (L.d v) (C v))

/-- Credits at sites which will never have to send or absorb another pair.
    A previously cleared site at distance three may have other neighbours,
    but none can still hold seven. -/
def Stable (L : Levels G r) (C F : Board V) :=
  ∀ v, 0<F v → 2≤L.d v ∧ C v+F v≤2 ∧
    ∀ w, L.d w=3 → G.adj w v → (L.d v=2 → C w≤1) ∧ C w≠7

theorem accounting (L : Levels G r) (C : Board V) (e : G.adj x y) :
    account L C + bill (L.d x) (sweep C x y x) + bill (L.d y) (sweep C x y y) =
      account L (sweep C x y) + bill (L.d x) (C x) + bill (L.d y) (C y) := by
  let A v := bill (L.d v) (C v)
  let B v := bill (L.d v) (sweep C x y v)
  have a : addBoard (addBoard A (single x (B x))) (single y (B y)) =
      addBoard (addBoard B (single x (A x))) (single y (A y)) := by
    funext i
    by_cases j : i=x
    · subst i; simp [addBoard,single,ne e,Nat.add_comm]
    by_cases k : i=y
    · subst i; simp [addBoard,single,j,Nat.add_comm]
    simp [addBoard,single,j,k,A,B,sweep]
  have b := congrArg (mass G) a
  rw [mass_add,mass_add,mass_single,mass_single,mass_add,mass_add,mass_single,mass_single] at b
  exact b

theorem linear_bill (h : Denied L C) (d : 2≤L.d x) (e : G.adj x y)
    (l : L.d x=L.d y+1) (s : 2≤C x) :
    account L C ≤ account L (sweep C x y)+(2-C x%2)+(if C x=7 then 1 else 0) := by
  let A v := bill (L.d v) (C v)
  let B v := bill (L.d v) (sweep C x y v)
  have a : addBoard (addBoard A (single x (B x))) (single y (B y)) =
      addBoard (addBoard B (single x (A x))) (single y (A y)) := by
    funext i
    by_cases j : i=x
    · subst i; simp [addBoard,single,ne e,Nat.add_comm]
    by_cases k : i=y
    · subst i; simp [addBoard,single,j,Nat.add_comm]
    simp [addBoard,single,j,k,A,B,sweep]
  have b := congrArg (mass G) a
  rw [mass_add,mass_add,mass_single,mass_single,mass_add,mass_add,mass_single,mass_single] at b
  have p := h.cap x
  have q := (denied_sweep h e l).cap y
  have m : A x+A y ≤ B x+B y+(2-C x%2)+(if C x=7 then 1 else 0) := by
    have t := L.bound x
    rcases (show (L.d x=2 ∧ L.d y=1) ∨ (L.d x=3 ∧ L.d y=2) by omega) with ⟨i,j⟩|⟨i,j⟩ <;>
      simp [A,B,bill,i,j,sweep,Ne.symm (ne e)] at p q ⊢ <;> split <;> omega
  change mass G A ≤ mass G B+_+_
  omega

omit [DecidableEq V] in
theorem active_free (st : Stable L C F) (a : 2 ≤ C x) : F x=0 :=
  Nat.eq_zero_of_le_zero (Nat.le_of_not_gt (fun i => by have := (st x i).2.1; omega))

theorem clear (h : Denied L C) (st : Stable L C F)
    (d : 2≤L.d x) (e : G.adj x y) (l : L.d x=L.d y+1) (s : 2≤C x) :
    (L.d x=2 → ∀ z, L.d z=3 → C z≤1) →
    Stable L (sweep C x y) (addBoard F (single x (2-C x%2))) := by
  intro late
  have m := active_free st s
  have b := L.bound x
  have u : L.d y ≤ 2 := by omega
  have p := h.cap x
  intro v t
  by_cases i : v=x
  · subst v
    have k : C x%2 ≤ 1 := by omega
    refine ⟨d,by simp [sweep,addBoard,single,m]; omega,?_⟩
    intro w a j
    have n : w≠y := fun t => by subst w; omega
    have r : sweep C x y w=C w := by simp [sweep,n,ne j]
    rw [r]
    refine ⟨?_,fun z => by have := reverse_fire h a z j d; omega⟩
    intro z
    have f : L.d x=2 := z
    -- Only clear a layer-two site after all deep pairs have gone.
    exact late f w a
  have f : 0<F v := by simpa [addBoard,single,i] using t
  obtain ⟨a,g,j⟩ := st v f
  have n : v≠y := by
    intro eq; subst v
    have := (j x (by omega) e).1 (by omega); omega
  refine ⟨a,by simp [sweep,i,n,addBoard,single]; exact g,?_⟩
  intro w dw wv
  by_cases c : w=x
  · subst w; simp [sweep]; omega
  have r : w≠y := fun t => by subst w; omega
  simp only [sweep,c,r,↓reduceIte]; exact j w dw wv
end Prepub.Prism
