import GateRowPrice
open GraphPebbling.Core GraphPebbling.PaperD
namespace Prepub.GateRow
open Diagonal Charge
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {G : Graph V} {H : Graph W} {r x z : V} {s i j : W}
  {C D : Board (V × W)} {U Y : Board W} {F : V → Bool}

/-- A nonnegative integer strategy. The first step from its center
    is allowed the full weight, and later steps cost a factor of two. -/
structure Strategy (G : Graph V) (r : V) where
  hub : V
  near : Near G hub r
  w : Board V
  cap : ∀ x, w x ≤ w hub
  up : ∀ x, 0 < w x → ¬ Near G x hub → ∃ y, G.adj x y ∧ 2*w x ≤ w y

def value (G : Graph V) (H : Graph W) (w : Board V) (C : Board (V × W)) :=
  mass (Strong G H) (fun v => w v.1 * C v)

theorem append (G : Graph V) (H : Graph W) (w : Board V) (C : Board (V × W))
    (v : V × W) (k : Nat) :
    value G H w (addBoard (single v k) C) = w v.1 * k + value G H w C := by
  have u : (fun a : V × W => w a.1 * addBoard (single v k) C a) =
      addBoard (single v (w v.1 * k)) (fun a => w a.1 * C a) := by
    funext a; by_cases l : a=v <;> simp [addBoard,single,l,Nat.mul_add]
  unfold value
  rw [u,mass_add,mass_single]

variable (T : Strategy G r)

def Quiet (T : Strategy G r) (C : Board (V × W)) :=
  ∀ x i, 0 < T.w x → ¬ Near G x T.hub → C (x,i) ≤ 1

theorem settle (bad : Miss (Strong G H) C (r,s)) :
    ∃ D, Miss (Strong G H) D (r,s) ∧ Quiet T D ∧ value G H T.w C ≤ value G H T.w D := by
  induction hn : mass (Strong G H) C using Nat.strongRecOn generalizing C with
  | ind n ih =>
    by_cases m : ∃ x i, 0 < T.w x ∧ ¬ Near G x T.hub ∧ 2 ≤ C (x,i)
    · obtain ⟨x,i,u,e,p⟩ := m
      obtain ⟨y,k,t⟩ := T.up x u e
      obtain ⟨A,rfl⟩ := extract p
      have a := aim k (show Near H i i from .inl rfl) bad
      rw [mass_add,mass_single] at hn
      obtain ⟨D,l,d,w⟩ := ih _ (show mass (Strong G H) (addBoard (single (y,i) 1) A) < n by
        rw [mass_add,mass_single];omega) a rfl
      refine ⟨D,l,d, Nat.le_trans ?_ w⟩
      rw [append,append]; simp only [Nat.mul_one,Nat.mul_two]; omega
    exact ⟨C,bad,fun x i h e => Nat.le_of_not_gt (fun q => m ⟨x,i,h,e,q⟩),Nat.le_refl _⟩

noncomputable def around (T : Strategy G r) (x : V) : Bool :=
  @decide (G.adj x T.hub) (Classical.propDecidable _)

theorem column (a : Quiet T C) (i : W) :
    mass G (fun x => T.w x * C (x,i)) + T.w T.hub ≤
      mass G T.w + T.w T.hub * score G (around T) T.hub C i := by
  let z := T.hub
  have u : leBoard (addBoard (fun x => T.w x*C (x,i)) (single z (T.w z)))
      (addBoard T.w (fun x => T.w z * addBoard (single z (C (z,i))) (pairs G (around T) C i) x)) := by
    intro x
    by_cases h : x=z
    · subst x
      simp only [addBoard,single,↓reduceIte,Nat.mul_add]
      omega
    simp only [addBoard,single,h,↓reduceIte,Nat.add_zero,Nat.zero_add]
    by_cases e : G.adj x T.hub
    · have k : C (x,i) ≤ 1 + pairs G (around T) C i x := by
        simp [pairs,around,e];omega
      have v := Nat.mul_le_mul_left (T.w x) k
      rw [Nat.mul_add,Nat.mul_one] at v
      exact Nat.le_trans v (Nat.add_le_add_left (Nat.mul_le_mul_right _ (T.cap x)) _)
    by_cases p : 0 < T.w x
    · have := a x i p (fun k => k.elim h e)
      exact Nat.le_trans (Nat.mul_le_mul_left (T.w x) this)
        (by rw [Nat.mul_one];exact Nat.le_add_right ..)
    simp [Nat.eq_zero_of_not_pos p]
  have q := mass_mono G u
  rw [mass_add,mass_single,mass_add] at q
  have scale (B : Board V) : mass G (fun x => T.w z * B x) = T.w z * mass G B :=
    total_scale_left _ _ _
  rw [scale,mass_add,mass_single] at q
  exact q

end Prepub.GateRow
