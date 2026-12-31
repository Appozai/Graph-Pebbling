import PrismPrice
import ZeroLoss
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Far Prepub.Prism
open Prepub.TwoFar (mark count positive)
namespace Prepub.Ten
set_option maxHeartbeats 1700000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {L : Levels G r}
  {B C : Board V} {x y z u v w g : V}

abbrev NoTen (L : Levels G r) (C : Board V) := Under L C 10

omit [DecidableEq V] in
theorem NoTen.block (h : NoTen L C) : Blocked L C := fun A sub l => h A sub (by omega)

def reserve (C : Board V) (x _z w : V) := addBoard (fun i => if i=x then C i-4 else C i) (single w 1)

theorem NoTen.reserve (h : NoTen L C) (dx : L.d x=3) (b : 4≤C x)
    (e : G.adj x z) (f : G.adj z w) (dw : L.d w=2) :
    Blocked L (Ten.reserve C x z w) := by
  intro A l p a
  let F := addBoard (decAt A w) (single x 4)
  by_cases t : A w=0
  · apply h A _ (by omega) a
    intro i; have := l i
    by_cases v : i=w
    · subst i; omega
    simp [Ten.reserve,addBoard,single,v] at this; split at this <;> omega
  have n : x≠w := fun q => by subst w; omega
  have r := restore (show 1≤A w by omega)
  have q : leBoard F C := by
    intro i; have := l i
    by_cases j : i=x
    · subst i; simp [Ten.reserve,F,addBoard,single,n,decAt] at *; omega
    by_cases k : i=w
    · subst i; simp [Ten.reserve,F,addBoard,single,j,decAt] at *; omega
    simp [Ten.reserve,F,addBoard,single,j,k,decAt] at *; omega
  have small : price3 L F≤10 := by
    have k := price_add L (decAt A w) (single w 1)
    rw [r,price_single] at k
    unfold F; rw [price_add,price_single]; simp [cost3,dw,dx] at k ⊢; omega
  have k := send (parcel e 2) f (k:=1) (by decide)
  obtain ⟨D,j,o⟩ := delivers_iff_coversDist_single.mp k
  have m : leBoard A (addBoard (decAt A w) D) := by
    conv => lhs; rw [←r]
    exact fun i => Nat.add_le_add_left (o i) _
  obtain ⟨Y,s,l⟩ := delivers_mono G m a
  exact h _ q small ⟨Y,reach_trans (reach_add_left G _ j) s,l⟩

def site (L : Levels G r) (B : Board V) (u : V) := L.d u=2 ∧ 2≤B u
structure Caps (L : Levels G r) (B : Board V) : Prop where
  mid : ∀ i, L.d i=2 → B i≤3
  gate : ∀ i, L.d i=1 → B i≤1
  free : ∀ i g, site L B i → G.adj i g → L.d g=1 → B g=0
  split : ∀ i j g, site L B i → site L B j → G.adj i g → G.adj j g → L.d g=1 → i=j

theorem caps (h : Blocked L B) : Caps L B := by
  constructor
  · intro i d; have := pilecap h i; rw [d] at this; omega
  · intro i d; have := pilecap h i; rw [d] at this; omega
  · intro i g m a b
    have t := pilecap (blocked_sweep h a (by have := m.1; omega)) g
    simp [b,sweep,Ne.symm (ne a)] at t; have := m.2; omega
  intro i j g m k a b d
  apply Classical.byContradiction; intro n
  have t := pilecap (blocked_sweep (blocked_sweep h a (by have := m.1; omega))
    b (by have := k.1; omega)) g
  simp [d,sweep,Ne.symm (ne a),Ne.symm (ne b),Ne.symm n,ne b] at t
  have := m.2; have := k.2; omega
end Prepub.Ten
