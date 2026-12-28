import SevenCan

/-! # Potentials that bar a win
    Every site gets a code from 0 to 6: a pile of `n` is worth `0, n/2, n, 2(n/2), 2n, 4(n/2), 4n`. If along every edge out of a
    region the pebble that arrives is worth no more than the two that leave, the total worth does not grow, so a site just
    outside the region stays below two pebbles when two pebbles on it would be worth more than the start. `guard` runs any
    number of such codings at once. Any graph. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

def wo : Nat → Nat → Nat
  | 0, _ => 0
  | 1, n => n / 2
  | 2, n => n
  | 3, n => 2 * (n / 2)
  | 4, n => 2 * n
  | 5, n => 4 * (n / 2)
  | _, n => 4 * n

/-- Worth of one arriving pebble, at most. -/
def gain : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | 5 => 4
  | _ => 4

/-- Worth of two leaving pebbles. -/
def loss : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 4
  | 5 => 4
  | _ => 8

theorem wo_up (k n : Nat) : wo k (n + 1) ≤ wo k n + gain k := by
  unfold wo gain; split <;> simp <;> omega
theorem wo_down (k n : Nat) (h : 2 ≤ n) : wo k (n - 2) + loss k ≤ wo k n := by
  unfold wo loss; split <;> simp <;> omega
theorem wo_mono (k : Nat) {m n : Nat} (h : m ≤ n) : wo k m ≤ wo k n := by
  unfold wo; split <;> omega

theorem total_two {f f' : V → Nat} {x y : V} (ne : x ≠ y) (h : ∀ v, v ≠ x → v ≠ y → f' v = f v) (le : f' x + f' y ≤ f x + f y) :
    total G.verts f' ≤ total G.verts f := by
  have t : ∀ (z : V) c, total G.verts (fun v => if v = z then c else 0) = c := fun z c => total_ite_eq G.nodup (G.complete z) c
  have a := total_add G.verts (fun v => f' v + if v = x then f x else 0) (fun v => if v = y then f y else 0)
  have b := total_add G.verts (fun v => f v + if v = x then f' x else 0) (fun v => if v = y then f' y else 0)
  have a' := total_add G.verts f' (fun v => if v = x then f x else 0)
  have b' := total_add G.verts f (fun v => if v = x then f' x else 0)
  have t₁ := t x (f x); have t₂ := t x (f' x); have t₃ := t y (f y); have t₄ := t y (f' y)
  have : total G.verts (fun v => (f' v + if v = x then f x else 0) + if v = y then f y else 0) =
      total G.verts (fun v => (f v + if v = x then f' x else 0) + if v = y then f' y else 0) := total_congr fun v _ => by
    by_cases vx : v = x
    · subst vx; simp only [if_true,if_neg ne]; omega
    · by_cases vy : v = y
      · subst vy; simp only [if_true,if_neg vx]; omega
      · simp only [if_neg vx,if_neg vy,h v vx vy]
  omega

/-- **Guard.** -/
theorem guard {ι : Type} {W : V → Prop} {k : ι → V → Nat} {N : ι → Nat} {L : Board V}
    (edge : ∀ i x y, W x → G.adj x y → gain (k i y) ≤ loss (k i x))
    (exit : ∀ x y, W x → G.adj x y → ¬ W y → y ≠ r ∧ ∃ i, N i < wo (k i y) 2)
    (start : ∀ i, total G.verts (fun v => wo (k i v) (L v)) ≤ N i) (out : ∀ v, ¬ W v → L v ≤ 1) (wr : ¬ W r) (r0 : L r = 0) :
    ¬ Solves G L r := by
  have main : ∀ E, Reach G L E → (∀ i, total G.verts (fun v => wo (k i v) (E v)) ≤ N i) ∧ (∀ v, ¬ W v → E v ≤ 1) ∧ E r = 0 := by
    intro E w
    induction w with
    | refl => exact ⟨start,out,r0⟩
    | @tail D E _ s ih =>
      obtain ⟨pot,low,root⟩ := ih
      obtain ⟨x,y,xy,two,ex,ey,rest⟩ := s
      have ne : x ≠ y := fun e => G.irrefl _ (e ▸ xy)
      have Wx : W x := Classical.byContradiction fun h => by have := low x h; omega
      have pot' : ∀ i, total G.verts (fun v => wo (k i v) (E v)) ≤ N i := fun i => by
        refine Nat.le_trans (total_two (x := x) (y := y) ne (fun v a b => by simp only [rest v a b]) ?_) (pot i)
        have e₁ : E x = D x - 2 := by omega
        have a := wo_down (k i x) (D x) two
        have b := wo_up (k i y) (D y)
        have c := edge i x y Wx xy
        simp only [e₁,ey]; omega
      refine ⟨pot',fun v h => ?_,?_⟩
      · by_cases vy : v = y
        · subst vy
          obtain ⟨_,i,big⟩ := exit x v Wx xy h
          refine Classical.byContradiction fun n => ?_
          have a := pot' i
          have b : wo (k i v) (E v) ≤ total G.verts (fun v => wo (k i v) (E v)) :=
            le_total_of_mem (f := fun v => wo (k i v) (E v)) (G.complete v)
          have c := wo_mono (k i v) (show 2 ≤ E v by omega)
          omega
        · have vx : v ≠ x := fun e => h (e ▸ Wx)
          rw [rest v vx vy]; exact low v h
      · by_cases ry : r = y
        · exact absurd ry.symm (exit x y Wx xy (ry ▸ wr)).1
        · have rx : r ≠ x := fun e => wr (e ▸ Wx)
          rw [rest r rx ry]; exact root
  rintro ⟨E,w,h⟩
  have := (main E w).2.2
  omega

/-- Three pairs on one site win against the root and any four more even sites. -/
def Pay (G : Graph V) (r : V) : Prop := ∀ a y₁ y₂ y₃ y₄ : V,
  Solves G (fun v => (if v = r ∨ v = y₁ ∨ v = y₂ ∨ v = y₃ ∨ v = y₄ then 0 else 1) + if v = a then 6 else 0) r

theorem start_le {f : V → Nat} {a b c : V} {n m l N : Nat} (h : ∀ v, f v ≤ (if v = a then n else 0) + (if v = b then m else 0) +
    (if v = c then l else 0)) (e : n + m + l ≤ N) : total G.verts f ≤ N := by
  have t : ∀ (z : V) c, total G.verts (fun v => if v = z then c else 0) = c := fun z c => total_ite_eq G.nodup (G.complete z) c
  refine Nat.le_trans (total_le_total fun v _ => h v) ?_
  rw [total_add,total_add,t,t,t]; exact e
end Seven
#print axioms Seven.guard
