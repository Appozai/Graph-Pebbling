import SevenBarrier

/-! # Two layers of empty sites stop three pairs
    The sites carry a layer number: 1 the start, 2 the first gates, 3 the part between, 4 the second gates,
    0 everything else. The start only leads to the first gates, and what lies before the second gates only
    leads to the second gates. `two_layers`: if all gates are empty and the start holds three pairs, no
    pebble gets past the second gates. `price_layers`: so under the price hypothesis the two layers together
    have more than (even sites) + 6 - (pairs) sites. Any graph, any distance, no cost hypothesis. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

/-- What `n` pebbles in layer `k` are worth. -/
def gateWorth (k n : Nat) : Nat :=
  if k = 1 then n / 2 else if k = 2 then n else if k = 3 then 2 * (n / 2) else if k = 4 then 2 * n else 0

theorem two_layers {L : Board V} (k : V → Nat) (kr : k r = 0) (hr : L r = 0)
    (one : ∀ u v, G.adj u v → k u = 1 → k v = 1 ∨ k v = 2)
    (mid : ∀ u v, G.adj u v → k u = 2 ∨ k u = 3 → k v = 1 ∨ k v = 2 ∨ k v = 3 ∨ k v = 4)
    (cap : ∀ v, k v ≤ 4) (out : ∀ v, k v = 0 → L v ≤ 1)
    (start : total G.verts (fun v => gateWorth (k v) (L v)) ≤ 3) : ¬ Solves G L r := by
  have main : ∀ E, Reach G L E →
      total G.verts (fun v => gateWorth (k v) (E v)) ≤ 3 ∧ ∀ v, k v = 0 → E v = L v := by
    intro E w
    induction w with
    | refl => exact ⟨start,fun _ _ => rfl⟩
    | @tail D E _ s ih =>
      obtain ⟨le,same⟩ := ih
      obtain ⟨x,y,xy,two,ex,ey,rest⟩ := s
      have ne : x ≠ y := fun e => G.irrefl _ (e ▸ xy)
      have at_x : gateWorth (k x) (D x) ≤ 3 :=
        Nat.le_trans (le_total_of_mem (f := fun v => gateWorth (k v) (D v)) (G.complete x)) le
      have kx0 : k x ≠ 0 := fun h => by have := same x h; have := out x h; omega
      have kx4 : k x ≠ 4 := fun h => by
        have : gateWorth (k x) (D x) = 2 * D x := by rw [h]; rfl
        omega
      have ky0 : k y ≠ 0 := fun h => by
        have := cap x
        by_cases h1 : k x = 1
        · have := one x y xy h1; omega
        · have := mid x y xy (by omega); omega
      -- the move costs `a` at `x` and brings at most `a` at `y`
      obtain ⟨a,lose,gain⟩ : ∃ a, gateWorth (k x) (E x) + a ≤ gateWorth (k x) (D x) ∧
          gateWorth (k y) (E y) ≤ gateWorth (k y) (D y) + a := by
        have cx := cap x; have cy := cap y
        by_cases h1 : k x = 1
        · have hy := one x y xy h1
          refine ⟨1,?_,?_⟩
          · simp only [gateWorth,h1,if_true]; omega
          · rcases hy with h | h <;> simp only [gateWorth,h,if_true,if_false,ey] <;> (try simp) <;> omega
        · have hy := mid x y xy (by omega)
          refine ⟨2,?_,?_⟩
          · have : k x = 2 ∨ k x = 3 := by omega
            rcases this with h | h <;> simp only [gateWorth,h,if_true,if_false,ex] <;> (try simp) <;> omega
          · rcases hy with h | h | h | h <;> simp only [gateWorth,h,if_true,if_false,ey] <;> (try simp) <;> omega
      refine ⟨?_,fun v h => ?_⟩
      · have t : total G.verts (fun v => gateWorth (k v) (E v)) + total G.verts (single x a) ≤
            total G.verts (fun v => gateWorth (k v) (D v)) + total G.verts (single y a) := by
          rw [← total_add,← total_add]
          refine total_le_total fun v _ => ?_
          by_cases e1 : v = x
          · subst e1; simp only [single,if_true,if_neg ne]; omega
          · by_cases e2 : v = y
            · subst e2; simp only [single,if_true,if_neg e1]; omega
            · rw [rest v e1 e2]; simp only [single,if_neg e1,if_neg e2]; omega
        have m1 : total G.verts (single x a) = a := mass_single G x a
        have m2 : total G.verts (single y a) = a := mass_single G y a
        omega
      · have a1 : v ≠ x := fun e => kx0 (e ▸ h)
        have a2 : v ≠ y := fun e => ky0 (e ▸ h)
        rw [rest v a1 a2]; exact same v h
  intro ⟨E,w,l⟩
  have := (main E w).2 r kr
  omega

/-- **The price opens every pair of layers.** -/
theorem price_layers {C : Board V} (all : Priced G r C) (k : V → Nat) (kr : k r = 0) {x : V} (kx : k x = 1)
    (one : ∀ u v, G.adj u v → k u = 1 → k v = 1 ∨ k v = 2)
    (mid : ∀ u v, G.adj u v → k u = 2 ∨ k u = 3 → k v = 1 ∨ k v = 2 ∨ k v = 3 ∨ k v = 4)
    (cap : ∀ v, k v ≤ 4) :
    evenCount G C + 6 < sites G (fun v => k v = 2 ∨ k v = 4) + pairSum G C := by
  classical
  apply Classical.byContradiction
  intro few
  have rx : r ≠ x := fun e => by rw [e] at kr; omega
  let Y : V → Prop := fun v => v = r ∨ k v = 2 ∨ k v = 4
  have sY : sites G Y = 1 + sites G (fun v => k v = 2 ∨ k v = 4) := by
    rw [sites_drop (p := Y) (a := r) (Or.inl rfl)]
    congr 1
    exact Nat.le_antisymm (sites_mono fun v h => h.1.resolve_left h.2)
      (sites_mono fun v h => ⟨Or.inr h,fun e => by rw [e] at h; omega⟩)
  have win := barrier (r := r) all (single x 3) Y (by rw [mass_single,sY]; omega)
  refine two_layers k kr ?_ one mid cap (fun v h => ?_) ?_ win
  · simp only [Y,single,if_neg rx]; simp
  · have : v ≠ x := fun e => by rw [e] at h; omega
    simp only [single,if_neg this]; split <;> omega
  · refine Nat.le_trans (total_le_total (g := single x 3) fun v _ => ?_) (Nat.le_of_eq (mass_single G x 3))
    by_cases e : v = x
    · subst e
      have : ¬ Y v := fun h => by rcases h with h | h; exact rx h.symm; omega
      simp only [gateWorth,kx,single,if_true,if_neg this]; omega
    · simp only [single,if_neg e]
      by_cases y : Y v
      · simp [gateWorth,y]
      · have a : k v ≠ 2 := fun h => y (Or.inr (Or.inl h))
        have b : k v ≠ 4 := fun h => y (Or.inr (Or.inr h))
        simp only [gateWorth,if_neg a,if_neg b,if_neg y]; split <;> (try split) <;> omega
end Seven
#print axioms Seven.two_layers
#print axioms Seven.price_layers
