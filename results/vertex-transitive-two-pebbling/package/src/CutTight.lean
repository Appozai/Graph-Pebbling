import CutReach
import CertNine
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext TenCross TenPeak
namespace Cut
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {B T : Board V} {r : V} {k : Nat}

theorem holes_split (hr : B r = 0) :
    sites G (Gate G r B) + sites G (Outside G r B) + 1 = zeroCount G B := by
  classical
  rw [zeros, ← sites_eq (G := G) r]
  unfold sites
  rw [← total_add, ← total_add]
  apply total_congr; intro v _
  by_cases e : v = r
  · subst e; simp [Gate, Outside, G.irrefl, hr]
  · by_cases a : G.adj v r <;> by_cases z : B v = 0 <;> simp [Gate, Outside, e, a, z]

open Classical in
theorem pairs_even (G : Graph V) (B : Board V) : mass G B + sites G (fun v => 0 < B v ∧ B v % 2 = 0) ≤
    2 * mass G (fun v => B v / 2) + supportSize G B := by
  rw [support_count]
  unfold mass sites
  rw [← total_scale_left, ← total_add, ← total_add]
  apply total_le_total; intro v _
  by_cases a : 0 < B v
  · by_cases b : B v % 2 = 0 <;> simp only [a, b, true_and, ite_true, ite_false] <;> omega
  · simp only [a, false_and, ite_false]; omega

theorem no_cheap (c : Connected G) (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B)
    (bad : ¬ Delivers G B r 2) {A : Board V} (le : leBoard A B) (win : Solves G A r) :
    zeroCount G B + (piK G c 1 - G.order) + 2 ≤ mass G A := by
  have := cheap_forbidden c bad A le win
  have := piRooted_le_piK G c r 1
  have := piRooted_ge_order G c r
  have := support_zero_sum G B
  omega

theorem gates_low (c : Connected G) (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B)
    (bad : ¬ Delivers G B r 2) (big : 1 ≤ zeroCount G B) : ∀ v, G.adj v r → B v ≤ 1 := by
  intro v a
  apply Nat.le_of_not_lt; intro b
  have := no_cheap c sc bad (A := single v 2) (fun u => by
    by_cases e : u = v <;> simp [single, e]; omega) (near_two a (lone v 2))
  rw [mass_single] at this; omega

/-- A pile next to an occupied site next to a neighbor of the root: that neighbor is empty. -/
theorem gate_empty (c : Connected G) (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B)
    (bad : ¬ Delivers G B r 2) (three : 3 ≤ zeroCount G B) {q u y : V} (qu : G.adj q u)
    (uy : G.adj u y) (yr : G.adj y r) (bq : 2 ≤ B q) (bu : 1 ≤ B u) : B y = 0 := by
  apply Classical.byContradiction; intro n
  have near := gates_low c sc bad (by omega)
  have a1 : u ≠ q := fun i => G.irrefl q (i ▸ qu)
  have a2 : y ≠ u := fun i => G.irrefl u (i ▸ uy)
  have a3 : y ≠ q := fun i => by have := near y yr; rw [i] at this; omega
  have := no_cheap c sc bad (A := addBoard (TenCross.toll q u) (single y 1)) (fun t => by
    by_cases i : t = q
    · subst i; simp [TenCross.toll, addBoard, single, Ne.symm a1, Ne.symm a3]; omega
    by_cases j : t = u
    · subst j; simp [TenCross.toll, addBoard, single, a1, Ne.symm a2]; omega
    by_cases l : t = y
    · subst l; simp [TenCross.toll, addBoard, single, a2, a3]; omega
    simp [TenCross.toll, addBoard, single, i, j, l])
    (near_two yr (delivers_plus (i := 1) (j := 1) (relay qu uy) (lone y 1)))
  simp only [TenCross.toll, mass_add, mass_single] at this; omega

/-- **Tight losses have only small piles.** Diameter three, any degree, no symmetry.
If the empty sites number at most the connectivity `k ≥ 3`, no pile exceeds four. -/
theorem tight_four (c : Connected G) (conn : IsKConnected G k) (d : Within G r)
    (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2)
    (p : Packed G B) (three : 3 ≤ zeroCount G B) (out : 1 ≤ sites G (Outside G r B))
    (tight : zeroCount G B ≤ k) : ∀ q, B q ≤ 4 := by
  classical
  intro q
  apply Nat.le_of_not_lt; intro big
  have hr := root_empty c sc bad
  have near := gates_low c sc bad (by omega)
  have split := holes_split (G := G) hr
  have ev := pairs_even G B
  have := piRooted_le_piK G c r 1
  have := piRooted_ge_order G c r
  have := support_zero_sum G B
  obtain ⟨n, ln, w⟩ := d q
  cases w with
  | refl => omega
  | @step _ u _ _ qu w =>
    have bu := p q (by omega) u qu
    cases w with
    | refl => omega
    | @step _ y _ _ uy w =>
      cases w with
      | refl => have := near u uy; have := no_cheap c sc bad (A := TenCross.toll q u) (fun t => by
                  have a1 : u ≠ q := fun i => G.irrefl q (i ▸ qu)
                  by_cases i : t = q
                  · subst i; simp [TenCross.toll, addBoard, single, Ne.symm a1]; omega
                  by_cases j : t = u
                  · subst j; simp [TenCross.toll, addBoard, single, a1]; omega
                  simp [TenCross.toll, addBoard, single, i, j]) (relay qu uy)
                simp only [TenCross.toll, mass_add, mass_single] at this; omega
      | @step _ s _ _ ys w =>
        cases w with
        | step => omega
        | refl =>
          have z := gate_empty c sc bad three qu uy ys (by omega) bu
          have := five conn bad hr near qu uy (by omega) bu z (fun i => G.irrefl _ (i ▸ ys))
            (by rw [ite_eq_left ys]; omega)
          omega

/-- **Private relays.** In a tight loss two piles of three never share an occupied neighbor that
leads to a neighbor of the root. -/
theorem tight_private (c : Connected G) (conn : IsKConnected G k)
    (sc : 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B) (bad : ¬ Delivers G B r 2)
    (three : 3 ≤ zeroCount G B) (out : 1 ≤ sites G (Outside G r B))
    (tight : zeroCount G B ≤ k) {a b u y : V} (au : G.adj a u) (bu : G.adj b u) (uy : G.adj u y)
    (yr : G.adj y r) (ba : 3 ≤ B a) (bb : 3 ≤ B b) (pu : 1 ≤ B u) : a = b := by
  classical
  apply Classical.byContradiction; intro ne
  have hr := root_empty c sc bad
  have near := gates_low c sc bad (by omega)
  have split := holes_split (G := G) hr
  have ev := pairs_even G B
  have := piRooted_le_piK G c r 1
  have := piRooted_ge_order G c r
  have := support_zero_sum G B
  have z := gate_empty c sc bad three au uy yr (by omega) pu
  have := shared conn bad hr near ne au bu uy ba bb pu z (fun i => G.irrefl _ (i ▸ yr))
    (by rw [ite_eq_left yr]; omega)
  omega

end Cut
#print axioms Cut.tight_four
#print axioms Cut.tight_private
