import Wall
/- **Graphs without a thin cut have two-pebbling.** The wall of a failing board, stated for the graph alone. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Prepub.Prism TenNext TenCross TenPeak Seven Spare Chain Sym Carry Orbit Law Grow Pile
namespace Thin
open Shell Wall
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r q : V} {B : Board V} {D : Nat}

/-- On a packed board a pile of six wins alone, with at most seven pebbles. -/
theorem six (d : Within G r) (pk : Packed G B) (big : 6 ≤ B q) : ∃ W, leBoard W B ∧ Solves G W r ∧ mass G W ≤ 7 := by
  have one : ∀ m, m ≤ B q → leBoard (single q m) B := fun m h x => by
    by_cases k : x = q
    · subst k; simpa [single] using h
    · simp [single, k]
  obtain ⟨k, k3, w⟩ := d q
  by_cases k2 : k ≤ 2
  · refine ⟨single q (2 ^ k), one _ ?_, delivers_of_walkLen G w (by simp [single]), ?_⟩
    · have := Nat.pow_le_pow_right (n := 2) (by decide) k2; omega
    · rw [mass_single]; have := Nat.pow_le_pow_right (n := 2) (by decide) k2; omega
  have e : k = 3 := by omega
  subst e
  cases w with
  | @step _ a _ _ qa w =>
    have a1 := pk q (by omega) a qa
    have ne : a ≠ q := fun k => G.irrefl q (by rwa [k] at qa)
    refine ⟨addBoard (single q 6) (single a 1), fun x => ?_, ?_, by rw [mass_add, mass_single, mass_single]; decide⟩
    · by_cases i : x = q
      · subst i; simp [addBoard, single, Ne.symm ne]; omega
      · by_cases j : x = a
        · subst j; simp [addBoard, single, i]; omega
        · simp [addBoard, single, i, j]
    · obtain ⟨E, re, le⟩ := delivers_plus (delivers_of_walkLen G (B := single q 6) (k := 3) (.step qa (.refl a)) (by simp [single]))
        (delivers_of_walkLen G (B := single a 1) (k := 1) (.refl a) (by simp [single]))
      obtain ⟨F, rf, lf⟩ := delivers_of_walkLen G (B := E) (k := 1) w (by omega)
      exact ⟨F, reach_trans re rf, lf⟩

theorem far_bound {X : V → Prop} {m : Nat} (h : ∀ v, B v / 2 ≤ m) :
    (total G.verts fun v => open Classical in if Far G X v then B v / 2 else 0) ≤ m * sites G (Far G X) := by
  classical
  unfold sites
  rw [Nat.mul_comm, ← scale_right]
  refine total_le_total fun v _ => ?_
  by_cases k : Far G X v
  · rw [ite_eq_left k, ite_eq_left k, Nat.one_mul]; exact h v
  · rw [ite_eq_right k]; exact Nat.zero_le _

/-- The rim is no larger than the number of empty sites, and at most one more than half of the root's neighbours lies on it. -/
theorem counts {X : V → Prop} (r0 : B r = 0) (xr : X r)
    (h : sites G (Wall.Rim G X) ≤ 1 + sites G (fun v => X v ∧ G.adj v r ∧ B v = 0) + sites G (fun v => Wall.Rim G X v ∧ ¬ G.adj v r ∧ B v = 0)) :
    sites G (Wall.Rim G X) ≤ zeroCount G B ∧ sites G (fun v => Wall.Rim G X v ∧ G.adj v r) ≤ sites G (fun v => X v ∧ G.adj v r) + 1 := by
  classical
  have e1 := sites_total (G := G) (Wall.Rim G X)
  have e2 := sites_total (G := G) fun v => X v ∧ G.adj v r ∧ B v = 0
  have e3 := sites_total (G := G) fun v => Wall.Rim G X v ∧ ¬ G.adj v r ∧ B v = 0
  have e4 := sites_total (G := G) fun v => B v = 0
  have e5 := sites_total (G := G) fun v => Wall.Rim G X v ∧ G.adj v r
  have e6 := sites_total (G := G) fun v => X v ∧ G.adj v r
  have e7 := zeros (G := G) B
  constructor
  · have p := total_le_total (xs := G.verts) (f := fun v => (if v = r then 1 else 0) + (if X v ∧ G.adj v r ∧ B v = 0 then 1 else 0) +
        (if Wall.Rim G X v ∧ ¬ G.adj v r ∧ B v = 0 then 1 else 0)) (g := fun v => if B v = 0 then 1 else 0) fun v _ => by
      by_cases vr : v = r
      · subst vr
        rw [ite_eq_left rfl, ite_eq_right fun k => G.irrefl v k.2.1, ite_eq_right fun k => k.1.1 xr, ite_eq_left r0]; exact Nat.le_refl _
      rw [ite_eq_right vr]
      by_cases z : B v = 0
      · rw [ite_eq_left z]
        by_cases x : X v
        · rw [ite_eq_right (c := Wall.Rim G X v ∧ ¬ G.adj v r ∧ B v = 0) fun k => k.1.1 x]; split <;> omega
        · rw [ite_eq_right (c := X v ∧ G.adj v r ∧ B v = 0) fun k => x k.1]; split <;> omega
      · rw [ite_eq_right fun k => z k.2.2, ite_eq_right fun k => z k.2.2]; exact Nat.zero_le _
    simp only [total_add, total_ite_eq G.nodup (G.complete r)] at p
    omega
  · have p := total_le_total (xs := G.verts) (f := fun v => (if Wall.Rim G X v ∧ G.adj v r then 1 else 0) + (if Wall.Rim G X v ∧ ¬ G.adj v r ∧ B v = 0 then 1 else 0))
        (g := fun v => if Wall.Rim G X v then 1 else 0) fun v _ => by
      by_cases k : Wall.Rim G X v
      · rw [ite_eq_left k]
        by_cases g : G.adj v r
        · rw [ite_eq_left ⟨k, g⟩, ite_eq_right fun t => t.2.1 g]; exact Nat.le_refl _
        · rw [ite_eq_right fun t => g t.2]; split <;> omega
      · rw [ite_eq_right fun t => k t.1, ite_eq_right fun t => k t.1]; exact Nat.zero_le _
    have q := total_le_total (xs := G.verts) (f := fun v => if X v ∧ G.adj v r ∧ B v = 0 then 1 else 0) (g := fun v => if X v ∧ G.adj v r then 1 else 0) fun v _ => by
      by_cases k : X v ∧ G.adj v r ∧ B v = 0
      · rw [ite_eq_left k, ite_eq_left ⟨k.1, k.2.1⟩]; exact Nat.le_refl _
      · rw [ite_eq_right k]; exact Nat.zero_le _
    simp only [total_add] at p
    omega

/-- **A thin cut around the root**, with `x` the price excess: a set `X` with the root whose rim has at most `m - x` vertices, such that at most
one more root neighbour lies on the rim than in `X`, and with at least `(rim + 2 x + 1) / w` vertices beyond the rim. -/
def Narrow (G : Graph V) (r : V) (x m w : Nat) (X : V → Prop) : Prop :=
  X r ∧ sites G (Wall.Rim G X) + x ≤ m ∧ sites G (fun v => Wall.Rim G X v ∧ G.adj v r) ≤ sites G (fun v => X v ∧ G.adj v r) + 1 ∧
    sites G (Wall.Rim G X) + 2 * x + 1 ≤ w * sites G (Far G X)

/-- **Every diameter.** A vertex-transitive graph of diameter at most `D` without two-pebbling has a cut of fewer than `4^D` vertices around the root. -/
theorem every (c : Connected G) (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D) (no : ¬ HasGlobal2PP G c) :
    ∃ X, Narrow G r (piK G c 1 - G.order) (4 ^ D - 2) (2 ^ (D + 1)) X := by
  have ⟨B, sc, bad⟩ : ∃ B, 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B ∧ ¬ Delivers G B r 2 := by
    apply Classical.byContradiction; intro k
    exact no ((one_root_iff c r tr).mpr fun B sc => Classical.byContradiction fun bad => k ⟨B, sc, bad⟩)
  obtain ⟨X, xr, a, b⟩ := board c sc bad
  obtain ⟨c1, c2⟩ := counts (root_empty c sc bad) xr a
  have h := Inward.half c tr le sc bad
  have cap : ∀ v, B v / 2 ≤ 2 ^ D := fun v => Classical.byContradiction fun k => by
    refine bad (delivers_of_walkLen G (Prepub.Demand.metric c v r).1 ?_)
    have := Nat.pow_le_pow_right (n := 2) (by decide) (le v r)
    change 2 * 2 ^ dst c v r ≤ B v
    omega
  have f := far_bound (G := G) (X := X) cap
  refine ⟨X, xr, by omega, c2, ?_⟩
  have : 2 ^ (D + 1) * sites G (Far G X) = 2 * (2 ^ D * sites G (Far G X)) := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ D) 2, Nat.mul_assoc]
  omega

/-- **Diameter three.** The rim has at most nine vertices, and at least six give at least two vertices beyond it. -/
theorem three (c : Connected G) (tr : TransitiveAt G r) (d : Within G r) (no : ¬ HasGlobal2PP G c) :
    ∃ X, (Narrow G r (piK G c 1 - G.order) 9 4 X ∨ Narrow G r (piK G c 1 - G.order) 5 16 X) := by
  have ⟨B0, sc0, bad0⟩ : ∃ B, 2 * piK G c 1 + 1 ≤ mass G B + supportSize G B ∧ ¬ Delivers G B r 2 := by
    apply Classical.byContradiction; intro k
    exact no ((one_root_iff c r tr).mpr fun B sc => Classical.byContradiction fun bad => k ⟨B, sc, bad⟩)
  have diam := all_centers tr d
  obtain ⟨B, sc, bad, pk, _, _⟩ := small_loss c diam sc0 bad0
  obtain ⟨X, xr, a, b⟩ := board c sc bad
  have r0 := root_empty c sc bad
  obtain ⟨c1, c2⟩ := counts r0 xr a
  have h := NineOut.board c tr d sc bad pk
  by_cases t : 6 ≤ zeroCount G B + (piK G c 1 - G.order)
  · have cap : ∀ v, B v / 2 ≤ 2 := fun v => Classical.byContradiction fun k => by
      obtain ⟨W, l, s, m⟩ := six (q := v) d pk (by omega)
      have := Cheap.dear c sc bad l s
      omega
    have f := far_bound (G := G) (X := X) cap
    exact ⟨X, .inl ⟨xr, by omega, c2, by omega⟩⟩
  · have cap : ∀ v, B v / 2 ≤ 8 := fun v => Classical.byContradiction fun k => by
      obtain ⟨n, n3, w⟩ := d v
      refine bad (delivers_of_walkLen G w ?_)
      have := Nat.pow_le_pow_right (n := 2) (by decide) n3
      omega
    have f := far_bound (G := G) (X := X) cap
    exact ⟨X, .inr ⟨xr, by omega, c2, by omega⟩⟩

/-- **No thin cut, diameter three.** Two-pebbling holds. Any degree. -/
theorem closed (c : Connected G) (tr : TransitiveAt G r) (d : Within G r)
    (thick : ∀ X, ¬ Narrow G r (piK G c 1 - G.order) 9 4 X ∧ ¬ Narrow G r (piK G c 1 - G.order) 5 16 X) : HasGlobal2PP G c :=
  Classical.byContradiction fun no => by
    obtain ⟨X, h | h⟩ := three c tr d no
    · exact (thick X).1 h
    · exact (thick X).2 h

/-- **No thin cut, any diameter.** Two-pebbling holds. -/
theorem closed_every (c : Connected G) (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D)
    (thick : ∀ X, ¬ Narrow G r (piK G c 1 - G.order) (4 ^ D - 2) (2 ^ (D + 1)) X) : HasGlobal2PP G c :=
  Classical.byContradiction fun no => by
    obtain ⟨X, h⟩ := every c tr le no
    exact thick X h

/-- The leftover graphs: every one has a thin cut around every root. -/
def Left (G : Graph V) (c : Connected G) : Prop := NineOut.Left G c ∧
  (∀ r, Within G r → ∃ X, (Narrow G r (piK G c 1 - G.order) 9 4 X ∨ Narrow G r (piK G c 1 - G.order) 5 16 X)) ∧
  ∀ r D, (∀ x y, dst c x y ≤ D) → ∃ X, Narrow G r (piK G c 1 - G.order) (4 ^ D - 2) (2 ^ (D + 1)) X

theorem frontier : Cut.Target ↔ ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G),
    (∀ r, TransitiveAt G r) → Left G c → HasGlobal2PP G c := by
  refine ⟨fun t V _ G c tr _ => t V G c tr, fun t => NineOut.frontier.mpr fun V _ G c tr l => ?_⟩
  apply Classical.byContradiction; intro no
  exact no (t V G c tr ⟨l, fun r d => three c (tr r) d no, fun r D le => every c (tr r) le no⟩)
end Thin
#print axioms Thin.every
#print axioms Thin.three
#print axioms Thin.closed
#print axioms Thin.closed_every
#print axioms Thin.frontier
