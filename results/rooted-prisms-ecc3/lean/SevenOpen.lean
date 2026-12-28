import SevenGates

/-! # Regions with few exits are wide open
    `region_open`: let every way out of a region `R` lead to an exit in `Q`, and let `H` be a set of sites
    of `R`. Under the price hypothesis, if `H` and `Q` together have at most (even sites) + 6 - (pairs)
    sites, then every site of `R` outside `H` still reaches an exit through `R` without meeting `H`.
    `end_open`: seven pairs and two exits, any three sites of the region when there is no surplus, any two when
    the surplus is one. Any graph, any distance, no cost hypothesis. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

open Classical in
/-- One pebble on every site of `S`. -/
noncomputable def onSet (S : V → Prop) : Board V := fun v => if S v then 1 else 0

theorem onSet_pos {S : V → Prop} {v : V} : 1 ≤ onSet S v ↔ S v := by
  unfold onSet; split <;> simp_all

/-- **Open regions.** -/
theorem region_open {C : Board V} (all : Priced G r C) {R H Q : V → Prop} {x : V} (hx : R x) (nx : ¬ H x)
    (exit : ∀ u v, R u → G.adj u v → R v ∨ Q v) (hR : ∀ v, H v → R v) (rR : ¬ R r) (rQ : ¬ Q r)
    (few : sites G H + sites G Q + pairSum G C ≤ evenCount G C + 6) :
    ∃ t q, Comp G (onSet fun v => R v ∧ ¬ H v) x t ∧ G.adj t q ∧ Q q := by
  classical
  apply Classical.byContradiction
  intro no
  let P : V → Prop := Comp G (onSet fun v => R v ∧ ¬ H v) x
  have inside : ∀ v, P v → R v ∧ ¬ H v := fun v h =>
    (onSet_pos (S := fun v => R v ∧ ¬ H v)).1 (Comp.right (show Comp G (onSet fun v => R v ∧ ¬ H v) x v from h))
  let k : V → Nat := fun v => if P v then 1 else if H v then 2 else if R v then 3 else if Q v then 4 else 0
  have k1 : ∀ v, k v = 1 ↔ P v := fun v => by
    simp only [k]; split
    · simp_all
    · split
      · simp_all
      · split
        · simp_all
        · split <;> simp_all
  have k24 : ∀ v, k v = 2 ∨ k v = 4 → H v ∨ Q v := fun v => by
    simp only [k]; split
    · simp
    · split
      · simp_all
      · split
        · simp
        · split <;> simp_all
  have kin : ∀ v, k v = 2 ∨ k v = 3 → R v := fun v => by
    simp only [k]; split
    · simp
    · split
      · next h => exact fun _ => hR v h
      · split
        · simp_all
        · split <;> simp
  have kR : ∀ v, R v ∨ Q v → 1 ≤ k v := fun v h => by
    simp only [k]; split
    · simp
    · split
      · simp
      · split
        · simp
        · split
          · simp
          · simp_all
  have cap : ∀ v, k v ≤ 4 := fun v => by
    simp only [k]; split
    · omega
    · split
      · omega
      · split
        · omega
        · split <;> omega
  have kr : k r = 0 := by
    have a : ¬ P r := fun h => rR (inside r h).1
    have b : ¬ H r := fun h => rR (hR r h)
    simp only [k,if_neg a,if_neg b,if_neg rR,if_neg rQ]
  have kx : k x = 1 := (k1 x).2 (Comp.refl (onSet_pos.2 ⟨hx,nx⟩))
  have big := price_layers all k kr kx (fun u v a h => by
    have pu := (k1 u).1 h
    rcases exit u v (inside u pu).1 a with rv | qv
    · by_cases hv : H v
      · right
        have : ¬ P v := fun p => (inside v p).2 hv
        simp only [k,if_neg this,if_pos hv]
      · left
        exact (k1 v).2 (Comp.trans pu (.step (Comp.right pu) a (.refl (onSet_pos.2 ⟨rv,hv⟩))))
    · exact absurd ⟨u,v,pu,a,qv⟩ no) (fun u v a h => by
    have := kR v (exit u v (kin u h) a)
    have := cap v
    omega) cap
  have small : sites G (fun v => k v = 2 ∨ k v = 4) ≤ sites G H + sites G Q := by
    have := sites_or (G := G) H Q
    exact Nat.le_trans (sites_mono k24) this
  omega

/-- Seven pairs, two exits: three sites of the region are not enough to close it, or two when the board has
    one empty site less. -/
theorem end_open {C : Board V} (all : Priced G r C) (seven : pairSum G C = 7) {R H : V → Prop} {x d c : V}
    (hx : R x) (nx : ¬ H x) (exit : ∀ u v, R u → G.adj u v → R v ∨ v = d ∨ v = c) (hR : ∀ v, H v → R v)
    (rR : ¬ R r) (dr : r ≠ d) (cr : r ≠ c) (few : sites G H + 3 ≤ evenCount G C) :
    ∃ t, Comp G (onSet fun v => R v ∧ ¬ H v) x t ∧ (G.adj t d ∨ G.adj t c) := by
  classical
  have two : sites G (fun v => v = d ∨ v = c) ≤ 2 := by
    have a := sites_or (G := G) (fun v => v = d) (fun v => v = c)
    have one : ∀ a : V, sites G (fun v => v = a) ≤ 1 := fun a =>
      Classical.byContradiction fun h => by
        obtain ⟨v,e,n⟩ := sites_two (G := G) (p := fun v => v = a) (by omega) a
        exact n e
    have := one d; have := one c; omega
  obtain ⟨t,q,a,b,e⟩ := region_open (Q := fun v => v = d ∨ v = c) all hx nx exit hR rR
    (fun h => by rcases h with h | h; exact dr h; exact cr h) (by omega)
  rcases e with e | e
  · exact ⟨t,a,.inl (e ▸ b)⟩
  · exact ⟨t,a,.inr (e ▸ b)⟩
end Seven
#print axioms Seven.region_open
#print axioms Seven.end_open
