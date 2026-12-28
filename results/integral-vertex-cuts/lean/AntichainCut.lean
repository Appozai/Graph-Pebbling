import DemandMetric

open GraphPebbling.Core Prepub Prepub.Demand
attribute [local instance] Classical.propDecidable

namespace PaperQ.AntichainCut

/-!
# Off-Path Antichain Bound (Core Lean 4.34.1)

For any finite connected simple graph `G`, root `a`, arbitrary pile site `v`, and any
subset `U` of off-path vertices (`v ∉ U`, `a ∉ U`) that is an antichain under reachability
by strictly `r`-increasing off-path paths (where `r(x) = d(v, a) - d(x, a)`):
the stock `(2^d - 1) e_v + 1_U` fails to reach `a`, so `|U| ≤ π(G, a) - 2^d`.

Proved cleanly via `Prepub.tariff` using truncated `Nat` height `r'(x) = d(v, a) - d(x, a)`
(which agrees with `r(x)` whenever `d(x, a) ≤ d(v, a)` and yields constant weight `1`
beyond distance `d(v, a)`).
-/

/-- A vertex `x` lies on a shortest `v`--`a` path. -/
def OnPath {V : Type} {G : Graph V} (h : Connected G) (v a x : V) : Prop :=
  d h v x + d h x a = d h v a

/-- `y` is reachable from `x` by a (possibly empty) walk staying off-path and strictly
    decreasing `d(·, a)` at every step (equivalently strictly increasing `d - d(·, a)`). -/
inductive OffPathLe {V : Type} {G : Graph V} (h : Connected G) (v a : V) : V → V → Prop where
  | refl {x : V} : ¬ OnPath h v a x → OffPathLe h v a x x
  | step {x y z : V} : ¬ OnPath h v a x → G.adj x y →
      d h y a + 1 = d h x a → OffPathLe h v a y z → OffPathLe h v a x z

private theorem d_self {V : Type} {G : Graph V} (h : Connected G) (x : V) : d h x x = 0 :=
  dist_eq h ⟨.refl x, fun _ _ => Nat.zero_le _⟩

private theorem d_symm {V : Type} {G : Graph V} (h : Connected G) (x y : V) :
    d h x y = d h y x :=
  Nat.le_antisymm ((metric h x y).2 _ (walkLen_symm (metric h y x).1))
                  ((metric h y x).2 _ (walkLen_symm (metric h x y).1))

private theorem d_triangle {V : Type} {G : Graph V} (h : Connected G) (x y z : V) :
    d h x z ≤ d h x y + d h y z :=
  (metric h x z).2 _ (walkLen_trans (metric h x y).1 (metric h y z).1)

private theorem offPathLe_trans {V : Type} {G : Graph V} (h : Connected G)
    {v a x y z : V} (h1 : OffPathLe h v a x y) (h2 : OffPathLe h v a y z) :
    OffPathLe h v a x z := by
  induction h1 with
  | refl _ => exact h2
  | step hx e hdec _ ih => exact .step hx e hdec (ih h2)

private theorem offPathLe_dist_le {V : Type} {G : Graph V} (h : Connected G)
    {v a x y : V} (h1 : OffPathLe h v a x y) : d h y a ≤ d h x a := by
  induction h1 with
  | refl _ => exact Nat.le_refl _
  | step _ _ hdec _ ih => omega

/-- If `x` is on a shortest `v`--`a` path and `y` is adjacent to `x` with `d(y, a) + 1 = d(x, a)`,
    then `y` is also on a shortest `v`--`a` path. -/
private theorem onPath_step_down {V : Type} {G : Graph V} (h : Connected G)
    {v a x y : V} (hx : OnPath h v a x) (e : G.adj x y) (hdec : d h y a + 1 = d h x a) :
    OnPath h v a y := by
  have h1 : d h v y ≤ d h v x + 1 := dist_step h v e
  have h2 : d h v a ≤ d h v y + d h y a := d_triangle h v y a
  unfold OnPath at hx ⊢
  omega

/-- **Off-Path Antichain Lower Bound:**
    If `U` is a binary off-path antichain (`∀ x, U x ≤ 1`, `U x = 1 → ¬ OnPath h v a x`,
    and no two distinct members of `U` are comparable under `OffPathLe`), then
    `2 ^ d(v, a) + mass G U ≤ π(G, a)`. -/
theorem offpath_antichain_le_surplus {V : Type} [DecidableEq V] {G : Graph V}
    (h : Connected G) (v a : V) (U : Board V)
    (hbit : ∀ x, U x ≤ 1)
    (hoff : ∀ x, 0 < U x → ¬ OnPath h v a x)
    (hanti : ∀ x y, 0 < U x → 0 < U y → OffPathLe h v a x y → x = y) :
    2 ^ d h v a + mass G U ≤ piRooted G h a 1 := by
  let dm := d h v a
  let w : V → Nat := fun x => 2 ^ (dm - d h x a)
  let marked : V → Prop := fun y => ∃ u, 0 < U u ∧ OffPathLe h v a u y
  have h_double : ∀ x, ¬ OnPath h v a x → (marked x ∧ U x = 0) ∨ (¬ (marked x ∧ U x = 0)) :=
    fun _ _ => Classical.em _
  -- `c0 x = w x` if `x` is on-path or `(marked x ∧ U x = 0)`, else `2 * w x`.
  let c0 : V → Nat := fun x =>
    if OnPath h v a x ∨ (marked x ∧ U x = 0) then w x else 2 * w x
  -- `cost u = 4 * w u` if `u` is unmarked off-path, else `2 * w u`.
  let cost : V → Nat := fun u =>
    if ¬ OnPath h v a u ∧ ¬ marked u then 4 * w u else 2 * w u
  let f : V → Nat → Nat := fun x j => (j - U x) * c0 x
  have hpay : ∀ u j, f u j + cost u ≤ f u (j + 2) := by
    intro u j
    by_cases hU0 : U u = 0
    · simp only [f, hU0, Nat.sub_zero, Nat.add_mul]
      by_cases hp : OnPath h v a u ∨ (marked u ∧ U u = 0)
      · have hc0 : c0 u = w u := by dsimp only [c0]; simp [hp]
        have hcost : cost u = 2 * w u := by
          dsimp only [cost]; split
          · next hbad =>
            exfalso; rcases hp with h1 | ⟨h2, _⟩
            · exact hbad.1 h1
            · exact hbad.2 h2
          · rfl
        rw [hc0, hcost]; omega
      · have hc0 : c0 u = 2 * w u := by dsimp only [c0]; simp [hp]
        have hcost : cost u = 4 * w u := by
          dsimp only [cost]; split
          · rfl
          · next hbad =>
            exfalso; exact hbad ⟨fun h1 => hp (Or.inl h1), fun h2 => hp (Or.inr ⟨h2, hU0⟩)⟩
        rw [hc0, hcost]; omega
    · have hU1 : U u = 1 := by have := hbit u; omega
      have hnu : ¬ OnPath h v a u := hoff u (by omega)
      have hmu : marked u := ⟨u, by omega, .refl hnu⟩
      have hc0 : c0 u = 2 * w u := by
        dsimp only [c0]; split
        · next hbad => rcases hbad with h1 | ⟨_, h2⟩; exact absurd h1 hnu; omega
        · rfl
      have hcost : cost u = 2 * w u := by
        dsimp only [cost]; split
        · next hbad => exact absurd hmu hbad.2
        · rfl
      simp only [f, hU1, hc0, hcost]
      have hsub : j + 2 - 1 = j + 1 := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul]
      have : (j - 1) * (2 * w u) ≤ j * (2 * w u) := Nat.mul_le_mul_right _ (Nat.sub_le j 1)
      omega
  have hedge : ∀ u y, G.adj u y → ∀ j, f y (j + 1) ≤ f y j + cost u := by
    intro u y e j
    have hstep_sub : j + 1 - U y ≤ (j - U y) + 1 := by omega
    have hmul : f y (j + 1) ≤ f y j + c0 y := by
      calc (j + 1 - U y) * c0 y
          ≤ ((j - U y) + 1) * c0 y := Nat.mul_le_mul_right _ hstep_sub
        _ = (j - U y) * c0 y + c0 y := by rw [Nat.add_mul, Nat.one_mul]
    have hcy_le : c0 y ≤ cost u := by
      have hd_step : d h u a ≤ d h y a + 1 := by
        rw [d_symm h u a, d_symm h y a]
        exact dist_step h a (G.symm e)
      have hw_le : w y ≤ 2 * w u := by
        dsimp only [w]
        by_cases hcmp : dm - d h y a ≤ dm - d h u a + 1
        · calc 2 ^ (dm - d h y a)
              ≤ 2 ^ (dm - d h u a + 1) := Nat.pow_le_pow_right (by decide) hcmp
            _ = 2 * 2 ^ (dm - d h u a) := by rw [Nat.pow_succ, Nat.mul_comm]
        · omega
      by_cases hdec : d h y a + 1 = d h u a ∧ d h u a ≤ dm
      · -- Strict decrease in `d(·, a)` within `dm`!
        have hw_eq : w y = 2 * w u := by
          dsimp only [w]
          rw [show dm - d h y a = (dm - d h u a) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        by_cases hup : OnPath h v a u
        · have hyp : OnPath h v a y := onPath_step_down h hup e hdec.1
          have hc0y : c0 y = w y := by dsimp only [c0]; simp [hyp]
          have hcostu : cost u = 2 * w u := by dsimp only [cost]; simp [hup]
          omega
        · by_cases hum : marked u
          · by_cases huU : U u = 0
            · rcases hum with ⟨u', hu'pos, hle'⟩
              have hdu' : d h u a ≤ d h u' a := offPathLe_dist_le h hle'
              have hyp_or : OnPath h v a y ∨ (marked y ∧ U y = 0) := by
                by_cases hyp : OnPath h v a y
                · exact Or.inl hyp
                · right
                  have hstep_uy : OffPathLe h v a u y := .step hup e hdec.1 (.refl hyp)
                  have hle_y : OffPathLe h v a u' y := offPathLe_trans h hle' hstep_uy
                  refine ⟨⟨u', hu'pos, hle_y⟩, ?_⟩
                  apply Classical.byContradiction; intro hypos
                  have heq := hanti u' y hu'pos (by omega) hle_y
                  subst heq
                  omega
              have hc0y : c0 y = w y := by dsimp only [c0]; simp [hyp_or]
              have hcostu : cost u = 2 * w u := by
                have hum' : marked u := ⟨u', hu'pos, hle'⟩
                dsimp only [cost]; simp [hum']
              omega
            · -- `u ∈ U`: cannot have `y` unmarked off-path or `y ∈ U`!
              have hu_pos : 0 < U u := by omega
              have hyp_or : OnPath h v a y ∨ (marked y ∧ U y = 0) := by
                by_cases hyp : OnPath h v a y
                · exact Or.inl hyp
                · right
                  have hstep_le : OffPathLe h v a u y := .step hup e hdec.1 (.refl hyp)
                  refine ⟨⟨u, hu_pos, hstep_le⟩, ?_⟩
                  apply Classical.byContradiction; intro hypos
                  have heq := hanti u y hu_pos (by omega) hstep_le
                  subst heq; omega
              have hc0y : c0 y = w y := by dsimp only [c0]; simp [hyp_or]
              have hcostu : cost u = 2 * w u := by dsimp only [cost]; simp [hum]
              omega
          · -- `u` is unmarked off-path: `cost u = 4 * w u ≥ 2 * w y ≥ c0 y`!
            have hcostu : cost u = 4 * w u := by dsimp only [cost]; simp [hup, hum]
            dsimp only [c0]; split <;> omega
      · -- Non-increasing `dm - d(·, a)`: `w y ≤ w u`, so `c0 y ≤ 2 * w y ≤ 2 * w u ≤ cost u`!
        have hw_le1 : w y ≤ w u := by
          dsimp only [w]
          apply Nat.pow_le_pow_right (by decide)
          omega
        have hc0_le : c0 y ≤ 2 * w y := by dsimp only [c0]; split <;> omega
        have hcost_ge : 2 * w u ≤ cost u := by dsimp only [cost]; split <;> omega
        omega
    omega
  -- Instantiate `B = (2^dm - 1) e_v + U`!
  let B : Board V := addBoard (single v (2 ^ dm - 1)) U
  have hv_on : OnPath h v a v := by unfold OnPath; rw [d_self h v]; omega
  have ha_on : OnPath h v a a := by unfold OnPath; rw [d_self h a]; omega
  have hvU : U v = 0 := by
    apply Classical.byContradiction; intro hpos; exact hoff v (by omega) hv_on
  have haU : U a = 0 := by
    apply Classical.byContradiction; intro hpos; exact hoff a (by omega) ha_on
  have hinit : (fun x => f x (B x)) = single v (2 ^ dm - 1) := by
    funext x
    by_cases hxv : x = v
    · rcases hxv with rfl
      have hc0v : c0 x = w x := by dsimp only [c0]; simp [hv_on]
      have hwv : w x = 1 := by simp [w, dm]
      simp [f, B, addBoard, single, hvU, hc0v, hwv]
    · simp [f, B, addBoard, single, hxv]
  have hfail : ¬ Delivers G B a 1 := by
    rintro ⟨E, hrc, hEa⟩
    have htar := tariff G f cost hedge hpay hrc
    rw [hinit, show total G.verts (single v (2 ^ dm - 1)) = 2 ^ dm - 1 from
      mass_single G v (2 ^ dm - 1)] at htar
    have hle_a := Nat.le_trans (le_total_of_mem (f := fun x => f x (E x)) (G.complete a)) htar
    have hc0a : c0 a = 2 ^ dm := by
      have : c0 a = w a := by dsimp only [c0]; simp [ha_on]
      rw [this]; simp [w, dm, d_self h a]
    simp only [f, haU, Nat.sub_zero, hc0a] at hle_a
    have := Nat.mul_le_mul_right (2 ^ dm) hEa
    have hpos : 1 ≤ 2 ^ dm := Nat.one_le_two_pow
    omega
  have hgt := piRooted_gt_of_fail G h a 1 hfail
  unfold B at hgt
  rw [mass_add, mass_single] at hgt
  have hpos : 1 ≤ 2 ^ dm := Nat.one_le_two_pow
  dsimp only [dm] at hgt hpos
  omega

end PaperQ.AntichainCut
