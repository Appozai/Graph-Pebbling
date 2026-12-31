import OrbitMain
import Odd
/- The averaging law. Collect the whole board toward every vertex at once and average over the symmetry.
One inequality results for every vertex-transitive graph, with no condition on degree, order or diameter.
`shade` is the sum of 2^(D - distance) and `reach` the sum of 2^distance, both seen from one vertex. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Spare Linked Chain Sym
namespace Law
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {D : Nat} {B : Board V}

noncomputable abbrev dst (c : Connected G) (x y : V) : Nat := Prepub.Demand.d c x y
/-- Weight of all vertices seen from `v`, near ones heavier. -/
noncomputable def shade (c : Connected G) (D : Nat) (v : V) : Nat := total G.verts fun u => 2 ^ (D - dst c v u)
/-- Weight of all vertices seen from `v`, far ones heavier. -/
noncomputable def reach (c : Connected G) (v : V) : Nat := total G.verts fun u => 2 ^ dst c v u

theorem dst_symm (c : Connected G) (x y : V) : dst c x y = dst c y x :=
  Nat.le_antisymm ((Prepub.Demand.metric c x y).2 _ (GraphPebbling.Core.walkLen_symm (Prepub.Demand.metric c y x).1))
    ((Prepub.Demand.metric c y x).2 _ (GraphPebbling.Core.walkLen_symm (Prepub.Demand.metric c x y).1))

theorem closer (c : Connected G) {v u : V} {j : Nat} (h : dst c v u = j+1) : ∃ w, dst c v w = j ∧ G.adj u w := by
  have w := GraphPebbling.Core.walkLen_symm (Prepub.Demand.metric c v u).1
  change WalkLen G u v (dst c v u) at w
  rw [h] at w
  cases w with
  | @step _ b _ _ e t =>
    refine ⟨b, ?_, e⟩
    have a := (Prepub.Demand.metric c v b).2 _ (GraphPebbling.Core.walkLen_symm t)
    have b := Prepub.Demand.dist_step c v (G.symm e)
    change dst c v _ ≤ _ at a; change dst c v u ≤ dst c v _ + 1 at b
    omega

theorem dst_zero (c : Connected G) {v u : V} (h : dst c v u = 0) : u = v := by
  have w := (Prepub.Demand.metric c v u).1
  change WalkLen G v u (dst c v u) at w
  rw [h] at w; cases w; rfl

theorem num_step {D k a : Nat} (h : k + 1 ≤ D) : 2 ^ (D - (k+1)) * a ≤ 2 ^ (D - k) * (a / 2) + 2 ^ (D - (k+1)) := by
  have e : 2 ^ (D - k) = 2 ^ (D - (k+1)) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
  rw [e, Nat.mul_assoc]
  have := Nat.mul_le_mul_left (2 ^ (D - (k+1))) (show a ≤ 2 * (a/2) + 1 by omega)
  rwa [Nat.mul_add, Nat.mul_one] at this

/-- Sweep layer by layer toward `v`. Each vertex wastes at most one pebble. -/
theorem layers (c : Connected G) (v : V) (le : ∀ u, dst c v u ≤ D) (B : Board V) : ∀ j, j ≤ D → ∃ T : Board V,
    (∀ u, T u ≠ 0 → dst c v u ≤ D - j) ∧ CoversDist G B T ∧
    (total G.verts fun u => 2 ^ (D - dst c v u) * B u) ≤ (total G.verts fun u => 2 ^ (D - dst c v u) * T u) +
      total G.verts fun u => if D - j < dst c v u then 2 ^ (D - dst c v u) else 0 := by
  intro j
  induction j with
  | zero => intro _; exact ⟨B, fun u _ => le u, ⟨B, .refl _, leBoard_refl _⟩, Nat.le_add_right _ _⟩
  | succ j ih =>
    intro hj
    obtain ⟨T, on, cov, sum⟩ := ih (by omega)
    obtain ⟨k, hk⟩ : ∃ k, D - j = k + 1 := ⟨D - j - 1, by omega⟩
    have hk' : D - (j+1) = k := by omega
    rw [hk] at on sum; rw [hk']
    let E : Board V := fun u => if dst c v u = k+1 then T u else 0
    let C : Board V := fun u => if dst c v u = k+1 then 0 else T u
    have ec : addBoard C E = T := by
      funext u; by_cases h : dst c v u = k+1 <;> simp [addBoard, C, E, h]
    obtain ⟨S, os, ms, cs⟩ := Root.sweep_on (H := G) (Q := fun u => dst c v u = k+1) (P := fun u => dst c v u = k)
      (fun u h => closer c h) (E := E) (fun u n => by
        apply Classical.byContradiction; intro h; exact n (by simp only [E, h, ite_false]))
    refine ⟨addBoard C S, fun u n => ?_, Odd.covers_trans cov ?_, Nat.le_trans sum ?_⟩
    · by_cases h : S u = 0
      · have cu : C u ≠ 0 := by simpa [addBoard, h] using n
        by_cases t : dst c v u = k+1
        · exact absurd (by simp [C, t]) cu
        · have := on u (by simpa [C, t] using cu); omega
      · exact Nat.le_of_eq (os u h)
    · rw [← ec]
      exact coversDist_add G ⟨C, .refl _, leBoard_refl _⟩ cs
    · have sS : (total G.verts fun u => 2 ^ (D - dst c v u) * S u) = total G.verts fun u => 2 ^ (D - k) * (E u / 2) := by
        rw [total_scale_left]
        refine Eq.trans (total_congr fun u _ => ?_) ((total_scale_left G.verts _ S).trans (congrArg _ ms))
        by_cases h : S u = 0
        · simp [h]
        · rw [os u h]
      have split : (total G.verts fun u => 2 ^ (D - dst c v u) * addBoard C S u) =
          (total G.verts fun u => 2 ^ (D - dst c v u) * C u) + total G.verts fun u => 2 ^ (D - k) * (E u / 2) := by
        rw [← sS, ← total_add]; exact total_congr fun u _ => Nat.mul_add _ _ _
      rw [split, ← total_add, ← total_add, ← total_add]
      refine total_le_total fun u _ => ?_
      have := le u
      by_cases h : dst c v u = k+1
      · have a := num_step (a := T u) (show k + 1 ≤ D by omega)
        simp only [h, E, C, ite_true, Nat.lt_irrefl, ite_false, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.lt_succ_self]
        exact a
      · by_cases g : k + 1 < dst c v u
        · simp [h, E, C, g, show k < dst c v u by omega]
        · simp [h, E, C, g, show ¬ k < dst c v u by omega]

/-- **Collection.** What any vertex can receive from any board. -/
theorem collect (c : Connected G) (v : V) (le : ∀ u, dst c v u ≤ D) (B : Board V) : ∃ t, Delivers G B v t ∧
    (total G.verts fun u => 2 ^ (D - dst c v u) * B u) + 2 ^ D ≤ 2 ^ D * t + shade c D v := by
  obtain ⟨T, on, cov, sum⟩ := layers c v le B D (Nat.le_refl _)
  rw [Nat.sub_self] at on sum
  have only : ∀ u, u ≠ v → T u = 0 := fun u n =>
    Classical.byContradiction fun h => n (dst_zero c (Nat.le_zero.mp (on u h)))
  have vv : dst c v v = 0 := Nat.le_zero.mp ((Prepub.Demand.metric c v v).2 _ (.refl _))
  refine ⟨T v, covers_delivers cov ⟨T, .refl _, Nat.le_refl _⟩, ?_⟩
  have a : (total G.verts fun u => 2 ^ (D - dst c v u) * T u) = 2 ^ D * T v := by
    refine Eq.trans (total_congr fun u _ => ?_) (total_ite_eq G.nodup (G.complete v) (2 ^ D * T v))
    by_cases h : u = v
    · subst h; simp [vv]
    · simp [h, only u h]
  have b : (total G.verts fun u => if 0 < dst c v u then 2 ^ (D - dst c v u) else 0) + 2 ^ D = shade c D v := by
    rw [← total_ite_eq G.nodup (G.complete v) (2 ^ D), ← total_add]
    refine total_congr fun u _ => ?_
    by_cases h : u = v
    · subst h; simp [vv]
    · have : 0 < dst c v u := Nat.pos_of_ne_zero fun z => h (dst_zero c z)
      simp [h, this]
  rw [a] at sum; omega

/-! ### Symmetry -/
theorem dst_iso (c : Connected G) (e : GraphIso G G) (x y : V) : dst c (e.toFun x) (e.toFun y) = dst c x y := by
  have one : ∀ (e : GraphIso G G) x y, dst c (e.toFun x) (e.toFun y) ≤ dst c x y := fun e x y => by
    have go : ∀ {a b : V} {n}, WalkLen G a b n → WalkLen G (e.toFun a) (e.toFun b) n := by
      intro a b n w
      induction w with
      | refl a => exact .refl _
      | step h _ ih => exact .step (e.map_adj h) ih
    exact (Prepub.Demand.metric c _ _).2 _ (go (Prepub.Demand.metric c x y).1)
  refine Nat.le_antisymm (one e x y) ?_
  have := one e.symm (e.toFun x) (e.toFun y)
  rwa [show e.symm.toFun (e.toFun x) = x from e.left_inv x, show e.symm.toFun (e.toFun y) = y from e.left_inv y] at this

theorem same (c : Connected G) (tr : TransitiveAt G r) (F : Nat → Nat) (v : V) :
    (total G.verts fun u => F (dst c v u)) = total G.verts fun u => F (dst c r u) := by
  obtain ⟨e, h⟩ := tr v
  have m := e.mapBoard_mass fun u => F (dst c v u)
  unfold mass at m
  rw [← m]
  refine total_congr fun u _ => ?_
  show F (dst c v (e.invFun u)) = _
  rw [← dst_iso c e, h, e.right_inv]

/-- **The averaging law.** If no vertex `v` can receive `cap v` pebbles, the board is light. -/
theorem spread (c : Connected G) (tr : TransitiveAt G r) (le : ∀ x y, dst c x y ≤ D) (cap : V → Nat)
    (lim : ∀ v t, Delivers G B v t → t + 1 ≤ cap v) :
    shade c D r * mass G B + 2 * (G.order * 2 ^ D) ≤ 2 ^ D * total G.verts cap + G.order * shade c D r := by
  have each : ∀ v, (total G.verts fun u => 2 ^ (D - dst c v u) * B u) + 2 * 2 ^ D ≤ 2 ^ D * cap v + shade c D r := fun v => by
    obtain ⟨t, d, s⟩ := collect c v (le v) B
    have a := Nat.mul_le_mul_left (2 ^ D) (lim v t d)
    rw [Nat.mul_add, Nat.mul_one] at a
    have b : shade c D v = shade c D r := same c tr (fun k => 2 ^ (D - k)) v
    omega
  have all := total_le_total (xs := G.verts) fun v _ => each v
  rw [total_add, total_add, total_const, total_const, total_scale_left,
    swap (fun (v u : V) => 2 ^ (D - dst c v u) * B u)] at all
  have e : (total G.verts fun u => total G.verts fun v => 2 ^ (D - dst c v u) * B u) = shade c D r * mass G B := by
    unfold mass; rw [← total_scale_left]
    refine total_congr fun u _ => ?_
    rw [scale_right]
    refine congrArg (· * B u) (Eq.trans (total_congr fun v _ => ?_) (same c tr (fun k => 2 ^ (D - k)) u))
    rw [dst_symm]
  rw [e] at all
  have o : G.verts.length = G.order := rfl
  rw [o] at all
  rw [show 2 * (G.order * 2 ^ D) = G.order * (2 * 2 ^ D) by ac_rfl]
  exact all
end Law
#print axioms Law.spread
