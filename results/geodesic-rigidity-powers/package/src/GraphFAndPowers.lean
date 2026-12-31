import CartesianAndCube
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Fintype.Pi

/-!
The 8-vertex, 10-edge graph `F = P₃ □ P₃ - {(2,2)}`, its exact distance table,
diameter `4`, geodesic-interval property, hypercube retraction `Q₄ → P₃ □ P₃ → F`,
matching `16^k` diametric-pile obstruction, and the unconditional exact global
Cartesian-power threshold `π(F^{□k}) = 16^k` for every `k ≥ 0` (including `k = 0`).
-/
namespace PaperR4.GraphF

open PaperR4
open PaperR4.Cartesian

/-- Edge list of the 8-vertex, 10-edge graph `F = P₃ □ P₃ - {(2,2)}`. -/
def edges : List (Fin 8 × Fin 8) :=
  [(0,1), (0,2), (1,3), (1,4), (2,4), (2,5), (3,6), (4,6), (4,7), (5,7)]

/-- The graph `F` on `Fin 8`. -/
def graphF : SimpleGraph (Fin 8) where
  Adj a b := (a, b) ∈ edges ∨ (b, a) ∈ edges
  symm.symm := fun _ _ h => h.symm
  loopless.irrefl := by decide

instance : DecidableRel graphF.Adj :=
  fun a b => inferInstanceAs (Decidable ((a, b) ∈ edges ∨ (b, a) ∈ edges))

/-- The 3-vertex path `P₃`. -/
def path3 : SimpleGraph (Fin 3) where
  Adj a b := a.val + 1 = b.val ∨ b.val + 1 = a.val
  symm.symm := fun _ _ h => h.symm
  loopless.irrefl := by intro a h; omega

instance : DecidableRel path3.Adj :=
  fun a b => inferInstanceAs (Decidable (a.val + 1 = b.val ∨ b.val + 1 = a.val))

instance : DecidableRel (path3.boxProd path3).Adj :=
  fun a b => inferInstanceAs (Decidable (path3.Adj a.1 b.1 ∧ a.2 = b.2 ∨
    path3.Adj a.2 b.2 ∧ a.1 = b.1))

/-- Embedding of `F` into the `3 × 3` grid `P₃ □ P₃`, omitting `(2, 2)`. -/
def point (v : Fin 8) : Fin 3 × Fin 3 :=
  match v.val with
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (0, 1)
  | 3 => (2, 0)
  | 4 => (1, 1)
  | 5 => (0, 2)
  | 6 => (2, 1)
  | _ => (1, 2)

/-- Retraction from `P₃ □ P₃` onto `F`, fixing all 8 vertices and sending `(2,2) ↦ 4`. -/
def retractGrid (p : Fin 3 × Fin 3) : Fin 8 :=
  match p.1.val, p.2.val with
  | 0, 0 => 0
  | 1, 0 => 1
  | 0, 1 => 2
  | 2, 0 => 3
  | 1, 1 => 4
  | 0, 2 => 5
  | 2, 1 => 6
  | 1, 2 => 7
  | _, _ => 4

theorem grid_section : ∀ v, retractGrid (point v) = v := by decide

theorem graphF_grid_identification : ∀ a b,
    graphF.Adj a b ↔ (path3.boxProd path3).Adj (point a) (point b) := by decide

theorem grid_retract_edge : ∀ a b, (path3.boxProd path3).Adj a b →
    graphF.Adj (retractGrid a) (retractGrid b) := by decide

theorem edges_length : edges.length = 10 := by decide

theorem edges_nodup : edges.Nodup := by decide

theorem graphF_edge_card : (Finset.univ.filter fun p : Fin 8 × Fin 8 =>
    p.1 < p.2 ∧ graphF.Adj p.1 p.2).card = 10 := by decide

theorem graphF_connected : graphF.Connected := by
  haveI : Nonempty (Fin 8) := ⟨0⟩
  refine ⟨?_⟩
  intro a b
  have toZero : ∀ v : Fin 8, graphF.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact (show graphF.Adj 0 1 by decide).reachable
    · exact (show graphF.Adj 0 2 by decide).reachable
    · exact (show graphF.Adj 0 1 by decide).reachable.trans (show graphF.Adj 1 3 by decide).reachable
    · exact (show graphF.Adj 0 1 by decide).reachable.trans (show graphF.Adj 1 4 by decide).reachable
    · exact (show graphF.Adj 0 2 by decide).reachable.trans (show graphF.Adj 2 5 by decide).reachable
    · exact (show graphF.Adj 0 1 by decide).reachable.trans
        ((show graphF.Adj 1 3 by decide).reachable.trans (show graphF.Adj 3 6 by decide).reachable)
    · exact (show graphF.Adj 0 2 by decide).reachable.trans
        ((show graphF.Adj 2 4 by decide).reachable.trans (show graphF.Adj 4 7 by decide).reachable)
  exact (toZero a).symm.trans (toZero b)

/-- L¹ grid distance formula on `F`. -/
def distF (a b : Fin 8) : ℕ :=
  let pa := point a
  let pb := point b
  ((pa.1.val : ℤ) - (pb.1.val : ℤ)).natAbs + ((pa.2.val : ℤ) - (pb.2.val : ℤ)).natAbs

private theorem distF_adj_step : ∀ a b : Fin 8, graphF.Adj a b →
    distF a b = 1 := by decide

private theorem distF_tri : ∀ a b c : Fin 8, distF a c ≤ distF a b + distF b c := by decide

private theorem distF_le_dist (a b : Fin 8) : distF a b ≤ graphF.dist a b := by
  obtain ⟨p, hp⟩ := (graphF_connected a b).exists_walk_length_eq_dist
  rw [← hp]
  clear hp
  induction p with
  | nil =>
      change distF _ _ ≤ 0
      have : ∀ x : Fin 8, distF x x = 0 := by decide
      rw [this]
  | @cons u v w hadj _ ih =>
      have h1 : distF u v = 1 := distF_adj_step u v hadj
      have ht : distF u w ≤ distF u v + distF v w := distF_tri u v w
      rw [SimpleGraph.Walk.length_cons]
      omega

private theorem distF_pred : ∀ x y : Fin 8, 0 < distF x y →
    ∃ z : Fin 8, graphF.Adj x z ∧ distF z y + 1 = distF x y := by decide

private theorem dist_le_distF (a b : Fin 8) : graphF.dist a b ≤ distF a b := by
  have hall : ∀ d : ℕ, ∀ x y : Fin 8, distF x y = d → graphF.dist x y ≤ d := by
    intro d
    induction d with
    | zero =>
        intro x y h
        have hxy : x = y := by revert x y h; decide
        subst y; simp
    | succ d ih =>
        intro x y h
        obtain ⟨z, hxz, hzy⟩ := distF_pred x y (by omega)
        have h1 : graphF.dist x z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxz
        have h2 := ih z y (by omega)
        have htri := graphF_connected.dist_triangle (u := x) (v := z) (w := y)
        omega
  exact hall (distF a b) a b rfl

/-- Exact graph distance on `F` equals the L¹ grid distance. -/
theorem graphF_dist_eq (a b : Fin 8) : graphF.dist a b = distF a b :=
  le_antisymm (dist_le_distF a b) (distF_le_dist a b)

private theorem distF_le_four : ∀ a b : Fin 8, distF a b ≤ 4 := by decide

theorem graphF_diam : graphF.diam = 4 := by
  have hle : ∀ a b : Fin 8, graphF.edist a b ≤ (4 : ℕ) := by
    intro a b
    have hlt : graphF.edist a b ≠ ⊤ :=
      SimpleGraph.edist_ne_top_iff_reachable.mpr (graphF_connected.preconnected a b)
    have hd : graphF.dist a b ≤ 4 := by
      rw [graphF_dist_eq]; exact distF_le_four a b
    rw [← ENat.natCast_toNat hlt]
    exact_mod_cast hd
  have h35 : graphF.edist 3 5 = (4 : ℕ) := by
    have hlt : graphF.edist 3 5 ≠ ⊤ :=
      SimpleGraph.edist_ne_top_iff_reachable.mpr (graphF_connected.preconnected 3 5)
    have hd : graphF.dist 3 5 = 4 := by rw [graphF_dist_eq]; decide
    rw [← ENat.natCast_toNat hlt]
    exact_mod_cast hd
  have heq : graphF.ediam = (4 : ℕ) :=
    le_antisymm (SimpleGraph.ediam_le_of_edist_le hle) (by rw [← h35]; exact SimpleGraph.edist_le_ediam)
  change graphF.ediam.toNat = 4
  rw [heq]; rfl

/-- `F` satisfies the geodesic-interval property (its unique diametric pair is `{3, 5}`). -/
theorem graphF_interval_property (z r v : Fin 8)
    (hdiam : graphF.dist z r = graphF.diam) :
    graphF.dist z v + graphF.dist v r = graphF.dist z r := by
  rw [graphF_diam] at hdiam
  simp only [graphF_dist_eq] at hdiam ⊢
  revert z r v hdiam
  decide

/-! ### Retraction from `Q₄` onto `F` and Cartesian-power transfer -/

abbrev Bits4 := Fin 4 → Fin 2

def cube4 : SimpleGraph Bits4 := cartesianPower (⊤ : SimpleGraph (Fin 2)) (Fin 4)

instance : DecidableRel cube4.Adj :=
  inferInstanceAs (DecidableRel (cartesianPower (⊤ : SimpleGraph (Fin 2)) (Fin 4)).Adj)

def cubeToGrid (b : Bits4) : Fin 3 × Fin 3 :=
  (⟨(b 0).val + (b 1).val, by have := (b 0).isLt; have := (b 1).isLt; omega⟩,
   ⟨(b 2).val + (b 3).val, by have := (b 2).isLt; have := (b 3).isLt; omega⟩)

theorem cube_grid_edge : ∀ a b, cube4.Adj a b →
    (path3.boxProd path3).Adj (cubeToGrid a) (cubeToGrid b) := by decide

/-- Graph homomorphism `Q₄ → P₃ □ P₃ → F`. -/
def cubeToF (b : Bits4) : Fin 8 := retractGrid (cubeToGrid b)

theorem cube_F_edge (a b : Bits4) (h : cube4.Adj a b) :
    graphF.Adj (cubeToF a) (cubeToF b) :=
  grid_retract_edge _ _ (cube_grid_edge a b h)

private def coordinateBits (a : Fin 3) : Fin 2 × Fin 2 :=
  match a.val with
  | 0 => (0, 0)
  | 1 => (1, 0)
  | _ => (1, 1)

/-- Explicit right inverse (section) `F ↪ Q₄`. -/
def cubeSection (v : Fin 8) : Bits4 := fun i =>
  match i.val with
  | 0 => (coordinateBits (point v).1).1
  | 1 => (coordinateBits (point v).1).2
  | 2 => (coordinateBits (point v).2).1
  | _ => (coordinateBits (point v).2).2

theorem cube_F_section : ∀ v, cubeToF (cubeSection v) = v := by decide

theorem cube_F_surjective : Function.Surjective cubeToF :=
  fun v => ⟨cubeSection v, cube_F_section v⟩

theorem cube_F_power_edge {I : Type*} {a b : I → Bits4}
    (h : (cartesianPower cube4 I).Adj a b) :
    (cartesianPower graphF I).Adj (coordinateMap cubeToF a) (coordinateMap cubeToF b) :=
  coordinateMap_edge cube4 graphF cubeToF cube_F_edge h

theorem cube_F_power_surjective (I : Type*) :
    Function.Surjective (coordinateMap (I := I) cubeToF) :=
  coordinateMap_surjective cubeToF cube_F_surjective

theorem power_bound_transfer (I : Type*) [Fintype I] [DecidableEq I]
    (N k : ℕ) (h : UniversalAtMass (cartesianPower cube4 I) N k) :
    UniversalAtMass (cartesianPower graphF I) N k :=
  cartesianPower_universalAtMass cube4 graphF cubeToF cube_F_edge
    cube_F_surjective N k h

/-! ### Matching `16^|I|` diametric-pile obstruction and exact power threshold -/

/-- Dyadic weight `2^(4 - dist(x, 5))` on `F`, sending `3 ↦ 1` and `5 ↦ 16`. -/
def weightF (v : Fin 8) : ℕ :=
  match v.val with
  | 0 => 4
  | 1 => 2
  | 2 => 8
  | 3 => 1
  | 4 => 4
  | 5 => 16
  | 6 => 2
  | _ => 8

theorem weightF_edge : ∀ a b, graphF.Adj a b → weightF b ≤ 2 * weightF a := by decide

theorem weightF_eq_metric (v : Fin 8) : weightF v = 2 ^ (4 - graphF.dist v 5) := by
  rw [graphF_dist_eq]
  revert v; decide

theorem power_pile_lower_bound (I : Type*) [Fintype I] [DecidableEq I]
    (N : ℕ) (h : CanReachK (cartesianPower graphF I)
      (purePile (fun _ : I => (3 : Fin 8)) N) (fun _ => (5 : Fin 8)) 1) :
    16 ^ Fintype.card I ≤ N := by
  have hb := productWeight_canReachK graphF weightF weightF_edge
    (purePile (fun _ : I => (3 : Fin 8)) N) (fun _ => (5 : Fin 8)) 1 h
  rw [purePile_potential] at hb
  simpa [productWeight, weightF] using hb

theorem power_pile_nonreachability (I : Type*) [Fintype I] [DecidableEq I]
    (N : ℕ) (hN : N < 16 ^ Fintype.card I) :
    ¬ CanReachK (cartesianPower graphF I)
      (purePile (fun _ : I => (3 : Fin 8)) N) (fun _ => (5 : Fin 8)) 1 :=
  fun h => (Nat.not_le_of_gt hN) (power_pile_lower_bound I N h)

theorem not_universal_below_power (I : Type*) [Fintype I] [DecidableEq I]
    (N : ℕ) (hN : N < 16 ^ Fintype.card I) :
    ¬ UniversalAtMass (cartesianPower graphF I) N 1 :=
  fun h => power_pile_nonreachability I N hN
    (h (purePile (fun _ : I => (3 : Fin 8)) N) (purePile_mass _ _) (fun _ => (5 : Fin 8)))

theorem cube_power_cardinal (I : Type*) [Fintype I] :
    2 ^ Fintype.card (I × Fin 4) = 16 ^ Fintype.card I := by
  rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm, pow_mul]
  rfl

/-- Unconditional exact global pebbling threshold `π(F^{□I}) = 16^{|I|}` for every
finite index type `I` (including the empty type, where `16^0 = 1`). -/
theorem exact_power_threshold_of_physical_cube_bound (I : Type*) [Fintype I]
    [DecidableEq I] :
    UniversalAtMass (cartesianPower graphF I) (16 ^ Fintype.card I) 1 ∧
      ∀ N, N < 16 ^ Fintype.card I →
        ¬ UniversalAtMass (cartesianPower graphF I) N 1 := by
  have hcube :
      UniversalAtMass (cartesianPower (⊤ : SimpleGraph (Fin 2)) (I × Fin 4))
        (2 ^ Fintype.card (I × Fin 4)) 1 := by
    let e : Fin (Fintype.card (I × Fin 4)) ≃ I × Fin 4 :=
      (Fintype.equivFin (I × Fin 4)).symm
    exact universalAtMass_coordinateReindex (⊤ : SimpleGraph (Fin 2)) e _ _
      (finTwoCube_universalAtMass (Fintype.card (I × Fin 4)))
  rw [cube_power_cardinal] at hcube
  have hupper := power_bound_transfer I (16 ^ Fintype.card I) 1
    (universalAtMass_flatten (⊤ : SimpleGraph (Fin 2)) (16 ^ Fintype.card I) 1 hcube)
  exact ⟨hupper, not_universal_below_power I⟩

/-- Exact global threshold `π(F^{□k}) = 16^k` for every `k : ℕ`, including `k = 0`. -/
theorem fin_F_power_exact_threshold (k : ℕ) :
    UniversalAtMass (cartesianPower graphF (Fin k)) (16 ^ k) 1 ∧
      ∀ N, N < 16 ^ k →
        ¬ UniversalAtMass (cartesianPower graphF (Fin k)) N 1 := by
  simpa using exact_power_threshold_of_physical_cube_bound (Fin k)

/-- Explicit `k = 0` specialization: `π(F^{□0}) = 16^0 = 1`. -/
theorem F_zero_power_exact_1 :
    UniversalAtMass (cartesianPower graphF (Fin 0)) 1 1 ∧
      ∀ N, N < 1 → ¬ UniversalAtMass (cartesianPower graphF (Fin 0)) N 1 := by
  simpa using fin_F_power_exact_threshold 0

/-- Explicit `k = 1` specialization: `π(F) = 16`. -/
theorem F_one_global_16 :
    UniversalAtMass (cartesianPower graphF (Fin 1)) 16 1 ∧
      ∀ N, N < 16 → ¬ UniversalAtMass (cartesianPower graphF (Fin 1)) N 1 := by
  simpa using fin_F_power_exact_threshold 1

/-- Explicit `k = 2` specialization: global `π(F^{□2}) = 16^2 = 256`. -/
theorem F_square_global_256 :
    UniversalAtMass (cartesianPower graphF (Fin 2)) 256 1 ∧
      ∀ N, N < 256 → ¬ UniversalAtMass (cartesianPower graphF (Fin 2)) N 1 := by
  simpa using fin_F_power_exact_threshold 2

/-! ### Exact single-graph rooted prices and helper-obstruction illustrations -/

/-- The corner roots `3` and `5` both have exact rooted price `16`. -/
theorem F_root_3_exact_16 :
    (∀ C : Config (Fin 8), mass C = 16 → CanReachK graphF C 3 1) ∧
      ¬ CanReachK graphF (purePile (5 : Fin 8) 15) 3 1 := by
  constructor
  · intro C hC
    have h1 := (fin_F_power_exact_threshold 1).1
    let C1 : Config (Fin 1 → Fin 8) := fun x => C (x 0)
    have hsum : (∑ x : Fin 1 → Fin 8, C1 x) = 16 := by
      let e : (Fin 1 → Fin 8) ≃ Fin 8 := Equiv.funUnique (Fin 1) (Fin 8)
      calc (∑ x : Fin 1 → Fin 8, C (x 0)) = ∑ v : Fin 8, C v :=
            Fintype.sum_equiv e (fun x : Fin 1 → Fin 8 => C (x 0)) C (fun _ => rfl)
        _ = 16 := hC
    have hr := h1 C1 (by simpa using hsum) (fun _ => (3 : Fin 8))
    let f : (Fin 1 → Fin 8) → Fin 8 := fun x => x 0
    have hf : ∀ a b, (cartesianPower graphF (Fin 1)).Adj a b → graphF.Adj (f a) (f b) := by
      rintro a b ⟨i, hi, _⟩
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0; exact hi
    have hpush := pushConfig_canReachK (cartesianPower graphF (Fin 1)) graphF f hf
      C1 (fun _ => (3 : Fin 8)) 1 hr
    have heq : pushConfig f C1 = C := by
      funext v
      unfold pushConfig weightedPotential
      rw [Finset.sum_eq_single (fun _ : Fin 1 => v)]
      · simp [f, C1]
      · intro x _ hne
        have : f x ≠ v := fun h => hne (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
        simp [this]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    simpa [heq, f] using hpush
  · intro h
    let w3 : Fin 8 → ℕ := fun v => 2 ^ (4 - distF v 3)
    have hw3 : ∀ a b, graphF.Adj a b → w3 b ≤ 2 * w3 a := by decide
    have hb := weightedPotential_canReachK graphF w3 (purePile (5 : Fin 8) 15) 3 1 hw3 h
    rw [purePile_potential] at hb
    have hval : 1 * w3 3 = 16 := by decide
    have h5 : w3 5 = 1 := by decide
    rw [hval, h5] at hb
    omega

theorem F_root_5_exact_16 :
    (∀ C : Config (Fin 8), mass C = 16 → CanReachK graphF C 5 1) ∧
      ¬ CanReachK graphF (purePile (3 : Fin 8) 15) 5 1 := by
  constructor
  · intro C hC
    have h1 := (fin_F_power_exact_threshold 1).1
    let C1 : Config (Fin 1 → Fin 8) := fun x => C (x 0)
    have hsum : (∑ x : Fin 1 → Fin 8, C1 x) = 16 := by
      let e : (Fin 1 → Fin 8) ≃ Fin 8 := Equiv.funUnique (Fin 1) (Fin 8)
      calc (∑ x : Fin 1 → Fin 8, C (x 0)) = ∑ v : Fin 8, C v :=
            Fintype.sum_equiv e (fun x : Fin 1 → Fin 8 => C (x 0)) C (fun _ => rfl)
        _ = 16 := hC
    have hr := h1 C1 (by simpa using hsum) (fun _ => (5 : Fin 8))
    let f : (Fin 1 → Fin 8) → Fin 8 := fun x => x 0
    have hf : ∀ a b, (cartesianPower graphF (Fin 1)).Adj a b → graphF.Adj (f a) (f b) := by
      rintro a b ⟨i, hi, _⟩
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0; exact hi
    have hpush := pushConfig_canReachK (cartesianPower graphF (Fin 1)) graphF f hf
      C1 (fun _ => (5 : Fin 8)) 1 hr
    have heq : pushConfig f C1 = C := by
      funext v
      unfold pushConfig weightedPotential
      rw [Finset.sum_eq_single (fun _ : Fin 1 => v)]
      · simp [f, C1]
      · intro x _ hne
        have : f x ≠ v := fun h => hne (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
        simp [this]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    simpa [heq, f] using hpush
  · intro h
    have hb := weightedPotential_canReachK graphF weightF (purePile (3 : Fin 8) 15) 5 1
      weightF_edge h
    rw [purePile_potential] at hb
    simp [weightF] at hb

/-- The center root `4` fails at mass `7` (one pebble on every other vertex). -/
theorem F_root_4_not_at_7 :
    ¬ CanReachK graphF (fun v => if v = 4 then 0 else 1) 4 1 := by
  intro h
  obtain ⟨D, hsteps, hroot⟩ := h
  cases hsteps with
  | refl => simp at hroot
  | step hfirst _ =>
      cases hfirst with
      | move u _ _ _ _ hstock _ _ _ =>
          have hs : 2 ≤ (if u = (4 : Fin 8) then 0 else 1) := hstock
          split_ifs at hs <;> omega

end PaperR4.GraphF
