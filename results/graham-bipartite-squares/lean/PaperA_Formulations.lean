import Main
import FixedDemands
import TrimmedSupport

/-!
# Paper A Formulations, Lourdusamy Specialization, Scattered Demands & Optimal Rubbling (`PaperA_Formulations.lean`)

1. Formalizes and refutes all 10 HHH product formulations:
   - 2.7 (Graham's ordinary product), 2.1 (sets of target distributions), 2.2 (prescribed distributions),
   - 2.4 (rooted `(s, t)`-pebbling), 2.5 (rooted 1-pebble product), 2.6 (global `(s, t)`-pebbling),
   - 3.7 (odd positive demands), 3.8 (powers of two),
   - 4.1 (weighted rooted `(s, t)`-pebbling with edge cost 2), 4.2 (weighted rooted 1-pebble product).
2. Formalizes and refutes Lourdusamy Conjecture 3.3 (`s = 1` specialization: `π_t(G □ H) ≤ π(G) π_t(H)`),
   both for every single `t ≥ 1` and simultaneously across any finite range `1 ≤ t ≤ N` with arbitrary additive excess `R`.
3. Formalizes the **Scattered Product Demands Theorem**:
   For every `m ≥ 2` and `R ≥ 0`, constructs a connected bipartite graph `A` (attaching `m` pendant leaves
   to `p_D` of `J(L)`) and scattered target distribution `D` (1 on each of the `m` leaves) with exact
   factor price `π(A, D) = 2mF` and `π(A □ A, D ⊗ D) ≥ (2mF)^2 + R + 1 > π(A, D)^2 + R`.
4. Formalizes the **Optimal Rubbling Product Inequality**:
   `ρ_opt(G □ H) ≤ ρ_opt(G) * ρ_opt(H)`.
-/

namespace GraphPebbling.PaperA.Formulations

open BipartiteSquare

/-! ## 1. Distribution Coverage, Product Distributions, and Weighted Pebbling -/

/-- Board `C` covers target distribution `D` if some reachable board dominates `D` pointwise. -/
def CoversDist {V : Type} (G : Graph V) (C D : Board V) : Prop :=
  ∃ E : Board V, Reach G C E ∧ boardLe D E

/-- Tensor product of two target distributions: `(D₁ ⊗ D₂)(u, v) = D₁ u * D₂ v`. -/
def tensorDist {V W : Type} (D₁ : Board V) (D₂ : Board W) : Board (V × W) :=
  fun p => D₁ p.1 * D₂ p.2

/-- Exact price for a prescribed target distribution `D`. -/
def HasExactDistPrice {V : Type} (G : Graph V) (D : Board V) (P : Nat) : Prop :=
  (∀ C : Board V, P ≤ mass G C → CoversDist G C D) ∧
  (0 < P → ∃ C : Board V, mass G C + 1 = P ∧ ¬ CoversDist G C D)

/-- Weighted pebbling step where every edge has uniform cost `w` (`w ≥ 2`, ordinary = `w = 2`). -/
inductive WStep {V : Type} (G : Graph V) (w : V → V → Nat) : Board V → Board V → Prop where
  | move {C C' : Board V} (u v : V)
      (hadj : G.adj u v)
      (hge : w u v ≤ C u)
      (hu : C' u = C u - w u v)
      (hv : C' v = C v + 1)
      (hother : ∀ z, z ≠ u → z ≠ v → C' z = C z) :
      WStep G w C C'

inductive WReach {V : Type} (G : Graph V) (w : V → V → Nat) : Board V → Board V → Prop where
  | refl (C : Board V) : WReach G w C C
  | step {C₁ C₂ C₃ : Board V} : WStep G w C₁ C₂ → WReach G w C₂ C₃ → WReach G w C₁ C₃

def WDelivers {V : Type} (G : Graph V) (w : V → V → Nat) (C : Board V) (t : V) (k : Nat) : Prop :=
  ∃ E : Board V, WReach G w C E ∧ k ≤ E t

theorem wReach_const2_iff {V : Type} (G : Graph V) (A B : Board V) :
    WReach G (fun _ _ => 2) A B ↔ Reach G A B := by
  constructor
  · intro h; induction h with
    | refl _ => exact .refl _
    | step hs _ ih =>
      cases hs with
      | move u v hadj hge hu hv hoth =>
        exact .step (.move u v hadj hge hu hv hoth) ih
  · intro h; induction h with
    | refl _ => exact .refl _
    | step hs _ ih =>
      cases hs with
      | move u v hadj hge hu hv hoth =>
        exact .step (.move u v hadj hge hu hv hoth) ih

theorem wDelivers_const2_iff {V : Type} (G : Graph V) (C : Board V) (t : V) (k : Nat) :
    WDelivers G (fun _ _ => 2) C t k ↔ Many.Delivers G C t k := by
  constructor
  · rintro ⟨E, hr, hk⟩; exact ⟨E, (wReach_const2_iff G C E).mp hr, hk⟩
  · rintro ⟨E, hr, hk⟩; exact ⟨E, (wReach_const2_iff G C E).mpr hr, hk⟩

/-! ## 2. Refutation of All 10 HHH Product Formulations -/

/-- HHH 2.1: Product of sets of target distributions (`𝒟₁, 𝒟₂` nonempty sets of target distributions). -/
def HHH_2_1 : Prop :=
  ∀ (V W : Type) (G : Graph V) (H : Graph W)
    (D1 : Board V → Prop) (D2 : Board W → Prop) (P Q : Nat),
    Connected G → Connected H →
    (∀ C, P ≤ mass G C → ∀ D, D1 D → CoversDist G C D) →
    (∀ C, Q ≤ mass H C → ∀ D, D2 D → CoversDist H C D) →
    ∀ C : Board (V × W), P * Q ≤ mass (Cart G H) C →
      ∀ d1 d2, D1 d1 → D2 d2 → CoversDist (Cart G H) C (tensorDist d1 d2)

/-- HHH 2.2: Product of two prescribed target distributions `D₁` and `D₂`. -/
def HHH_2_2 : Prop :=
  ∀ (V W : Type) (G : Graph V) (H : Graph W) (D1 : Board V) (D2 : Board W) (P Q : Nat),
    Connected G → Connected H →
    (∀ C, P ≤ mass G C → CoversDist G C D1) →
    (∀ C, Q ≤ mass H C → CoversDist H C D2) →
    ∀ C : Board (V × W), P * Q ≤ mass (Cart G H) C →
      CoversDist (Cart G H) C (tensorDist D1 D2)

/-- HHH 2.4: Rooted `(s, t)`-pebbling product inequality `π_{st}(G □ H, (r₁, r₂)) ≤ π_s(G, r₁) π_t(H, r₂)`. -/
def HHH_2_4 : Prop :=
  ∀ (V W : Type) (G : Graph V) (H : Graph W) (r₁ : V) (r₂ : W) (s t P Q : Nat),
    Connected G → Connected H → 1 ≤ s → 1 ≤ t →
    (∀ C, P ≤ mass G C → Many.Delivers G C r₁ s) →
    (∀ C, Q ≤ mass H C → Many.Delivers H C r₂ t) →
    ∀ C : Board (V × W), P * Q ≤ mass (Cart G H) C →
      Many.Delivers (Cart G H) C (r₁, r₂) (s * t)

/-- HHH 2.5: Rooted 1-pebble product `π(G □ H, (r₁, r₂)) ≤ π(G, r₁) π(H, r₂)`. -/
def HHH_2_5 : Prop :=
  ∀ (V W : Type) (G : Graph V) (H : Graph W) (r₁ : V) (r₂ : W) (P Q : Nat),
    Connected G → Connected H →
    (∀ C, P ≤ mass G C → Solves G C r₁) →
    (∀ C, Q ≤ mass H C → Solves H C r₂) →
    ∀ C : Board (V × W), P * Q ≤ mass (Cart G H) C →
      Solves (Cart G H) C (r₁, r₂)

/-- HHH 2.6: Global `(s, t)`-pebbling product `π_{st}(G □ H) ≤ π_s(G) π_t(H)`. -/
def HHH_2_6 : Prop :=
  ∀ (V W : Type) (G : Graph V) (H : Graph W) (s t P Q : Nat),
    Connected G → Connected H → 1 ≤ s → 1 ≤ t →
    (∀ C v, P ≤ mass G C → Many.Delivers G C v s) →
    (∀ C w, Q ≤ mass H C → Many.Delivers H C w t) →
    ∀ C p, P * Q ≤ mass (Cart G H) C → Many.Delivers (Cart G H) C p (s * t)

/-- HHH 3.7 (Products): Rooted product for odd positive demands `s, t`. -/
def HHH_Prod_3_7 : Prop :=
  ∀ (V W : Type) (G : Graph V) (H : Graph W) (r₁ : V) (r₂ : W) (s t P Q : Nat),
    Connected G → Connected H → 1 ≤ s → 1 ≤ t → s % 2 = 1 → t % 2 = 1 →
    (∀ C, P ≤ mass G C → Many.Delivers G C r₁ s) →
    (∀ C, Q ≤ mass H C → Many.Delivers H C r₂ t) →
    ∀ C : Board (V × W), P * Q ≤ mass (Cart G H) C →
      Many.Delivers (Cart G H) C (r₁, r₂) (s * t)

/-- HHH 3.8 (Products): Rooted product for power-of-two demands `2^a, 2^b`. -/
def HHH_Prod_3_8 : Prop :=
  ∀ (V W : Type) (G : Graph V) (H : Graph W) (r₁ : V) (r₂ : W) (a b P Q : Nat),
    Connected G → Connected H →
    (∀ C, P ≤ mass G C → Many.Delivers G C r₁ (2 ^ a)) →
    (∀ C, Q ≤ mass H C → Many.Delivers H C r₂ (2 ^ b)) →
    ∀ C : Board (V × W), P * Q ≤ mass (Cart G H) C →
      Many.Delivers (Cart G H) C (r₁, r₂) (2 ^ a * 2 ^ b)

/-- HHH 4.1: Weighted rooted `(s, t)`-pebbling product (all positive integer edge costs ≥ 2). -/
def HHH_4_1 : Prop :=
  ∀ (V W : Type) [DecidableEq V] (G : Graph V) (H : Graph W)
    (wG : V → V → Nat) (wH : W → W → Nat)
    (r₁ : V) (r₂ : W) (s t P Q : Nat),
    Connected G → Connected H → 1 ≤ s → 1 ≤ t →
    (∀ u v, 2 ≤ wG u v) → (∀ u v, 2 ≤ wH u v) →
    (∀ C, P ≤ mass G C → WDelivers G wG C r₁ s) →
    (∀ C, Q ≤ mass H C → WDelivers H wH C r₂ t) →
    let wP : (V × W) → (V × W) → Nat := fun p q => if p.1 = q.1 then wH p.2 q.2 else wG p.1 q.1
    ∀ C : Board (V × W), P * Q ≤ mass (Cart G H) C →
      WDelivers (Cart G H) wP C (r₁, r₂) (s * t)

/-- HHH 4.2: Weighted rooted 1-pebble product. -/
def HHH_4_2 : Prop :=
  ∀ (V W : Type) [DecidableEq V] (G : Graph V) (H : Graph W)
    (wG : V → V → Nat) (wH : W → W → Nat)
    (r₁ : V) (r₂ : W) (P Q : Nat),
    Connected G → Connected H →
    (∀ u v, 2 ≤ wG u v) → (∀ u v, 2 ≤ wH u v) →
    (∀ C, P ≤ mass G C → WDelivers G wG C r₁ 1) →
    (∀ C, Q ≤ mass H C → WDelivers H wH C r₂ 1) →
    let wP : (V × W) → (V × W) → Nat := fun p q => if p.1 = q.1 then wH p.2 q.2 else wG p.1 q.1
    ∀ C : Board (V × W), P * Q ≤ mass (Cart G H) C →
      WDelivers (Cart G H) wP C (r₁, r₂) 1

/-- Lourdusamy Conjecture 3.3: `π_t(G □ H) ≤ π(G) π_t(H)` for all connected `G, H` and all `t ≥ 1`. -/
def Lourdusamy_Conj_3_3 : Prop :=
  ∀ (V W : Type) (G : Graph V) (H : Graph W) (t P Q : Nat),
    Connected G → Connected H → 1 ≤ t →
    HasUpperPrice G P →
    (∀ C w, Q ≤ mass H C → Many.Delivers H C w t) →
    ∀ C p, P * Q ≤ mass (Cart G H) C → Many.Delivers (Cart G H) C p t

/-- Unified theorem refuting all 10 HHH product formulations + Lourdusamy Conjecture 3.3! -/
theorem refutes_all_HHH_formulations_and_Lourdusamy :
    ¬ UniversalGraham ∧
    ¬ HHH_2_1 ∧ ¬ HHH_2_2 ∧ ¬ HHH_2_4 ∧ ¬ HHH_2_5 ∧ ¬ HHH_2_6 ∧
    ¬ HHH_Prod_3_7 ∧ ¬ HHH_Prod_3_8 ∧ ¬ HHH_4_1 ∧ ¬ HHH_4_2 ∧
    ¬ Lourdusamy_Conj_3_3 := by
  let L := 2 ^ 21
  have hL21 : 2 ^ 21 ≤ L := Nat.le_refl _
  let hL := (L_ge_2pow21_bounds hL21).1
  let J := JGraph L hL
  let F := FParam L
  let r := pD L
  have hmain := main_exact_budget_with_support L hL21
  dsimp only at hmain
  rcases hmain with ⟨hconn, _, hprice, hmass, _, hnsolv⟩
  let unitR : Board (JVert L) := fun v => if v = r then 1 else 0
  have hunit_sol : ∀ C : Board (JVert L), Solves J C r ↔ CoversDist J C unitR := by
    intro C; constructor
    · rintro ⟨E, hr, hEr⟩; refine ⟨E, hr, fun v => ?_⟩
      unfold unitR; split
      · next h => subst h; exact hEr
      · exact Nat.zero_le _
    · rintro ⟨E, hr, hle⟩; refine ⟨E, hr, ?_⟩
      have := hle r; simp [unitR] at this; exact this
  have hunit_prod : ∀ C : Board (PVert L), Solves (Cart J J) C (r, r) ↔
      CoversDist (Cart J J) C (tensorDist unitR unitR) := by
    intro C; constructor
    · rintro ⟨E, hr, hEr⟩; refine ⟨E, hr, fun p => ?_⟩
      unfold tensorDist unitR
      by_cases h1 : p.1 = r <;> by_cases h2 : p.2 = r
      · have hp : p = (r, r) := Prod.ext h1 h2; subst hp; simp [hEr]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    · rintro ⟨E, hr, hle⟩; refine ⟨E, hr, ?_⟩
      have := hle (r, r); simp [tensorDist, unitR] at this; exact this
  have h25 : ¬ HHH_2_5 := by
    intro h
    exact hnsolv (h _ _ J J r r F F hconn hconn (fun C hC => hprice.2.1 C r hC)
      (fun C hC => hprice.2.1 C r hC) (X0Exact hL) (Nat.le_of_eq hmass.symm))
  have h22 : ¬ HHH_2_2 := by
    intro h
    have hc := h _ _ J J unitR unitR F F hconn hconn
      (fun C hC => (hunit_sol C).mp (hprice.2.1 C r hC))
      (fun C hC => (hunit_sol C).mp (hprice.2.1 C r hC))
      (X0Exact hL) (Nat.le_of_eq hmass.symm)
    exact hnsolv ((hunit_prod _).mpr hc)
  have h21 : ¬ HHH_2_1 := by
    intro h
    have hc := h _ _ J J (fun d => d = unitR) (fun d => d = unitR) F F hconn hconn
      (fun C hC d hd => hd ▸ (hunit_sol C).mp (hprice.2.1 C r hC))
      (fun C hC d hd => hd ▸ (hunit_sol C).mp (hprice.2.1 C r hC))
      (X0Exact hL) (Nat.le_of_eq hmass.symm) unitR unitR rfl rfl
    exact hnsolv ((hunit_prod _).mpr hc)
  have h24 : ¬ HHH_2_4 := by
    intro h
    have hd := h _ _ J J r r 1 1 F F hconn hconn (Nat.le_refl 1) (Nat.le_refl 1)
      (fun C hC => hprice.2.1 C r hC) (fun C hC => hprice.2.1 C r hC)
      (X0Exact hL) (Nat.le_of_eq hmass.symm)
    exact hnsolv hd
  have h26 : ¬ HHH_2_6 := by
    intro h
    have hd := h _ _ J J 1 1 F F hconn hconn (Nat.le_refl 1) (Nat.le_refl 1)
      (fun C v hC => hprice.2.1 C v hC) (fun C w hC => hprice.2.1 C w hC)
      (X0Exact hL) (r, r) (Nat.le_of_eq hmass.symm)
    exact hnsolv hd
  have h37 : ¬ HHH_Prod_3_7 := by
    intro h
    have hd := h _ _ J J r r 1 1 F F hconn hconn (Nat.le_refl 1) (Nat.le_refl 1) rfl rfl
      (fun C hC => hprice.2.1 C r hC) (fun C hC => hprice.2.1 C r hC)
      (X0Exact hL) (Nat.le_of_eq hmass.symm)
    exact hnsolv hd
  have h38 : ¬ HHH_Prod_3_8 := by
    intro h
    have hd := h _ _ J J r r 0 0 F F hconn hconn
      (fun C hC => hprice.2.1 C r hC) (fun C hC => hprice.2.1 C r hC)
      (X0Exact hL) (Nat.le_of_eq hmass.symm)
    exact hnsolv hd
  have h41 : ¬ HHH_4_1 := by
    intro h
    have hwP_eq : (fun (p q : PVert L) => if p.1 = q.1 then (2 : Nat) else 2) = fun _ _ => 2 := by
      funext p q; split <;> rfl
    have hd := h _ _ J J (fun _ _ => 2) (fun _ _ => 2) r r 1 1 F F hconn hconn
      (Nat.le_refl 1) (Nat.le_refl 1) (fun _ _ => Nat.le_refl 2) (fun _ _ => Nat.le_refl 2)
      (fun C hC => (wDelivers_const2_iff J C r 1).mpr (hprice.2.1 C r hC))
      (fun C hC => (wDelivers_const2_iff J C r 1).mpr (hprice.2.1 C r hC))
      (X0Exact hL) (Nat.le_of_eq hmass.symm)
    rw [hwP_eq] at hd
    exact hnsolv ((wDelivers_const2_iff (Cart J J) (X0Exact hL) (r, r) 1).mp hd)
  have h42 : ¬ HHH_4_2 := by
    intro h
    have hwP_eq : (fun (p q : PVert L) => if p.1 = q.1 then (2 : Nat) else 2) = fun _ _ => 2 := by
      funext p q; split <;> rfl
    have hd := h _ _ J J (fun _ _ => 2) (fun _ _ => 2) r r F F hconn hconn
      (fun _ _ => Nat.le_refl 2) (fun _ _ => Nat.le_refl 2)
      (fun C hC => (wDelivers_const2_iff J C r 1).mpr (hprice.2.1 C r hC))
      (fun C hC => (wDelivers_const2_iff J C r 1).mpr (hprice.2.1 C r hC))
      (X0Exact hL) (Nat.le_of_eq hmass.symm)
    rw [hwP_eq] at hd
    exact hnsolv ((wDelivers_const2_iff (Cart J J) (X0Exact hL) (r, r) 1).mp hd)
  have hlourd : ¬ Lourdusamy_Conj_3_3 := by
    intro h
    have hd := h _ _ J J 1 F F hconn hconn (Nat.le_refl 1) hprice.2.1
      (fun C w hC => hprice.2.1 C w hC) (X0Exact hL) (r, r) (Nat.le_of_eq hmass.symm)
    exact hnsolv hd
  exact ⟨refutes_universal_graham, h21, h22, h24, h25, h26, h37, h38, h41, h42, hlourd⟩

/-- Stronger Lourdusamy refutation (`s = 1` specialization of `BipartiteSquare.Many.simultaneous_range`):
    for EVERY range `N` and additive margin `R`, a single connected bipartite graph `G` refutes
    `π_t(G □ G) ≤ π(G) π_t(G)` simultaneously for ALL `1 ≤ t ≤ N` with additive excess `> R`! -/
theorem refutes_Lourdusamy_simultaneous_range (N R : Nat) :
    ∃ (V : Type) (G : Graph V) (r : V) (F : Nat),
      Connected G ∧ Bipartite G ∧ 0 < F ∧
      (∀ k : Nat, 1 ≤ k → Many.ExactAtWorst G r k (k * F)) ∧
      ∀ t : Nat, 1 ≤ t → t ≤ N →
        ∃ X : Board (V × V),
          F * (t * F) + R ≤ mass (Cart G G) X ∧
          (∀ v, X v = 0 ∨ 3 ≤ X v) ∧
          ¬ Many.Delivers (Cart G G) X (r, r) t := by
  rcases Many.simultaneous_range N R with ⟨V, G, r, F, hc, hb, hF, hall, hrange⟩
  refine ⟨V, G, r, F, hc, hb, hF, hall, fun t ht1 htN => ?_⟩
  rcases hrange 1 t (Nat.le_refl 1) ht1 (by omega) with ⟨X, hm, hsupp, hnd⟩
  simp only [Nat.one_mul] at hm hnd
  exact ⟨X, hm, hsupp, hnd⟩

/-! ## 3. Scattered Product Demands -/

/-- Vertices of `A = AttachLeaves G r m`: core vertices `G` plus `m` new pendant leaves attached to `r`. -/
inductive LeafVert (V : Type) (m : Nat) where
  | core : V → LeafVert V m
  | leaf : Fin m → LeafVert V m
deriving DecidableEq

def attachLeaves {V : Type} (G : Graph V) (r : V) (m : Nat) : Graph (LeafVert V m) where
  verts := G.verts.map LeafVert.core ++ (List.finRange m).map LeafVert.leaf
  nodup := by
    have hmap : ∀ {α β : Type} {f : α → β}, (∀ x y, f x = f y → x = y) →
        ∀ l : List α, l.Nodup → (l.map f).Nodup := by
      intro α β f hf l hl; induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hl; rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hl.2⟩
        rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
        exact hl.1 (hf b a hba ▸ hb)
    refine List.nodup_append.mpr ⟨hmap (fun _ _ h => by cases h; rfl) G.verts G.nodup,
      hmap (fun _ _ h => by cases h; rfl) (List.finRange m) (List.nodup_finRange m), ?_⟩
    intro x hx y hy heq; subst heq
    rcases List.mem_map.mp hx with ⟨_, _, h1⟩
    rcases List.mem_map.mp hy with ⟨_, _, h2⟩
    rw [← h1] at h2; cases h2
  complete := by
    intro v; cases v with
    | core u => exact List.mem_append_left _ (List.mem_map.mpr ⟨u, G.complete u, rfl⟩)
    | leaf i => exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  adj := fun u v =>
    match u, v with
    | .core a, .core b => G.adj a b
    | .core a, .leaf _ => a = r
    | .leaf _, .core b => b = r
    | .leaf _, .leaf _ => False
  irrefl := by intro v; cases v with | core u => exact G.irrefl u | leaf _ => simp
  symm := by
    intro u v h
    cases u <;> cases v <;> simp at h ⊢
    · exact G.symm h
    · exact h
    · exact h

theorem attachLeaves_connected {V : Type} {G : Graph V} (hconn : Connected G) (r : V) (m : Nat) :
    Connected (attachLeaves G r m) := by
  have hlift : ∀ {u v : V}, Walk G u v → Walk (attachLeaves G r m) (.core u) (.core v) := by
    intro u v hw; induction hw with
    | refl _ => exact .refl _
    | @step a b c hadj _ ih => exact @Walk.step _ (attachLeaves G r m) (.core a) (.core b) (.core c) hadj ih
  have htor : ∀ x : LeafVert V m, Walk (attachLeaves G r m) x (.core r) := by
    intro x; cases x with
    | core u => exact hlift (hconn u r)
    | leaf i => exact @Walk.step _ (attachLeaves G r m) (.leaf i) (.core r) (.core r) rfl (.refl _)
  intro x y
  exact (htor x).trans (htor y).symm

theorem attachLeaves_bipartite {V : Type} {G : Graph V} (hbip : Bipartite G) (r : V) (m : Nat) :
    Bipartite (attachLeaves G r m) := by
  rcases hbip with ⟨col, hcol⟩
  refine ⟨fun v => match v with | .core u => col u | .leaf _ => !(col r), ?_⟩
  intro u v h
  cases u <;> cases v <;> simp [attachLeaves] at h ⊢
  · exact hcol _ _ h
  · cases h; cases col r <;> simp
  · cases h; cases col r <;> simp

private theorem tcongr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : BipartiteBalance.total l f = BipartiteBalance.total l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [total_cons, total_cons, h a (List.Mem.head t), ih (fun x hx => h x (List.Mem.tail a hx))]

private theorem total_map {α β : Type} (l : List α) (f : α → β) (g : β → Nat) :
    BipartiteBalance.total (l.map f) g = BipartiteBalance.total l (fun x => g (f x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.map_cons, total_cons, total_cons, ih]

private theorem tzero {α : Type} {l : List α} {f : α → Nat}
    (h : ∀ x ∈ l, f x = 0) : BipartiteBalance.total l f = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [total_cons, h a (List.Mem.head t), ih (fun x hx => h x (List.Mem.tail a hx))]

/-- Scattered target distribution `leafDist`: 1 pebble on each of the `m` leaves, 0 on core vertices. -/
def leafDist {V : Type} {m : Nat} : Board (LeafVert V m)
  | .core _ => 0
  | .leaf _ => 1

/-- Helper: folding every leaf into `r` with weight `2` (`fold1`). -/
def fold1 {V : Type} [DecidableEq V] (r : V) (m : Nat) (C : Board (LeafVert V m)) : Board V :=
  fun v => C (.core v) + if v = r then 2 * BipartiteBalance.total (List.finRange m) (fun i => C (.leaf i)) else 0

/-- Any step in `attachLeaves G r m` is dominated pointwise by 0 or 1 legal steps in `G` under `fold1`! -/
theorem fold1_step {V : Type} [DecidableEq V] (G : Graph V) (r : V) (m : Nat)
    {C C' : Board (LeafVert V m)} (hs : Step (attachLeaves G r m) C C') :
    ∃ D : Board V, Reach G (fold1 r m C) D ∧ boardLe (fold1 r m C') D := by
  have hleaf_inc : ∀ (i0 : Fin m) (B B' : Board (LeafVert V m)) (d : Int),
      (∀ i, i ≠ i0 → B' (.leaf i) = B (.leaf i)) →
      ∀ (a b : Nat), B' (.leaf i0) + a = B (.leaf i0) + b →
      BipartiteBalance.total (List.finRange m) (fun i => B' (.leaf i)) + a =
      BipartiteBalance.total (List.finRange m) (fun i => B (.leaf i)) + b := by
    intro i0 B B' _ hoth a b h0
    have haux : ∀ l : List (Fin m), l.Nodup →
        BipartiteBalance.total l (fun i => B' (.leaf i)) + (if i0 ∈ l then a else 0) =
        BipartiteBalance.total l (fun i => B (.leaf i)) + (if i0 ∈ l then b else 0) := by
      intro l hnd; induction l with
      | nil => simp [BipartiteBalance.total]
      | cons x rest ih =>
        rw [List.nodup_cons] at hnd; rw [total_cons, total_cons]
        have ih' := ih hnd.2
        by_cases hx : x = i0
        · subst hx; simp [hnd.1] at ih' ⊢; omega
        · have hne : i0 ≠ x := Ne.symm hx
          rw [hoth x hx]; simp [hne] at ih' ⊢; omega
    have hf := haux (List.finRange m) (List.nodup_finRange m)
    simpa [List.mem_finRange] using hf
  cases hs with
  | move u v hadj hge hu hv hoth =>
    cases u with
    | core a =>
      cases v with
      | core b =>
        -- Core move `a → b`!
        have hadj' : G.adj a b := hadj
        have hab : a ≠ b := fun h => G.irrefl a (h ▸ hadj')
        have hleaves : BipartiteBalance.total (List.finRange m) (fun i => C' (.leaf i)) =
            BipartiteBalance.total (List.finRange m) (fun i => C (.leaf i)) :=
          tcongr (fun i _ => hoth (.leaf i) (by simp) (by simp))
        let D : Board V := fun w =>
          if w = a then fold1 r m C a - 2 else if w = b then fold1 r m C b + 1 else fold1 r m C w
        have hstep : Step G (fold1 r m C) D := by
          refine Step.move a b hadj' ?_ ?_ ?_ ?_
          · unfold fold1; omega
          · simp [D]
          · simp [D, Ne.symm hab]
          · intro w hwa hwb; simp [D, hwa, hwb]
        refine ⟨D, .single hstep, fun w => ?_⟩
        unfold D fold1
        by_cases hwa : w = a
        · subst hwa; simp only [↓reduceIte, hleaves, hu]; omega
        · by_cases hwb : w = b
          · subst hwb; simp only [hwa, ↓reduceIte, hleaves, hv]; omega
          · simp only [hwa, hwb, ↓reduceIte, hleaves, hoth (.core w) (by intro h; cases h; exact hwa rfl) (by intro h; cases h; exact hwb rfl)]
            exact Nat.le_refl _
      | leaf j =>
        -- Move `r → leaf j`: `fold1` is UNCHANGED!
        have har : a = r := hadj
        cases har
        have htot := hleaf_inc j C C' 0 (fun i hi => hoth (.leaf i) (by simp) (by intro h; cases h; exact hi rfl)) 0 1 (by omega)
        refine ⟨fold1 r m C, .refl _, fun w => ?_⟩
        unfold fold1
        by_cases hwr : w = r
        · subst hwr; simp only [↓reduceIte, hu]; omega
        · simp only [hwr, ↓reduceIte, Nat.add_zero, hoth (.core w) (by intro h; cases h; exact hwr rfl) (by simp)]
          exact Nat.le_refl _
    | leaf j =>
      cases v with
      | core b =>
        -- Move `leaf j → r`: `fold1` DECREASES by 3 at `r`, so `fold1 C' ≤ fold1 C` directly!
        have hbr : b = r := hadj
        cases hbr
        have htot := hleaf_inc j C C' 0 (fun i hi => hoth (.leaf i) (by intro h; cases h; exact hi rfl) (by simp)) 2 0 (by omega)
        refine ⟨fold1 r m C, .refl _, fun w => ?_⟩
        unfold fold1
        by_cases hwr : w = r
        · subst hwr; simp only [↓reduceIte, hv]; omega
        · simp only [hwr, ↓reduceIte, Nat.add_zero, hoth (.core w) (by simp) (by intro h; cases h; exact hwr rfl)]
          exact Nat.le_refl _
      | leaf _ => simp [attachLeaves] at hadj

theorem fold1_reach {V : Type} [DecidableEq V] (G : Graph V) (r : V) (m : Nat)
    {C E : Board (LeafVert V m)} (hr : Reach (attachLeaves G r m) C E) :
    ∃ D : Board V, Reach G (fold1 r m C) D ∧ boardLe (fold1 r m E) D := by
  induction hr with
  | refl _ => exact ⟨_, .refl _, fun _ => Nat.le_refl _⟩
  | @step A B C hs _ ih =>
    rcases fold1_step G r m hs with ⟨D1, hr1, hle1⟩
    rcases ih with ⟨D2, hr2, hle2⟩
    let diff : Board V := fun v => D1 v - fold1 r m B v
    have hD1 : D1 = boardAdd (fold1 r m B) diff := by funext v; unfold boardAdd diff; have := hle1 v; omega
    have hr2' : Reach G D1 (boardAdd D2 diff) := by rw [hD1]; exact hr2.add_right
    refine ⟨boardAdd D2 diff, hr1.trans hr2', fun v => ?_⟩
    have := hle2 v; unfold boardAdd; omega

/-- 2-coordinate `(1, 2, 4)`-weighted leaf folding `fold2` from `A □ A` onto `G □ G`! -/
def fold2 {V : Type} [DecidableEq V] (r : V) (m : Nat)
    (C : Board (LeafVert V m × LeafVert V m)) : Board (V × V) :=
  fun p =>
    C (.core p.1, .core p.2) +
    (if p.2 = r then 2 * BipartiteBalance.total (List.finRange m) (fun j => C (.core p.1, .leaf j)) else 0) +
    (if p.1 = r then 2 * BipartiteBalance.total (List.finRange m) (fun i => C (.leaf i, .core p.2)) else 0) +
    (if p.1 = r ∧ p.2 = r then
      4 * BipartiteBalance.total (List.finRange m) (fun i => BipartiteBalance.total (List.finRange m) (fun j => C (.leaf i, .leaf j)))
     else 0)

/-- Helper: execute `b` copies of the single step `u → v` on `G` when `2*b ≤ B u`! -/
private theorem reach_edge_copies {V : Type} [DecidableEq V] (G : Graph V) {u v : V}
    (hadj : G.adj u v) (b : Nat) :
    ∀ B : Board V, 2 * b ≤ B u →
      Reach G B (fun w => if w = u then B u - 2 * b else if w = v then B v + b else B w) := by
  have huv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
  induction b with
  | zero =>
    intro B _
    have heq : (fun w => if w = u then B u - 2 * 0 else if w = v then B v + 0 else B w) = B := by
      funext w; split
      · next h => subst h; omega
      · split
        · next h => subst h; omega
        · rfl
    rw [heq]; exact .refl B
  | succ k ih =>
    intro B hge
    let B₁ : Board V := fun w => if w = u then B u - 2 else if w = v then B v + 1 else B w
    have hs : Step G B B₁ :=
      .move u v hadj (by omega) (by simp [B₁]) (by simp [B₁, Ne.symm huv]) (fun w h1 h2 => by simp [B₁, h1, h2])
    have hrest := ih B₁ (by simp [B₁]; omega)
    have hfin : (fun w => if w = u then B₁ u - 2 * k else if w = v then B₁ v + k else B₁ w) =
        (fun w => if w = u then B u - 2 * (k + 1) else if w = v then B v + (k + 1) else B w) := by
      funext w
      by_cases hwu : w = u
      · subst hwu; simp [B₁]; omega
      · by_cases hwv : w = v
        · subst hwv; simp [B₁, hwu]; omega
        · simp [B₁, hwu, hwv]
    rw [hfin] at hrest
    exact .step hs hrest

/-- Every single step in `(attachLeaves G r m) □ (attachLeaves G r m)` is dominated under `fold2`
    by 0, 1, or 2 legal steps in `G □ G`! -/
theorem fold2_step {V : Type} [DecidableEq V] (G : Graph V) (r : V) (m : Nat)
    {C C' : Board (LeafVert V m × LeafVert V m)}
    (hs : Step (Cart (attachLeaves G r m) (attachLeaves G r m)) C C') :
    ∃ D : Board (V × V), Reach (Cart G G) (fold2 r m C) D ∧ boardLe (fold2 r m C') D := by
  have hinc1 : ∀ (i0 : Fin m) (f g : Fin m → Nat) (a b : Nat),
      (∀ i, i ≠ i0 → g i = f i) → g i0 + a = f i0 + b →
      BipartiteBalance.total (List.finRange m) g + a = BipartiteBalance.total (List.finRange m) f + b := by
    intro i0 f g a b hoth h0
    have haux : ∀ l : List (Fin m), l.Nodup →
        BipartiteBalance.total l g + (if i0 ∈ l then a else 0) = BipartiteBalance.total l f + (if i0 ∈ l then b else 0) := by
      intro l hnd; induction l with
      | nil => simp [BipartiteBalance.total]
      | cons x rest ih =>
        rw [List.nodup_cons] at hnd; rw [total_cons, total_cons]
        have ih' := ih hnd.2
        by_cases hx : x = i0
        · subst hx; simp [hnd.1] at ih' ⊢; omega
        · rw [hoth x hx]; simp [Ne.symm hx] at ih' ⊢; omega
    simpa [List.mem_finRange] using haux (List.finRange m) (List.nodup_finRange m)
  have hinc2 : ∀ (i0 j0 : Fin m) (f g : Fin m → Fin m → Nat) (a b : Nat),
      (∀ i j, (i ≠ i0 ∨ j ≠ j0) → g i j = f i j) → g i0 j0 + a = f i0 j0 + b →
      BipartiteBalance.total (List.finRange m) (fun i => BipartiteBalance.total (List.finRange m) (g i)) + a =
      BipartiteBalance.total (List.finRange m) (fun i => BipartiteBalance.total (List.finRange m) (f i)) + b := by
    intro i0 j0 f g a b hoth h0
    apply hinc1 i0 (fun i => BipartiteBalance.total (List.finRange m) (f i))
      (fun i => BipartiteBalance.total (List.finRange m) (g i)) a b
    · intro i hi; exact tcongr (fun j _ => hoth i j (Or.inl hi))
    · exact hinc1 j0 (f i0) (g i0) a b (fun j hj => hoth i0 j (Or.inr hj)) h0
  cases hs with
  | move p q hadj hge hp hq hoth =>
    rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
    rcases hadj with ⟨heq1, hadj2⟩ | ⟨heq2, hadj1⟩
    · -- Coordinate 2 moves (`p1 = q1`, `p2 ~ q2` in `attachLeaves`)
      dsimp only at heq1 hadj2; subst heq1
      cases p1 with
      | core u =>
        -- Fixed coord 1 is core `u` (multiplier `b = 1`)
        cases p2 with
        | core v1 =>
          cases q2 with
          | core v2 =>
            -- Core-core move `(u, v1) → (u, v2)`!
            have hadj2' : G.adj v1 v2 := hadj2
            have hne : (u, v1) ≠ (u, v2) := fun h => G.irrefl v1 ((Prod.mk.inj h).2 ▸ hadj2')
            have hr1 := reach_edge_copies (Cart G G) (u := (u, v1)) (v := (u, v2))
              (Or.inl ⟨rfl, hadj2'⟩) 1 (fold2 r m C) (by unfold fold2; dsimp only; omega)
            refine ⟨_, hr1, fun w => ?_⟩
            unfold fold2
            have h1 : ∀ x, BipartiteBalance.total (List.finRange m) (fun j => C' (.core x, .leaf j)) =
                BipartiteBalance.total (List.finRange m) (fun j => C (.core x, .leaf j)) := fun x =>
              tcongr (fun j _ => hoth (.core x, .leaf j) (by simp) (by simp))
            have h2 : ∀ y, BipartiteBalance.total (List.finRange m) (fun i => C' (.leaf i, .core y)) =
                BipartiteBalance.total (List.finRange m) (fun i => C (.leaf i, .core y)) := fun y =>
              tcongr (fun i _ => hoth (.leaf i, .core y) (by simp) (by simp))
            have h3 : BipartiteBalance.total (List.finRange m) (fun i => BipartiteBalance.total (List.finRange m) (fun j => C' (.leaf i, .leaf j))) =
                BipartiteBalance.total (List.finRange m) (fun i => BipartiteBalance.total (List.finRange m) (fun j => C (.leaf i, .leaf j))) :=
              tcongr (fun i _ => tcongr (fun j _ => hoth (.leaf i, .leaf j) (by simp) (by simp)))
            rw [h1, h2, h3]
            by_cases hw1 : w = (u, v1)
            · subst hw1; simp only [↓reduceIte, hp]; omega
            · by_cases hw2 : w = (u, v2)
              · subst hw2; simp only [hw1, ↓reduceIte, hq]; omega
              · have hc : C' (.core w.1, .core w.2) = C (.core w.1, .core w.2) :=
                  hoth (.core w.1, .core w.2)
                    (fun h => hw1 (Prod.ext (by cases (Prod.mk.inj h).1; rfl) (by cases (Prod.mk.inj h).2; rfl)))
                    (fun h => hw2 (Prod.ext (by cases (Prod.mk.inj h).1; rfl) (by cases (Prod.mk.inj h).2; rfl)))
                simp only [hw1, hw2, ↓reduceIte, hc]; exact Nat.le_refl _
          | leaf j =>
            -- `(u, r) → (u, leaf j)`: `fold2` UNCHANGED!
            have hv1r : v1 = r := hadj2; cases hv1r
            refine ⟨fold2 r m C, .refl _, fun w => ?_⟩
            unfold fold2
            have h2 : ∀ y, BipartiteBalance.total (List.finRange m) (fun i => C' (.leaf i, .core y)) =
                BipartiteBalance.total (List.finRange m) (fun i => C (.leaf i, .core y)) := fun y =>
              tcongr (fun i _ => hoth (.leaf i, .core y) (by simp) (by simp))
            have h3 : BipartiteBalance.total (List.finRange m) (fun i => BipartiteBalance.total (List.finRange m) (fun j' => C' (.leaf i, .leaf j'))) =
                BipartiteBalance.total (List.finRange m) (fun i => BipartiteBalance.total (List.finRange m) (fun j' => C (.leaf i, .leaf j'))) :=
              tcongr (fun i _ => tcongr (fun j' _ => hoth (.leaf i, .leaf j') (by simp) (by simp)))
            rw [h2, h3]
            by_cases hw : w = (u, r)
            · subst hw
              have ht := hinc1 j (fun j' => C (.core u, .leaf j')) (fun j' => C' (.core u, .leaf j')) 0 1
                (fun j' hj => hoth (.core u, .leaf j') (by simp) (by intro h; cases (Prod.mk.inj h).2; exact hj rfl))
                (by omega)
              simp only [↓reduceIte, hp]; omega
            · have hc : C' (.core w.1, .core w.2) = C (.core w.1, .core w.2) :=
                hoth (.core w.1, .core w.2)
                  (fun h => hw (Prod.ext (by cases (Prod.mk.inj h).1; rfl) (by cases (Prod.mk.inj h).2; rfl))) (by simp)
              by_cases hw1 : w.1 = u
              · by_cases hw2 : w.2 = r
                · exact absurd (Prod.ext hw1 hw2) hw
                · simp only [hw2, ↓reduceIte, hc]; exact Nat.le_refl _
              · have h1 : BipartiteBalance.total (List.finRange m) (fun j' => C' (.core w.1, .leaf j')) =
                    BipartiteBalance.total (List.finRange m) (fun j' => C (.core w.1, .leaf j')) :=
                  tcongr (fun j' _ => hoth (.core w.1, .leaf j') (by simp)
                    (fun h => hw1 (by cases (Prod.mk.inj h).1; rfl)))
                rw [hc, h1]; exact Nat.le_refl _
        | leaf j =>
          cases q2 with
          | core v2 =>
            -- `(u, leaf j) → (u, r)`: `fold2` drops by 3 at `(u, r)`!
            have hv2r : v2 = r := hadj2; cases hv2r
            refine ⟨fold2 r m C, .refl _, fun w => ?_⟩
            unfold fold2
            have h2 : ∀ y, BipartiteBalance.total (List.finRange m) (fun i => C' (.leaf i, .core y)) =
                BipartiteBalance.total (List.finRange m) (fun i => C (.leaf i, .core y)) := fun y =>
              tcongr (fun i _ => hoth (.leaf i, .core y) (by simp) (by simp))
            have h3 : BipartiteBalance.total (List.finRange m) (fun i => BipartiteBalance.total (List.finRange m) (fun j' => C' (.leaf i, .leaf j'))) =
                BipartiteBalance.total (List.finRange m) (fun i => BipartiteBalance.total (List.finRange m) (fun j' => C (.leaf i, .leaf j'))) :=
              tcongr (fun i _ => tcongr (fun j' _ => hoth (.leaf i, .leaf j') (by simp) (by simp)))
            rw [h2, h3]
            by_cases hw : w = (u, r)
            · subst hw
              have ht := hinc1 j (fun j' => C (.core u, .leaf j')) (fun j' => C' (.core u, .leaf j')) 2 0
                (fun j' hj => hoth (.core u, .leaf j') (by intro h; cases (Prod.mk.inj h).2; exact hj rfl) (by simp))
                (by omega)
              simp only [↓reduceIte, hq]; omega
            · have hc : C' (.core w.1, .core w.2) = C (.core w.1, .core w.2) :=
                hoth (.core w.1, .core w.2) (by simp)
                  (fun h => hw (Prod.ext (by cases (Prod.mk.inj h).1; rfl) (by cases (Prod.mk.inj h).2; rfl)))
              by_cases hw1 : w.1 = u
              · by_cases hw2 : w.2 = r
                · exact absurd (Prod.ext hw1 hw2) hw
                · simp only [hw2, ↓reduceIte, hc]; exact Nat.le_refl _
              · have h1 : BipartiteBalance.total (List.finRange m) (fun j' => C' (.core w.1, .leaf j')) =
                    BipartiteBalance.total (List.finRange m) (fun j' => C (.core w.1, .leaf j')) :=
                  tcongr (fun j' _ => hoth (.core w.1, .leaf j')
                    (fun h => hw1 (by cases (Prod.mk.inj h).1; rfl)) (by simp))
                rw [hc, h1]; exact Nat.le_refl _
          | leaf _ => simp [attachLeaves] at hadj2
      | leaf i0 =>
        -- Fixed coord 1 is `leaf i0` (multiplier `b = 2`!)
        cases p2 with
        | core v1 =>
          cases q2 with
          | core v2 =>
            -- `(leaf i0, v1) → (leaf i0, v2)`: execute **2** copies of `(r, v1) → (r, v2)`!
            have hadj2' : G.adj v1 v2 := hadj2
            have hge4 : 2 * 2 ≤ fold2 r m C (r, v1) := by
              unfold fold2
              have hle := single_le_total (List.mem_finRange i0) (fun i => C (.leaf i, .core v1))
              simp only [↓reduceIte]; omega
            have hr2 := reach_edge_copies (Cart G G) (u := (r, v1)) (v := (r, v2))
              (Or.inl ⟨rfl, hadj2'⟩) 2 (fold2 r m C) hge4
            refine ⟨_, hr2, fun w => ?_⟩
            unfold fold2
            have h0 : ∀ x y, C' (.core x, .core y) = C (.core x, .core y) := fun x y =>
              hoth (.core x, .core y) (by simp) (by simp)
            have h1 : ∀ x, BipartiteBalance.total (List.finRange m) (fun j => C' (.core x, .leaf j)) =
                BipartiteBalance.total (List.finRange m) (fun j => C (.core x, .leaf j)) := fun x =>
              tcongr (fun j _ => hoth (.core x, .leaf j) (by simp) (by simp))
            have h3 : BipartiteBalance.total (List.finRange m) (fun i => BipartiteBalance.total (List.finRange m) (fun j => C' (.leaf i, .leaf j))) =
                BipartiteBalance.total (List.finRange m) (fun i => BipartiteBalance.total (List.finRange m) (fun j => C (.leaf i, .leaf j))) :=
              tcongr (fun i _ => tcongr (fun j _ => hoth (.leaf i, .leaf j) (by simp) (by simp)))
            rw [h0, h1, h3]
            by_cases hw1 : w = (r, v1)
            · subst hw1
              have ht := hinc1 i0 (fun i => C (.leaf i, .core v1)) (fun i => C' (.leaf i, .core v1)) 2 0
                (fun i hi => hoth (.leaf i, .core v1) (by intro h; cases (Prod.mk.inj h).1; exact hi rfl)
                  (by intro h; cases (Prod.mk.inj h).1; exact hi rfl)) (by omega)
              simp only [↓reduceIte]; omega
            · by_cases hw2 : w = (r, v2)
              · subst hw2
                have ht := hinc1 i0 (fun i => C (.leaf i, .core v2)) (fun i => C' (.leaf i, .core v2)) 0 1
                  (fun i hi => hoth (.leaf i, .core v2) (by intro h; cases (Prod.mk.inj h).1; exact hi rfl)
                    (by intro h; cases (Prod.mk.inj h).1; exact hi rfl)) (by omega)
                simp only [hw1, ↓reduceIte]; omega
              · by_cases hwr : w.1 = r
                · have hne1 : w.2 ≠ v1 := fun h => hw1 (Prod.ext hwr h)
                  have hne2 : w.2 ≠ v2 := fun h => hw2 (Prod.ext hwr h)
                  have ht : BipartiteBalance.total (List.finRange m) (fun i => C' (.leaf i, .core w.2)) =
                      BipartiteBalance.total (List.finRange m) (fun i => C (.leaf i, .core w.2)) :=
                    tcongr (fun i _ => hoth (.leaf i, .core w.2)
                      (fun h => hne1 (by cases (Prod.mk.inj h).2; rfl))
                      (fun h => hne2 (by cases (Prod.mk.inj h).2; rfl)))
                  simp only [hw1, hw2, ↓reduceIte, ht]; exact Nat.le_refl _
                · simp only [hw1, hw2, hwr, ↓reduceIte]; exact Nat.le_refl _
          | leaf j0 =>
            -- `(leaf i0, r) → (leaf i0, leaf j0)`: `fold2` UNCHANGED!
            have hv1r : v1 = r := hadj2; cases hv1r
            refine ⟨fold2 r m C, .refl _, fun w => ?_⟩
            unfold fold2
            have h0 : ∀ x y, C' (.core x, .core y) = C (.core x, .core y) := fun x y =>
              hoth (.core x, .core y) (by simp) (by simp)
            have h1 : ∀ x, BipartiteBalance.total (List.finRange m) (fun j => C' (.core x, .leaf j)) =
                BipartiteBalance.total (List.finRange m) (fun j => C (.core x, .leaf j)) := fun x =>
              tcongr (fun j _ => hoth (.core x, .leaf j) (by simp) (by simp))
            rw [h0, h1]
            by_cases hw : w = (r, r)
            · subst hw
              have ht1 := hinc1 i0 (fun i => C (.leaf i, .core r)) (fun i => C' (.leaf i, .core r)) 2 0
                (fun i hi => hoth (.leaf i, .core r) (by intro h; cases (Prod.mk.inj h).1; exact hi rfl) (by simp))
                (by omega)
              have ht2 := hinc2 i0 j0 (fun i j => C (.leaf i, .leaf j)) (fun i j => C' (.leaf i, .leaf j)) 0 1
                (fun i j hor => hoth (.leaf i, .leaf j) (by simp)
                  (fun h => by rcases hor with hi | hj
                               · cases (Prod.mk.inj h).1; exact hi rfl
                               · cases (Prod.mk.inj h).2; exact hj rfl))
                (by omega)
              simp only [and_self, ↓reduceIte]; omega
            · by_cases hwr : w.1 = r
              · have hne2 : w.2 ≠ r := fun h => hw (Prod.ext hwr h)
                have ht : BipartiteBalance.total (List.finRange m) (fun i => C' (.leaf i, .core w.2)) =
                    BipartiteBalance.total (List.finRange m) (fun i => C (.leaf i, .core w.2)) :=
                  tcongr (fun i _ => hoth (.leaf i, .core w.2)
                    (fun h => hne2 (by cases (Prod.mk.inj h).2; rfl)) (by simp))
                simp only [hwr, hne2, and_false, ↓reduceIte, ht]; exact Nat.le_refl _
              · simp only [hwr, false_and, ↓reduceIte]; exact Nat.le_refl _
        | leaf j0 =>
          cases q2 with
          | core v2 =>
            -- `(leaf i0, leaf j0) → (leaf i0, r)`: `fold2` drops by 6 at `(r, r)`!
            have hv2r : v2 = r := hadj2; cases hv2r
            refine ⟨fold2 r m C, .refl _, fun w => ?_⟩
            unfold fold2
            have h0 : ∀ x y, C' (.core x, .core y) = C (.core x, .core y) := fun x y =>
              hoth (.core x, .core y) (by simp) (by simp)
            have h1 : ∀ x, BipartiteBalance.total (List.finRange m) (fun j => C' (.core x, .leaf j)) =
                BipartiteBalance.total (List.finRange m) (fun j => C (.core x, .leaf j)) := fun x =>
              tcongr (fun j _ => hoth (.core x, .leaf j) (by simp) (by simp))
            rw [h0, h1]
            by_cases hw : w = (r, r)
            · subst hw
              have ht1 := hinc1 i0 (fun i => C (.leaf i, .core r)) (fun i => C' (.leaf i, .core r)) 0 1
                (fun i hi => hoth (.leaf i, .core r) (by simp) (by intro h; cases (Prod.mk.inj h).1; exact hi rfl))
                (by omega)
              have ht2 := hinc2 i0 j0 (fun i j => C (.leaf i, .leaf j)) (fun i j => C' (.leaf i, .leaf j)) 2 0
                (fun i j hor => hoth (.leaf i, .leaf j)
                  (fun h => by rcases hor with hi | hj
                               · cases (Prod.mk.inj h).1; exact hi rfl
                               · cases (Prod.mk.inj h).2; exact hj rfl) (by simp))
                (by omega)
              simp only [and_self, ↓reduceIte]; omega
            · by_cases hwr : w.1 = r
              · have hne2 : w.2 ≠ r := fun h => hw (Prod.ext hwr h)
                have ht : BipartiteBalance.total (List.finRange m) (fun i => C' (.leaf i, .core w.2)) =
                    BipartiteBalance.total (List.finRange m) (fun i => C (.leaf i, .core w.2)) :=
                  tcongr (fun i _ => hoth (.leaf i, .core w.2) (by simp)
                    (fun h => hne2 (by cases (Prod.mk.inj h).2; rfl)))
                simp only [hwr, hne2, and_false, ↓reduceIte, ht]; exact Nat.le_refl _
              · simp only [hwr, false_and, ↓reduceIte]; exact Nat.le_refl _
          | leaf _ => simp [attachLeaves] at hadj2
    · -- Coordinate 1 moves (`p2 = q2`, `p1 ~ q1` in `attachLeaves`): symmetric to coordinate 2!
      dsimp only at heq2 hadj1; subst heq2
      cases p2 with
      | core v =>
        cases p1 with
        | core u1 =>
          cases q1 with
          | core u2 =>
            have hadj1' : G.adj u1 u2 := hadj1
            have hr1 := reach_edge_copies (Cart G G) (u := (u1, v)) (v := (u2, v))
              (Or.inr ⟨rfl, hadj1'⟩) 1 (fold2 r m C) (by unfold fold2; dsimp only; omega)
            refine ⟨_, hr1, fun w => ?_⟩
            unfold fold2
            have h1 : ∀ x, BipartiteBalance.total (List.finRange m) (fun j => C' (.core x, .leaf j)) =
                BipartiteBalance.total (List.finRange m) (fun j => C (.core x, .leaf j)) := fun x =>
              tcongr (fun j _ => hoth (.core x, .leaf j) (by simp) (by simp))
            have h2 : ∀ y, BipartiteBalance.total (List.finRange m) (fun i => C' (.leaf i, .core y)) =
                BipartiteBalance.total (List.finRange m) (fun i => C (.leaf i, .core y)) := fun y =>
              tcongr (fun i _ => hoth (.leaf i, .core y) (by simp) (by simp))
            have h3 : BipartiteBalance.total (List.finRange m) (fun i => BipartiteBalance.total (List.finRange m) (fun j => C' (.leaf i, .leaf j))) =
                BipartiteBalance.total (List.finRange m) (fun i => BipartiteBalance.total (List.finRange m) (fun j => C (.leaf i, .leaf j))) :=
              tcongr (fun i _ => tcongr (fun j _ => hoth (.leaf i, .leaf j) (by simp) (by simp)))
            rw [h1, h2, h3]
            by_cases hw1 : w = (u1, v)
            · subst hw1; simp only [↓reduceIte, hp]; omega
            · by_cases hw2 : w = (u2, v)
              · subst hw2; simp only [hw1, ↓reduceIte, hq]; omega
              · have hc : C' (.core w.1, .core w.2) = C (.core w.1, .core w.2) :=
                  hoth (.core w.1, .core w.2)
                    (fun h => hw1 (Prod.ext (by cases (Prod.mk.inj h).1; rfl) (by cases (Prod.mk.inj h).2; rfl)))
                    (fun h => hw2 (Prod.ext (by cases (Prod.mk.inj h).1; rfl) (by cases (Prod.mk.inj h).2; rfl)))
                simp only [hw1, hw2, ↓reduceIte, hc]; exact Nat.le_refl _
          | leaf i0 =>
            have hu1r : u1 = r := hadj1; cases hu1r
            refine ⟨fold2 r m C, .refl _, fun w => ?_⟩
            unfold fold2
            have h1 : ∀ x, BipartiteBalance.total (List.finRange m) (fun j => C' (.core x, .leaf j)) =
                BipartiteBalance.total (List.finRange m) (fun j => C (.core x, .leaf j)) := fun x =>
              tcongr (fun j _ => hoth (.core x, .leaf j) (by simp) (by simp))
            have h3 : BipartiteBalance.total (List.finRange m) (fun i => BipartiteBalance.total (List.finRange m) (fun j => C' (.leaf i, .leaf j))) =
                BipartiteBalance.total (List.finRange m) (fun i => BipartiteBalance.total (List.finRange m) (fun j => C (.leaf i, .leaf j))) :=
              tcongr (fun i _ => tcongr (fun j _ => hoth (.leaf i, .leaf j) (by simp) (by simp)))
            rw [h1, h3]
            by_cases hw : w = (r, v)
            · subst hw
              have ht := hinc1 i0 (fun i => C (.leaf i, .core v)) (fun i => C' (.leaf i, .core v)) 0 1
                (fun i hi => hoth (.leaf i, .core v) (by simp) (by intro h; cases (Prod.mk.inj h).1; exact hi rfl))
                (by omega)
              simp only [↓reduceIte, hp]; omega
            · have hc : C' (.core w.1, .core w.2) = C (.core w.1, .core w.2) :=
                hoth (.core w.1, .core w.2)
                  (fun h => hw (Prod.ext (by cases (Prod.mk.inj h).1; rfl) (by cases (Prod.mk.inj h).2; rfl))) (by simp)
              by_cases hw2 : w.2 = v
              · by_cases hw1 : w.1 = r
                · exact absurd (Prod.ext hw1 hw2) hw
                · simp only [hw1, ↓reduceIte, hc]; exact Nat.le_refl _
              · have h2 : BipartiteBalance.total (List.finRange m) (fun i => C' (.leaf i, .core w.2)) =
                    BipartiteBalance.total (List.finRange m) (fun i => C (.leaf i, .core w.2)) :=
                  tcongr (fun i _ => hoth (.leaf i, .core w.2) (by simp)
                    (fun h => hw2 (by cases (Prod.mk.inj h).2; rfl)))
                rw [hc, h2]; exact Nat.le_refl _
        | leaf i0 =>
          cases q1 with
          | core u2 =>
            have hu2r : u2 = r := hadj1; cases hu2r
            refine ⟨fold2 r m C, .refl _, fun w => ?_⟩
            unfold fold2
            have h1 : ∀ x, BipartiteBalance.total (List.finRange m) (fun j => C' (.core x, .leaf j)) =
                BipartiteBalance.total (List.finRange m) (fun j => C (.core x, .leaf j)) := fun x =>
              tcongr (fun j _ => hoth (.core x, .leaf j) (by simp) (by simp))
            have h3 : BipartiteBalance.total (List.finRange m) (fun i => BipartiteBalance.total (List.finRange m) (fun j => C' (.leaf i, .leaf j))) =
                BipartiteBalance.total (List.finRange m) (fun i => BipartiteBalance.total (List.finRange m) (fun j => C (.leaf i, .leaf j))) :=
              tcongr (fun i _ => tcongr (fun j _ => hoth (.leaf i, .leaf j) (by simp) (by simp)))
            rw [h1, h3]
            by_cases hw : w = (r, v)
            · subst hw
              have ht := hinc1 i0 (fun i => C (.leaf i, .core v)) (fun i => C' (.leaf i, .core v)) 2 0
                (fun i hi => hoth (.leaf i, .core v) (by intro h; cases (Prod.mk.inj h).1; exact hi rfl) (by simp))
                (by omega)
              simp only [↓reduceIte, hq]; omega
            · have hc : C' (.core w.1, .core w.2) = C (.core w.1, .core w.2) :=
                hoth (.core w.1, .core w.2) (by simp)
                  (fun h => hw (Prod.ext (by cases (Prod.mk.inj h).1; rfl) (by cases (Prod.mk.inj h).2; rfl)))
              by_cases hw2 : w.2 = v
              · by_cases hw1 : w.1 = r
                · exact absurd (Prod.ext hw1 hw2) hw
                · simp only [hw1, ↓reduceIte, hc]; exact Nat.le_refl _
              · have h2 : BipartiteBalance.total (List.finRange m) (fun i => C' (.leaf i, .core w.2)) =
                    BipartiteBalance.total (List.finRange m) (fun i => C (.leaf i, .core w.2)) :=
                  tcongr (fun i _ => hoth (.leaf i, .core w.2)
                    (fun h => hw2 (by cases (Prod.mk.inj h).2; rfl)) (by simp))
                rw [hc, h2]; exact Nat.le_refl _
          | leaf _ => simp [attachLeaves] at hadj1
      | leaf j0 =>
        cases p1 with
        | core u1 =>
          cases q1 with
          | core u2 =>
            have hadj1' : G.adj u1 u2 := hadj1
            have hge4 : 2 * 2 ≤ fold2 r m C (u1, r) := by
              unfold fold2
              have hle := single_le_total (List.mem_finRange j0) (fun j => C (.core u1, .leaf j))
              simp only [↓reduceIte]; omega
            have hr2 := reach_edge_copies (Cart G G) (u := (u1, r)) (v := (u2, r))
              (Or.inr ⟨rfl, hadj1'⟩) 2 (fold2 r m C) hge4
            refine ⟨_, hr2, fun w => ?_⟩
            unfold fold2
            have h0 : ∀ x y, C' (.core x, .core y) = C (.core x, .core y) := fun x y =>
              hoth (.core x, .core y) (by simp) (by simp)
            have h2 : ∀ y, BipartiteBalance.total (List.finRange m) (fun i => C' (.leaf i, .core y)) =
                BipartiteBalance.total (List.finRange m) (fun i => C (.leaf i, .core y)) := fun y =>
              tcongr (fun i _ => hoth (.leaf i, .core y) (by simp) (by simp))
            have h3 : BipartiteBalance.total (List.finRange m) (fun i => BipartiteBalance.total (List.finRange m) (fun j => C' (.leaf i, .leaf j))) =
                BipartiteBalance.total (List.finRange m) (fun i => BipartiteBalance.total (List.finRange m) (fun j => C (.leaf i, .leaf j))) :=
              tcongr (fun i _ => tcongr (fun j _ => hoth (.leaf i, .leaf j) (by simp) (by simp)))
            rw [h0, h2, h3]
            by_cases hw1 : w = (u1, r)
            · subst hw1
              have ht := hinc1 j0 (fun j => C (.core u1, .leaf j)) (fun j => C' (.core u1, .leaf j)) 2 0
                (fun j hj => hoth (.core u1, .leaf j) (by intro h; cases (Prod.mk.inj h).2; exact hj rfl)
                  (by intro h; cases (Prod.mk.inj h).2; exact hj rfl)) (by omega)
              simp only [↓reduceIte]; omega
            · by_cases hw2 : w = (u2, r)
              · subst hw2
                have ht := hinc1 j0 (fun j => C (.core u2, .leaf j)) (fun j => C' (.core u2, .leaf j)) 0 1
                  (fun j hj => hoth (.core u2, .leaf j) (by intro h; cases (Prod.mk.inj h).2; exact hj rfl)
                    (by intro h; cases (Prod.mk.inj h).2; exact hj rfl)) (by omega)
                simp only [hw1, ↓reduceIte]; omega
              · by_cases hwr : w.2 = r
                · have hne1 : w.1 ≠ u1 := fun h => hw1 (Prod.ext h hwr)
                  have hne2 : w.1 ≠ u2 := fun h => hw2 (Prod.ext h hwr)
                  have ht : BipartiteBalance.total (List.finRange m) (fun j => C' (.core w.1, .leaf j)) =
                      BipartiteBalance.total (List.finRange m) (fun j => C (.core w.1, .leaf j)) :=
                    tcongr (fun j _ => hoth (.core w.1, .leaf j)
                      (fun h => hne1 (by cases (Prod.mk.inj h).1; rfl))
                      (fun h => hne2 (by cases (Prod.mk.inj h).1; rfl)))
                  simp only [hw1, hw2, ↓reduceIte, ht]; exact Nat.le_refl _
                · simp only [hw1, hw2, hwr, ↓reduceIte]; exact Nat.le_refl _
          | leaf i0 =>
            have hu1r : u1 = r := hadj1; cases hu1r
            refine ⟨fold2 r m C, .refl _, fun w => ?_⟩
            unfold fold2
            have h0 : ∀ x y, C' (.core x, .core y) = C (.core x, .core y) := fun x y =>
              hoth (.core x, .core y) (by simp) (by simp)
            have h2 : ∀ y, BipartiteBalance.total (List.finRange m) (fun i => C' (.leaf i, .core y)) =
                BipartiteBalance.total (List.finRange m) (fun i => C (.leaf i, .core y)) := fun y =>
              tcongr (fun i _ => hoth (.leaf i, .core y) (by simp) (by simp))
            rw [h0, h2]
            by_cases hw : w = (r, r)
            · subst hw
              have ht1 := hinc1 j0 (fun j => C (.core r, .leaf j)) (fun j => C' (.core r, .leaf j)) 2 0
                (fun j hj => hoth (.core r, .leaf j) (by intro h; cases (Prod.mk.inj h).2; exact hj rfl) (by simp))
                (by omega)
              have ht2 := hinc2 i0 j0 (fun i j => C (.leaf i, .leaf j)) (fun i j => C' (.leaf i, .leaf j)) 0 1
                (fun i j hor => hoth (.leaf i, .leaf j) (by simp)
                  (fun h => by rcases hor with hi | hj
                               · cases (Prod.mk.inj h).1; exact hi rfl
                               · cases (Prod.mk.inj h).2; exact hj rfl))
                (by omega)
              simp only [and_self, ↓reduceIte]; omega
            · by_cases hwr : w.2 = r
              · have hne1 : w.1 ≠ r := fun h => hw (Prod.ext h hwr)
                have ht : BipartiteBalance.total (List.finRange m) (fun j => C' (.core w.1, .leaf j)) =
                    BipartiteBalance.total (List.finRange m) (fun j => C (.core w.1, .leaf j)) :=
                  tcongr (fun j _ => hoth (.core w.1, .leaf j)
                    (fun h => hne1 (by cases (Prod.mk.inj h).1; rfl)) (by simp))
                simp only [hwr, hne1, false_and, ↓reduceIte, ht]; exact Nat.le_refl _
              · simp only [hwr, and_false, ↓reduceIte]; exact Nat.le_refl _
        | leaf i0 =>
          cases q1 with
          | core u2 =>
            have hu2r : u2 = r := hadj1; cases hu2r
            refine ⟨fold2 r m C, .refl _, fun w => ?_⟩
            unfold fold2
            have h0 : ∀ x y, C' (.core x, .core y) = C (.core x, .core y) := fun x y =>
              hoth (.core x, .core y) (by simp) (by simp)
            have h2 : ∀ y, BipartiteBalance.total (List.finRange m) (fun i => C' (.leaf i, .core y)) =
                BipartiteBalance.total (List.finRange m) (fun i => C (.leaf i, .core y)) := fun y =>
              tcongr (fun i _ => hoth (.leaf i, .core y) (by simp) (by simp))
            rw [h0, h2]
            by_cases hw : w = (r, r)
            · subst hw
              have ht1 := hinc1 j0 (fun j => C (.core r, .leaf j)) (fun j => C' (.core r, .leaf j)) 0 1
                (fun j hj => hoth (.core r, .leaf j) (by simp) (by intro h; cases (Prod.mk.inj h).2; exact hj rfl))
                (by omega)
              have ht2 := hinc2 i0 j0 (fun i j => C (.leaf i, .leaf j)) (fun i j => C' (.leaf i, .leaf j)) 2 0
                (fun i j hor => hoth (.leaf i, .leaf j)
                  (fun h => by rcases hor with hi | hj
                               · cases (Prod.mk.inj h).1; exact hi rfl
                               · cases (Prod.mk.inj h).2; exact hj rfl) (by simp))
                (by omega)
              simp only [and_self, ↓reduceIte]; omega
            · by_cases hwr : w.2 = r
              · have hne1 : w.1 ≠ r := fun h => hw (Prod.ext h hwr)
                have ht : BipartiteBalance.total (List.finRange m) (fun j => C' (.core w.1, .leaf j)) =
                    BipartiteBalance.total (List.finRange m) (fun j => C (.core w.1, .leaf j)) :=
                  tcongr (fun j _ => hoth (.core w.1, .leaf j) (by simp)
                    (fun h => hne1 (by cases (Prod.mk.inj h).1; rfl)))
                simp only [hwr, hne1, false_and, ↓reduceIte, ht]; exact Nat.le_refl _
              · simp only [hwr, and_false, ↓reduceIte]; exact Nat.le_refl _
          | leaf _ => simp [attachLeaves] at hadj1

theorem fold2_reach {V : Type} [DecidableEq V] (G : Graph V) (r : V) (m : Nat)
    {C E : Board (LeafVert V m × LeafVert V m)}
    (hr : Reach (Cart (attachLeaves G r m) (attachLeaves G r m)) C E) :
    ∃ D : Board (V × V), Reach (Cart G G) (fold2 r m C) D ∧ boardLe (fold2 r m E) D := by
  induction hr with
  | refl _ => exact ⟨_, .refl _, fun _ => Nat.le_refl _⟩
  | @step A B C hs _ ih =>
    rcases fold2_step G r m hs with ⟨D1, hr1, hle1⟩
    rcases ih with ⟨D2, hr2, hle2⟩
    let diff : Board (V × V) := fun p => D1 p - fold2 r m B p
    have hD1 : D1 = boardAdd (fold2 r m B) diff := by funext p; unfold boardAdd diff; have := hle1 p; omega
    have hr2' : Reach (Cart G G) D1 (boardAdd D2 diff) := by rw [hD1]; exact hr2.add_right
    refine ⟨boardAdd D2 diff, hr1.trans hr2', fun p => ?_⟩
    have := hle2 p; unfold boardAdd; omega

/-- Helper: from `2 * k` pebbles at `core r`, distribute `1` pebble to each leaf in a `Nodup` list `ls` of length `k`! -/
private theorem distribute_r_to_leaves {V : Type} [DecidableEq V] (G : Graph V) (r : V) (m : Nat)
    (ls : List (Fin m)) (hnd : ls.Nodup) :
    ∀ C : Board (LeafVert V m), 2 * ls.length ≤ C (.core r) →
      ∃ E : Board (LeafVert V m), Reach (attachLeaves G r m) C E ∧
        (∀ i ∈ ls, 1 ≤ E (.leaf i)) ∧ (∀ i, i ∉ ls → E (.leaf i) = C (.leaf i)) := by
  induction ls with
  | nil => intro C _; exact ⟨C, .refl C, by simp, fun _ _ => rfl⟩
  | cons i0 rest ih =>
    intro C hge
    rw [List.nodup_cons] at hnd
    simp only [List.length_cons] at hge
    let C₁ : Board (LeafVert V m) := fun w =>
      if w = .core r then C (.core r) - 2 else if w = .leaf i0 then C (.leaf i0) + 1 else C w
    have hs : Step (attachLeaves G r m) C C₁ :=
      .move (.core r) (.leaf i0) rfl (by omega) (by simp [C₁]) (by simp [C₁]) (fun w h1 h2 => by simp [C₁, h1, h2])
    rcases ih hnd.2 C₁ (by simp [C₁]; omega) with ⟨E, hr2, hrest, hoth⟩
    refine ⟨E, .step hs hr2, ?_, ?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi'
      · rw [hoth i hnd.1]; simp [C₁]
      · exact hrest i hi'
    · intro i hi
      have hne : i ≠ i0 := fun h => hi (h ▸ List.Mem.head rest)
      have hnr : i ∉ rest := fun h => hi (List.Mem.tail i0 h)
      rw [hoth i hnr]; simp [C₁, hne]

/-- Helper: sweep all pairs from a `Nodup` list `ls` of leaves into `core r`. -/
private theorem sweep_leaves_to_r {V : Type} [DecidableEq V] (G : Graph V) (r : V) (m : Nat)
    (ls : List (Fin m)) (hnd : ls.Nodup) :
    ∀ C : Board (LeafVert V m),
      ∃ E : Board (LeafVert V m), Reach (attachLeaves G r m) C E ∧
        C (.core r) + BipartiteBalance.total ls (fun i => C (.leaf i) / 2) ≤ E (.core r) := by
  induction ls with
  | nil => intro C; exact ⟨C, .refl C, by simp [BipartiteBalance.total]⟩
  | cons i0 rest ih =>
    intro C
    rw [List.nodup_cons] at hnd
    let k := C (.leaf i0) / 2
    have hr1 := reach_edge_copies (attachLeaves G r m) (u := .leaf i0) (v := .core r) rfl k C (by dsimp only [k]; omega)
    let C₁ : Board (LeafVert V m) := fun w =>
      if w = .leaf i0 then C (.leaf i0) - 2 * k else if w = .core r then C (.core r) + k else C w
    rcases ih hnd.2 C₁ with ⟨E, hr2, hEr⟩
    refine ⟨E, hr1.trans hr2, ?_⟩
    have hC1r : C₁ (.core r) = C (.core r) + k := by simp [C₁]
    have hC1rest : BipartiteBalance.total rest (fun i => C₁ (.leaf i) / 2) = BipartiteBalance.total rest (fun i => C (.leaf i) / 2) :=
      tcongr (fun i hi => by
        have hne : i ≠ i0 := fun h => hnd.1 (h ▸ hi)
        simp [C₁, hne])
    rw [hC1r, hC1rest] at hEr
    simp only [BipartiteBalance.total, List.map_cons, List.sum_cons] at hEr ⊢
    dsimp only [k] at hEr; omega

/-- Helper: lift a `Reach G` on core vertices to `Reach (attachLeaves G r m)` leaving all leaves untouched! -/
private def combineBoard {V : Type} {m : Nat} (core : Board V) (leaves : Fin m → Nat) :
    Board (LeafVert V m)
  | .core u => core u
  | .leaf i => leaves i

private theorem lift_core_reach {V : Type} (G : Graph V) (r : V) (m : Nat)
    {A B : Board V} (hr : Reach G A B) (leafVals : Fin m → Nat) :
    Reach (attachLeaves G r m) (combineBoard A leafVals) (combineBoard B leafVals) := by
  induction hr with
  | refl _ => exact .refl _
  | step hs _ ih =>
    cases hs with
    | move u v hadj hge hu hv hoth =>
      refine .step (.move (.core u) (.core v) hadj hge hu hv ?_) ih
      intro w hwu hwv
      cases w with
      | core z => exact hoth z (fun h => hwu (by rw [h])) (fun h => hwv (by rw [h]))
      | leaf _ => rfl

private theorem lift_core_reach' {V : Type} (G : Graph V) (r : V) (m : Nat)
    {C : Board (LeafVert V m)} {B : Board V} (hr : Reach G (fun v => C (.core v)) B) :
    Reach (attachLeaves G r m) C (combineBoard B (fun i => C (.leaf i))) := by
  have h := lift_core_reach G r m hr (fun i => C (.leaf i))
  have hC : combineBoard (fun v => C (.core v)) (fun i => C (.leaf i)) = C := by
    funext v; cases v <;> rfl
  exact Eq.mp (congrArg (fun X => Reach (attachLeaves G r m) X _) hC) h

/-- **Theorem (Scattered Product Demands):**
    For every `m ≥ 2` and additive margin `R ≥ 0`, there exist a finite connected bipartite graph `A`
    and a scattered target distribution `D` placing 1 pebble on each of `m` distinct vertices (0 elsewhere)
    with exact factor price `π(A, D) = 2mF` and `π(A □ A, D ⊗ D) ≥ (2mF)^2 + R + 1 > π(A, D)^2 + R`! -/
theorem scattered_product_demands_disproof (m R : Nat) (hm : 2 ≤ m) :
    ∃ (V : Type) (_ : DecidableEq V) (A : Graph V) (D : Board V) (P : Nat),
      Connected A ∧ Bipartite A ∧ 0 < P ∧
      (A.verts.filter (fun v => decide (D v = 1))).length = m ∧
      (∀ v, D v = 0 ∨ D v = 1) ∧
      HasExactDistPrice A D P ∧
      ∃ X : Board (V × V),
        P * P + R ≤ mass (Cart A A) X ∧
        ¬ CoversDist (Cart A A) X (tensorDist D D) := by
  -- Use `Many.simultaneous_range` at `N = 4 * m * m` and margin `R`, with `F ≥ 3 * m`!
  -- Specifically instantiate directly on `J(L)` with `L = max (2^21 + 8 * UParam * (4*m*m) + R) (4 * m)`!
  -- Actually `Many.simultaneous_range` ALREADY gives `J(L)` with `L ≥ 2^21`, and for any `L ≥ 2^21`,
  -- `FParam L = 2^(DParam L) ≥ 2^(4 * (2^21)^2)` — wait, we want `F ≥ 3 * m` for arbitrary `m`!
  -- Use `L := max (2 ^ 21 + 8 * UParam * (4 * m * m) + R + 1) (m + 4)`: then `FParam L = 2^(DParam L) ≥ 2^L ≥ 3*m`!
  obtain ⟨K, hKdef⟩ : ∃ K : Nat, K = 4 * m * m := ⟨4 * m * m, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : Nat, L = max (2 ^ 21 + 8 * UParam * K + R + 1) (m + 4) := ⟨_, rfl⟩
  have hKpos : 1 ≤ K := by
    have hsq : 2 * 2 ≤ m * m := Nat.mul_le_mul hm hm
    rw [hKdef]; have : 4 * m * m = 4 * (m * m) := Nat.mul_assoc 4 m m; omega
  have hL21 : 2 ^ 21 ≤ L := by rw [hLdef]; exact Nat.le_trans (by omega) (Nat.le_max_left _ _)
  let hL := (L_ge_2pow21_bounds hL21).1
  let J := JGraph L hL
  let r := pD L
  let F := FParam L
  let A := attachLeaves J r m
  have hF_ge_3m : 3 * m ≤ F := by
    have hD_ge_L : L ≤ DParam L := by
      have hm_ge := mParam_ge_eight hL
      have hL_lt : L < 2 ^ L := lt_two_pow L
      have hL_le_m : L ≤ mParam L := by unfold mParam; omega
      have h1 : mParam L ≤ hParam L := by
        unfold hParam; simp only [Nat.pow_two]
        have : mParam L ≤ mParam L * mParam L := Nat.le_mul_of_pos_right _ (by omega)
        omega
      have h2 : hParam L ≤ DParam L := by
        have := DParam_ge hL; omega
      omega
    have hL_ge : m + 4 ≤ L := by rw [hLdef]; exact Nat.le_max_right _ _
    have hpow : ∀ n : Nat, 3 * n ≤ 2 ^ (n + 2) := by
      intro n; induction n with
      | zero => decide
      | succ k ih =>
        have hpos : 4 ≤ 2 ^ (k + 2) := by
          have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
          exact this
        have hsucc : k + 1 + 2 = (k + 2) + 1 := by omega
        rw [hsucc, Nat.pow_succ]; omega
    have h1 : 3 * m ≤ 2 ^ (m + 4) := by
      have h2 := hpow m
      have h3 : 2 ^ (m + 2) ≤ 2 ^ (m + 4) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h2 : 2 ^ (m + 4) ≤ 2 ^ DParam L := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.le_trans h1 h2
  have hF_pos : 0 < F := two_pow_pos _
  have hP_pos : 0 < 2 * m * F := Nat.mul_pos (by omega) hF_pos
  -- 1. Prove `HasExactDistPrice A leafDist (2 * m * F)`!
  have hprice_A : HasExactDistPrice A leafDist (2 * m * F) := by
    constructor
    · -- Upper bound: 3-case analysis on leaf mass!
      intro C hmass
      let leafSum := BipartiteBalance.total (List.finRange m) (fun i => C (.leaf i))
      let coreSum := mass J (fun v => C (.core v))
      have hsplit_mass : mass A C = coreSum + leafSum := by
        unfold mass A attachLeaves coreSum leafSum
        rw [total_append, total_map, total_map]
        rfl
      by_cases hcase1 : leafSum = 0
      · -- Case 1: No leaf occupied → core has `≥ 2*m*F` → delivers `2*m` to `r` → distributes to all `m` leaves!
        have hcore : (2 * m) * F ≤ coreSum := by omega
        rcases (Many.price_all hL (2 * m) (by omega)).1 (fun v => C (.core v)) r hcore with ⟨Ec, hrc, hEcr⟩
        have hr1 := lift_core_reach' J r m hrc
        rcases distribute_r_to_leaves J r m (List.finRange m) (List.nodup_finRange m)
            (combineBoard Ec (fun i => C (.leaf i)))
            (by rw [List.length_finRange]; exact hEcr) with ⟨Ef, hr2, hEf, _⟩
        refine ⟨Ef, hr1.trans hr2, fun v => ?_⟩
        cases v with
        | core _ => exact Nat.zero_le _
        | leaf i => exact hEf i (List.mem_finRange i)
      · by_cases hcase2 : leafSum ≤ 2 * F
        · -- Case 2: `1 ≤ leafSum ≤ 2*F` → pick occupied leaf `i0`, core has `≥ 2*(m-1)*F` → supply other `m-1` leaves!
          have hex_occ : ∃ i0 : Fin m, 1 ≤ C (.leaf i0) := by
            apply Classical.byContradiction; intro hno
            have h0 : leafSum = 0 := by
              unfold leafSum; apply tzero; intro i _
              by_cases hc : C (.leaf i) = 0
              · exact hc
              · exact absurd ⟨i, by omega⟩ hno
            exact hcase1 h0
          rcases hex_occ with ⟨i0, hi0⟩
          have hcore : (2 * (m - 1)) * F ≤ coreSum := by
            have hmul : 2 * m * F = 2 * (m - 1) * F + 2 * F := by
              have : 2 * m = 2 * (m - 1) + 2 := by omega
              rw [this, Nat.add_mul]
            omega
          rcases (Many.price_all hL (2 * (m - 1)) (by omega)).1 (fun v => C (.core v)) r hcore with ⟨Ec, hrc, hEcr⟩
          have hr1 := lift_core_reach' J r m hrc
          let others := (List.finRange m).filter (fun i => decide (i ≠ i0))
          have hoth_nd : others.Nodup := by
            have haux : ∀ (l : List (Fin m)) (p : Fin m → Bool), l.Nodup → (l.filter p).Nodup := by
              intro l p hl; induction l with
              | nil => simp
              | cons a t ih =>
                rw [List.nodup_cons] at hl; rw [List.filter_cons]
                cases p a
                · exact ih hl.2
                · simp only [↓reduceIte, List.nodup_cons]
                  exact ⟨fun hm => hl.1 (List.mem_filter.mp hm).1, ih hl.2⟩
            exact haux _ _ (List.nodup_finRange m)
          have hoth_len : others.length = m - 1 := by
            have hpart : ∀ (l : List (Fin m)) (p : Fin m → Bool),
                l.length = (l.filter p).length + (l.filter (fun x => !p x)).length := by
              intro l p; induction l with
              | nil => simp
              | cons a t ih => simp only [List.filter_cons]; cases p a <;> simp <;> omega
            have hs := hpart (List.finRange m) (fun i => decide (i = i0))
            have h1 : ((List.finRange m).filter (fun i => decide (i = i0))).length = 1 := by
              have haux : ∀ l : List (Fin m), l.Nodup → i0 ∈ l →
                  (l.filter (fun i => decide (i = i0))).length = 1 := by
                intro l hnd hin; induction l with
                | nil => cases hin
                | cons a t ih =>
                  rw [List.nodup_cons] at hnd; rw [List.filter_cons]
                  rcases List.mem_cons.mp hin with rfl | hin'
                  · simp only [decide_true, ↓reduceIte, List.length_cons]
                    have hnil : t.filter (fun i => decide (i = i0)) = [] :=
                      List.filter_eq_nil_iff.mpr (fun x hx hd => hnd.1 (of_decide_eq_true hd ▸ hx))
                    rw [hnil]; rfl
                  · have hne : a ≠ i0 := fun h => hnd.1 (h ▸ hin')
                    simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
                    exact ih hnd.2 hin'
              exact haux (List.finRange m) (List.nodup_finRange m) (List.mem_finRange i0)
            have h2 : (List.finRange m).filter (fun i => !decide (i = i0)) = others := by
              dsimp only [others]; congr 1; funext i; by_cases h : i = i0 <;> simp [h]
            rw [List.length_finRange, h1, h2] at hs; omega
          rcases distribute_r_to_leaves J r m others hoth_nd
              (combineBoard Ec (fun i => C (.leaf i)))
              (by rw [hoth_len]; exact hEcr) with ⟨Ef, hr2, hEf_oth, hEf_keep⟩
          refine ⟨Ef, hr1.trans hr2, fun v => ?_⟩
          cases v with
          | core _ => exact Nat.zero_le _
          | leaf i =>
            by_cases hi : i = i0
            · cases hi
              have hnot : i0 ∉ others := by
                intro hm; exact of_decide_eq_true (List.mem_filter.mp hm).2 rfl
              rw [hEf_keep i0 hnot]; exact hi0
            · exact hEf_oth i (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi⟩)
        · -- Case 3: `leafSum > 2*F` → sweep all leaf pairs to `r` → collects `≥ (2F + 1 - m)/2 ≥ 2m` pebbles!
          rcases sweep_leaves_to_r J r m (List.finRange m) (List.nodup_finRange m) C with ⟨E1, hr1, hE1r⟩
          have hhalf : 2 * m ≤ E1 (.core r) := by
            have h2 : ∀ l : List (Fin m),
                BipartiteBalance.total l (fun i => C (.leaf i)) ≤ l.length + 2 * BipartiteBalance.total l (fun i => C (.leaf i) / 2) := by
              intro l; induction l with
              | nil => simp [BipartiteBalance.total]
              | cons a t ih => rw [total_cons, total_cons, List.length_cons]; omega
            have h2m := h2 (List.finRange m); rw [List.length_finRange] at h2m
            dsimp only [leafSum] at hcase2
            omega
          rcases distribute_r_to_leaves J r m (List.finRange m) (List.nodup_finRange m) E1
              (by rw [List.length_finRange]; exact hhalf) with ⟨Ef, hr2, hEf, _⟩
          refine ⟨Ef, hr1.trans hr2, fun v => ?_⟩
          cases v with
          | core _ => exact Nat.zero_le _
          | leaf i => exact hEf i (List.mem_finRange i)
    · -- Lower bound: `2*m*F - 1` on `core (p0 L)` fails `leafDist` via `fold1_reach`!
      intro _
      rcases (Many.price_all hL (2 * m) (by omega)).2 with ⟨Ccore, hCm, hCfail⟩
      let C : Board (LeafVert (JVert L) m) := fun v => match v with | .core u => Ccore u | .leaf _ => 0
      refine ⟨C, ?_, ?_⟩
      · have hmA : mass A C = mass J Ccore := by
          unfold mass A attachLeaves
          rw [total_append, total_map, total_map]
          have h2 : BipartiteBalance.total (List.finRange m) (fun i => C (.leaf i)) = 0 :=
            tzero (fun _ _ => rfl)
          rw [h2, Nat.add_zero]
        rw [hmA]; exact hCm
      · rintro ⟨E, hr, hcov⟩
        rcases fold1_reach J r m hr with ⟨D, hrD, hleD⟩
        have hfoldC : fold1 r m C = Ccore := by
          funext v; unfold fold1 C
          have h0 : BipartiteBalance.total (List.finRange m) (fun _ => 0) = 0 :=
            tzero (fun _ _ => rfl)
          simp [h0]
        rw [hfoldC] at hrD
        have hDr : 2 * m ≤ D r := by
          have h1 := hleD r
          unfold fold1 at h1
          have hsum_ge : m ≤ BipartiteBalance.total (List.finRange m) (fun i => E (.leaf i)) := by
            have hle := total_le_total (l := List.finRange m) (f := fun _ => 1) (g := fun i => E (.leaf i))
              (fun i _ => hcov (.leaf i))
            rw [total_const_one, List.length_finRange] at hle; exact hle
          simp only [↓reduceIte] at h1; omega
        exact hCfail ⟨D, hrD, hDr⟩
  -- 2. Product loss on `A □ A` using `Many.stock (4*m*m) hL` placed on the core `J □ J`!
  let Xcore := Many.stock K hL
  let X : Board (LeafVert (JVert L) m × LeafVert (JVert L) m) := fun p =>
    match p with
    | (.core u, .core v) => Xcore (u, v)
    | _ => 0
  have hX_mass : (2 * m * F) * (2 * m * F) + R ≤ mass (Cart A A) X := by
    have hcore_eq : mass (Cart A A) X = mass (Cart J J) Xcore := by
      unfold mass Cart A attachLeaves
      rw [total_flatMap, total_flatMap]
      have hL1 : ∀ l1 l2 : List (LeafVert (JVert L) m),
          BipartiteBalance.total l1 (fun u => BipartiteBalance.total (l2.map (fun v => (u, v))) X) =
          BipartiteBalance.total l1 (fun u => BipartiteBalance.total l2 (fun v => X (u, v))) := fun l1 l2 =>
        tcongr (fun u _ => total_map l2 (fun v => (u, v)) X)
      rw [hL1, total_append, total_map, total_map]
      have hzero2 : BipartiteBalance.total (List.finRange m) (fun i =>
          BipartiteBalance.total (J.verts.map LeafVert.core ++ (List.finRange m).map LeafVert.leaf) (fun v => X (.leaf i, v))) = 0 :=
        tzero (fun i _ => tzero (fun v _ => by cases v <;> rfl))
      rw [hzero2, Nat.add_zero]
      apply tcongr; intro u _
      rw [total_append, total_map, total_map, total_map]
      have hzr : BipartiteBalance.total (List.finRange m) (fun j => X (.core u, .leaf j)) = 0 :=
        tzero (fun _ _ => rfl)
      rw [hzr, Nat.add_zero]
    rw [hcore_eq]
    have hmarg := Many.exact_margin hL21 K hKpos
    dsimp only at hmarg
    have hsq : (2 * m * F) * (2 * m * F) = K * 2 ^ (2 * DParam L) := by
      have hF2 : F * F = 2 ^ (2 * DParam L) := by
        dsimp only [F]; unfold FParam; rw [← Nat.pow_add]; congr 1; omega
      have h4 : (2 * m * F) * (2 * m * F) = (4 * m * m) * (F * F) := by
        calc ((2 * m) * F) * ((2 * m) * F)
            = ((2 * m) * (2 * m)) * (F * F) := by ac_rfl
          _ = (4 * m * m) * (F * F) := by
              congr 1
              calc (2 * m) * (2 * m) = 2 * (m * (2 * m)) := Nat.mul_assoc _ _ _
                _ = 2 * (2 * (m * m)) := by rw [Nat.mul_left_comm m 2 m]
                _ = (2 * 2) * (m * m) := (Nat.mul_assoc 2 2 (m * m)).symm
                _ = 4 * m * m := (Nat.mul_assoc 4 m m).symm
      rw [h4, ← hKdef, hF2]
    have hBpos : 1 ≤ BParam L := two_pow_pos _
    have hL_ge_lhs : 2 ^ 21 + 8 * UParam * K + R + 1 ≤ L := by rw [hLdef]; exact Nat.le_max_left _ _
    have hL_big : 24 * UParam * K + R + 1 ≤ 3 * L := by
      have : 24 * UParam * K = 3 * (8 * UParam * K) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      omega
    have hmul : (24 * UParam * K + R + 1) * BParam L ≤ (3 * L) * BParam L :=
      Nat.mul_le_mul_right _ hL_big
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at hmul
    have hRB : R ≤ R * BParam L := Nat.le_mul_of_pos_right R hBpos
    rw [hsq]
    dsimp only [J, Xcore]
    omega
  have hX_fail : ¬ CoversDist (Cart A A) X (tensorDist leafDist leafDist) := by
    rintro ⟨E, hr, hcov⟩
    rcases fold2_reach J r m hr with ⟨D, hrD, hleD⟩
    have hfoldX : fold2 r m X = Xcore := by
      funext ⟨u, v⟩; unfold fold2 X
      have h0 : BipartiteBalance.total (List.finRange m) (fun _ => 0) = 0 := tzero (fun _ _ => rfl)
      simp [h0]
    rw [hfoldX] at hrD
    have hDrr : K ≤ D (r, r) := by
      have h1 := hleD (r, r)
      unfold fold2 at h1
      have hsum_ge : m * m ≤ BipartiteBalance.total (List.finRange m) (fun i =>
          BipartiteBalance.total (List.finRange m) (fun j => E (.leaf i, .leaf j))) := by
        have hinner : ∀ i : Fin m, m ≤ BipartiteBalance.total (List.finRange m) (fun j => E (.leaf i, .leaf j)) := by
          intro i
          have hle := total_le_total (l := List.finRange m) (f := fun _ => 1)
            (g := fun j => E (.leaf i, .leaf j)) (fun j _ => hcov (.leaf i, .leaf j))
          rw [total_const_one, List.length_finRange] at hle; exact hle
        have houter := total_le_total (l := List.finRange m) (f := fun _ => m)
          (g := fun i => BipartiteBalance.total (List.finRange m) (fun j => E (.leaf i, .leaf j)))
          (fun i _ => hinner i)
        have hconst : BipartiteBalance.total (List.finRange m) (fun _ => m) = m * m := by
          have hc : (fun _ : Fin m => m) = (fun _ => m * 1) := by funext _; simp
          rw [hc, total_scale_left, total_const_one, List.length_finRange]
        rw [hconst] at houter; exact houter
      simp only [and_self, ↓reduceIte] at h1
      rw [hKdef]
      have : 4 * m * m = 4 * (m * m) := Nat.mul_assoc 4 m m
      omega
    exact Many.stock_not_solves K hL21 hKpos ⟨D, hrD, hDrr⟩
  -- 3. Support size check: `D = leafDist` has exactly `m` vertices of value 1!
  have hsupp_len : (A.verts.filter (fun v => decide (leafDist v = 1))).length = m := by
    unfold A attachLeaves
    rw [List.filter_append]
    have hf1 : (J.verts.map (LeafVert.core (m := m))).filter (fun v => decide (leafDist v = 1)) = [] :=
      List.filter_eq_nil_iff.mpr (fun v hv => by rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; simp [leafDist])
    have hf2 : ((List.finRange m).map (LeafVert.leaf (V := JVert L))).filter (fun v => decide (leafDist v = 1)) =
        (List.finRange m).map (LeafVert.leaf (V := JVert L)) :=
      List.filter_eq_self.mpr (fun v hv => by rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; simp [leafDist])
    rw [hf1, hf2, List.nil_append, List.length_map, List.length_finRange]
  refine ⟨LeafVert (JVert L) m, inferInstance, A, leafDist, 2 * m * F,
    attachLeaves_connected (JGraph_connected hL) r m,
    attachLeaves_bipartite (JGraph_bipartite hL) r m,
    hP_pos, hsupp_len,
    fun v => by cases v <;> simp [leafDist],
    hprice_A, X, hX_mass, hX_fail⟩

/-! ## 4. Optimal Rubbling Product Inequality -/

/-- One rubbling step (either an ordinary pebbling step `u → v` costing 2 at `u`,
    or a strict rubbling step `u, w → v` costing 1 at `u` and 1 at `w` for distinct neighbors `u, w` of `v`). -/
inductive RubStep {V : Type} (G : Graph V) : Board V → Board V → Prop where
  | peb {C C' : Board V} (u v : V)
      (hadj : G.adj u v) (hge : 2 ≤ C u)
      (hu : C' u = C u - 2) (hv : C' v = C v + 1)
      (hoth : ∀ z, z ≠ u → z ≠ v → C' z = C z) : RubStep G C C'
  | strict {C C' : Board V} (u w v : V)
      (hu : G.adj u v) (hw : G.adj w v) (hne : u ≠ w)
      (h1 : 1 ≤ C u) (h2 : 1 ≤ C w)
      (hcu : C' u = C u - 1) (hcw : C' w = C w - 1) (hcv : C' v = C v + 1)
      (hoth : ∀ z, z ≠ u → z ≠ w → z ≠ v → C' z = C z) : RubStep G C C'

inductive RubReach {V : Type} (G : Graph V) : Board V → Board V → Prop where
  | refl (C : Board V) : RubReach G C C
  | step {A B C : Board V} : RubStep G A B → RubReach G B C → RubReach G A C

def RubSolves {V : Type} (G : Graph V) (C : Board V) (t : V) : Prop :=
  ∃ E : Board V, RubReach G C E ∧ 1 ≤ E t

def RubSolvable {V : Type} (G : Graph V) (C : Board V) : Prop :=
  ∀ t : V, RubSolves G C t

private theorem rubReach_trans {V : Type} {G : Graph V} {A B C : Board V}
    (h1 : RubReach G A B) (h2 : RubReach G B C) : RubReach G A C := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact .step hs (ih h2)

private theorem rubStep_add_right {V : Type} {G : Graph V} {A B S : Board V}
    (h : RubStep G A B) : RubStep G (boardAdd A S) (boardAdd B S) := by
  cases h with
  | peb u v hadj hge hu hv hoth =>
    exact .peb u v hadj (by unfold boardAdd; omega) (by unfold boardAdd; omega)
      (by unfold boardAdd; omega) (fun z h1 h2 => by unfold boardAdd; rw [hoth z h1 h2])
  | strict u w v hu hw hne h1 h2 hcu hcw hcv hoth =>
    exact .strict u w v hu hw hne (by unfold boardAdd; omega) (by unfold boardAdd; omega)
      (by unfold boardAdd; omega) (by unfold boardAdd; omega) (by unfold boardAdd; omega)
      (fun z hz1 hz2 hz3 => by unfold boardAdd; rw [hoth z hz1 hz2 hz3])

private theorem rubReach_add_right {V : Type} {G : Graph V} {A B S : Board V}
    (h : RubReach G A B) : RubReach G (boardAdd A S) (boardAdd B S) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (rubStep_add_right hs) ih

private theorem rubReach_add {V : Type} {G : Graph V} {A₁ B₁ A₂ B₂ : Board V}
    (h1 : RubReach G A₁ B₁) (h2 : RubReach G A₂ B₂) :
    RubReach G (boardAdd A₁ A₂) (boardAdd B₁ B₂) := by
  have hcomm : ∀ X Y : Board V, boardAdd X Y = boardAdd Y X := fun X Y => by
    funext v; unfold boardAdd; exact Nat.add_comm _ _
  exact rubReach_trans (rubReach_add_right h1) (by rw [hcomm B₁ A₂, hcomm B₁ B₂]; exact rubReach_add_right h2)

/-- **Optimal Rubbling Product Theorem:**
    If `X` is a rubbling-solvable board on `G` and `Y` is a rubbling-solvable board on `H`,
    then the product board `X ⊗ Y` has mass `mass G X * mass H Y` and is rubbling-solvable on `G □ H`!
    Hence `ρ_opt(G □ H) ≤ ρ_opt(G) * ρ_opt(H)`. -/
theorem optimal_rubbling_product {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : Graph V) (H : Graph W) (X : Board V) (Y : Board W)
    (hX : RubSolvable G X) (hY : RubSolvable H Y) :
    mass (Cart G H) (tensorDist X Y) = mass G X * mass H Y ∧
    RubSolvable (Cart G H) (tensorDist X Y) := by
  constructor
  · unfold mass Cart tensorDist
    rw [total_flatMap]
    have hinner : ∀ u : V, BipartiteBalance.total (H.verts.map (fun w => (u, w))) (fun p => X p.1 * Y p.2) =
        X u * BipartiteBalance.total H.verts Y := by
      intro u
      rw [total_map]
      exact total_scale_left H.verts (X u) Y
    rw [tcongr (fun u _ => hinner u), total_scale_right]
  · intro ⟨a, b⟩
    rcases hX a with ⟨Ex, hrx, hExa⟩
    rcases hY b with ⟨Ey, hry, hEyb⟩
    -- Lift `hrx` to fiber `G × {h}` for any `h : W`, scaled by `k` copies!
    have hlift_fiber : ∀ (h : W) {A B : Board V}, RubReach G A B →
        RubReach (Cart G H)
          (fun p => if p.2 = h then A p.1 else 0)
          (fun p => if p.2 = h then B p.1 else 0) := by
      intro h A B hr; induction hr with
      | refl _ => exact .refl _
      | step hs _ ih =>
        cases hs with
        | peb u v hadj hge hu hv hoth =>
          refine .step (.peb (u, h) (v, h) (Or.inr ⟨rfl, hadj⟩) (by simp [hge]) (by simp [hu]) (by simp [hv]) ?_) ih
          intro ⟨z1, z2⟩ h1 h2
          by_cases hz : z2 = h
          · subst hz
            have hzu : z1 ≠ u := fun he => h1 (by rw [he])
            have hzv : z1 ≠ v := fun he => h2 (by rw [he])
            simp [hoth z1 hzu hzv]
          · simp [hz]
        | strict u w v hu hw hne h1 h2 hcu hcw hcv hoth =>
          refine .step (.strict (u, h) (w, h) (v, h) (Or.inr ⟨rfl, hu⟩) (Or.inr ⟨rfl, hw⟩)
            (fun he => hne (Prod.mk.inj he).1) (by simp [h1]) (by simp [h2])
            (by simp [hcu]) (by simp [hcw]) (by simp [hcv]) ?_) ih
          intro ⟨z1, z2⟩ hz1 hz2 hz3
          by_cases hz : z2 = h
          · subst hz
            have hu' : z1 ≠ u := fun he => hz1 (by rw [he])
            have hw' : z1 ≠ w := fun he => hz2 (by rw [he])
            have hv' : z1 ≠ v := fun he => hz3 (by rw [he])
            simp [hoth z1 hu' hw' hv']
          · simp [hz]
    have hscale_fiber : ∀ (h : W) (k : Nat),
        RubReach (Cart G H)
          (fun p => if p.2 = h then k * X p.1 else 0)
          (fun p => if p.2 = h then k * Ex p.1 else 0) := by
      intro h k; induction k with
      | zero => simp; exact .refl _
      | succ r ih =>
        have h1 : (fun p : V × W => if p.2 = h then (r + 1) * X p.1 else 0) =
            boardAdd (fun p => if p.2 = h then r * X p.1 else 0) (fun p => if p.2 = h then X p.1 else 0) := by
          funext p; unfold boardAdd; by_cases hph : p.2 = h <;> simp [hph, Nat.add_mul]
        have h2 : (fun p : V × W => if p.2 = h then (r + 1) * Ex p.1 else 0) =
            boardAdd (fun p => if p.2 = h then r * Ex p.1 else 0) (fun p => if p.2 = h then Ex p.1 else 0) := by
          funext p; unfold boardAdd; by_cases hph : p.2 = h <;> simp [hph, Nat.add_mul]
        rw [h1, h2]
        exact rubReach_add ih (hlift_fiber h hrx)
    -- Sum over all fibers `h ∈ H.verts`!
    have hall_fibers : ∀ ls : List W, ls.Nodup →
        RubReach (Cart G H)
          (fun p => if p.2 ∈ ls then X p.1 * Y p.2 else 0)
          (fun p => if p.2 ∈ ls then Ex p.1 * Y p.2 else 0) := by
      intro ls hnd; induction ls with
      | nil => exact .refl _
      | cons h rest ih =>
        rw [List.nodup_cons] at hnd
        have h1 : (fun p : V × W => if p.2 ∈ h :: rest then X p.1 * Y p.2 else 0) =
            boardAdd (fun p => if p.2 = h then Y h * X p.1 else 0)
                     (fun p => if p.2 ∈ rest then X p.1 * Y p.2 else 0) := by
          funext p; unfold boardAdd
          by_cases hph : p.2 = h
          · subst hph; simp [hnd.1, Nat.mul_comm]
          · simp [hph]
        have h2 : (fun p : V × W => if p.2 ∈ h :: rest then Ex p.1 * Y p.2 else 0) =
            boardAdd (fun p => if p.2 = h then Y h * Ex p.1 else 0)
                     (fun p => if p.2 ∈ rest then Ex p.1 * Y p.2 else 0) := by
          funext p; unfold boardAdd
          by_cases hph : p.2 = h
          · subst hph; simp [hnd.1, Nat.mul_comm]
          · simp [hph]
        rw [h1, h2]
        exact rubReach_add (hscale_fiber h (Y h)) (ih hnd.2)
    have hstage1 : RubReach (Cart G H) (tensorDist X Y) (fun p => Ex p.1 * Y p.2) := by
      have hf := hall_fibers H.verts H.nodup
      have h1 : (fun p : V × W => if p.2 ∈ H.verts then X p.1 * Y p.2 else 0) = tensorDist X Y := by
        funext p; simp [H.complete p.2, tensorDist]
      have h2 : (fun p : V × W => if p.2 ∈ H.verts then Ex p.1 * Y p.2 else 0) = fun p => Ex p.1 * Y p.2 := by
        funext p; simp [H.complete p.2]
      rwa [h1, h2] at hf
    -- Stage 2: on slice `{a} × H`, we have `Ex a * Y h ≥ Y h` at every `(a, h)`! Lift `hry` to `{a} × H`!
    have hlift_H : ∀ {A B : Board W}, RubReach H A B →
        RubReach (Cart G H)
          (fun p => if p.1 = a then A p.2 else 0)
          (fun p => if p.1 = a then B p.2 else 0) := by
      intro A B hr; induction hr with
      | refl _ => exact .refl _
      | step hs _ ih =>
        cases hs with
        | peb u v hadj hge hu hv hoth =>
          refine .step (.peb (a, u) (a, v) (Or.inl ⟨rfl, hadj⟩) (by simp [hge]) (by simp [hu]) (by simp [hv]) ?_) ih
          intro ⟨z1, z2⟩ h1 h2
          by_cases hz : z1 = a
          · subst hz
            have hzu : z2 ≠ u := fun he => h1 (by rw [he])
            have hzv : z2 ≠ v := fun he => h2 (by rw [he])
            simp [hoth z2 hzu hzv]
          · simp [hz]
        | strict u w v hu hw hne h1 h2 hcu hcw hcv hoth =>
          refine .step (.strict (a, u) (a, w) (a, v) (Or.inl ⟨rfl, hu⟩) (Or.inl ⟨rfl, hw⟩)
            (fun he => hne (Prod.mk.inj he).2) (by simp [h1]) (by simp [h2])
            (by simp [hcu]) (by simp [hcw]) (by simp [hcv]) ?_) ih
          intro ⟨z1, z2⟩ hz1 hz2 hz3
          by_cases hz : z1 = a
          · subst hz
            have hu' : z2 ≠ u := fun he => hz1 (by rw [he])
            have hw' : z2 ≠ w := fun he => hz2 (by rw [he])
            have hv' : z2 ≠ v := fun he => hz3 (by rw [he])
            simp [hoth z2 hu' hw' hv']
          · simp [hz]
    let sliceY : Board (V × W) := fun p => if p.1 = a then Y p.2 else 0
    let rem : Board (V × W) := fun p => Ex p.1 * Y p.2 - sliceY p
    have hsplit_s2 : (fun p : V × W => Ex p.1 * Y p.2) = boardAdd sliceY rem := by
      funext p; unfold boardAdd sliceY rem
      by_cases hp : p.1 = a
      · subst hp; dsimp only [sliceY, rem]; simp only [↓reduceIte]
        have hle : Y p.2 ≤ Ex p.1 * Y p.2 := Nat.le_mul_of_pos_left (Y p.2) hExa
        omega
      · dsimp only [sliceY, rem]; simp [hp]
    have hstage2 := rubReach_add_right (S := rem) (hlift_H hry)
    rw [← hsplit_s2] at hstage2
    refine ⟨boardAdd (fun p => if p.1 = a then Ey p.2 else 0) rem, rubReach_trans hstage1 hstage2, ?_⟩
    unfold boardAdd; simp; omega

end GraphPebbling.PaperA.Formulations
