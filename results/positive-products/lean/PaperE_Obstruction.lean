/-
Paper E: Transfer Obstruction (`L11_Graph`) & Factor Certification (`L13_Graph`)
(`PaperE_Obstruction.lean`)

Pure Lean 4.34.1 (no Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Imports `PebblingCore`, `PaperD_TwoPebbling`, `PaperE_BlockAssemblies`.
-/

import PebblingCore
import PaperD_TwoPebbling
import PaperE_BlockAssemblies

open GraphPebbling.Core
open GraphPebbling.PaperD

namespace GraphPebbling.PaperE

/-! ## 5. Transfer Obstruction & 8-Vertex Factor Certification -/

/-- Literal 11-edge Class-0-at-root-0 graph `L11_Graph` with edges `01,02,23,34,45,16,25,27,46,47,67`. -/
def l11AdjBool (u v : Fin 8) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && (b == 1 || b == 2)) ||
  (a == 1 && b == 6) ||
  (a == 2 && (b == 3 || b == 5 || b == 7)) ||
  (a == 3 && b == 4) ||
  (a == 4 && (b == 5 || b == 6 || b == 7)) ||
  (a == 6 && b == 7)

def L11_Graph : Graph (Fin 8) where
  verts := List.finRange 8
  nodup := List.nodup_finRange 8
  complete := fun v => List.mem_finRange v
  adj := fun u v => l11AdjBool u v = true
  irrefl := fun v => by revert v; decide
  symm := by
    have hall : ∀ u v : Fin 8, l11AdjBool u v = l11AdjBool v u := by decide
    intro u v h; rw [hall]; exact h

instance (u v : Fin 8) : Decidable (L11_Graph.adj u v) :=
  inferInstanceAs (Decidable (l11AdjBool u v = true))

/-- Literal 13-edge graph `L13_Alt` (`L11_Graph` plus `{36, 56}`), isomorphic to `L13_Graph` via `0 ↔ 1`. -/
def l13AltAdjBool (u v : Fin 8) : Bool :=
  l11AdjBool u v ||
  (min u.val v.val == 3 && max u.val v.val == 6) ||
  (min u.val v.val == 5 && max u.val v.val == 6)

def L13_Alt : Graph (Fin 8) where
  verts := List.finRange 8
  nodup := List.nodup_finRange 8
  complete := fun v => List.mem_finRange v
  adj := fun u v => l13AltAdjBool u v = true
  irrefl := fun v => by revert v; decide
  symm := by
    have hall : ∀ u v : Fin 8, l13AltAdjBool u v = l13AltAdjBool v u := by decide
    intro u v h; rw [hall]; exact h

def swap01 (v : Fin 8) : Fin 8 :=
  if v = 0 then 1 else if v = 1 then 0 else v

/-- Explicit graph isomorphism `L13_Graph ≅ L13_Alt` via vertex transposition `0 ↔ 1`. -/
def L13_iso_Alt : GraphIso L13_Graph L13_Alt where
  toFun := swap01
  invFun := swap01
  left_inv := fun v => by revert v; decide
  right_inv := fun v => by revert v; decide
  map_adj := by
    have h : ∀ u v : Fin 8, l13AdjBool u v = true → l13AltAdjBool (swap01 u) (swap01 v) = true := by decide
    intro u v huv; exact h u v huv
  inv_adj := by
    have h : ∀ u v : Fin 8, l13AltAdjBool u v = true → l13AdjBool (swap01 u) (swap01 v) = true := by decide
    intro u v huv; exact h u v huv

theorem L11_Graph_sub_L13_Alt {u v : Fin 8} (h : L11_Graph.adj u v) : L13_Alt.adj u v := by
  have hall : ∀ a b : Fin 8, l11AdjBool a b = true → l13AltAdjBool a b = true := by decide
  exact hall u v h

/-- Generic pebbling firing helpers for clean analytic `Fin 8` rooted price proofs! -/
private def fireK {V : Type} [DecidableEq V] (B : Board V) (u v : V) (k : Nat) : Board V :=
  fun w => if w = u then B u - 2 * k else if w = v then B v + k else B w

private theorem reach_fireK {V : Type} [DecidableEq V] (G : Graph V) {u v : V} (huv : G.adj u v)
    (B : Board V) (k : Nat) (hk : 2 * k ≤ B u) : Reach G B (fireK B u v k) := by
  have hne : u ≠ v := fun h => G.irrefl v (h ▸ huv)
  induction k with
  | zero =>
    have heq : fireK B u v 0 = B := funext (fun w => by
      unfold fireK
      by_cases h1 : w = u; · subst h1; simp
      · by_cases h2 : w = v; · subst h2; simp [h1]
        · simp [h1, h2])
    rw [heq]; exact .refl B
  | succ k ih =>
    apply Reach.tail (ih (by omega))
    refine ⟨u, v, huv, ?_, ?_, ?_, ?_⟩
    · unfold fireK; simp only [↓reduceIte]; omega
    · unfold fireK; simp only [↓reduceIte]; omega
    · unfold fireK; simp only [Ne.symm hne, ↓reduceIte]; omega
    · intro w h1 h2; unfold fireK; simp [h1, h2]

/-- **Generic Star Bound:** if `¬ Delivers G B r 1`, `G.adj u r`, and `S` is a nodup list of neighbors
    of `u` (`u ∉ S`), then `B u + ∑_{w ∈ S} ⌊B w / 2⌋ ≤ 1`! -/
private theorem star_bound {V : Type} [DecidableEq V] (G : Graph V) (B : Board V) (r u : V)
    (hns : ¬ Delivers G B r 1) (hur : G.adj u r) (S : List V)
    (hnd : S.Nodup) (huS : u ∉ S) (hSadj : ∀ w ∈ S, G.adj w u) :
    B u + total S (fun w => B w / 2) ≤ 1 := by
  have hgather : ∀ (L : List V) (C : Board V), L.Nodup → u ∉ L → (∀ w ∈ L, G.adj w u) →
      ∃ E : Board V, Reach G C E ∧ C u + total L (fun w => C w / 2) ≤ E u := by
    intro L; induction L with
    | nil => intro C _ _ _; exact ⟨C, .refl C, by simp [total]⟩
    | cons a t ih =>
      intro C hnd' huL hLa
      rcases List.nodup_cons.mp hnd' with ⟨hat, hnt⟩
      have ha_ne_u : a ≠ u := fun h => huL (by simp [h])
      have hu_t : u ∉ t := fun h => huL (List.mem_cons_of_mem a h)
      have ha_adj : G.adj a u := hLa a (List.mem_cons_self ..)
      have ht_adj : ∀ w ∈ t, G.adj w u := fun w hw => hLa w (List.mem_cons_of_mem a hw)
      let C' := fireK C a u (C a / 2)
      have hr1 : Reach G C C' := reach_fireK G ha_adj C (C a / 2) (by omega)
      rcases ih C' hnt hu_t ht_adj with ⟨E, hr2, hE⟩
      refine ⟨E, reach_trans hr1 hr2, ?_⟩
      have hC'u : C' u = C u + C a / 2 := by dsimp only [C', fireK]; simp [Ne.symm ha_ne_u]
      have hC't : total t (fun w => C' w / 2) = total t (fun w => C w / 2) :=
        total_congr (fun w hw => by
          have hwa : w ≠ a := fun h => hat (h ▸ hw)
          have hwu : w ≠ u := fun h => hu_t (h ▸ hw)
          dsimp only [C', fireK]; simp [hwa, hwu])
      rw [hC'u, hC't] at hE; rw [total_cons]; omega
  rcases hgather S B hnd huS hSadj with ⟨E, hrE, hEu⟩
  apply Classical.byContradiction; intro hgt
  have hr2 := reach_fireK G hur E 1 (by omega)
  apply hns; refine ⟨fireK E u r 1, reach_trans hrE hr2, ?_⟩
  have hne : u ≠ r := fun h => G.irrefl r (h ▸ hur)
  unfold fireK; simp [Ne.symm hne]

private theorem mass_fin8 (G : Graph (Fin 8)) (hv : G.verts = List.finRange 8) (B : Board (Fin 8)) :
    mass G B = B 0 + B 1 + B 2 + B 3 + B 4 + B 5 + B 6 + B 7 := by
  unfold mass; rw [hv]
  have hfr : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hfr]; simp only [total_cons, total_nil]; omega

private theorem root_zero_of_not_del {V : Type} (G : Graph V) (B : Board V) (r : V)
    (hns : ¬ Delivers G B r 1) : B r = 0 := by
  apply Classical.byContradiction; intro hpos
  exact hns ⟨B, .refl B, by omega⟩

private theorem not_del_fireK {V : Type} [DecidableEq V] (G : Graph V) {u v : V} (huv : G.adj u v)
    (B : Board V) (r : V) (hns : ¬ Delivers G B r 1) (k : Nat) (hk : 2 * k ≤ B u) :
    ¬ Delivers G (fireK B u v k) r 1 := fun ⟨E, hr, hE⟩ =>
  hns ⟨E, reach_trans (reach_fireK G huv B k hk) hr, hE⟩

private theorem l13_iso_price (f : Fin 8 → Fin 8) (hinv : ∀ v, f (f v) = v)
    (hadj : ∀ u v : Fin 8, L13_Graph.adj u v → L13_Graph.adj (f u) (f v))
    {r : Fin 8} (h : HasExactRootedPrice L13_Graph r 1 8) :
    HasExactRootedPrice L13_Graph (f r) 1 8 := by
  let e : GraphIso L13_Graph L13_Graph :=
    { toFun := f, invFun := f, left_inv := hinv, right_inv := hinv,
      map_adj := fun huv => hadj _ _ huv, inv_adj := fun huv => hadj _ _ huv }
  refine ⟨fun B hBm => ?_, fun _ => ?_⟩
  · have hm : mass L13_Graph (e.symm.mapBoard B) = mass L13_Graph B := e.symm.mapBoard_mass B
    have hdel := h.1 (e.symm.mapBoard B) (by omega)
    have hmap := e.map_delivers hdel
    have hB : e.mapBoard (e.symm.mapBoard B) = B := funext (fun w => by unfold GraphIso.mapBoard GraphIso.symm; simp [e, hinv])
    rw [hB] at hmap; exact hmap
  · rcases h.2 (by omega) with ⟨B, hBm, hnd⟩
    refine ⟨e.mapBoard B, by rw [e.mapBoard_mass]; exact hBm, fun hd => hnd ?_⟩
    have hmap := e.symm.map_delivers hd
    have hB : e.symm.mapBoard (e.mapBoard B) = B := funext (fun w => by unfold GraphIso.mapBoard GraphIso.symm; simp [e, hinv])
    have hr : e.symm.toFun (e.toFun r) = r := e.left_inv r
    rw [hB, hr] at hmap; exact hmap

/-- Generic Class-0 lower bound on any `Fin 8` graph (`1` on every non-root vertex gives mass `7` and `¬ Delivers`). -/
private theorem fin8_price_lower (G : Graph (Fin 8)) (hv : G.verts = List.finRange 8) (r : Fin 8) :
    ∃ B : Board (Fin 8), mass G B = 7 ∧ ¬ Delivers G B r 1 := by
  let B : Board (Fin 8) := fun v => if v = r then 0 else 1
  refine ⟨B, ?_, fun ⟨E, hr, hE⟩ => ?_⟩
  · rw [mass_fin8 G hv]; dsimp only [B]; revert r; decide
  · have hEq : E = B := by
      cases hr with
      | refl => rfl
      | @tail M _ hr' hs =>
        have hM : M = B := by
          clear hs hE
          induction hr' with
          | refl => rfl
          | tail _ hs' ih =>
            subst ih; rcases hs' with ⟨u, _, _, hu2, _, _, _⟩
            dsimp only [B] at hu2; split at hu2 <;> omega
        subst hM; rcases hs with ⟨u, _, _, hu2, _, _, _⟩
        dsimp only [B] at hu2; split at hu2 <;> omega
    rw [hEq] at hE; dsimp only [B] at hE; simp at hE

/-- Exact rooted price `π(L13_Graph, 2) = 8`. -/
theorem L13_Graph_root2_price : HasExactRootedPrice L13_Graph 2 1 8 := by
  refine ⟨fun B hBm => Classical.byContradiction (fun hns => ?_), fun _ => fin8_price_lower L13_Graph rfl 2⟩
  rw [mass_fin8 L13_Graph rfl] at hBm
  have hb2 := root_zero_of_not_del L13_Graph B 2 hns
  have s1 := star_bound L13_Graph B 2 1 hns (by decide) [0] (by decide) (by decide) (by decide)
  have s3 := star_bound L13_Graph B 2 3 hns (by decide) [4, 6] (by decide) (by decide) (by decide)
  have s5 := star_bound L13_Graph B 2 5 hns (by decide) [4, 6] (by decide) (by decide) (by decide)
  have s7 := star_bound L13_Graph B 2 7 hns (by decide) [4, 6] (by decide) (by decide) (by decide)
  simp only [total_cons, total_nil] at s1 s3 s5 s7
  by_cases h46 : 1 ≤ B 4 / 2 + B 6 / 2
  · omega
  · have h0ge2 : 2 ≤ B 0 := by omega
    have f06 := star_bound L13_Graph (fireK B 0 6 1) 2 3
      (not_del_fireK L13_Graph (by decide) B 2 hns 1 h0ge2) (by decide) [6] (by decide) (by decide) (by decide)
    simp [fireK, total_cons, total_nil] at f06; omega

/-- Exact rooted price `π(L13_Graph, 6) = 8`. -/
theorem L13_Graph_root6_price : HasExactRootedPrice L13_Graph 6 1 8 := by
  refine ⟨fun B hBm => Classical.byContradiction (fun hns => ?_), fun _ => fin8_price_lower L13_Graph rfl 6⟩
  rw [mass_fin8 L13_Graph rfl] at hBm
  have hb6 := root_zero_of_not_del L13_Graph B 6 hns
  have s0 := star_bound L13_Graph B 6 0 hns (by decide) [1] (by decide) (by decide) (by decide)
  have s3 := star_bound L13_Graph B 6 3 hns (by decide) [2] (by decide) (by decide) (by decide)
  have s4 := star_bound L13_Graph B 6 4 hns (by decide) [] (by decide) (by decide) (by decide)
  have s5 := star_bound L13_Graph B 6 5 hns (by decide) [2] (by decide) (by decide) (by decide)
  have s7 := star_bound L13_Graph B 6 7 hns (by decide) [2] (by decide) (by decide) (by decide)
  simp only [total_cons, total_nil] at s0 s3 s4 s5 s7
  by_cases h2 : 2 ≤ B 2
  · omega
  · have h1ge2 : 2 ≤ B 1 := by omega
    have f12 := star_bound L13_Graph (fireK B 1 2 1) 6 3
      (not_del_fireK L13_Graph (by decide) B 6 hns 1 h1ge2) (by decide) [2] (by decide) (by decide) (by decide)
    simp [fireK, total_cons, total_nil] at f12; omega

/-- Exact rooted price `π(L13_Graph, 3) = 8`. -/
theorem L13_Graph_root3_price : HasExactRootedPrice L13_Graph 3 1 8 := by
  refine ⟨fun B hBm => Classical.byContradiction (fun hns => ?_), fun _ => fin8_price_lower L13_Graph rfl 3⟩
  rw [mass_fin8 L13_Graph rfl] at hBm
  have hb3 := root_zero_of_not_del L13_Graph B 3 hns
  have s2 := star_bound L13_Graph B 3 2 hns (by decide) [1, 5, 7] (by decide) (by decide) (by decide)
  have s4 := star_bound L13_Graph B 3 4 hns (by decide) [5, 7] (by decide) (by decide) (by decide)
  have s6 := star_bound L13_Graph B 3 6 hns (by decide) [0, 5, 7] (by decide) (by decide) (by decide)
  simp only [total_cons, total_nil] at s2 s4 s6
  by_cases h57 : 2 ≤ B 5 ∨ 2 ≤ B 7
  · rcases h57 with h | h <;> omega
  · by_cases h0 : 2 ≤ B 0
    · have f01 := star_bound L13_Graph (fireK B 0 1 1) 3 2
        (not_del_fireK L13_Graph (by decide) B 3 hns 1 h0) (by decide) [1] (by decide) (by decide) (by decide)
      simp [fireK, total_cons, total_nil] at f01
      by_cases h1 : 2 ≤ B 1
      · have f10 := star_bound L13_Graph (fireK B 1 0 1) 3 6
          (not_del_fireK L13_Graph (by decide) B 3 hns 1 h1) (by decide) [0] (by decide) (by decide) (by decide)
        simp [fireK, total_cons, total_nil] at f10; omega
      · omega
    · by_cases h1 : 2 ≤ B 1
      · have f10 := star_bound L13_Graph (fireK B 1 0 1) 3 6
          (not_del_fireK L13_Graph (by decide) B 3 hns 1 h1) (by decide) [0] (by decide) (by decide) (by decide)
        simp [fireK, total_cons, total_nil] at f10; omega
      · omega

/-- Exact rooted price `π(L13_Graph, 0) = 8`. -/
theorem L13_Graph_root0_price : HasExactRootedPrice L13_Graph 0 1 8 := by
  refine ⟨fun B hBm => Classical.byContradiction (fun hns => ?_), fun _ => fin8_price_lower L13_Graph rfl 0⟩
  rw [mass_fin8 L13_Graph rfl] at hBm
  have hb0 := root_zero_of_not_del L13_Graph B 0 hns
  have s1 := star_bound L13_Graph B 0 1 hns (by decide) [2] (by decide) (by decide) (by decide)
  have s6 := star_bound L13_Graph B 0 6 hns (by decide) [3, 4, 5, 7] (by decide) (by decide) (by decide)
  simp only [total_cons, total_nil] at s1 s6
  by_cases h6 : B 6 = 1
  · have h2ge2 : 2 ≤ B 2 := by omega
    have f23 := star_bound L13_Graph (fireK B 2 3 1) 0 6
      (not_del_fireK L13_Graph (by decide) B 0 hns 1 h2ge2) (by decide) [3] (by decide) (by decide) (by decide)
    simp [fireK, total_cons, total_nil] at f23; omega
  · by_cases h2 : 2 ≤ B 2
    · by_cases h3 : 2 ≤ B 3
      · have f32 := star_bound L13_Graph (fireK B 3 2 1) 0 1
          (not_del_fireK L13_Graph (by decide) B 0 hns 1 h3) (by decide) [2] (by decide) (by decide) (by decide)
        have f25 := star_bound L13_Graph (fireK B 2 5 1) 0 6
          (not_del_fireK L13_Graph (by decide) B 0 hns 1 h2) (by decide) [3, 5] (by decide) (by decide) (by decide)
        have f27 := star_bound L13_Graph (fireK B 2 7 1) 0 6
          (not_del_fireK L13_Graph (by decide) B 0 hns 1 h2) (by decide) [3, 7] (by decide) (by decide) (by decide)
        simp [fireK, total_cons, total_nil] at f32 f25 f27; omega
      · by_cases h5 : 2 ≤ B 5
        · have f52 := star_bound L13_Graph (fireK B 5 2 1) 0 1
            (not_del_fireK L13_Graph (by decide) B 0 hns 1 h5) (by decide) [2] (by decide) (by decide) (by decide)
          have f23 := star_bound L13_Graph (fireK B 2 3 1) 0 6
            (not_del_fireK L13_Graph (by decide) B 0 hns 1 h2) (by decide) [3, 5] (by decide) (by decide) (by decide)
          have f27 := star_bound L13_Graph (fireK B 2 7 1) 0 6
            (not_del_fireK L13_Graph (by decide) B 0 hns 1 h2) (by decide) [5, 7] (by decide) (by decide) (by decide)
          simp [fireK, total_cons, total_nil] at f52 f23 f27; omega
        · by_cases h7 : 2 ≤ B 7
          · have f72 := star_bound L13_Graph (fireK B 7 2 1) 0 1
              (not_del_fireK L13_Graph (by decide) B 0 hns 1 h7) (by decide) [2] (by decide) (by decide) (by decide)
            have f23 := star_bound L13_Graph (fireK B 2 3 1) 0 6
              (not_del_fireK L13_Graph (by decide) B 0 hns 1 h2) (by decide) [3, 7] (by decide) (by decide) (by decide)
            have f25 := star_bound L13_Graph (fireK B 2 5 1) 0 6
              (not_del_fireK L13_Graph (by decide) B 0 hns 1 h2) (by decide) [5, 7] (by decide) (by decide) (by decide)
            simp [fireK, total_cons, total_nil] at f72 f23 f25; omega
          · have h4 : 2 ≤ B 4 := by omega
            have n1 := not_del_fireK L13_Graph (by decide : L13_Graph.adj 4 3) B 0 hns 1 h4
            have f43_25 := star_bound L13_Graph (fireK (fireK B 4 3 1) 2 5 1) 0 6
              (not_del_fireK L13_Graph (by decide) _ 0 n1 1 (by simp [fireK]; omega)) (by decide) [3, 5] (by decide) (by decide) (by decide)
            have f43_27 := star_bound L13_Graph (fireK (fireK B 4 3 1) 2 7 1) 0 6
              (not_del_fireK L13_Graph (by decide) _ 0 n1 1 (by simp [fireK]; omega)) (by decide) [3, 7] (by decide) (by decide) (by decide)
            have n2 := not_del_fireK L13_Graph (by decide : L13_Graph.adj 4 5) B 0 hns 1 h4
            have f45_27 := star_bound L13_Graph (fireK (fireK B 4 5 1) 2 7 1) 0 6
              (not_del_fireK L13_Graph (by decide) _ 0 n2 1 (by simp [fireK]; omega)) (by decide) [5, 7] (by decide) (by decide) (by decide)
            simp [fireK, total_cons, total_nil] at f43_25 f43_27 f45_27; omega
    · -- `B 2 ≤ 1`, `B 6 = 0`: forces `B 1 = 1, B 2 = 1`, one of `{3,4,5,7}` is `3`, the other three are `1`!
      by_cases h3 : 2 ≤ B 3
      · have f32 := star_bound L13_Graph (fireK B 3 2 1) 0 1
          (not_del_fireK L13_Graph (by decide) B 0 hns 1 h3) (by decide) [2] (by decide) (by decide) (by decide)
        simp [fireK, total_cons, total_nil] at f32; omega
      · by_cases h5 : 2 ≤ B 5
        · have f52 := star_bound L13_Graph (fireK B 5 2 1) 0 1
            (not_del_fireK L13_Graph (by decide) B 0 hns 1 h5) (by decide) [2] (by decide) (by decide) (by decide)
          simp [fireK, total_cons, total_nil] at f52; omega
        · by_cases h7 : 2 ≤ B 7
          · have f72 := star_bound L13_Graph (fireK B 7 2 1) 0 1
              (not_del_fireK L13_Graph (by decide) B 0 hns 1 h7) (by decide) [2] (by decide) (by decide) (by decide)
            simp [fireK, total_cons, total_nil] at f72; omega
          · -- `B 4 = 3, B 1 = B 2 = B 3 = 1`: chain `4 → 3 → 2 → 1 → 0`!
            have h4 : 2 ≤ B 4 := by omega
            have n1 := not_del_fireK L13_Graph (by decide : L13_Graph.adj 4 3) B 0 hns 1 h4
            have n2 := not_del_fireK L13_Graph (by decide : L13_Graph.adj 3 2) _ 0 n1 1 (by simp [fireK]; omega)
            have n3 := not_del_fireK L13_Graph (by decide : L13_Graph.adj 2 1) _ 0 n2 1 (by simp [fireK]; omega)
            have n4 := not_del_fireK L13_Graph (by decide : L13_Graph.adj 1 0) _ 0 n3 1 (by simp [fireK]; omega)
            exact n4 ⟨_, .refl _, by simp [fireK]⟩

/-- Exact rooted price `π(L13_Graph, 4) = 8`. -/
theorem L13_Graph_root4_price : HasExactRootedPrice L13_Graph 4 1 8 := by
  refine ⟨fun B hBm => Classical.byContradiction (fun hns => ?_), fun _ => fin8_price_lower L13_Graph rfl 4⟩
  rw [mass_fin8 L13_Graph rfl] at hBm
  have hb4 := root_zero_of_not_del L13_Graph B 4 hns
  have s3 := star_bound L13_Graph B 4 3 hns (by decide) [2] (by decide) (by decide) (by decide)
  have s5 := star_bound L13_Graph B 4 5 hns (by decide) [2] (by decide) (by decide) (by decide)
  have s6 := star_bound L13_Graph B 4 6 hns (by decide) [0] (by decide) (by decide) (by decide)
  have s7 := star_bound L13_Graph B 4 7 hns (by decide) [2] (by decide) (by decide) (by decide)
  simp only [total_cons, total_nil] at s3 s5 s6 s7
  by_cases h1_8 : 8 ≤ B 1
  · have f10 := star_bound L13_Graph (fireK B 1 0 4) 4 6
      (not_del_fireK L13_Graph (by decide) B 4 hns 4 h1_8) (by decide) [0] (by decide) (by decide) (by decide)
    simp [fireK, total_cons, total_nil] at f10; omega
  · by_cases h1_6 : 6 ≤ B 1
    · have f10 := star_bound L13_Graph (fireK B 1 0 3) 4 6
        (not_del_fireK L13_Graph (by decide) B 4 hns 3 h1_6) (by decide) [0] (by decide) (by decide) (by decide)
      have f12_3 := star_bound L13_Graph (fireK B 1 2 3) 4 3
        (not_del_fireK L13_Graph (by decide) B 4 hns 3 h1_6) (by decide) [2] (by decide) (by decide) (by decide)
      have f12_5 := star_bound L13_Graph (fireK B 1 2 3) 4 5
        (not_del_fireK L13_Graph (by decide) B 4 hns 3 h1_6) (by decide) [2] (by decide) (by decide) (by decide)
      have f12_7 := star_bound L13_Graph (fireK B 1 2 3) 4 7
        (not_del_fireK L13_Graph (by decide) B 4 hns 3 h1_6) (by decide) [2] (by decide) (by decide) (by decide)
      simp [fireK, total_cons, total_nil] at f10 f12_3 f12_5 f12_7; omega
    · by_cases h1_4 : 4 ≤ B 1
      · have f10 := star_bound L13_Graph (fireK B 1 0 2) 4 6
          (not_del_fireK L13_Graph (by decide) B 4 hns 2 h1_4) (by decide) [0] (by decide) (by decide) (by decide)
        have f12_3 := star_bound L13_Graph (fireK B 1 2 2) 4 3
          (not_del_fireK L13_Graph (by decide) B 4 hns 2 h1_4) (by decide) [2] (by decide) (by decide) (by decide)
        have f12_5 := star_bound L13_Graph (fireK B 1 2 2) 4 5
          (not_del_fireK L13_Graph (by decide) B 4 hns 2 h1_4) (by decide) [2] (by decide) (by decide) (by decide)
        have f12_7 := star_bound L13_Graph (fireK B 1 2 2) 4 7
          (not_del_fireK L13_Graph (by decide) B 4 hns 2 h1_4) (by decide) [2] (by decide) (by decide) (by decide)
        simp [fireK, total_cons, total_nil] at f10 f12_3 f12_5 f12_7; omega
      · by_cases h1_2 : 2 ≤ B 1
        · have f10 := star_bound L13_Graph (fireK B 1 0 1) 4 6
            (not_del_fireK L13_Graph (by decide) B 4 hns 1 h1_2) (by decide) [0] (by decide) (by decide) (by decide)
          have f12_3 := star_bound L13_Graph (fireK B 1 2 1) 4 3
            (not_del_fireK L13_Graph (by decide) B 4 hns 1 h1_2) (by decide) [2] (by decide) (by decide) (by decide)
          have f12_5 := star_bound L13_Graph (fireK B 1 2 1) 4 5
            (not_del_fireK L13_Graph (by decide) B 4 hns 1 h1_2) (by decide) [2] (by decide) (by decide) (by decide)
          have f12_7 := star_bound L13_Graph (fireK B 1 2 1) 4 7
            (not_del_fireK L13_Graph (by decide) B 4 hns 1 h1_2) (by decide) [2] (by decide) (by decide) (by decide)
          simp [fireK, total_cons, total_nil] at f10 f12_3 f12_5 f12_7
          -- Forces `B 0 = 2, B 1 = 3, B 2 = 0, B 3 = B 5 = B 7 = 1` → chain `0 → 1 → 2 → 3 → 4`!
          have h0 : 2 ≤ B 0 := by omega
          have n1 := not_del_fireK L13_Graph (by decide : L13_Graph.adj 0 1) B 4 hns 1 h0
          have n2 := not_del_fireK L13_Graph (by decide : L13_Graph.adj 1 2) _ 4 n1 2 (by simp [fireK]; omega)
          have n3 := not_del_fireK L13_Graph (by decide : L13_Graph.adj 2 3) _ 4 n2 1 (by simp [fireK])
          have n4 := not_del_fireK L13_Graph (by decide : L13_Graph.adj 3 4) _ 4 n3 1 (by simp [fireK]; omega)
          exact n4 ⟨_, .refl _, by simp [fireK]⟩
        · -- `B 1 ≤ 1`: forces `B 0 = 3, B 1 = 1, B 2 = 1, B 3 = B 5 = B 7 = 1` → chain `0 → 1 → 2 → 3 → 4`!
          have h0 : 2 ≤ B 0 := by omega
          have n1 := not_del_fireK L13_Graph (by decide : L13_Graph.adj 0 1) B 4 hns 1 h0
          have n2 := not_del_fireK L13_Graph (by decide : L13_Graph.adj 1 2) _ 4 n1 1 (by simp [fireK]; omega)
          have n3 := not_del_fireK L13_Graph (by decide : L13_Graph.adj 2 3) _ 4 n2 1 (by simp [fireK]; omega)
          have n4 := not_del_fireK L13_Graph (by decide : L13_Graph.adj 3 4) _ 4 n3 1 (by simp [fireK]; omega)
          exact n4 ⟨_, .refl _, by simp [fireK]⟩

/-- **8-Vertex Factor Certification (`L13_Graph_global_class0`):**
    `L13_Graph` is globally Class 0 (`π(L13_Graph, r) = 8` for EVERY `r : Fin 8` and `π(L13_Graph) = 8`)! -/
theorem L13_Graph_global_class0 :
    (∀ r : Fin 8, HasExactRootedPrice L13_Graph r 1 8) ∧
    HasExactGlobalKPrice L13_Graph 1 8 := by
  have hr5 : HasExactRootedPrice L13_Graph 5 1 8 := by
    let sw : Fin 8 → Fin 8 := fun v => if v = 3 then 5 else if v = 5 then 3 else v
    have hadj : ∀ u v : Fin 8, l13AdjBool u v = true → l13AdjBool (sw u) (sw v) = true := by decide
    exact l13_iso_price sw (fun v => by revert v; decide) (fun u v huv => hadj u v huv) L13_Graph_root3_price
  have hr7 : HasExactRootedPrice L13_Graph 7 1 8 := by
    let sw : Fin 8 → Fin 8 := fun v => if v = 3 then 7 else if v = 7 then 3 else v
    have hadj : ∀ u v : Fin 8, l13AdjBool u v = true → l13AdjBool (sw u) (sw v) = true := by decide
    exact l13_iso_price sw (fun v => by revert v; decide) (fun u v huv => hadj u v huv) L13_Graph_root3_price
  have hall : ∀ r : Fin 8, HasExactRootedPrice L13_Graph r 1 8 := fun r =>
    match r with
    | ⟨0, _⟩ => L13_Graph_root0_price
    | ⟨1, _⟩ => L13_Graph_root1_price
    | ⟨2, _⟩ => L13_Graph_root2_price
    | ⟨3, _⟩ => L13_Graph_root3_price
    | ⟨4, _⟩ => L13_Graph_root4_price
    | ⟨5, _⟩ => hr5
    | ⟨6, _⟩ => L13_Graph_root6_price
    | ⟨7, _⟩ => hr7
  refine ⟨hall, fun r => (hall r).1, fun _ => ?_⟩
  rcases fin8_price_lower L13_Graph rfl 0 with ⟨B, hBm, hnd⟩
  exact ⟨0, B, hBm, hnd⟩

/-- **Exact Rooted Price of Obstruction Graph `L11_Graph` at root `0` (`π(L11_Graph, 0) = 8`).** -/
theorem L11_Graph_root0_price : HasExactRootedPrice L11_Graph 0 1 8 := by
  refine ⟨fun B hBm => Classical.byContradiction (fun hns => ?_), fun _ => fin8_price_lower L11_Graph rfl 0⟩
  rw [mass_fin8 L11_Graph rfl] at hBm
  have hb0 := root_zero_of_not_del L11_Graph B 0 hns
  have s1 := star_bound L11_Graph B 0 1 hns (by decide) [6] (by decide) (by decide) (by decide)
  have s2 := star_bound L11_Graph B 0 2 hns (by decide) [3, 5, 7] (by decide) (by decide) (by decide)
  simp only [total_cons, total_nil] at s1 s2
  by_cases h4_8 : 8 ≤ B 4
  · have f46 := star_bound L11_Graph (fireK B 4 6 4) 0 1
      (not_del_fireK L11_Graph (by decide) B 0 hns 4 h4_8) (by decide) [6] (by decide) (by decide) (by decide)
    simp [fireK, total_cons, total_nil] at f46; omega
  · by_cases h4_6 : 6 ≤ B 4
    · have f46 := star_bound L11_Graph (fireK B 4 6 3) 0 1
        (not_del_fireK L11_Graph (by decide) B 0 hns 3 h4_6) (by decide) [6] (by decide) (by decide) (by decide)
      have f43 := star_bound L11_Graph (fireK B 4 3 3) 0 2
        (not_del_fireK L11_Graph (by decide) B 0 hns 3 h4_6) (by decide) [3] (by decide) (by decide) (by decide)
      have f45 := star_bound L11_Graph (fireK B 4 5 3) 0 2
        (not_del_fireK L11_Graph (by decide) B 0 hns 3 h4_6) (by decide) [5] (by decide) (by decide) (by decide)
      have f47 := star_bound L11_Graph (fireK B 4 7 3) 0 2
        (not_del_fireK L11_Graph (by decide) B 0 hns 3 h4_6) (by decide) [7] (by decide) (by decide) (by decide)
      simp [fireK, total_cons, total_nil] at f46 f43 f45 f47; omega
    · by_cases h4_4 : 4 ≤ B 4
      · have f46 := star_bound L11_Graph (fireK B 4 6 2) 0 1
          (not_del_fireK L11_Graph (by decide) B 0 hns 2 h4_4) (by decide) [6] (by decide) (by decide) (by decide)
        have f43 := star_bound L11_Graph (fireK B 4 3 2) 0 2
          (not_del_fireK L11_Graph (by decide) B 0 hns 2 h4_4) (by decide) [3] (by decide) (by decide) (by decide)
        have f45 := star_bound L11_Graph (fireK B 4 5 2) 0 2
          (not_del_fireK L11_Graph (by decide) B 0 hns 2 h4_4) (by decide) [5] (by decide) (by decide) (by decide)
        have f47 := star_bound L11_Graph (fireK B 4 7 2) 0 2
          (not_del_fireK L11_Graph (by decide) B 0 hns 2 h4_4) (by decide) [7] (by decide) (by decide) (by decide)
        have f35 := star_bound L11_Graph (fireK (fireK B 4 3 1) 4 5 1) 0 2
          (not_del_fireK L11_Graph (by decide) _ 0 (not_del_fireK L11_Graph (by decide) B 0 hns 1 (by omega)) 1 (by simp [fireK]; omega))
          (by decide) [3, 5] (by decide) (by decide) (by decide)
        have f37 := star_bound L11_Graph (fireK (fireK B 4 3 1) 4 7 1) 0 2
          (not_del_fireK L11_Graph (by decide) _ 0 (not_del_fireK L11_Graph (by decide) B 0 hns 1 (by omega)) 1 (by simp [fireK]; omega))
          (by decide) [3, 7] (by decide) (by decide) (by decide)
        have f57 := star_bound L11_Graph (fireK (fireK B 4 5 1) 4 7 1) 0 2
          (not_del_fireK L11_Graph (by decide) _ 0 (not_del_fireK L11_Graph (by decide) B 0 hns 1 (by omega)) 1 (by simp [fireK]; omega))
          (by decide) [5, 7] (by decide) (by decide) (by decide)
        simp [fireK, total_cons, total_nil] at f46 f43 f45 f47 f35 f37 f57; omega
      · by_cases h4_2 : 2 ≤ B 4
        · have f46 := star_bound L11_Graph (fireK B 4 6 1) 0 1
            (not_del_fireK L11_Graph (by decide) B 0 hns 1 h4_2) (by decide) [6] (by decide) (by decide) (by decide)
          have f43 := star_bound L11_Graph (fireK B 4 3 1) 0 2
            (not_del_fireK L11_Graph (by decide) B 0 hns 1 h4_2) (by decide) [3, 5, 7] (by decide) (by decide) (by decide)
          have f45 := star_bound L11_Graph (fireK B 4 5 1) 0 2
            (not_del_fireK L11_Graph (by decide) B 0 hns 1 h4_2) (by decide) [3, 5, 7] (by decide) (by decide) (by decide)
          have f47 := star_bound L11_Graph (fireK B 4 7 1) 0 2
            (not_del_fireK L11_Graph (by decide) B 0 hns 1 h4_2) (by decide) [3, 5, 7] (by decide) (by decide) (by decide)
          simp [fireK, total_cons, total_nil] at f46 f43 f45 f47
          -- Forces `B 1 = 0, B 2 = 0, B 6 = 2, B 4 = 3, B 3 = B 5 = B 7 = 1` → `6 → 4` (`4:4`), then `4 → 3, 4 → 5`!
          have h6ge2 : 2 ≤ B 6 := by omega
          have n1 := not_del_fireK L11_Graph (by decide : L11_Graph.adj 6 4) B 0 hns 1 h6ge2
          have n2 := not_del_fireK L11_Graph (by decide : L11_Graph.adj 4 3) _ 0 n1 1 (by simp [fireK]; omega)
          have n3 := not_del_fireK L11_Graph (by decide : L11_Graph.adj 4 5) _ 0 n2 1 (by simp [fireK]; omega)
          have h := star_bound L11_Graph _ 0 2 n3 (by decide) [3, 5] (by decide) (by decide) (by decide)
          simp [fireK, total_cons, total_nil] at h; omega
        · -- `B 4 ≤ 1`!
          by_cases h2 : B 2 = 1
          · have h6ge2 : 2 ≤ B 6 := by omega
            have f67 := star_bound L11_Graph (fireK B 6 7 1) 0 2
              (not_del_fireK L11_Graph (by decide) B 0 hns 1 h6ge2) (by decide) [7] (by decide) (by decide) (by decide)
            simp [fireK, total_cons, total_nil] at f67; omega
          · by_cases h7 : 2 ≤ B 7
            · have f76 := star_bound L11_Graph (fireK B 7 6 1) 0 1
                (not_del_fireK L11_Graph (by decide) B 0 hns 1 h7) (by decide) [6] (by decide) (by decide) (by decide)
              simp [fireK, total_cons, total_nil] at f76
              have h6ge2 : 2 ≤ B 6 := by omega
              have f67 := star_bound L11_Graph (fireK B 6 7 1) 0 2
                (not_del_fireK L11_Graph (by decide) B 0 hns 1 h6ge2) (by decide) [7] (by decide) (by decide) (by decide)
              simp [fireK, total_cons, total_nil] at f67; omega
            · by_cases h6 : 2 ≤ B 6
              · by_cases h7pos : B 7 = 1
                · have f67 := star_bound L11_Graph (fireK B 6 7 1) 0 2
                    (not_del_fireK L11_Graph (by decide) B 0 hns 1 h6) (by decide) [3, 5, 7] (by decide) (by decide) (by decide)
                  simp [fireK, total_cons, total_nil] at f67; omega
                · -- `B 7 = 0, B 6 ≥ 2`: either `B 3 ≥ 2, B 5 = 1, B 4 = 1` or `B 5 ≥ 2, B 3 = 1, B 4 = 1`!
                  by_cases h3 : 2 ≤ B 3
                  · have n1 := not_del_fireK L11_Graph (by decide : L11_Graph.adj 6 4) B 0 hns 1 h6
                    have n2 := not_del_fireK L11_Graph (by decide : L11_Graph.adj 4 5) _ 0 n1 1 (by simp [fireK]; omega)
                    have h := star_bound L11_Graph _ 0 2 n2 (by decide) [3, 5] (by decide) (by decide) (by decide)
                    simp [fireK, total_cons, total_nil] at h; omega
                  · have h5 : 2 ≤ B 5 := by omega
                    have n1 := not_del_fireK L11_Graph (by decide : L11_Graph.adj 6 4) B 0 hns 1 h6
                    have n2 := not_del_fireK L11_Graph (by decide : L11_Graph.adj 4 3) _ 0 n1 1 (by simp [fireK]; omega)
                    have h := star_bound L11_Graph _ 0 2 n2 (by decide) [3, 5] (by decide) (by decide) (by decide)
                    simp [fireK, total_cons, total_nil] at h; omega
              · -- `B 6 ≤ 1, B 7 ≤ 1, B 2 = 0, B 4 ≤ 1`: forces `B 1 = B 6 = B 4 = 1` and (`B 3 ≥ 2` or `B 5 ≥ 2`)!
                by_cases h3 : 2 ≤ B 3
                · have n1 := not_del_fireK L11_Graph (by decide : L11_Graph.adj 3 4) B 0 hns 1 h3
                  have n2 := not_del_fireK L11_Graph (by decide : L11_Graph.adj 4 6) _ 0 n1 1 (by simp [fireK]; omega)
                  have h := star_bound L11_Graph _ 0 1 n2 (by decide) [6] (by decide) (by decide) (by decide)
                  simp [fireK, total_cons, total_nil] at h; omega
                · have h5 : 2 ≤ B 5 := by omega
                  have n1 := not_del_fireK L11_Graph (by decide : L11_Graph.adj 5 4) B 0 hns 1 h5
                  have n2 := not_del_fireK L11_Graph (by decide : L11_Graph.adj 4 6) _ 0 n1 1 (by simp [fireK]; omega)
                  have h := star_bound L11_Graph _ 0 1 n2 (by decide) [6] (by decide) (by decide) (by decide)
                  simp [fireK, total_cons, total_nil] at h; omega

/-- Explicit mass-13 obstruction stock on `K_2 □ L11_Graph`: row `0` empty, row `1` carries `L13_C2`
    (`9 e_4 + e_3 + e_5 + e_6 + e_7`). -/
def X0_L11 : Board (Fin 2 × Fin 8) :=
  fun p => if p.1 = 1 then L13_C2 p.2 else 0

/-- **Transfer Obstruction (`thm_universal_transfer_false`):**
    On `K_2 □ L11_Graph` (where `L11_Graph` has `π(L11_Graph, 0) = 8`), the mass-13 configuration `X0_L11`
    delivers `0` pebbles to `(0, 0)` yet EVERY reachable configuration `E` has `mass (fibre E 0) ≤ 4 < 13 - 8 = 5`,
    refuting universal scalar transfer inequality `(2)` for arbitrary Class-0 partners! -/
theorem thm_universal_transfer_false :
    mass (Cart K2Graph L11_Graph) X0_L11 = 13 ∧
    ¬ Delivers (Cart K2Graph L11_Graph) X0_L11 (0, 0) 1 ∧
    (∀ E : Board (Fin 2 × Fin 8), Reach (Cart K2Graph L11_Graph) X0_L11 E →
      mass L11_Graph (fibre E 0) ≤ 4) ∧
    ¬ (∃ E : Board (Fin 2 × Fin 8), Reach (Cart K2Graph L11_Graph) X0_L11 E ∧
      mass (Cart K2Graph L11_Graph) X0_L11 ≤ mass L11_Graph (fibre E 0) + 8) := by
  have hm : mass (Cart K2Graph L11_Graph) X0_L11 = 13 := by
    rw [mass_cart_eq_sum_fibres]
    have hK2 : K2Graph.verts = [0, 1] := by decide
    rw [hK2, total_cons, total_cons, total_nil, Nat.add_zero]
    rw [mass_fin8 L11_Graph rfl, mass_fin8 L11_Graph rfl]
    decide
  -- Part 1: `¬ Delivers (Cart K2Graph L11_Graph) X0_L11 (0, 0) 1` via 2-to-1 projection onto `L13_Graph`!
  have hnodel : ¬ Delivers (Cart K2Graph L11_Graph) X0_L11 (0, 0) 1 := by
    rintro ⟨E, hr, hE00⟩
    let proj : Board (Fin 2 × Fin 8) → Board (Fin 8) := fun C v => 2 * C (0, v) + C (1, v)
    have hstep_proj : ∀ A C : Board (Fin 2 × Fin 8), Step (Cart K2Graph L11_Graph) A C →
        ∃ D : Board (Fin 8), Reach L11_Graph (proj A) D ∧ leBoard (proj C) D := by
      intro A C hs
      rcases hs with ⟨p, q, hpq, hp2, hp_eq, hq_eq, hoth⟩
      rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
      rcases hpq with ⟨hrow, hadj⟩ | ⟨hcol, hK2⟩
      · dsimp only at hrow hadj; subst hrow
        have hne : p2 ≠ q2 := fun h => L11_Graph.irrefl q2 (h ▸ hadj)
        have hp1_c : p1 = 0 ∨ p1 = 1 := match p1 with | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl
        rcases hp1_c with rfl | rfl
        · -- Step inside row `0`: `proj` takes 2 steps `p2 → q2`!
          refine ⟨fireK (proj A) p2 q2 2, reach_fireK L11_Graph hadj (proj A) 2 (by dsimp only [proj]; omega), fun v => ?_⟩
          dsimp only [proj, fireK]
          by_cases hv1 : v = p2
          · subst hv1; simp only [↓reduceIte]
            have h1 := hoth (1, v) (fun h => by cases h) (fun h => by cases h); omega
          · by_cases hv2 : v = q2
            · subst hv2; simp only [hv1, ↓reduceIte]
              have h1 := hoth (1, v) (fun h => by cases h) (fun h => by cases h); omega
            · simp only [hv1, hv2, ↓reduceIte]
              have h0 := hoth (0, v) (fun h => hv1 (congrArg Prod.snd h)) (fun h => hv2 (congrArg Prod.snd h))
              have h1 := hoth (1, v) (fun h => by cases h) (fun h => by cases h); omega
        · -- Step inside row `1`: `proj` takes 1 step `p2 → q2`!
          refine ⟨fireK (proj A) p2 q2 1, reach_fireK L11_Graph hadj (proj A) 1 (by dsimp only [proj]; omega), fun v => ?_⟩
          dsimp only [proj, fireK]
          by_cases hv1 : v = p2
          · subst hv1; simp only [↓reduceIte]
            have h0 := hoth (0, v) (fun h => by cases h) (fun h => by cases h); omega
          · by_cases hv2 : v = q2
            · subst hv2; simp only [hv1, ↓reduceIte]
              have h0 := hoth (0, v) (fun h => by cases h) (fun h => by cases h); omega
            · simp only [hv1, hv2, ↓reduceIte]
              have h0 := hoth (0, v) (fun h => by cases h) (fun h => by cases h)
              have h1 := hoth (1, v) (fun h => hv1 (congrArg Prod.snd h)) (fun h => hv2 (congrArg Prod.snd h)); omega
      · dsimp only at hcol hK2; subst hcol
        -- Cross-row step `(p1, p2) → (q1, p2)`: `leBoard (proj C) (proj A)`!
        refine ⟨proj A, .refl _, fun v => ?_⟩
        dsimp only [proj]
        by_cases hv : v = p2
        · subst hv
          have hp1_c : p1 = 0 ∨ p1 = 1 := match p1 with | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl
          have hq1_c : q1 = 0 ∨ q1 = 1 := match q1 with | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl
          rcases hp1_c with rfl | rfl <;> rcases hq1_c with rfl | rfl
          · exact absurd hK2 (K2Graph.irrefl 0)
          · omega
          · omega
          · exact absurd hK2 (K2Graph.irrefl 1)
        · have h0 := hoth (0, v) (fun h => hv (congrArg Prod.snd h)) (fun h => hv (congrArg Prod.snd h))
          have h1 := hoth (1, v) (fun h => hv (congrArg Prod.snd h)) (fun h => hv (congrArg Prod.snd h)); omega
    have hreach_proj : ∀ A E : Board (Fin 2 × Fin 8), Reach (Cart K2Graph L11_Graph) A E →
        ∃ D : Board (Fin 8), Reach L11_Graph (proj A) D ∧ leBoard (proj E) D := by
      intro A E hr'
      induction hr' with
      | refl => exact ⟨proj A, .refl _, fun _ => Nat.le_refl _⟩
      | tail _ hs ih =>
        rcases ih with ⟨D1, hr1, hle1⟩
        rcases hstep_proj _ _ hs with ⟨D2, hr2, hle2⟩
        rcases reach_mono L11_Graph hle1 hr2 with ⟨D3, hr3, hle3⟩
        exact ⟨D3, reach_trans hr1 hr3, fun v => Nat.le_trans (hle2 v) (hle3 v)⟩
    rcases hreach_proj X0_L11 E hr with ⟨D, hrD, hleD⟩
    have hproj0 : proj X0_L11 = L13_C2 := funext (fun v => by dsimp only [proj, X0_L11]; simp)
    rw [hproj0] at hrD
    have hr13W : Reach L13_Alt L13_C2 D := by
      clear hleD
      induction hrD with
      | refl => exact .refl _
      | tail _ hs ih =>
        rcases hs with ⟨u, v, huv, h2, hu, hv, ho⟩
        exact .tail ih ⟨u, v, L11_Graph_sub_L13_Alt huv, h2, hu, hv, ho⟩
    have hdel13W : Delivers L13_Alt L13_C2 0 2 := ⟨D, hr13W, by have := hleD 0; dsimp only [proj] at this; omega⟩
    have hdel13C := L13_iso_Alt.symm.map_delivers hdel13W
    have hC2_inv : L13_iso_Alt.symm.mapBoard L13_C2 = L13_C2 := by
      funext v; unfold GraphIso.mapBoard GraphIso.symm L13_iso_Alt swap01 L13_C2; revert v; decide
    have h0_to_1 : L13_iso_Alt.symm.toFun 0 = 1 := rfl
    rw [hC2_inv, h0_to_1] at hdel13C
    exact thm_L13_five_nonneighbor_failure.2.2.2.1 hdel13C
  -- Part 2: Invariant `Ψ(C) = mass (fibre C 0) + pairSum (fibre C 1)` never increases!
  have hrow0_le : ∀ E : Board (Fin 2 × Fin 8), Reach (Cart K2Graph L11_Graph) X0_L11 E →
      mass L11_Graph (fibre E 0) ≤ 4 := by
    let Ψ : Board (Fin 2 × Fin 8) → Nat := fun C => mass L11_Graph (fibre C 0) + pairSum L11_Graph (fibre C 1)
    have hstep_Ψ : ∀ A C : Board (Fin 2 × Fin 8), Step (Cart K2Graph L11_Graph) A C → Ψ C ≤ Ψ A := by
      intro A C hs
      rcases hs with ⟨p, q, hpq, hp2, hp_eq, hq_eq, hoth⟩
      rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
      rcases hpq with ⟨hrow, hadj⟩ | ⟨hcol, hK2⟩
      · dsimp only at hrow hadj; subst hrow
        have hne : p2 ≠ q2 := fun h => L11_Graph.irrefl q2 (h ▸ hadj)
        match p1 with
        | ⟨0, _⟩ =>
          have h1eq : fibre C 1 = fibre A 1 := funext (fun v => hoth (1, v) (fun h => by cases h) (fun h => by cases h))
          have hm0 : mass L11_Graph (fibre C 0) + 1 = mass L11_Graph (fibre A 0) := by
            have hst : Step L11_Graph (fibre A 0) (fibre C 0) :=
              ⟨p2, q2, hadj, hp2, hp_eq, hq_eq, fun w h1 h2 =>
                hoth (0, w) (fun h => h1 (congrArg Prod.snd h)) (fun h => h2 (congrArg Prod.snd h))⟩
            exact step_mass L11_Graph hst
          dsimp only [Ψ]; rw [h1eq]; omega
        | ⟨1, _⟩ =>
          have h0eq : fibre C 0 = fibre A 0 := funext (fun v => hoth (0, v) (fun h => by cases h) (fun h => by cases h))
          have hp1 : pairSum L11_Graph (fibre C 1) ≤ pairSum L11_Graph (fibre A 1) := by
            have hst : Step L11_Graph (fibre A 1) (fibre C 1) :=
              ⟨p2, q2, hadj, hp2, hp_eq, hq_eq, fun w h1 h2 =>
                hoth (1, w) (fun h => h1 (congrArg Prod.snd h)) (fun h => h2 (congrArg Prod.snd h))⟩
            exact step_pairSum_le L11_Graph hst
          dsimp only [Ψ]; rw [h0eq]; omega
      · dsimp only at hcol hK2; subst hcol
        have hp1_c : p1 = 0 ∨ p1 = 1 := match p1 with | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl
        have hq1_c : q1 = 0 ∨ q1 = 1 := match q1 with | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl
        rcases hp1_c with rfl | rfl <;> rcases hq1_c with rfl | rfl
        · exact absurd hK2 (K2Graph.irrefl 0)
        · -- `0 → 1` at column `p2`: `mass 0` drops by 2, `pairSum 1` rises by ≤ 1!
          have hm0 : mass L11_Graph (fibre C 0) + 2 = mass L11_Graph (fibre A 0) := by
            unfold mass
            have h1 : total L11_Graph.verts (fun v => fibre C 0 v + if v = p2 then 2 else 0) =
                total L11_Graph.verts (fibre A 0) :=
              total_congr (fun v _ => by
                unfold fibre; by_cases hv : v = p2
                · subst hv; simp only [↓reduceIte]; exact hp_eq
                · simp only [hv, ↓reduceIte, Nat.add_zero]
                  exact hoth (0, v) (fun h => hv (congrArg Prod.snd h)) (fun h => by cases h))
            rw [total_add, total_ite_eq L11_Graph.nodup (L11_Graph.complete p2)] at h1; exact h1
          have hp1 : pairSum L11_Graph (fibre C 1) ≤ pairSum L11_Graph (fibre A 1) + 1 := by
            unfold pairSum
            have h1 : total L11_Graph.verts (fun v => fibre C 1 v / 2) ≤
                total L11_Graph.verts (fun v => fibre A 1 v / 2 + if v = p2 then 1 else 0) :=
              total_le_total (fun v _ => by
                unfold fibre; by_cases hv : v = p2
                · subst hv; simp only [↓reduceIte]; omega
                · simp only [hv, ↓reduceIte, Nat.add_zero]
                  rw [hoth (1, v) (fun h => by cases h) (fun h => hv (congrArg Prod.snd h))]; exact Nat.le_refl _)
            rw [total_add, total_ite_eq L11_Graph.nodup (L11_Graph.complete p2)] at h1; exact h1
          dsimp only [Ψ]; omega
        · -- `1 → 0` at column `p2`: `mass 0` rises by 1, `pairSum 1` drops by 1!
          have hm0 : mass L11_Graph (fibre C 0) = mass L11_Graph (fibre A 0) + 1 := by
            unfold mass
            have h1 : total L11_Graph.verts (fibre C 0) =
                total L11_Graph.verts (fun v => fibre A 0 v + if v = p2 then 1 else 0) :=
              total_congr (fun v _ => by
                unfold fibre; by_cases hv : v = p2
                · subst hv; simp only [↓reduceIte]; exact hq_eq
                · simp only [hv, ↓reduceIte, Nat.add_zero]
                  exact hoth (0, v) (fun h => by cases h) (fun h => hv (congrArg Prod.snd h)))
            rw [h1, total_add, total_ite_eq L11_Graph.nodup (L11_Graph.complete p2)]
          have hp1 : pairSum L11_Graph (fibre C 1) + 1 = pairSum L11_Graph (fibre A 1) := by
            unfold pairSum
            have h1 : total L11_Graph.verts (fun v => fibre C 1 v / 2 + if v = p2 then 1 else 0) =
                total L11_Graph.verts (fun v => fibre A 1 v / 2) :=
              total_congr (fun v _ => by
                unfold fibre; by_cases hv : v = p2
                · subst hv; simp only [↓reduceIte]; omega
                · simp only [hv, ↓reduceIte, Nat.add_zero]
                  rw [hoth (1, v) (fun h => hv (congrArg Prod.snd h)) (fun h => by cases h)])
            rw [total_add, total_ite_eq L11_Graph.nodup (L11_Graph.complete p2)] at h1; exact h1
          dsimp only [Ψ]; omega
        · exact absurd hK2 (K2Graph.irrefl 1)
    have hreach_Ψ : ∀ E, Reach (Cart K2Graph L11_Graph) X0_L11 E → Ψ E ≤ Ψ X0_L11 := by
      intro E hr'; induction hr' with
      | refl => exact Nat.le_refl _
      | tail _ hs ih => exact Nat.le_trans (hstep_Ψ _ _ hs) ih
    have hΨ0 : Ψ X0_L11 = 4 := by
      dsimp only [Ψ]; rw [mass_fin8 L11_Graph rfl]
      unfold pairSum; have hfr : L11_Graph.verts = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
      rw [hfr]; decide
    intro E hrE; have := hreach_Ψ E hrE; dsimp only [Ψ] at this hΨ0; omega
  exact ⟨hm, hnodel, hrow0_le, fun ⟨E, hrE, hge⟩ => by have := hrow0_le E hrE; omega⟩

end GraphPebbling.PaperE
