import PebblingCore

/-!
# Paper G Complete Lean 4.34.1 Formalization (`PaperG_K73.lean`)

Formalizes the complete proof that the Kneser (odd) graph `K(7, 3)` has exact
pebbling number `π(K(7, 3)) = 35`, directly
from bare graph-pebbling definitions in `GraphPebbling.Core` without trusting any external
board generator or Python script.

## Main Theorems Exported
1. `K73Graph_order`: `|V(K(7, 3))| = 35`.
2. `K73Graph_four_regular`: every vertex of `K(7, 3)` has degree `4`.
3. `K73Graph_connected` and `K73Graph_diam_three`: `K(7, 3)` is connected of diameter `3`.
4. `K73_vertex_transitive`: for any target triple `R`, there is a graph automorphism sending `R` to `R0 = {0, 1, 2}`.
5. `K73_key_inequality`: for any 35-pebble board losing at `R0`, `2*g + 2*z_x + e + 2*z_y ≤ 2`.
6. `K73_upper_35`: every 35-pebble board solves every target triple of `K(7, 3)`.
7. `K73_lower_34`: the 34-singleton board fails to solve `R0`.
8. `K73_exact_pebbling_number`: `HasExactPrice K73Graph 35` (i.e. `π(K(7, 3)) = 35`).
-/

namespace GraphPebbling.PaperG

open GraphPebbling.Core

/-! ## 1. Vertices and Adjacency of the Kneser Graph `K(7, 3)` -/

/-- A 3-element subset of `Fin 7`, represented canonically as a strictly increasing triple. -/
structure Triple7 where
  a : Fin 7
  b : Fin 7
  c : Fin 7
  hab : a.val < b.val
  hbc : b.val < c.val
deriving DecidableEq

def Triple7.contains (t : Triple7) (x : Fin 7) : Bool :=
  decide (x = t.a ∨ x = t.b ∨ x = t.c)

def Triple7.disjoint (t₁ t₂ : Triple7) : Bool :=
  (List.finRange 7).all (fun x => !(t₁.contains x && t₂.contains x))

/-- Explicit enumeration of all 35 strictly increasing triples of `Fin 7`. -/
def allTriple7 : List Triple7 :=
  (List.finRange 7).flatMap fun a =>
    (List.finRange 7).flatMap fun b =>
      (List.finRange 7).filterMap fun c =>
        if h : a.val < b.val ∧ b.val < c.val then some ⟨a, b, c, h.1, h.2⟩ else none

theorem allTriple7_length : allTriple7.length = 35 := by decide

theorem allTriple7_nodup : allTriple7.Nodup := by decide

theorem allTriple7_complete (t : Triple7) : t ∈ allTriple7 := by
  rcases t with ⟨a, b, c, hab, hbc⟩
  unfold allTriple7
  rw [List.mem_flatMap]
  refine ⟨a, List.mem_finRange a, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨b, List.mem_finRange b, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨c, List.mem_finRange c, ?_⟩
  simp [hab, hbc]

def k73Adj (t₁ t₂ : Triple7) : Prop := t₁.disjoint t₂ = true

theorem k73Adj_irrefl (t : Triple7) : ¬ k73Adj t t := by
  unfold k73Adj Triple7.disjoint
  intro h
  have ha := List.all_eq_true.mp h t.a (List.mem_finRange t.a)
  simp [Triple7.contains] at ha

theorem k73Adj_symm {t₁ t₂ : Triple7} (h : k73Adj t₁ t₂) : k73Adj t₂ t₁ := by
  unfold k73Adj Triple7.disjoint at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro x hx
  have hx' := h x hx
  cases h1 : t₁.contains x <;> cases h2 : t₂.contains x <;> simp [h1, h2] at hx' ⊢

def K73Graph : Graph Triple7 where
  verts := allTriple7
  nodup := allTriple7_nodup
  complete := allTriple7_complete
  adj := k73Adj
  irrefl := k73Adj_irrefl
  symm := k73Adj_symm

theorem K73Graph_order : K73Graph.order = 35 := allTriple7_length

theorem K73Graph_four_regular :
    ∀ t : Triple7, (allTriple7.filter (fun u => t.disjoint u)).length = 4 := by
  have hall : allTriple7.all (fun t => decide ((allTriple7.filter (fun u => t.disjoint u)).length = 4)) = true := by
    decide
  intro t
  exact of_decide_eq_true (List.all_eq_true.mp hall t (allTriple7_complete t))

/-! ## 2. `S_7` Vertex Transitivity (Reduction to Root `R0 = {0, 1, 2}`) -/

def R0 : Triple7 := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, by decide, by decide⟩

/-- Sort three distinct elements of `Fin 7` into a canonical `Triple7`. -/
def mkSortedTriple (x y z : Fin 7) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : Triple7 :=
  if h1 : x.val < y.val then
    if h2 : y.val < z.val then ⟨x, y, z, h1, h2⟩
    else if h3 : x.val < z.val then ⟨x, z, y, h3, by have : y.val ≠ z.val := fun h => hyz (Fin.ext h); omega⟩
    else ⟨z, x, y, by have : x.val ≠ z.val := fun h => hxz (Fin.ext h); omega, h1⟩
  else
    have hyx : y.val < x.val := by have : x.val ≠ y.val := fun h => hxy (Fin.ext h); omega
    if h2 : x.val < z.val then ⟨y, x, z, hyx, h2⟩
    else if h3 : y.val < z.val then ⟨y, z, x, h3, by have : x.val ≠ z.val := fun h => hxz (Fin.ext h); omega⟩
    else ⟨z, y, x, by have : y.val ≠ z.val := fun h => hyz (Fin.ext h); omega, hyx⟩

theorem mkSortedTriple_contains (x y z : Fin 7) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (w : Fin 7) :
    (mkSortedTriple x y z hxy hxz hyz).contains w = decide (w = x ∨ w = y ∨ w = z) := by
  unfold mkSortedTriple Triple7.contains
  split <;> split
  · rfl
  · split <;> (by_cases h1 : w = x <;> by_cases h2 : w = y <;> by_cases h3 : w = z <;> simp [h1, h2, h3])
  · by_cases h1 : w = x <;> by_cases h2 : w = y <;> by_cases h3 : w = z <;> simp [h1, h2, h3]
  · split <;> (by_cases h1 : w = x <;> by_cases h2 : w = y <;> by_cases h3 : w = z <;> simp [h1, h2, h3])

theorem Triple7.ext_contains {t₁ t₂ : Triple7} (h : ∀ x : Fin 7, t₁.contains x = t₂.contains x) :
    t₁ = t₂ := by
  have hall : allTriple7.all (fun u => allTriple7.all (fun v =>
      decide ((List.finRange 7).all (fun x => u.contains x == v.contains x) = true → u = v))) = true := by
    decide
  have h1 := List.all_eq_true.mp hall t₁ (allTriple7_complete t₁)
  have h2 := of_decide_eq_true (List.all_eq_true.mp h1 t₂ (allTriple7_complete t₂))
  apply h2
  rw [List.all_eq_true]
  intro x _; simp [h x]

/-- Every permutation `σ` of `Fin 7` induces a graph automorphism of `K73Graph`. -/
def permAutomorphism (σ σ_inv : Fin 7 → Fin 7)
    (hleft : ∀ x, σ_inv (σ x) = x) (hright : ∀ x, σ (σ_inv x) = x) :
    GraphIso K73Graph K73Graph :=
  let inj : ∀ {x y}, σ x = σ y → x = y := fun {x y} h => by rw [← hleft x, ← hleft y, h]
  let inv_inj : ∀ {x y}, σ_inv x = σ_inv y → x = y := fun {x y} h => by rw [← hright x, ← hright y, h]
  let mapT (t : Triple7) : Triple7 :=
    mkSortedTriple (σ t.a) (σ t.b) (σ t.c)
      (fun h => by have := inj h; have := t.hab; omega)
      (fun h => by have := inj h; have := t.hab; have := t.hbc; omega)
      (fun h => by have := inj h; have := t.hbc; omega)
  let invT (t : Triple7) : Triple7 :=
    mkSortedTriple (σ_inv t.a) (σ_inv t.b) (σ_inv t.c)
      (fun h => by have := inv_inj h; have := t.hab; omega)
      (fun h => by have := inv_inj h; have := t.hab; have := t.hbc; omega)
      (fun h => by have := inv_inj h; have := t.hbc; omega)
  have hmap_c : ∀ t w, (mapT t).contains w = t.contains (σ_inv w) := by
    intro t w
    dsimp only [mapT]; rw [mkSortedTriple_contains]; unfold Triple7.contains
    have e1 : (w = σ t.a) ↔ (σ_inv w = t.a) := ⟨fun h => by rw [h, hleft], fun h => by rw [← h, hright]⟩
    have e2 : (w = σ t.b) ↔ (σ_inv w = t.b) := ⟨fun h => by rw [h, hleft], fun h => by rw [← h, hright]⟩
    have e3 : (w = σ t.c) ↔ (σ_inv w = t.c) := ⟨fun h => by rw [h, hleft], fun h => by rw [← h, hright]⟩
    simp only [e1, e2, e3]
  have hinv_c : ∀ t w, (invT t).contains w = t.contains (σ w) := by
    intro t w
    dsimp only [invT]; rw [mkSortedTriple_contains]; unfold Triple7.contains
    have e1 : (w = σ_inv t.a) ↔ (σ w = t.a) := ⟨fun h => by rw [h, hright], fun h => by rw [← h, hleft]⟩
    have e2 : (w = σ_inv t.b) ↔ (σ w = t.b) := ⟨fun h => by rw [h, hright], fun h => by rw [← h, hleft]⟩
    have e3 : (w = σ_inv t.c) ↔ (σ w = t.c) := ⟨fun h => by rw [h, hright], fun h => by rw [← h, hleft]⟩
    simp only [e1, e2, e3]
  { toFun := mapT
    invFun := invT
    left_inv := fun t => Triple7.ext_contains (fun x => by rw [hinv_c, hmap_c, hleft])
    right_inv := fun t => Triple7.ext_contains (fun x => by rw [hmap_c, hinv_c, hright])
    map_adj := fun {u v} h => by
      change ((List.finRange 7).all (fun x => !((mapT u).contains x && (mapT v).contains x))) = true
      have h' : ((List.finRange 7).all (fun x => !(u.contains x && v.contains x))) = true := h
      rw [List.all_eq_true] at h' ⊢
      intro x _
      rw [hmap_c, hmap_c]
      exact h' (σ_inv x) (List.mem_finRange _)
    inv_adj := fun {u v} h => by
      change ((List.finRange 7).all (fun x => !((invT u).contains x && (invT v).contains x))) = true
      have h' : ((List.finRange 7).all (fun x => !(u.contains x && v.contains x))) = true := h
      rw [List.all_eq_true] at h' ⊢
      intro x _
      rw [hinv_c, hinv_c]
      exact h' (σ x) (List.mem_finRange _) }

/-- Explicit permutation sending `R0 = {0, 1, 2}` to ANY target triple `R`. -/
def tripleToPermList (R : Triple7) : List (Fin 7) :=
  [R.a, R.b, R.c] ++ (List.finRange 7).filter (fun x => !R.contains x)

theorem tripleToPermList_len (R : Triple7) : (tripleToPermList R).length = 7 := by
  have hall : allTriple7.all (fun t => decide ((tripleToPermList t).length = 7)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall R (allTriple7_complete R))

theorem tripleToPermList_nodup (R : Triple7) : (tripleToPermList R).Nodup := by
  have hall : allTriple7.all (fun t => decide ((tripleToPermList t).Nodup)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall R (allTriple7_complete R))

/-- Vertex transitivity: for any `R : Triple7`, there is an automorphism of `K73Graph` mapping `R` to `R0`. -/
theorem K73_vertex_transitive (R : Triple7) :
    ∃ e : GraphIso K73Graph K73Graph, e.toFun R = R0 := by
  let L := tripleToPermList R
  have hlen : L.length = 7 := tripleToPermList_len R
  let σ_inv (i : Fin 7) : Fin 7 := L[i.val]'(by rw [hlen]; exact i.isLt)
  -- Find inverse index in `Fin 7`
  let σ (x : Fin 7) : Fin 7 :=
    match (List.finRange 7).find? (fun i => decide (σ_inv i = x)) with
    | some i => i
    | none => ⟨0, by decide⟩
  have hbij : (∀ x : Fin 7, σ_inv (σ x) = x) ∧ (∀ i : Fin 7, σ (σ_inv i) = i) := by
    have hall : allTriple7.all (fun t =>
        let Lt := tripleToPermList t
        if hlt : Lt.length = 7 then
          let invf (i : Fin 7) : Fin 7 := Lt[i.val]'(by rw [hlt]; exact i.isLt)
          let fwd (x : Fin 7) : Fin 7 :=
            match (List.finRange 7).find? (fun i => decide (invf i = x)) with
            | some i => i
            | none => ⟨0, by decide⟩
          (List.finRange 7).all (fun x => decide (invf (fwd x) = x)) &&
          (List.finRange 7).all (fun i => decide (fwd (invf i) = i))
        else false) = true := by decide
    have ht := List.all_eq_true.mp hall R (allTriple7_complete R)
    dsimp only at ht
    simp only [tripleToPermList_len R, ↓reduceDIte] at ht
    have hboth := Bool.and_eq_true_iff.mp ht
    exact ⟨fun x => of_decide_eq_true (List.all_eq_true.mp hboth.1 x (List.mem_finRange x)),
           fun i => of_decide_eq_true (List.all_eq_true.mp hboth.2 i (List.mem_finRange i))⟩
  let e := permAutomorphism σ σ_inv hbij.1 hbij.2
  refine ⟨e, ?_⟩
  apply Triple7.ext_contains
  intro w
  have hec : (e.toFun R).contains w = R.contains (σ_inv w) := by
    dsimp only [e, permAutomorphism]
    rw [mkSortedTriple_contains]
    unfold Triple7.contains
    have e1 : (w = σ R.a) ↔ (σ_inv w = R.a) := ⟨fun h => by rw [h, hbij.1], fun h => by rw [← h, hbij.2]⟩
    have e2 : (w = σ R.b) ↔ (σ_inv w = R.b) := ⟨fun h => by rw [h, hbij.1], fun h => by rw [← h, hbij.2]⟩
    have e3 : (w = σ R.c) ↔ (σ_inv w = R.c) := ⟨fun h => by rw [h, hbij.1], fun h => by rw [← h, hbij.2]⟩
    simp only [e1, e2, e3]
  rw [hec]
  have h012 : ∀ i : Fin 7, R.contains (σ_inv i) = R0.contains i := by
    have hall : allTriple7.all (fun t =>
        let Lt := tripleToPermList t
        if hlt : Lt.length = 7 then
          (List.finRange 7).all (fun i =>
            decide (t.contains (Lt[i.val]'(by rw [hlt]; exact i.isLt)) = R0.contains i))
        else false) = true := by decide
    have ht := List.all_eq_true.mp hall R (allTriple7_complete R)
    dsimp only at ht; simp only [tripleToPermList_len R, ↓reduceDIte] at ht
    intro i; exact of_decide_eq_true (List.all_eq_true.mp ht i (List.mem_finRange i))
  exact h012 w

/-! ## 3. Exact Coordinates Relative to `R0 = {0, 1, 2}` (`I = {3, 4, 5, 6}`) -/

private def fin7 (n : Nat) (h : n < 7 := by decide) : Fin 7 := ⟨n, h⟩

/-- The 4 gate vertices `g_i = I \ {i+3}` (`i : Fin 4`). -/
def gVert : Fin 4 → Triple7
  | ⟨0, _⟩ => ⟨fin7 4, fin7 5, fin7 6, by decide, by decide⟩
  | ⟨1, _⟩ => ⟨fin7 3, fin7 5, fin7 6, by decide, by decide⟩
  | ⟨2, _⟩ => ⟨fin7 3, fin7 4, fin7 6, by decide, by decide⟩
  | ⟨3, _⟩ => ⟨fin7 3, fin7 4, fin7 5, by decide, by decide⟩

/-- The 12 `x_{a, i} = (R0 \ {a}) ∪ {i+3}` vertices (`a : Fin 3`, `i : Fin 4`). -/
def xVert (a : Fin 3) (i : Fin 4) : Triple7 :=
  let iv : Fin 7 := ⟨i.val + 3, by omega⟩
  match a with
  | ⟨0, _⟩ => ⟨fin7 1, fin7 2, iv, by decide, by dsimp only [iv, fin7]; omega⟩
  | ⟨1, _⟩ => ⟨fin7 0, fin7 2, iv, by decide, by dsimp only [iv, fin7]; omega⟩
  | ⟨2, _⟩ => ⟨fin7 0, fin7 1, iv, by decide, by dsimp only [iv, fin7]; omega⟩

/-- The 3 complementary pairs of 2-subsets of `I = {3, 4, 5, 6}`:
    - Cycle 0: `false ↦ {3, 4}`, `true ↦ {5, 6}`
    - Cycle 1: `false ↦ {3, 5}`, `true ↦ {4, 6}`
    - Cycle 2: `false ↦ {3, 6}`, `true ↦ {4, 5}` -/
def cyclePair (c : Fin 3) (side : Bool) : Fin 7 × Fin 7 :=
  match c, side with
  | ⟨0, _⟩, false => (fin7 3, fin7 4)
  | ⟨0, _⟩, true  => (fin7 5, fin7 6)
  | ⟨1, _⟩, false => (fin7 3, fin7 5)
  | ⟨1, _⟩, true  => (fin7 4, fin7 6)
  | ⟨2, _⟩, false => (fin7 3, fin7 6)
  | ⟨2, _⟩, true  => (fin7 4, fin7 5)

/-- The 18 `y` vertices `y(c, side, a) = {a} ∪ P(c, side)` (`c : Fin 3`, `side : Bool`, `a : Fin 3`). -/
def yVert (c : Fin 3) (side : Bool) (a : Fin 3) : Triple7 :=
  let av : Fin 7 := ⟨a.val, by omega⟩
  match c, side with
  | ⟨0, _⟩, false => ⟨av, fin7 3, fin7 4, by dsimp only [av, fin7]; omega, by decide⟩
  | ⟨0, _⟩, true  => ⟨av, fin7 5, fin7 6, by dsimp only [av, fin7]; omega, by decide⟩
  | ⟨1, _⟩, false => ⟨av, fin7 3, fin7 5, by dsimp only [av, fin7]; omega, by decide⟩
  | ⟨1, _⟩, true  => ⟨av, fin7 4, fin7 6, by dsimp only [av, fin7]; omega, by decide⟩
  | ⟨2, _⟩, false => ⟨av, fin7 3, fin7 6, by dsimp only [av, fin7]; omega, by decide⟩
  | ⟨2, _⟩, true  => ⟨av, fin7 4, fin7 5, by dsimp only [av, fin7]; omega, by decide⟩

/-- Does `i : Fin 4` (representing `i+3 ∈ I`) lie in the 2-subset `P(c, side)`? -/
def pairHasI (c : Fin 3) (side : Bool) (i : Fin 4) : Bool :=
  let p := cyclePair c side
  decide (i.val + 3 = p.1.val ∨ i.val + 3 = p.2.val)

def allGVerts : List Triple7 := (List.finRange 4).map gVert
def allXVerts : List Triple7 := (List.finRange 3).flatMap (fun a => (List.finRange 4).map (xVert a))
def allYVerts : List Triple7 :=
  (List.finRange 3).flatMap (fun c =>
    [false, true].flatMap (fun s => (List.finRange 3).map (yVert c s)))

def coordVerts : List Triple7 := [R0] ++ allGVerts ++ allXVerts ++ allYVerts

theorem coordVerts_nodup : coordVerts.Nodup := by decide
theorem coordVerts_perm : ∀ t : Triple7, t ∈ coordVerts ↔ t ∈ allTriple7 := by
  have hall : allTriple7.all (fun t => decide (t ∈ coordVerts)) = true := by decide
  intro t
  exact ⟨fun _ => allTriple7_complete t, fun _ => of_decide_eq_true (List.all_eq_true.mp hall t (allTriple7_complete t))⟩

/-- Exact adjacency checks for the coordinate system (instant `decide` on finite indices). -/
theorem adj_g_R0 (i : Fin 4) : K73Graph.adj (gVert i) R0 := by
  have h : (List.finRange 4).all (fun i => (gVert i).disjoint R0) = true := by decide
  exact List.all_eq_true.mp h i (List.mem_finRange i)

theorem adj_x_g (a : Fin 3) (i : Fin 4) : K73Graph.adj (xVert a i) (gVert i) := by
  have h : (List.finRange 3).all (fun a => (List.finRange 4).all (fun i => (xVert a i).disjoint (gVert i))) = true := by decide
  exact List.all_eq_true.mp (List.all_eq_true.mp h a (List.mem_finRange a)) i (List.mem_finRange i)

theorem adj_y_x (c : Fin 3) (s : Bool) (a : Fin 3) (i : Fin 4) (hnot : pairHasI c s i = false) :
    K73Graph.adj (yVert c s a) (xVert a i) := by
  have h : (List.finRange 3).all (fun c => [false, true].all (fun s =>
      (List.finRange 3).all (fun a => (List.finRange 4).all (fun i =>
        pairHasI c s i || (yVert c s a).disjoint (xVert a i))))) = true := by decide
  have hc := List.all_eq_true.mp h c (List.mem_finRange c)
  have hs := List.all_eq_true.mp hc s (by cases s <;> simp)
  have ha := List.all_eq_true.mp hs a (List.mem_finRange a)
  have hi := List.all_eq_true.mp ha i (List.mem_finRange i)
  rw [hnot] at hi; exact hi

theorem adj_y_cycle (c : Fin 3) (s : Bool) (a b : Fin 3) (hne : a ≠ b) :
    K73Graph.adj (yVert c s a) (yVert c (!s) b) := by
  have h : (List.finRange 3).all (fun c => [false, true].all (fun s =>
      (List.finRange 3).all (fun a => (List.finRange 3).all (fun b =>
        decide (a = b) || (yVert c s a).disjoint (yVert c (!s) b))))) = true := by decide
  have hc := List.all_eq_true.mp h c (List.mem_finRange c)
  have hs := List.all_eq_true.mp hc s (by cases s <;> simp)
  have ha := List.all_eq_true.mp hs a (List.mem_finRange a)
  have hb := List.all_eq_true.mp ha b (List.mem_finRange b)
  simp [hne] at hb; exact hb

/-- Connectedness and diameter 3 of `K(7, 3)`. -/
theorem K73Graph_connected_and_diam3 : Connected K73Graph ∧ HasDiam K73Graph 3 := by
  -- Check that every vertex is within distance 3 of `R0` using the explicit coordinates!
  have htoR0 : ∀ t : Triple7, ∃ d, d ≤ 3 ∧ WalkLen K73Graph t R0 d := by
    intro t
    have hm : t ∈ coordVerts := (coordVerts_perm t).mpr (allTriple7_complete t)
    unfold coordVerts allGVerts allXVerts allYVerts at hm
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_flatMap] at hm
    rcases hm with ((rfl | ⟨i, _, rfl⟩) | ⟨a, _, j, _, rfl⟩) | ⟨c, _, s, _, a, _, rfl⟩
    · exact ⟨0, by omega, .refl R0⟩
    · exact ⟨1, by omega, .step (adj_g_R0 i) (.refl R0)⟩
    · exact ⟨2, by omega, .step (adj_x_g a j) (.step (adj_g_R0 j) (.refl R0))⟩
    · -- Every `P(c, s)` misses at least one `i ∈ Fin 4`!
      have hex : ∃ i : Fin 4, pairHasI c s i = false := by
        have h : (List.finRange 3).all (fun c => [false, true].all (fun s =>
            (List.finRange 4).any (fun i => !pairHasI c s i))) = true := by decide
        have hs := List.all_eq_true.mp (List.all_eq_true.mp h c (List.mem_finRange c)) s (by cases s <;> simp)
        rcases List.any_eq_true.mp hs with ⟨i, _, hi⟩
        exact ⟨i, by cases hp : pairHasI c s i <;> simp [hp] at hi ⊢⟩
      rcases hex with ⟨i, hi⟩
      exact ⟨3, by omega, .step (adj_y_x c s a i hi) (.step (adj_x_g a i) (.step (adj_g_R0 i) (.refl R0)))⟩
  have hwalk3 : ∀ u v : Triple7, ∃ d, d ≤ 3 ∧ WalkLen K73Graph u v d := by
    intro u v
    rcases K73_vertex_transitive v with ⟨e, hev⟩
    rcases htoR0 (e.toFun u) with ⟨d, hd, hw⟩
    have hw' := e.symm.map_walkLen hw
    dsimp only [GraphIso.symm] at hw'
    rw [e.left_inv, ← hev, e.left_inv] at hw'
    exact ⟨d, hd, hw'⟩
  refine ⟨fun u v => let ⟨d, _, hw⟩ := hwalk3 u v; ⟨d, hw⟩, hwalk3, ?_⟩
  -- Witness `dist(y(0, false, 0), R0) = 3` (since `y(0, false, 0) = {0, 3, 4}` shares 0 with R0,
  -- and has no common neighbor with R0 because any neighbor of R0 is in `{3,4,5,6}`, which hits `{3,4}`!)
  let y0 := yVert ⟨0, by decide⟩ false ⟨0, by decide⟩
  refine ⟨y0, R0, ?_, ?_⟩
  · exact .step (adj_y_x ⟨0, by decide⟩ false ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide))
      (.step (adj_x_g ⟨0, by decide⟩ ⟨2, by decide⟩) (.step (adj_g_R0 ⟨2, by decide⟩) (.refl R0)))
  · intro d' hw
    have haux : ∀ {u v : Triple7} {d : Nat}, WalkLen K73Graph u v d → u = y0 → v = R0 → 3 ≤ d := by
      intro u v d h hu hv
      cases h with
      | refl => subst hu; exact absurd hv (by decide)
      | @step _ v1 _ k1 h1 hw1 =>
        subst hu
        cases hw1 with
        | refl => subst hv; have h1' : y0.disjoint R0 = true := h1; exact absurd h1' (by decide)
        | @step _ v2 _ k2 h2 hw2 =>
          cases hw2 with
          | refl =>
            subst hv
            have hno2 : allTriple7.all (fun v => !(y0.disjoint v && v.disjoint R0)) = true := by decide
            have hv' := List.all_eq_true.mp hno2 v1 (allTriple7_complete v1)
            have h1' : y0.disjoint v1 = true := h1
            have h2' : v1.disjoint R0 = true := h2
            simp [h1', h2'] at hv'
          | step _ _ => omega
    exact haux hw rfl rfl

/-! ## 4. Four Rooted Tree Sweeps and Key Inequality `2g + 2z_x + e + 2z_y ≤ 2` -/

/-- General parallel sweep on a `Nodup` list of disjoint `(child, parent)` edge pairs where
    children are pairwise distinct and disjoint from all parents.
    Even simpler: sequential push of `C u / 2` from each `u ∈ leaves` to its `parent u`! -/
private theorem sweep_layer {V : Type} [DecidableEq V] (G : Graph V)
    (leaves : List V) (hnd : leaves.Nodup)
    (parent : V → V)
    (hdisj : ∀ u ∈ leaves, ∀ v ∈ leaves, parent u ≠ v)
    (hadj : ∀ u ∈ leaves, G.adj u (parent u))
    (C : Board V) :
    ∃ E : Board V, Reach G C E ∧
      (∀ w, w ∉ leaves → E w = C w + total (leaves.filter (fun u => decide (parent u = w))) (fun u => C u / 2)) := by
  induction leaves generalizing C with
  | nil => exact ⟨C, .refl C, fun w _ => by simp⟩
  | cons u rest ih =>
    rw [List.nodup_cons] at hnd
    have hu_adj : G.adj u (parent u) := hadj u (List.Mem.head rest)
    have hup : u ≠ parent u := fun h => by
      have h' := hu_adj; rw [← h] at h'; exact G.irrefl u h'
    let ku := C u / 2
    let rem : Board V := fun w => if w = u then C u - 2 * ku else C w
    have hC_eq : C = addBoard (single u (2 * ku)) rem := by
      funext w; unfold addBoard single rem
      by_cases hwu : w = u
      · subst hwu; simp only [↓reduceIte, ku]; omega
      · simp [hwu]
    let C₁ := addBoard (single (parent u) ku) rem
    have hr1 : Reach G C C₁ := by
      rw [hC_eq]; exact reach_add_right G rem (reach_edge_push G hu_adj ku)
    have hC1_rest : ∀ v ∈ rest, C₁ v = C v := by
      intro v hv
      have hvu : v ≠ u := fun h => hnd.1 (h ▸ hv)
      have hvp : v ≠ parent u := fun h => hdisj u (List.Mem.head rest) v (List.Mem.tail u hv) h.symm
      unfold C₁ addBoard single rem; simp [hvu, hvp]
    rcases ih hnd.2
      (fun a ha b hb => hdisj a (List.Mem.tail u ha) b (List.Mem.tail u hb))
      (fun a ha => hadj a (List.Mem.tail u ha)) C₁ with ⟨E, hr2, hE⟩
    refine ⟨E, reach_trans hr1 hr2, ?_⟩
    intro w hw
    have hwu : w ≠ u := fun h => hw (h ▸ List.Mem.head rest)
    have hwr : w ∉ rest := fun h => hw (List.Mem.tail u h)
    have hEw := hE w hwr
    have hcongr : total (rest.filter (fun a => decide (parent a = w))) (fun a => C₁ a / 2) =
        total (rest.filter (fun a => decide (parent a = w))) (fun a => C a / 2) :=
      total_congr (fun a ha => by rw [hC1_rest a (List.mem_filter.mp ha).1])
    rw [hcongr] at hEw
    rw [List.filter_cons]
    by_cases hpu : parent u = w
    · subst hpu
      simp only [decide_true, ↓reduceIte, total_cons]
      have hC1w : C₁ (parent u) = ku + C (parent u) := by
        unfold C₁ addBoard single rem; simp [Ne.symm hup]
      rw [hC1w] at hEw; dsimp only [ku] at hEw; omega
    · simp only [decide_eq_false hpu, Bool.false_eq_true, ↓reduceIte]
      have hC1w : C₁ w = C w := by
        unfold C₁ addBoard single rem; simp [hwu, Ne.symm hpu]
      rw [hC1w] at hEw; exact hEw

/-- For a fixed `i : Fin 4`, define the exact Level-3 (`y` with `i ∉ P`, 9 vertices) and
    Level-4 (`x_{a,j}` with `j ≠ i`, 9 vertices, plus `y` with `i ∈ P`, 9 vertices) lists and parents! -/
def sideAvoidI (c : Fin 3) (i : Fin 4) : Bool :=
  if pairHasI c false i then true else false

theorem pairHasI_sideAvoidI (c : Fin 3) (i : Fin 4) : pairHasI c (sideAvoidI c i) i = false := by
  have h : (List.finRange 3).all (fun c => (List.finRange 4).all (fun i =>
      !pairHasI c (sideAvoidI c i) i)) = true := by decide
  have hi := List.all_eq_true.mp (List.all_eq_true.mp h c (List.mem_finRange c)) i (List.mem_finRange i)
  cases hp : pairHasI c (sideAvoidI c i) i <;> simp [hp] at hi ⊢

/-- For `j ≠ i`, the unique `(c, side)` with `P(c, side) = I \ {i, j}`. -/
def complCycleSide (i j : Fin 4) : Fin 3 × Bool :=
  match (List.finRange 3).find? (fun c => !pairHasI c false i && !pairHasI c false j) with
  | some c => (c, false)
  | none =>
    match (List.finRange 3).find? (fun c => !pairHasI c true i && !pairHasI c true j) with
    | some c => (c, true)
    | none => (⟨0, by decide⟩, false)

def treeL2 (i : Fin 4) : List Triple7 := (List.finRange 3).map (fun a => xVert a i)

def treeL3 (i : Fin 4) : List Triple7 :=
  (List.finRange 3).flatMap (fun c => (List.finRange 3).map (fun a => yVert c (sideAvoidI c i) a))

def treeL4X (i : Fin 4) : List Triple7 :=
  (List.finRange 3).flatMap (fun a =>
    ((List.finRange 4).filter (fun j => decide (j ≠ i))).map (fun j => xVert a j))

def treeL4Y (i : Fin 4) : List Triple7 :=
  (List.finRange 3).flatMap (fun c => (List.finRange 3).map (fun a => yVert c (!(sideAvoidI c i)) a))

def treeL4 (i : Fin 4) : List Triple7 := treeL4X i ++ treeL4Y i

/-- Parent map for tree `i` (maps L4 → L3, L3 → L2, L2 → g_i). -/
def treeParent (i : Fin 4) (t : Triple7) : Triple7 :=
  -- Lookup by membership in our finite coordinate tables!
  match (List.finRange 3).find? (fun a => decide (xVert a i = t)) with
  | some _ => gVert i
  | none =>
    match (List.finRange 3).find? (fun c => (List.finRange 3).any (fun a => decide (yVert c (sideAvoidI c i) a = t))) with
    | some _ =>
      match (List.finRange 3).find? (fun a => (List.finRange 3).any (fun c => decide (yVert c (sideAvoidI c i) a = t))) with
      | some a => xVert a i
      | none => gVert i
    | none =>
      -- Level 4: either `xVert a j` (`j ≠ i`) or `yVert c (!sideAvoidI c i) a`
      match (List.finRange 3).find? (fun a => (List.finRange 4).any (fun j => decide (j ≠ i ∧ xVert a j = t))) with
      | some a =>
        match (List.finRange 4).find? (fun j => decide (j ≠ i ∧ xVert a j = t)) with
        | some j =>
          let cs := complCycleSide i j
          yVert cs.1 cs.2 a
        | none => gVert i
      | none =>
        match (List.finRange 3).find? (fun c => (List.finRange 3).any (fun a => decide (yVert c (!(sideAvoidI c i)) a = t))) with
        | some c =>
          match (List.finRange 3).find? (fun a => decide (yVert c (!(sideAvoidI c i)) a = t)) with
          | some a =>
            let b : Fin 3 := ⟨(a.val + 1) % 3, by omega⟩
            yVert c (sideAvoidI c i) b
          | none => gVert i
        | none => gVert i

/-- Verify all structural tree invariants for all 4 trees `i ∈ Fin 4` in one instant `decide`! -/
private theorem tree_invariants (i : Fin 4) :
    (treeL4 i).Nodup ∧ (treeL3 i).Nodup ∧ (treeL2 i).Nodup ∧
    (∀ u ∈ treeL4 i, ∀ v ∈ treeL4 i, treeParent i u ≠ v) ∧
    (∀ u ∈ treeL4 i, K73Graph.adj u (treeParent i u)) ∧
    (∀ u ∈ treeL4 i, treeParent i u ∈ treeL3 i) ∧
    (∀ u ∈ treeL3 i, u ∉ treeL4 i) ∧
    (∀ u ∈ treeL3 i, ∀ v ∈ treeL3 i, treeParent i u ≠ v) ∧
    (∀ u ∈ treeL3 i, K73Graph.adj u (treeParent i u)) ∧
    (∀ u ∈ treeL3 i, treeParent i u ∈ treeL2 i) ∧
    (∀ u ∈ treeL2 i, u ∉ treeL4 i ∧ u ∉ treeL3 i) ∧
    (∀ u ∈ treeL2 i, treeParent i u = gVert i) ∧
    (∀ u ∈ treeL2 i, K73Graph.adj u (gVert i)) ∧
    (gVert i ∉ treeL4 i ∧ gVert i ∉ treeL3 i ∧ gVert i ∉ treeL2 i) := by
  have hall : (List.finRange 4).all (fun i =>
      decide (treeL4 i).Nodup && decide (treeL3 i).Nodup && decide (treeL2 i).Nodup &&
      (treeL4 i).all (fun u => (treeL4 i).all (fun v => decide (treeParent i u ≠ v))) &&
      (treeL4 i).all (fun u => u.disjoint (treeParent i u)) &&
      (treeL4 i).all (fun u => decide (treeParent i u ∈ treeL3 i)) &&
      (treeL3 i).all (fun u => decide (u ∉ treeL4 i)) &&
      (treeL3 i).all (fun u => (treeL3 i).all (fun v => decide (treeParent i u ≠ v))) &&
      (treeL3 i).all (fun u => u.disjoint (treeParent i u)) &&
      (treeL3 i).all (fun u => decide (treeParent i u ∈ treeL2 i)) &&
      (treeL2 i).all (fun u => decide (u ∉ treeL4 i ∧ u ∉ treeL3 i)) &&
      (treeL2 i).all (fun u => decide (treeParent i u = gVert i)) &&
      (treeL2 i).all (fun u => u.disjoint (gVert i)) &&
      decide (gVert i ∉ treeL4 i ∧ gVert i ∉ treeL3 i ∧ gVert i ∉ treeL2 i)) = true := by
    decide
  have hi := List.all_eq_true.mp hall i (List.mem_finRange i)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hi
  rcases hi with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- Helper: summing `total (ls.filter (parent · = w)) f` over all `w ∈ parents` equals `total ls f`
    whenever `parents.Nodup` and `∀ u ∈ ls, parent u ∈ parents`. -/
private theorem total_fiber_sum {α : Type} [DecidableEq α]
    (ls parents : List α) (hnd : parents.Nodup) (parent : α → α)
    (hmap : ∀ u ∈ ls, parent u ∈ parents) (f : α → Nat) :
    total parents (fun w => total (ls.filter (fun u => decide (parent u = w))) f) = total ls f := by
  induction ls with
  | nil => exact total_zero_of_all_zero (fun _ _ => rfl)
  | cons u rest ih =>
    have hsplit : total parents (fun w => total ((u :: rest).filter (fun a => decide (parent a = w))) f) =
        total parents (fun w => (if parent u = w then f u else 0) +
          total (rest.filter (fun a => decide (parent a = w))) f) := by
      apply total_congr; intro w _
      rw [List.filter_cons]
      by_cases h : parent u = w
      · simp [h, total_cons]
      · simp [h]
    rw [hsplit, total_add]
    have hu : total parents (fun w => if parent u = w then f u else 0) = f u := by
      have hc : total parents (fun w => if parent u = w then f u else 0) =
          total parents (fun w => if w = parent u then f u else 0) :=
        total_congr (fun w _ => by by_cases h : w = parent u <;> simp [h, Ne.symm])
      rw [hc]
      exact total_ite_eq hnd (hmap u (List.Mem.head rest)) (f u)
    rw [hu, ih (fun a ha => hmap a (List.Mem.tail u ha)), total_cons]

/-- **Single-tree inequality:** If `C` fails `R0`, then for each `i : Fin 4`:
    `16 * C(g_i) + 8 * ∑_{L2(i)} C + 4 * ∑_{L3(i)} C + 2 * ∑_{L4(i)} (C v - 1) ≤ 76`. -/
theorem single_tree_inequality (i : Fin 4) {C : Board Triple7} (hfail : ¬ Solves K73Graph C R0) :
    16 * C (gVert i) +
    8 * total (treeL2 i) C +
    4 * total (treeL3 i) C +
    2 * total (treeL4 i) (fun v => C v - 1) ≤ 76 := by
  rcases tree_invariants i with
    ⟨hnd4, hnd3, hnd2, hdisj4, hadj4, hmap43, h3not4, hdisj3, hadj3, hmap32, h2not, hp2, hadj2, hgnot⟩
  -- Sweep 1: L4 → L3
  rcases sweep_layer K73Graph (treeL4 i) hnd4 (treeParent i) hdisj4 hadj4 C with ⟨E1, hr1, hE1⟩
  -- Sweep 2: L3 → L2
  rcases sweep_layer K73Graph (treeL3 i) hnd3 (treeParent i) hdisj3 hadj3 E1 with ⟨E2, hr2, hE2⟩
  -- Sweep 3: L2 → g_i
  have hdisj2 : ∀ u ∈ treeL2 i, ∀ v ∈ treeL2 i, treeParent i u ≠ v := by
    intro u hu v hv; rw [hp2 u hu]; exact fun h => hgnot.2.2 (h ▸ hv)
  have hadj2' : ∀ u ∈ treeL2 i, K73Graph.adj u (treeParent i u) := by
    intro u hu; rw [hp2 u hu]; exact hadj2 u hu
  rcases sweep_layer K73Graph (treeL2 i) hnd2 (treeParent i) hdisj2 hadj2' E2 with ⟨E3, hr3, hE3⟩
  -- At `E3`, `E3 (gVert i) ≤ 1` (else 1 move `g_i → R0` solves `R0`!)
  have hEg1 : E3 (gVert i) ≤ 1 := by
    by_cases hle : E3 (gVert i) ≤ 1
    · exact hle
    · have hpush := delivers_of_walkLen K73Graph (B := E3) (WalkLen.step (adj_g_R0 i) (.refl R0)) (k := 1) (by omega)
      rcases hpush with ⟨Ef, hrf, hEf⟩
      exact absurd ⟨Ef, reach_trans (reach_trans (reach_trans hr1 hr2) hr3) hrf, hEf⟩ hfail
  -- Unwind `E3 (gVert i)` → `E2` on L2 → `E1` on L3 → `C` on L4!
  have hL1 : E3 (gVert i) = C (gVert i) + total (treeL2 i) (fun u => E2 u / 2) := by
    have h3g := hE3 (gVert i) hgnot.2.2
    have h2g := hE2 (gVert i) hgnot.2.1
    have h1g := hE1 (gVert i) hgnot.1
    have hnil3 : (treeL3 i).filter (fun u => decide (treeParent i u = gVert i)) = [] :=
      List.filter_eq_nil_iff.mpr (fun u hu hd => hgnot.2.2 (of_decide_eq_true hd ▸ hmap32 u hu))
    have hnil4 : (treeL4 i).filter (fun u => decide (treeParent i u = gVert i)) = [] :=
      List.filter_eq_nil_iff.mpr (fun u hu hd => hgnot.2.1 (of_decide_eq_true hd ▸ hmap43 u hu))
    have hall2 : (treeL2 i).filter (fun u => decide (treeParent i u = gVert i)) = treeL2 i :=
      List.filter_eq_self.mpr (fun u hu => decide_eq_true (hp2 u hu))
    rw [hall2] at h3g; rw [hnil3] at h2g; rw [hnil4] at h1g
    simp only [total_nil, Nat.add_zero] at h2g h1g
    rw [h3g, h2g, h1g]
  have hL2 : total (treeL2 i) E2 = total (treeL2 i) C + total (treeL3 i) (fun u => E1 u / 2) := by
    have hcongr : total (treeL2 i) E2 =
        total (treeL2 i) (fun w => C w + total ((treeL3 i).filter (fun u => decide (treeParent i u = w))) (fun u => E1 u / 2)) := by
      apply total_congr; intro w hw
      have h2w := hE2 w (h2not w hw).2
      have h1w := hE1 w (h2not w hw).1
      have hnil4 : (treeL4 i).filter (fun u => decide (treeParent i u = w)) = [] :=
        List.filter_eq_nil_iff.mpr (fun u hu hd => (h2not w hw).2 (of_decide_eq_true hd ▸ hmap43 u hu))
      rw [hnil4] at h1w; simp only [total_nil, Nat.add_zero] at h1w
      rw [h2w, h1w]
    rw [hcongr, total_add, total_fiber_sum (treeL3 i) (treeL2 i) hnd2 (treeParent i) hmap32]
  have hL3 : total (treeL3 i) E1 = total (treeL3 i) C + total (treeL4 i) (fun u => C u / 2) := by
    have hcongr : total (treeL3 i) E1 =
        total (treeL3 i) (fun w => C w + total ((treeL4 i).filter (fun u => decide (treeParent i u = w))) (fun u => C u / 2)) :=
      total_congr (fun w hw => hE1 w (h3not4 w hw))
    rw [hcongr, total_add, total_fiber_sum (treeL4 i) (treeL3 i) hnd3 (treeParent i) hmap43]
  -- Elementary integer-floor bounds on each layer:
  have hfloor2 : total (treeL2 i) E2 ≤ 2 * total (treeL2 i) (fun u => E2 u / 2) + (treeL2 i).length := by
    have h := total_le_total (xs := treeL2 i) (f := E2) (g := fun u => 2 * (E2 u / 2) + 1) (fun u _ => by omega)
    rw [total_add, total_scale_left, total_const, Nat.mul_one] at h; exact h
  have hfloor3 : total (treeL3 i) E1 ≤ 2 * total (treeL3 i) (fun u => E1 u / 2) + (treeL3 i).length := by
    have h := total_le_total (xs := treeL3 i) (f := E1) (g := fun u => 2 * (E1 u / 2) + 1) (fun u _ => by omega)
    rw [total_add, total_scale_left, total_const, Nat.mul_one] at h; exact h
  have hfloor4 : total (treeL4 i) (fun u => C u - 1) ≤ 2 * total (treeL4 i) (fun u => C u / 2) := by
    have h := total_le_total (xs := treeL4 i) (f := fun u => C u - 1) (g := fun u => 2 * (C u / 2)) (fun u _ => by omega)
    rw [total_scale_left] at h; exact h
  have hlen2 : (treeL2 i).length = 3 := by
    have h : (List.finRange 4).all (fun i => decide ((treeL2 i).length = 3)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))
  have hlen3 : (treeL3 i).length = 9 := by
    have h : (List.finRange 4).all (fun i => decide ((treeL3 i).length = 9)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))
  omega

/-- Aggregate statistics of a board `C` on `K(7, 3)` relative to `R0 = {0, 1, 2}`. -/
def gMass (C : Board Triple7) : Nat := total allGVerts C
def xMass (C : Board Triple7) : Nat := total allXVerts C
def yMass (C : Board Triple7) : Nat := total allYVerts C
def zXCount (C : Board Triple7) : Nat := total allXVerts (fun v => if C v = 0 then 1 else 0)
def zYCount (C : Board Triple7) : Nat := total allYVerts (fun v => if C v = 0 then 1 else 0)
def eXCount (C : Board Triple7) : Nat := total allXVerts (fun v => C v - 1)

theorem mass_decomp_R0 (C : Board Triple7) :
    mass K73Graph C = C R0 + gMass C + xMass C + yMass C := by
  have heq : total allTriple7 C = total coordVerts C :=
    total_nodup_perm_eq allTriple7 coordVerts allTriple7_nodup coordVerts_nodup
      (fun t => (coordVerts_perm t).symm) C
  unfold mass K73Graph gMass xMass yMass
  rw [heq]
  unfold coordVerts
  simp only [total_append, total_cons, total_nil, Nat.add_zero]

theorem xMass_identity (C : Board Triple7) : xMass C + zXCount C = 12 + eXCount C := by
  have hlen : allXVerts.length = 12 := by decide
  have h := total_congr (xs := allXVerts)
    (f := fun v => C v + (if C v = 0 then 1 else 0))
    (g := fun v => 1 + (C v - 1))
    (fun v _ => by by_cases hv : C v = 0 <;> simp [hv] <;> omega)
  rw [total_add, total_add, total_const, Nat.mul_one, hlen] at h
  exact h

theorem yExcess_identity (C : Board Triple7) :
    total allYVerts (fun v => C v - 1) + 18 = yMass C + zYCount C := by
  have hlen : allYVerts.length = 18 := by decide
  have h := total_congr (xs := allYVerts)
    (f := fun v => (C v - 1) + 1)
    (g := fun v => C v + (if C v = 0 then 1 else 0))
    (fun v _ => by by_cases hv : C v = 0 <;> simp [hv] <;> omega)
  rw [total_add, total_add, total_const, Nat.mul_one, hlen] at h
  exact h

/-- **Key Inequality (1) of Paper G:**
    For any 35-pebble configuration `C` failing `R0`,
    `C R0 = 0` and `2 * g + 2 * z_x + e + 2 * z_y ≤ 2`! -/
theorem K73_key_inequality {C : Board Triple7} (hmass : mass K73Graph C = 35)
    (hfail : ¬ Solves K73Graph C R0) :
    C R0 = 0 ∧ 2 * gMass C + 2 * zXCount C + eXCount C + 2 * zYCount C ≤ 2 := by
  have hR0 : C R0 = 0 := by
    by_cases h : C R0 = 0
    · exact h
    · exact absurd ⟨C, .refl C, by omega⟩ hfail
  -- Sum `single_tree_inequality i` over `i ∈ [0, 1, 2, 3]`!
  have h0 := single_tree_inequality ⟨0, by decide⟩ hfail
  have h1 := single_tree_inequality ⟨1, by decide⟩ hfail
  have h2 := single_tree_inequality ⟨2, by decide⟩ hfail
  have h3 := single_tree_inequality ⟨3, by decide⟩ hfail
  -- Exact multiplicity identities across the 4 trees (checked via finite list permutation/count!)
  have hG_sum :
      C (gVert ⟨0, by decide⟩) + C (gVert ⟨1, by decide⟩) + C (gVert ⟨2, by decide⟩) + C (gVert ⟨3, by decide⟩) =
      gMass C := by
    unfold gMass allGVerts
    have hfr : List.finRange 4 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := by decide
    rw [hfr]; simp only [List.map_cons, List.map_nil, total_cons, total_nil]; omega
  -- Generic count-based sum identity for finite lists of `Triple7`:
  have hlist_count : ∀ (ls : List Triple7) (f : Triple7 → Nat),
      total ls f = total allTriple7 (fun t => ls.count t * f t) := by
    intro ls f; induction ls with
    | nil =>
      symm; exact total_zero_of_all_zero (fun _ _ => by simp)
    | cons a rest ih =>
      simp only [total_cons, ih]
      have hcnt : ∀ t : Triple7, (a :: rest).count t * f t =
          (if t = a then f a else 0) + rest.count t * f t := by
        intro t
        by_cases hta : t = a
        · subst hta; simp [List.count_cons_self, Nat.add_mul]; omega
        · simp [List.count_cons_of_ne (Ne.symm hta), hta]
      have hc := total_congr (xs := allTriple7) (fun t _ => hcnt t)
      rw [hc, total_add, total_ite_eq allTriple7_nodup (allTriple7_complete a)]
  let allL2 := treeL2 ⟨0, by decide⟩ ++ treeL2 ⟨1, by decide⟩ ++ treeL2 ⟨2, by decide⟩ ++ treeL2 ⟨3, by decide⟩
  let allL3 := treeL3 ⟨0, by decide⟩ ++ treeL3 ⟨1, by decide⟩ ++ treeL3 ⟨2, by decide⟩ ++ treeL3 ⟨3, by decide⟩
  let allL4 := treeL4 ⟨0, by decide⟩ ++ treeL4 ⟨1, by decide⟩ ++ treeL4 ⟨2, by decide⟩ ++ treeL4 ⟨3, by decide⟩
  have hL2_sum : total allL2 C = xMass C := by
    rw [hlist_count allL2 C, show xMass C = total allXVerts C from rfl, hlist_count allXVerts C]
    have hcnt : allTriple7.all (fun t => decide (allL2.count t = allXVerts.count t)) = true := by decide
    exact total_congr (fun t ht => by rw [of_decide_eq_true (List.all_eq_true.mp hcnt t ht)])
  have hL3_sum : total allL3 C = 2 * yMass C := by
    rw [hlist_count allL3 C, show yMass C = total allYVerts C from rfl, hlist_count allYVerts C, ← total_scale_left]
    have hcnt : allTriple7.all (fun t => decide (allL3.count t = 2 * allYVerts.count t)) = true := by decide
    exact total_congr (fun t ht => by
      rw [of_decide_eq_true (List.all_eq_true.mp hcnt t ht), Nat.mul_assoc])
  have hL4_sum : total allL4 (fun v => C v - 1) = 3 * eXCount C + 2 * total allYVerts (fun v => C v - 1) := by
    rw [hlist_count allL4, show eXCount C = total allXVerts (fun v => C v - 1) from rfl,
        hlist_count allXVerts, hlist_count allYVerts, ← total_scale_left, ← total_scale_left, ← total_add]
    have hcnt : allTriple7.all (fun t => decide (allL4.count t = 3 * allXVerts.count t + 2 * allYVerts.count t)) = true := by decide
    exact total_congr (fun t ht => by
      rw [of_decide_eq_true (List.all_eq_true.mp hcnt t ht), Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc])
  have hL2_split : total allL2 C =
      total (treeL2 ⟨0, by decide⟩) C + total (treeL2 ⟨1, by decide⟩) C +
      total (treeL2 ⟨2, by decide⟩) C + total (treeL2 ⟨3, by decide⟩) C := by
    dsimp only [allL2]; simp only [total_append]
  have hL3_split : total allL3 C =
      total (treeL3 ⟨0, by decide⟩) C + total (treeL3 ⟨1, by decide⟩) C +
      total (treeL3 ⟨2, by decide⟩) C + total (treeL3 ⟨3, by decide⟩) C := by
    dsimp only [allL3]; simp only [total_append]
  have hL4_split : total allL4 (fun v => C v - 1) =
      total (treeL4 ⟨0, by decide⟩) (fun v => C v - 1) + total (treeL4 ⟨1, by decide⟩) (fun v => C v - 1) +
      total (treeL4 ⟨2, by decide⟩) (fun v => C v - 1) + total (treeL4 ⟨3, by decide⟩) (fun v => C v - 1) := by
    dsimp only [allL4]; simp only [total_append]
  have hmd := mass_decomp_R0 C
  have hxid := xMass_identity C
  have hyid := yExcess_identity C
  refine ⟨hR0, ?_⟩
  omega

/-! ## 5. Legal-Move Routing Toolkit & All Remaining Cases (Cases 1 and 2) -/

/-- Occupied-path delivery lemma: given a simple path `v₀ ~ v₁ ~ ... ~ v_m = t` (encoded as
    `vs = [v₀, ..., v_{m-1}]`, `vs.Nodup`, `t ∉ vs`), if `C v₀ ≥ 2` and `C v_k ≥ 1` for all
    `k ≥ 1` in `vs`, then we can legally reach `E` with `E t = C t + 1` and `E w = C w` for all `w ∉ t :: vs`! -/
private def AdjToTarget {V : Type} (G : Graph V) : List V → V → Prop
  | [], _ => False
  | [v], t => G.adj v t
  | u :: v :: rest, t => G.adj u v ∧ AdjToTarget G (v :: rest) t

private theorem occupied_chain_reach {V : Type} [DecidableEq V] (G : Graph V)
    (vs : List V) (t : V) (hnd : (t :: vs).Nodup) (hadj : AdjToTarget G vs t) :
    ∀ C : Board V,
      (match vs with | [] => True | v0 :: rest => 2 ≤ C v0 ∧ ∀ u ∈ rest, 1 ≤ C u) →
      ∃ E : Board V, Reach G C E ∧ E t = C t + 1 ∧ ∀ w, w ∉ t :: vs → E w = C w := by
  induction vs with
  | nil => cases hadj
  | cons u rest ih =>
    cases rest with
    | nil =>
      intro C ⟨h2, _⟩
      have hut : u ≠ t := by
        rw [List.nodup_cons] at hnd; intro h; exact hnd.1 (h ▸ List.Mem.head [])
      let E : Board V := fun w => if w = u then C u - 2 else if w = t then C t + 1 else C w
      have hs : Step G C E :=
        ⟨u, t, hadj, h2, by simp [E]; omega, by simp [E, Ne.symm hut], fun w hwu hwt => by simp [E, hwu, hwt]⟩
      refine ⟨E, reach_step hs, by simp [E, Ne.symm hut], ?_⟩
      intro w hw
      have hwt : w ≠ t := fun h => hw (h ▸ List.Mem.head _)
      have hwu : w ≠ u := fun h => hw (List.Mem.tail t (h ▸ List.Mem.head _))
      simp [E, hwu, hwt]
    | cons v tail =>
      intro C ⟨h2, h1⟩
      rcases hadj with ⟨huv, hrest⟩
      have hne_uv : u ≠ v := fun h => G.irrefl u (h ▸ huv)
      have hnd' : (t :: v :: tail).Nodup := by
        rw [List.nodup_cons] at hnd ⊢
        rw [List.nodup_cons] at hnd
        exact ⟨fun hm => hnd.1 (List.Mem.tail u hm), hnd.2.2⟩
      have hut : u ≠ t := by
        rw [List.nodup_cons] at hnd; intro h; exact hnd.1 (h ▸ List.Mem.head _)
      have hu_not : u ∉ v :: tail := by
        rw [List.nodup_cons, List.nodup_cons] at hnd; exact hnd.2.1
      let C₁ : Board V := fun w => if w = u then C u - 2 else if w = v then C v + 1 else C w
      have hs : Step G C C₁ :=
        ⟨u, v, huv, h2, by simp [C₁]; omega, by simp [C₁, Ne.symm hne_uv], fun w hwu hwv => by simp [C₁, hwu, hwv]⟩
      have hC1_v : 2 ≤ C₁ v := by
        have hv1 := h1 v (List.Mem.head tail)
        simp [C₁, Ne.symm hne_uv]; omega
      have hC1_tail : ∀ z ∈ tail, 1 ≤ C₁ z := by
        intro z hz
        have hzu : z ≠ u := fun h => hu_not (List.Mem.tail v (h ▸ hz))
        have hzv : z ≠ v := by
          rw [List.nodup_cons, List.nodup_cons, List.nodup_cons] at hnd
          intro h; exact hnd.2.2.1 (h ▸ hz)
        simp [C₁, hzu, hzv]; exact h1 z (List.Mem.tail v hz)
      rcases ih hnd' hrest C₁ ⟨hC1_v, hC1_tail⟩ with ⟨E, hr2, hEt, hEoth⟩
      refine ⟨E, reach_head hs hr2, ?_, ?_⟩
      · have hC1t : C₁ t = C t := by
          have hvt : t ≠ v := by
            rw [List.nodup_cons] at hnd; intro h; exact hnd.1 (List.Mem.tail u (h ▸ List.Mem.head tail))
          simp [C₁, Ne.symm hut, hvt]
        rw [hEt, hC1t]
      · intro w hw
        have hwt : w ≠ t := fun h => hw (h ▸ List.Mem.head _)
        have hwu : w ≠ u := fun h => hw (List.Mem.tail t (h ▸ List.Mem.head _))
        have hwv : w ≠ v := fun h => hw (List.Mem.tail t (List.Mem.tail u (h ▸ List.Mem.head _)))
        have hw' : w ∉ t :: v :: tail := by
          intro hm; rcases List.mem_cons.mp hm with rfl | hm'
          · exact hwt rfl
          · exact hw (List.Mem.tail t (List.Mem.tail u hm'))
        rw [hEoth w hw']
        simp [C₁, hwu, hwv]

/-- Cyclic vertex indexing of the 6-cycle `c : Fin 3`:
    `0: (false, 0) - 1: (true, 1) - 2: (false, 2) - 3: (true, 0) - 4: (false, 1) - 5: (true, 2) - 0`! -/
def cycV (c : Fin 3) : Fin 6 → Triple7
  | ⟨0, _⟩ => yVert c false ⟨0, by decide⟩
  | ⟨1, _⟩ => yVert c true  ⟨1, by decide⟩
  | ⟨2, _⟩ => yVert c false ⟨2, by decide⟩
  | ⟨3, _⟩ => yVert c true  ⟨0, by decide⟩
  | ⟨4, _⟩ => yVert c false ⟨1, by decide⟩
  | ⟨5, _⟩ => yVert c true  ⟨2, by decide⟩

private def cycVerts (c : Fin 3) : List Triple7 := (List.finRange 6).map (cycV c)

private def stepCW6 (k : Fin 6) : Fin 6 := ⟨(k.val + 1) % 6, by omega⟩
private def stepCCW6 (k : Fin 6) : Fin 6 := ⟨(k.val + 5) % 6, by omega⟩

private def buildArc6 (step : Fin 6 → Fin 6) (v : Fin 6) : Nat → Fin 6 → List (Fin 6)
  | 0, _ => []
  | fuel + 1, cur => if cur = v then [] else cur :: buildArc6 step v fuel (step cur)

private def chkArc6 (step : Fin 6 → Fin 6) (t : Fin 6) : Fin 6 → List (Fin 6) → Bool
  | cur, [] => decide (step cur = t)
  | cur, nxt :: ts => decide (step cur = nxt) && chkArc6 step t nxt ts

/-- On any 6-cycle `c`, if `u` (`C (cycV c u) ≥ 2`) and `v` are vertices of `c`, and at most ONE
    vertex of `c` is empty in `C` (and `v` is occupied, i.e. `1 ≤ C (cycV c v)`), then we can
    reach `E` with `2 ≤ E (cycV c v)` while leaving EVERY vertex outside cycle `c` completely untouched! -/
theorem cycle6_route_to_pair (c : Fin 3) (u v : Fin 6) (C : Board Triple7)
    (hu2 : 2 ≤ C (cycV c u))
    (hv1 : 1 ≤ C (cycV c v))
    (hatmost1 : total (List.finRange 6) (fun k => if C (cycV c k) = 0 then 1 else 0) ≤ 1) :
    ∃ E : Board Triple7, Reach K73Graph C E ∧ 2 ≤ E (cycV c v) ∧
      ∀ w, w ∉ cycVerts c → E w = C w := by
  by_cases huv : u = v
  · subst huv; exact ⟨C, .refl C, hu2, fun _ _ => rfl⟩
  · let arc1 := buildArc6 stepCW6 v 6 u
    let arc2 := buildArc6 stepCCW6 v 6 u
    have harcs : ∀ (c' : Fin 3) (u' v' : Fin 6), u' ≠ v' →
        (v' :: buildArc6 stepCW6 v' 6 u').Nodup ∧
        (v' :: buildArc6 stepCCW6 v' 6 u').Nodup ∧
        AdjToTarget K73Graph ((buildArc6 stepCW6 v' 6 u').map (cycV c')) (cycV c' v') ∧
        AdjToTarget K73Graph ((buildArc6 stepCCW6 v' 6 u').map (cycV c')) (cycV c' v') ∧
        (∃ r1, buildArc6 stepCW6 v' 6 u' = u' :: r1) ∧
        (∃ r2, buildArc6 stepCCW6 v' 6 u' = u' :: r2) ∧
        (∀ x, x ∈ (buildArc6 stepCW6 v' 6 u').tail → x ∉ (buildArc6 stepCCW6 v' 6 u').tail) := by
      have hadj_cw : ∀ (c' : Fin 3) (k : Fin 6), K73Graph.adj (cycV c' k) (cycV c' (stepCW6 k)) := by
        have h : (List.finRange 3).all (fun c' => (List.finRange 6).all (fun k =>
            (cycV c' k).disjoint (cycV c' (stepCW6 k)))) = true := by decide
        intro c' k; exact List.all_eq_true.mp (List.all_eq_true.mp h c' (List.mem_finRange c')) k (List.mem_finRange k)
      have hadj_ccw : ∀ (c' : Fin 3) (k : Fin 6), K73Graph.adj (cycV c' k) (cycV c' (stepCCW6 k)) := by
        have h : (List.finRange 3).all (fun c' => (List.finRange 6).all (fun k =>
            (cycV c' k).disjoint (cycV c' (stepCCW6 k)))) = true := by decide
        intro c' k; exact List.all_eq_true.mp (List.all_eq_true.mp h c' (List.mem_finRange c')) k (List.mem_finRange k)
      have hpath_ok : ∀ (step : Fin 6 → Fin 6) (c' : Fin 3)
          (hstep : ∀ k, K73Graph.adj (cycV c' k) (cycV c' (step k)))
          (a : Fin 6) (rest : List (Fin 6)) (t' : Fin 6),
          chkArc6 step t' a rest = true →
          AdjToTarget K73Graph ((a :: rest).map (cycV c')) (cycV c' t') := by
        intro step c' hstep a rest t'
        induction rest generalizing a with
        | nil =>
          intro h
          have heq : step a = t' := of_decide_eq_true h
          rw [← heq]; exact hstep a
        | cons b ts ih =>
          intro h
          have hb := Bool.and_eq_true_iff.mp h
          have h1 : step a = b := of_decide_eq_true hb.1
          exact ⟨h1 ▸ hstep a, ih b hb.2⟩
      have hdec : (List.finRange 6).all (fun u' => (List.finRange 6).all (fun v' =>
          decide (u' = v') ||
          (decide (v' :: buildArc6 stepCW6 v' 6 u').Nodup &&
           decide (v' :: buildArc6 stepCCW6 v' 6 u').Nodup &&
           (match buildArc6 stepCW6 v' 6 u' with
            | [] => false
            | a :: rest => decide (a = u') && chkArc6 stepCW6 v' a rest) &&
           (match buildArc6 stepCCW6 v' 6 u' with
            | [] => false
            | a :: rest => decide (a = u') && chkArc6 stepCCW6 v' a rest) &&
           (buildArc6 stepCW6 v' 6 u').tail.all (fun x => decide (x ∉ (buildArc6 stepCCW6 v' 6 u').tail))))) = true := by
        decide
      intro c' u' v' hne'
      have hv' := List.all_eq_true.mp (List.all_eq_true.mp hdec u' (List.mem_finRange u')) v' (List.mem_finRange v')
      simp only [decide_eq_false hne', Bool.false_or, Bool.and_eq_true] at hv'
      rcases hv' with ⟨⟨⟨⟨hn1, hn2⟩, hc1⟩, hc2⟩, hdisj⟩
      have hn1' : (v' :: buildArc6 stepCW6 v' 6 u').Nodup := of_decide_eq_true hn1
      have hn2' : (v' :: buildArc6 stepCCW6 v' 6 u').Nodup := of_decide_eq_true hn2
      cases ha1 : buildArc6 stepCW6 v' 6 u' with
      | nil => rw [ha1] at hc1; simp at hc1
      | cons a1 r1 =>
        rw [ha1] at hc1; have hc1' := Bool.and_eq_true_iff.mp hc1
        have ha1eq : a1 = u' := of_decide_eq_true hc1'.1; cases ha1eq
        cases ha2 : buildArc6 stepCCW6 v' 6 u' with
        | nil => rw [ha2] at hc2; simp at hc2
        | cons a2 r2 =>
          rw [ha2] at hc2; have hc2' := Bool.and_eq_true_iff.mp hc2
          have ha2eq : a2 = u' := of_decide_eq_true hc2'.1; cases ha2eq
          refine ⟨ha1 ▸ hn1', ha2 ▸ hn2', ?_, ?_, ⟨r1, rfl⟩, ⟨r2, rfl⟩, ?_⟩
          · exact hpath_ok stepCW6 c' (hadj_cw c') u' r1 v' hc1'.2
          · exact hpath_ok stepCCW6 c' (hadj_ccw c') u' r2 v' hc2'.2
          · intro x hx
            rw [← ha1] at hx
            have hdisj' := List.all_eq_true.mp hdisj x hx
            rw [ha2] at hdisj'
            exact of_decide_eq_true hdisj'
    rcases harcs c u v huv with ⟨hnd1, hnd2, hadj1, hadj2, ⟨r1, hr1⟩, ⟨r2, hr2⟩, hdisj⟩
    have hcyc_inj : ∀ x y : Fin 6, cycV c x = cycV c y → x = y := by
      have h : (List.finRange 3).all (fun c' => (List.finRange 6).all (fun x => (List.finRange 6).all (fun y =>
          decide (cycV c' x = cycV c' y → x = y)))) = true := by decide
      intro x y
      exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
        (List.all_eq_true.mp h c (List.mem_finRange c)) x (List.mem_finRange x)) y (List.mem_finRange y))
    have hmap_nd : ∀ l : List (Fin 6), l.Nodup → (l.map (cycV c)).Nodup := by
      intro l hl; induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hl; rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hl.2⟩
        rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
        exact hl.1 (hcyc_inj b a hba ▸ hb)
    by_cases hall1 : ∀ k ∈ r1, 1 ≤ C (cycV c k)
    · rw [hr1] at hnd1 hadj1
      have hnd1' : (cycV c v :: (cycV c u :: r1.map (cycV c))).Nodup := by
        simpa [List.map_cons] using hmap_nd (v :: u :: r1) hnd1
      have hadj1' : AdjToTarget K73Graph (cycV c u :: r1.map (cycV c)) (cycV c v) := by
        simpa [List.map_cons] using hadj1
      have hpre : 2 ≤ C (cycV c u) ∧ ∀ w ∈ r1.map (cycV c), 1 ≤ C w := by
        refine ⟨hu2, ?_⟩
        intro w hw; rcases List.mem_map.mp hw with ⟨k, hk, rfl⟩; exact hall1 k hk
      rcases occupied_chain_reach K73Graph (cycV c u :: r1.map (cycV c)) (cycV c v) hnd1' hadj1' C hpre with
        ⟨E, hr, hEv, hEoth⟩
      refine ⟨E, hr, by omega, ?_⟩
      intro w hw
      apply hEoth
      intro hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact hw (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)
      · rcases List.mem_cons.mp hm' with rfl | hm''
        · exact hw (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)
        · rcases List.mem_map.mp hm'' with ⟨k, _, rfl⟩
          exact hw (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
    · have hex1 : ∃ z1 ∈ r1, C (cycV c z1) = 0 := by
        apply Classical.byContradiction; intro hno
        apply hall1; intro k hk
        by_cases h0 : C (cycV c k) = 0
        · exact absurd ⟨k, hk, h0⟩ hno
        · omega
      rcases hex1 with ⟨z1, hz1, hCz1⟩
      have hall2 : ∀ k ∈ r2, 1 ≤ C (cycV c k) := by
        intro k hk
        have hne : k ≠ z1 := by
          intro heq; subst heq
          have hz1' : k ∈ (buildArc6 stepCW6 v 6 u).tail := by rw [hr1]; exact hz1
          have hk' : k ∈ (buildArc6 stepCCW6 v 6 u).tail := by rw [hr2]; exact hk
          exact hdisj k hz1' hk'
        by_cases h0 : C (cycV c k) = 0
        · have hge2 : 2 ≤ total (List.finRange 6) (fun m => if C (cycV c m) = 0 then 1 else 0) := by
            have hle : total (List.finRange 6) (fun m => if m = z1 then 1 else if m = k then 1 else 0) ≤
                total (List.finRange 6) (fun m => if C (cycV c m) = 0 then 1 else 0) := by
              apply total_le_total; intro m _
              by_cases hm1 : m = z1
              · subst hm1; simp [hCz1]
              · by_cases hm2 : m = k
                · subst hm2; simp [hm1, h0]
                · simp [hm1, hm2]
            have hsum2 : total (List.finRange 6) (fun m => if m = z1 then 1 else if m = k then 1 else 0) = 2 := by
              have hsp : (fun m : Fin 6 => if m = z1 then 1 else if m = k then 1 else 0) =
                  (fun m => (if m = z1 then 1 else 0) + (if m = k then 1 else 0)) := by
                funext m; by_cases hm1 : m = z1
                · subst hm1; simp [Ne.symm hne]
                · simp [hm1]
              rw [hsp, total_add,
                  total_ite_eq (List.nodup_finRange 6) (List.mem_finRange z1) 1,
                  total_ite_eq (List.nodup_finRange 6) (List.mem_finRange k) 1]
            omega
          omega
        · omega
      rw [hr2] at hnd2 hadj2
      have hnd2' : (cycV c v :: (cycV c u :: r2.map (cycV c))).Nodup := by
        simpa [List.map_cons] using hmap_nd (v :: u :: r2) hnd2
      have hadj2' : AdjToTarget K73Graph (cycV c u :: r2.map (cycV c)) (cycV c v) := by
        simpa [List.map_cons] using hadj2
      have hpre : 2 ≤ C (cycV c u) ∧ ∀ w ∈ r2.map (cycV c), 1 ≤ C w := by
        refine ⟨hu2, ?_⟩
        intro w hw; rcases List.mem_map.mp hw with ⟨k, hk, rfl⟩; exact hall2 k hk
      rcases occupied_chain_reach K73Graph (cycV c u :: r2.map (cycV c)) (cycV c v) hnd2' hadj2' C hpre with
        ⟨E, hr, hEv, hEoth⟩
      refine ⟨E, hr, by omega, ?_⟩
      intro w hw
      apply hEoth
      intro hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact hw (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)
      · rcases List.mem_cons.mp hm' with rfl | hm''
        · exact hw (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)
        · rcases List.mem_map.mp hm'' with ⟨k, _, rfl⟩
          exact hw (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)

/-- Helper: map `(side, a)` into `Fin 6` for `cycV c`! -/
def cycIdx : Bool → Fin 3 → Fin 6
  | false, ⟨0, _⟩ => ⟨0, by decide⟩
  | true,  ⟨1, _⟩ => ⟨1, by decide⟩
  | false, ⟨2, _⟩ => ⟨2, by decide⟩
  | true,  ⟨0, _⟩ => ⟨3, by decide⟩
  | false, ⟨1, _⟩ => ⟨4, by decide⟩
  | true,  ⟨2, _⟩ => ⟨5, by decide⟩

theorem cycV_cycIdx (c : Fin 3) (s : Bool) (a : Fin 3) : cycV c (cycIdx s a) = yVert c s a := by
  rcases a with ⟨av, hav⟩
  match s, av, hav with
  | false, 0, _ => rfl
  | false, 1, _ => rfl
  | false, 2, _ => rfl
  | true, 0, _ => rfl
  | true, 1, _ => rfl
  | true, 2, _ => rfl

/-- Helper: given a board `C` with `C (yVert c (sideAvoidI c i) a) ≥ 2`, `C (xVert a i) ≥ 1`, and `C (gVert i) ≥ 1`,
    `C` immediately solves `R0` in 3 moves (`y → x → g → R0`)! -/
private theorem win_from_y_x_g (c : Fin 3) (a : Fin 3) (i : Fin 4) (C : Board Triple7)
    (hy : 2 ≤ C (yVert c (sideAvoidI c i) a))
    (hx : 1 ≤ C (xVert a i))
    (hg : 1 ≤ C (gVert i)) :
    Solves K73Graph C R0 := by
  have h1 : K73Graph.adj (yVert c (sideAvoidI c i) a) (xVert a i) :=
    adj_y_x c (sideAvoidI c i) a i (pairHasI_sideAvoidI c i)
  have h2 : K73Graph.adj (xVert a i) (gVert i) := adj_x_g a i
  have h3 : K73Graph.adj (gVert i) R0 := adj_g_R0 i
  have hnd : ([R0, yVert c (sideAvoidI c i) a, xVert a i, gVert i]).Nodup := by
    have h : (List.finRange 3).all (fun c => (List.finRange 3).all (fun a => (List.finRange 4).all (fun i =>
        decide ([R0, yVert c (sideAvoidI c i) a, xVert a i, gVert i]).Nodup))) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp h c (List.mem_finRange c)) a (List.mem_finRange a)) i (List.mem_finRange i))
  rcases occupied_chain_reach K73Graph [yVert c (sideAvoidI c i) a, xVert a i, gVert i] R0 hnd
    ⟨h1, h2, h3⟩ C ⟨hy, by intro u hu; simp at hu; rcases hu with rfl | rfl <;> assumption⟩ with ⟨E, hr, hER, _⟩
  exact ⟨E, hr, by omega⟩

/-- Helper: pushing `y → x → g` from a single pair at `yVert c (sideAvoidI c i) a` and `1` at `xVert a i`
    adds `+1` to `gVert i` and leaves all vertices outside `{gVert i, yVert ..., xVert a i}` untouched! -/
private theorem deliver_to_g_from_y_x (c : Fin 3) (a : Fin 3) (i : Fin 4) (C : Board Triple7)
    (hy : 2 ≤ C (yVert c (sideAvoidI c i) a)) (hx : 1 ≤ C (xVert a i)) :
    ∃ E : Board Triple7, Reach K73Graph C E ∧ E (gVert i) = C (gVert i) + 1 ∧
      ∀ w, w ≠ gVert i → w ≠ yVert c (sideAvoidI c i) a → w ≠ xVert a i → E w = C w := by
  have h1 : K73Graph.adj (yVert c (sideAvoidI c i) a) (xVert a i) :=
    adj_y_x c (sideAvoidI c i) a i (pairHasI_sideAvoidI c i)
  have h2 : K73Graph.adj (xVert a i) (gVert i) := adj_x_g a i
  have hnd : ([gVert i, yVert c (sideAvoidI c i) a, xVert a i]).Nodup := by
    have h : (List.finRange 3).all (fun c => (List.finRange 3).all (fun a => (List.finRange 4).all (fun i =>
        decide ([gVert i, yVert c (sideAvoidI c i) a, xVert a i]).Nodup))) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp h c (List.mem_finRange c)) a (List.mem_finRange a)) i (List.mem_finRange i))
  rcases occupied_chain_reach K73Graph [yVert c (sideAvoidI c i) a, xVert a i] (gVert i) hnd
    ⟨h1, h2⟩ C ⟨hy, by intro u hu; simp at hu; subst hu; exact hx⟩ with ⟨E, hr, hEg, hoth⟩
  exact ⟨E, hr, hEg, fun w h1 h2 h3 => hoth w (by simp [h1, h2, h3])⟩

/-- Helper: if `two` distinct `y` vertices on the SAME side `s` of cycle `c` (`a₁ ≠ a₂`) are both `≥ 2`,
    and `zXCount C ≤ 1`, then `C` solves `R0`! -/
private theorem win_from_two_heavy_same_side (c : Fin 3) (s : Bool) (a₁ a₂ : Fin 3) (hne : a₁ ≠ a₂)
    (C : Board Triple7) (h1 : 2 ≤ C (yVert c s a₁)) (h2 : 2 ≤ C (yVert c s a₂))
    (hzx : zXCount C ≤ 1) :
    Solves K73Graph C R0 := by
  -- Find two distinct `i₁ ≠ i₂ ∈ Fin 4` with `sideAvoidI c i = s`!
  have hex2i : ∃ i₁ i₂ : Fin 4, i₁ ≠ i₂ ∧ sideAvoidI c i₁ = s ∧ sideAvoidI c i₂ = s := by
    have h : (List.finRange 3).all (fun c => [false, true].all (fun s =>
        (List.finRange 4).any (fun i₁ => (List.finRange 4).any (fun i₂ =>
          decide (i₁ ≠ i₂ ∧ sideAvoidI c i₁ = s ∧ sideAvoidI c i₂ = s))))) = true := by decide
    have hs := List.all_eq_true.mp (List.all_eq_true.mp h c (List.mem_finRange c)) s (by cases s <;> simp)
    rcases List.any_eq_true.mp hs with ⟨i₁, _, h2'⟩
    rcases List.any_eq_true.mp h2' with ⟨i₂, _, h3'⟩
    exact ⟨i₁, i₂, of_decide_eq_true h3'⟩
  rcases hex2i with ⟨i₁, i₂, hi_ne, hs1, hs2⟩
  -- Since `zXCount C ≤ 1`, at least one of `i₁, i₂` has ALL 3 `xVert a i` occupied!
  have hex_i : ∃ i : Fin 4, sideAvoidI c i = s ∧ ∀ a : Fin 3, 1 ≤ C (xVert a i) := by
    by_cases hok1 : ∀ a : Fin 3, 1 ≤ C (xVert a i₁)
    · exact ⟨i₁, hs1, hok1⟩
    · refine ⟨i₂, hs2, fun a => ?_⟩
      by_cases hpos : 1 ≤ C (xVert a i₂)
      · exact hpos
      · -- Both some `xVert a' i₁` and `xVert a i₂` are 0 → `zXCount ≥ 2`, contradiction!
        have hex1 : ∃ a' : Fin 3, C (xVert a' i₁) = 0 := by
          apply Classical.byContradiction; intro hno
          apply hok1; intro a'
          by_cases h0 : C (xVert a' i₁) = 0
          · exact absurd ⟨a', h0⟩ hno
          · omega
        rcases hex1 with ⟨a', ha'0⟩
        have ha0 : C (xVert a i₂) = 0 := by omega
        have hxv_ne : xVert a' i₁ ≠ xVert a i₂ := by
          have h : (List.finRange 3).all (fun a' => (List.finRange 3).all (fun a =>
              (List.finRange 4).all (fun i₁ => (List.finRange 4).all (fun i₂ =>
                decide (i₁ = i₂ ∨ xVert a' i₁ ≠ xVert a i₂))))) = true := by decide
          have h' := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
            (List.all_eq_true.mp h a' (List.mem_finRange a')) a (List.mem_finRange a))
            i₁ (List.mem_finRange i₁)) i₂ (List.mem_finRange i₂))
          rcases h' with h' | h'
          · exact absurd h' hi_ne
          · exact h'
        have hmem1 : xVert a' i₁ ∈ allXVerts := by
          unfold allXVerts; rw [List.mem_flatMap]
          exact ⟨a', List.mem_finRange a', List.mem_map.mpr ⟨i₁, List.mem_finRange i₁, rfl⟩⟩
        have hmem2 : xVert a i₂ ∈ allXVerts := by
          unfold allXVerts; rw [List.mem_flatMap]
          exact ⟨a, List.mem_finRange a, List.mem_map.mpr ⟨i₂, List.mem_finRange i₂, rfl⟩⟩
        have hndX : allXVerts.Nodup := by decide
        have hge2 : 2 ≤ zXCount C := by
          unfold zXCount
          have hle := total_le_total (xs := allXVerts)
            (f := fun v => (if v = xVert a' i₁ then 1 else 0) + (if v = xVert a i₂ then 1 else 0))
            (g := fun v => if C v = 0 then 1 else 0)
            (fun v _ => by
              by_cases h1' : v = xVert a' i₁
              · subst h1'; simp [ha'0, hxv_ne]
              · by_cases h2' : v = xVert a i₂
                · subst h2'; simp [h1', ha0]
                · simp [h1', h2'])
          rw [total_add, total_ite_eq hndX hmem1 1, total_ite_eq hndX hmem2 1] at hle
          exact hle
        omega
  rcases hex_i with ⟨i, hsi, hallx⟩
  subst hsi
  -- Push `y(c, sideAvoidI c i, a₁) → x(a₁, i) → g_i`, then `win_from_y_x_g` with `a₂`!
  rcases deliver_to_g_from_y_x c a₁ i C h1 (hallx a₁) with ⟨E1, hr1, hEg1, hoth1⟩
  have hneq_y : yVert c (sideAvoidI c i) a₂ ≠ yVert c (sideAvoidI c i) a₁ := by
    intro heq
    have h : (List.finRange 3).all (fun c => [false, true].all (fun s =>
        (List.finRange 3).all (fun a => (List.finRange 3).all (fun b =>
          decide (yVert c s a = yVert c s b → a = b))))) = true := by decide
    have h' := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp h c (List.mem_finRange c)) (sideAvoidI c i) (by cases sideAvoidI c i <;> simp))
      a₂ (List.mem_finRange a₂)) a₁ (List.mem_finRange a₁)) heq
    exact hne h'.symm
  have hdisj_gxy : yVert c (sideAvoidI c i) a₂ ≠ gVert i ∧ yVert c (sideAvoidI c i) a₂ ≠ xVert a₁ i ∧
      xVert a₂ i ≠ gVert i ∧ xVert a₂ i ≠ yVert c (sideAvoidI c i) a₁ ∧ xVert a₂ i ≠ xVert a₁ i := by
    have h : (List.finRange 3).all (fun c => (List.finRange 4).all (fun i =>
        (List.finRange 3).all (fun a₁ => (List.finRange 3).all (fun a₂ =>
          decide (a₁ = a₂ ∨ (yVert c (sideAvoidI c i) a₂ ≠ gVert i ∧ yVert c (sideAvoidI c i) a₂ ≠ xVert a₁ i ∧
            xVert a₂ i ≠ gVert i ∧ xVert a₂ i ≠ yVert c (sideAvoidI c i) a₁ ∧ xVert a₂ i ≠ xVert a₁ i)))))) = true := by decide
    have h' := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp h c (List.mem_finRange c)) i (List.mem_finRange i))
      a₁ (List.mem_finRange a₁)) a₂ (List.mem_finRange a₂))
    rcases h' with h' | h'
    · exact absurd h' hne
    · exact h'
  have hE1_y2 : 2 ≤ E1 (yVert c (sideAvoidI c i) a₂) := by
    rw [hoth1 _ hdisj_gxy.1 hneq_y hdisj_gxy.2.1]; exact h2
  have hE1_x2 : 1 ≤ E1 (xVert a₂ i) := by
    rw [hoth1 _ hdisj_gxy.2.2.1 hdisj_gxy.2.2.2.1 hdisj_gxy.2.2.2.2]; exact hallx a₂
  rcases win_from_y_x_g c a₂ i E1 hE1_y2 hE1_x2 (by omega) with ⟨Ef, hrf, hEf⟩
  exact ⟨Ef, reach_trans hr1 hrf, hEf⟩

/-- **Main Rooted Upper Bound:** Every 35-pebble board on `K(7, 3)` solves `R0 = {0, 1, 2}`! -/
theorem K73_rooted_upper_35 (C : Board Triple7) (hmass : mass K73Graph C = 35) :
    Solves K73Graph C R0 := by
  apply Classical.byContradiction
  intro hfail
  rcases K73_key_inequality hmass hfail with ⟨hR0, hkey⟩
  have hmd := mass_decomp_R0 C
  have hxid := xMass_identity C
  -- Helper: any single cycle's empty count is ≤ `zYCount C`!
  have hcyc_empty_le : ∀ c : Fin 3,
      total (List.finRange 6) (fun k => if C (cycV c k) = 0 then 1 else 0) ≤ zYCount C := by
    intro c
    have hsub : ∀ k : Fin 6, cycV c k ∈ allYVerts := by
      have h : (List.finRange 3).all (fun c => (List.finRange 6).all (fun k => decide (cycV c k ∈ allYVerts))) = true := by decide
      intro k; exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h c (List.mem_finRange c)) k (List.mem_finRange k))
    have hnd_cyc : (cycVerts c).Nodup := by
      have h : (List.finRange 3).all (fun c => decide (cycVerts c).Nodup) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp h c (List.mem_finRange c))
    have hndY : allYVerts.Nodup := by decide
    have hmap : total (List.finRange 6) (fun k => if C (cycV c k) = 0 then 1 else 0) =
        total (cycVerts c) (fun v => if C v = 0 then 1 else 0) := by
      unfold cycVerts
      have haux : ∀ l : List (Fin 6), total l (fun k => if C (cycV c k) = 0 then 1 else 0) =
          total (l.map (cycV c)) (fun v => if C v = 0 then 1 else 0) := by
        intro l; induction l with
        | nil => rfl
        | cons a t ih => simp [total_cons, ih]
      exact haux (List.finRange 6)
    rw [hmap]
    unfold zYCount
    have hsplit := total_filter_split allYVerts (fun v => decide (v ∈ cycVerts c)) (fun v => if C v = 0 then 1 else 0)
    have hperm : total (allYVerts.filter (fun v => decide (v ∈ cycVerts c))) (fun v => if C v = 0 then 1 else 0) =
        total (cycVerts c) (fun v => if C v = 0 then 1 else 0) := by
      have hnd_f : (allYVerts.filter (fun v => decide (v ∈ cycVerts c))).Nodup := by
        have haux : ∀ (l : List Triple7) (p : Triple7 → Bool), l.Nodup → (l.filter p).Nodup := by
          intro l p hl; induction l with
          | nil => simp
          | cons a t ih =>
            rw [List.nodup_cons] at hl; rw [List.filter_cons]
            cases p a
            · exact ih hl.2
            · simp only [↓reduceIte, List.nodup_cons]
              exact ⟨fun hm => hl.1 (List.mem_filter.mp hm).1, ih hl.2⟩
        exact haux allYVerts _ hndY
      apply total_nodup_perm_eq _ _ hnd_f hnd_cyc
      intro v; rw [List.mem_filter]; simp only [decide_eq_true_eq]
      constructor
      · exact fun h => h.2
      · intro hv
        rcases List.mem_map.mp hv with ⟨k, _, rfl⟩
        exact ⟨hsub k, hv⟩
    omega
  -- ==========================================================================
  -- CASE 1: `gMass C ≥ 1` or `eXCount C ≥ 1`!
  -- ==========================================================================
  by_cases hcase1 : 1 ≤ gMass C ∨ 1 ≤ eXCount C
  · have hzx0 : zXCount C = 0 := by omega
    have hzy0 : zYCount C = 0 := by omega
    have hallX : ∀ (a : Fin 3) (i : Fin 4), 1 ≤ C (xVert a i) := by
      intro a i
      by_cases h0 : C (xVert a i) = 0
      · have hm : xVert a i ∈ allXVerts := by
          unfold allXVerts; rw [List.mem_flatMap]
          exact ⟨a, List.mem_finRange a, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩
        have h1 := le_total_of_mem (f := fun v => if C v = 0 then 1 else 0) hm
        simp [h0] at h1; unfold zXCount at hzx0; omega
      · omega
    have hallY : ∀ (c : Fin 3) (s : Bool) (a : Fin 3), 1 ≤ C (yVert c s a) := by
      intro c s a
      by_cases h0 : C (yVert c s a) = 0
      · have hm : yVert c s a ∈ allYVerts := by
          unfold allYVerts; rw [List.mem_flatMap]
          exact ⟨c, List.mem_finRange c, List.mem_flatMap.mpr
            ⟨s, by cases s <;> simp, List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩⟩⟩
        have h1 := le_total_of_mem (f := fun v => if C v = 0 then 1 else 0) hm
        simp [h0] at h1; unfold zYCount at hzy0; omega
      · omega
    -- `Y ≥ 21 > 18`, so some `y` vertex has `≥ 2` pebbles!
    have hY_ge21 : 21 ≤ yMass C := by omega
    have hex_y2 : ∃ (c : Fin 3) (s : Bool) (a : Fin 3), 2 ≤ C (yVert c s a) := by
      have hlenY : allYVerts.length = 18 := by decide
      have hgt : allYVerts.length * 1 < total allYVerts C := by unfold yMass at hY_ge21; omega
      rcases exists_ge_of_total_gt allYVerts C 1 hgt with ⟨v, hv, hCv⟩
      unfold allYVerts at hv
      rcases List.mem_flatMap.mp hv with ⟨c, _, hv1⟩
      rcases List.mem_flatMap.mp hv1 with ⟨s, _, hv2⟩
      rcases List.mem_map.mp hv2 with ⟨a, _, rfl⟩
      exact ⟨c, s, a, hCv⟩
    rcases hex_y2 with ⟨c0, s0, a0, hy0⟩
    -- Produce a reachable board `C₁` where some `i : Fin 4` has `1 ≤ C₁ (gVert i)`, some `a1 : Fin 3` has `1 ≤ C₁ (xVert a1 i)`,
    -- AND `C₁` equals `C` on ALL `y` vertices!
    have hex_ready : ∃ (C₁ : Board Triple7) (i : Fin 4) (a1 : Fin 3),
        Reach K73Graph C C₁ ∧ 1 ≤ C₁ (gVert i) ∧ 1 ≤ C₁ (xVert a1 i) ∧
        ∀ v ∈ allYVerts, C₁ v = C v := by
      rcases hcase1 with hg1 | he1
      · -- Some `g_i` has `≥ 1`
        have hex_g : ∃ i : Fin 4, 1 ≤ C (gVert i) := by
          have hgt : allGVerts.length * 0 < total allGVerts C := by unfold gMass at hg1; omega
          rcases exists_ge_of_total_gt allGVerts C 0 hgt with ⟨v, hv, hCv⟩
          rcases List.mem_map.mp hv with ⟨i, _, rfl⟩
          exact ⟨i, hCv⟩
        rcases hex_g with ⟨i, hgi⟩
        exact ⟨C, i, ⟨0, by decide⟩, .refl C, hgi, hallX ⟨0, by decide⟩ i, fun _ _ => rfl⟩
      · -- Some `x_{a_e, i}` has `≥ 2`! Push 1 pebble `x_{a_e, i} → g_i` and pick `a1 ≠ a_e`!
        have hex_x2 : ∃ (a_e : Fin 3) (i : Fin 4), 2 ≤ C (xVert a_e i) := by
          have hgt : allXVerts.length * 0 < total allXVerts (fun v => C v - 1) := by unfold eXCount at he1; omega
          rcases exists_ge_of_total_gt allXVerts (fun v => C v - 1) 0 hgt with ⟨v, hv, hCv⟩
          unfold allXVerts at hv
          rcases List.mem_flatMap.mp hv with ⟨a_e, _, hv1⟩
          rcases List.mem_map.mp hv1 with ⟨i, _, rfl⟩
          exact ⟨a_e, i, by omega⟩
        rcases hex_x2 with ⟨a_e, i, hx2⟩
        let a1 : Fin 3 := ⟨(a_e.val + 1) % 3, by omega⟩
        have hne_a : a1 ≠ a_e := by intro h; have := congrArg Fin.val h; dsimp only [a1] at this; omega
        have hstep : Step K73Graph C (fun w => if w = xVert a_e i then C (xVert a_e i) - 2
            else if w = gVert i then C (gVert i) + 1 else C w) := by
          have hne_xg : xVert a_e i ≠ gVert i := fun h => K73Graph.irrefl _ (h ▸ adj_x_g a_e i)
          exact ⟨xVert a_e i, gVert i, adj_x_g a_e i, hx2, by simp; omega, by simp [Ne.symm hne_xg],
            fun w h1 h2 => by simp [h1, h2]⟩
        refine ⟨_, i, a1, reach_step hstep, ?_, ?_, ?_⟩
        · have hne_xg : xVert a_e i ≠ gVert i := fun h => K73Graph.irrefl _ (h ▸ adj_x_g a_e i)
          simp [Ne.symm hne_xg]
        · have hdisj : xVert a1 i ≠ xVert a_e i ∧ xVert a1 i ≠ gVert i := by
            have h : (List.finRange 3).all (fun a => (List.finRange 3).all (fun b => (List.finRange 4).all (fun i =>
                decide (a = b ∨ (xVert a i ≠ xVert b i ∧ xVert a i ≠ gVert i))))) = true := by decide
            rcases of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
              (List.all_eq_true.mp h a1 (List.mem_finRange a1)) a_e (List.mem_finRange a_e))
              i (List.mem_finRange i)) with h' | h'
            · exact absurd h' hne_a
            · exact h'
          simp [hdisj.1, hdisj.2]; exact hallX a1 i
        · intro v hv
          have hdisj : v ≠ xVert a_e i ∧ v ≠ gVert i := by
            have h : allYVerts.all (fun v => (List.finRange 3).all (fun a => (List.finRange 4).all (fun i =>
                decide (v ≠ xVert a i ∧ v ≠ gVert i)))) = true := by decide
            exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
              (List.all_eq_true.mp h v hv) a_e (List.mem_finRange a_e)) i (List.mem_finRange i))
          simp [hdisj.1, hdisj.2]
    rcases hex_ready with ⟨C₁, i, a1, hr1, hg1, hx1, hC1Y⟩
    -- Route `y(c0, s0, a0)` inside cycle `c0` to `y(c0, sideAvoidI c0 i, a1)` (raising it to `≥ 2`), then win!
    have hmem_y : ∀ k : Fin 6, cycV c0 k ∈ allYVerts := by
      have h : (List.finRange 3).all (fun c => (List.finRange 6).all (fun k => decide (cycV c k ∈ allYVerts))) = true := by decide
      intro k; exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h c0 (List.mem_finRange c0)) k (List.mem_finRange k))
    have hC1_u : 2 ≤ C₁ (cycV c0 (cycIdx s0 a0)) := by
      rw [hC1Y _ (hmem_y _), cycV_cycIdx]; exact hy0
    have hC1_v : 1 ≤ C₁ (cycV c0 (cycIdx (sideAvoidI c0 i) a1)) := by
      rw [hC1Y _ (hmem_y _), cycV_cycIdx]; exact hallY c0 (sideAvoidI c0 i) a1
    have hC1_at1 : total (List.finRange 6) (fun k => if C₁ (cycV c0 k) = 0 then 1 else 0) ≤ 1 := by
      have hc : total (List.finRange 6) (fun k => if C₁ (cycV c0 k) = 0 then 1 else 0) =
          total (List.finRange 6) (fun k => if C (cycV c0 k) = 0 then 1 else 0) :=
        total_congr (fun k _ => by rw [hC1Y _ (hmem_y k)])
      rw [hc]; have := hcyc_empty_le c0; omega
    rcases cycle6_route_to_pair c0 (cycIdx s0 a0) (cycIdx (sideAvoidI c0 i) a1) C₁ hC1_u hC1_v hC1_at1 with
      ⟨E2, hr2, hE2y, hE2oth⟩
    rw [cycV_cycIdx] at hE2y
    have hgx_not_cyc : gVert i ∉ cycVerts c0 ∧ xVert a1 i ∉ cycVerts c0 := by
      have h : (List.finRange 3).all (fun c => (List.finRange 4).all (fun i => (List.finRange 3).all (fun a =>
          decide (gVert i ∉ cycVerts c ∧ xVert a i ∉ cycVerts c)))) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
        (List.all_eq_true.mp h c0 (List.mem_finRange c0)) i (List.mem_finRange i)) a1 (List.mem_finRange a1))
    have hE2g : 1 ≤ E2 (gVert i) := by rw [hE2oth _ hgx_not_cyc.1]; exact hg1
    have hE2x : 1 ≤ E2 (xVert a1 i) := by rw [hE2oth _ hgx_not_cyc.2]; exact hx1
    rcases win_from_y_x_g c0 a1 i E2 hE2y hE2x hE2g with ⟨Ef, hrf, hEf⟩
    exact hfail ⟨Ef, reach_trans (reach_trans hr1 hr2) hrf, hEf⟩
  -- ==========================================================================
  -- CASE 2: `gMass C = 0` and `eXCount C = 0`! (`zX + zY ≤ 1`, `Y = 23 + zX ≥ 23`)
  -- ==========================================================================
  · have hg0 : gMass C = 0 := by omega
    have he0 : eXCount C = 0 := by omega
    have hzxzy : zXCount C + zYCount C ≤ 1 := by omega
    have hY_ge23 : 23 ≤ yMass C := by omega
    -- Subcase 2a: Heavy `y` vertices in TWO DIFFERENT cycles `c₁ ≠ c₂`!
    by_cases htwo_cyc : ∃ (c₁ c₂ : Fin 3) (s₁ s₂ : Bool) (a₁ a₂ : Fin 3),
        c₁ ≠ c₂ ∧ 2 ≤ C (yVert c₁ s₁ a₁) ∧ 2 ≤ C (yVert c₂ s₂ a₂)
    · rcases htwo_cyc with ⟨c₁, c₂, s₁, s₂, a₁, a₂, hc_ne, hhy1, hhy2⟩
      -- Since `zXCount C ≤ 1`, pick `i : Fin 4` with ALL 3 `xVert a i` occupied!
      have hex_i : ∃ i : Fin 4, ∀ a : Fin 3, 1 ≤ C (xVert a i) := by
        let i0 : Fin 4 := ⟨0, by decide⟩
        let i1 : Fin 4 := ⟨1, by decide⟩
        by_cases h0 : ∀ a : Fin 3, 1 ≤ C (xVert a i0)
        · exact ⟨i0, h0⟩
        · refine ⟨i1, fun a => ?_⟩
          by_cases hpos : 1 ≤ C (xVert a i1)
          · exact hpos
          · have hex0 : ∃ a' : Fin 3, C (xVert a' i0) = 0 := by
              apply Classical.byContradiction; intro hno; apply h0; intro a'
              by_cases hz : C (xVert a' i0) = 0
              · exact absurd ⟨a', hz⟩ hno
              · omega
            rcases hex0 with ⟨a', ha'0⟩
            have hne_x : xVert a' i0 ≠ xVert a i1 := by
              have h : (List.finRange 3).all (fun a' => (List.finRange 3).all (fun a =>
                  decide (xVert a' i0 ≠ xVert a i1))) = true := by decide
              exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h a' (List.mem_finRange a')) a (List.mem_finRange a))
            have hndX : allXVerts.Nodup := by decide
            have hge2 : 2 ≤ zXCount C := by
              unfold zXCount
              have hm1 : xVert a' i0 ∈ allXVerts := by
                unfold allXVerts; rw [List.mem_flatMap]
                exact ⟨a', List.mem_finRange a', List.mem_map.mpr ⟨i0, List.mem_finRange i0, rfl⟩⟩
              have hm2 : xVert a i1 ∈ allXVerts := by
                unfold allXVerts; rw [List.mem_flatMap]
                exact ⟨a, List.mem_finRange a, List.mem_map.mpr ⟨i1, List.mem_finRange i1, rfl⟩⟩
              have hle := total_le_total (xs := allXVerts)
                (f := fun v => (if v = xVert a' i0 then 1 else 0) + (if v = xVert a i1 then 1 else 0))
                (g := fun v => if C v = 0 then 1 else 0)
                (fun v _ => by
                  by_cases h1 : v = xVert a' i0
                  · subst h1; simp [ha'0, hne_x]
                  · by_cases h2 : v = xVert a i1
                    · subst h2; simp [h1, show C (xVert a i1) = 0 by omega]
                    · simp [h1, h2])
              rw [total_add, total_ite_eq hndX hm1 1, total_ite_eq hndX hm2 1] at hle
              exact hle
            omega
      rcases hex_i with ⟨i, hallx⟩
      -- Since `zYCount C ≤ 1`, pick `b₁ ≠ b₂ ∈ Fin 3` with `yVert c₁ (sideAvoidI c₁ i) b₁ ≥ 1` and `yVert c₂ (sideAvoidI c₂ i) b₂ ≥ 1`!
      have hex_b : ∃ b₁ b₂ : Fin 3, b₁ ≠ b₂ ∧
          1 ≤ C (yVert c₁ (sideAvoidI c₁ i) b₁) ∧ 1 ≤ C (yVert c₂ (sideAvoidI c₂ i) b₂) := by
        -- Among the 3 disjoint pairs `(0, 1)`, `(1, 2)`, `(2, 0)`, at most ONE of the 6 vertices can be 0!
        have hdisj_y : ∀ (c' c'' : Fin 3) (s' s'' : Bool) (x' x'' : Fin 3),
            (c' ≠ c'' ∨ x' ≠ x'') → yVert c' s' x' ≠ yVert c'' s'' x'' := by
          have h : (List.finRange 3).all (fun c' => (List.finRange 3).all (fun c'' =>
              [false, true].all (fun s' => [false, true].all (fun s'' =>
                (List.finRange 3).all (fun x' => (List.finRange 3).all (fun x'' =>
                  decide ((c' = c'' ∧ x' = x'') ∨ yVert c' s' x' ≠ yVert c'' s'' x''))))))) = true := by decide
          intro c' c'' s' s'' x' x'' hor
          have h' := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
            (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h c' (List.mem_finRange c'))
            c'' (List.mem_finRange c'')) s' (by cases s' <;> simp)) s'' (by cases s'' <;> simp))
            x' (List.mem_finRange x')) x'' (List.mem_finRange x''))
          rcases h' with ⟨rfl, rfl⟩ | hne'
          · rcases hor with hne | hne <;> exact absurd rfl hne
          · exact hne'
        have hndY : allYVerts.Nodup := by decide
        have hno_two_zero : ∀ u v : Triple7, u ∈ allYVerts → v ∈ allYVerts → u ≠ v → C u = 0 → C v = 0 → False := by
          intro u v hu hv hne hCu hCv
          have hle := total_le_total (xs := allYVerts)
            (f := fun w => (if w = u then 1 else 0) + (if w = v then 1 else 0))
            (g := fun w => if C w = 0 then 1 else 0)
            (fun w _ => by
              by_cases h1 : w = u
              · subst h1; simp [hCu, hne]
              · by_cases h2 : w = v
                · subst h2; simp [h1, hCv]
                · simp [h1, h2])
          rw [total_add, total_ite_eq hndY hu 1, total_ite_eq hndY hv 1] at hle
          unfold zYCount at hzxzy; omega
        have hmemY : ∀ c s b, yVert c s b ∈ allYVerts := by
          intro c s b; unfold allYVerts; rw [List.mem_flatMap]
          exact ⟨c, List.mem_finRange c, List.mem_flatMap.mpr
            ⟨s, by cases s <;> simp, List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩⟩⟩
        let f0 : Fin 3 := ⟨0, by decide⟩; let f1 : Fin 3 := ⟨1, by decide⟩; let f2 : Fin 3 := ⟨2, by decide⟩
        by_cases p01 : 1 ≤ C (yVert c₁ (sideAvoidI c₁ i) f0) ∧ 1 ≤ C (yVert c₂ (sideAvoidI c₂ i) f1)
        · exact ⟨f0, f1, by decide, p01.1, p01.2⟩
        · by_cases p12 : 1 ≤ C (yVert c₁ (sideAvoidI c₁ i) f1) ∧ 1 ≤ C (yVert c₂ (sideAvoidI c₂ i) f2)
          · exact ⟨f1, f2, by decide, p12.1, p12.2⟩
          · -- One of `(c1, 0), (c2, 1)` is 0 AND one of `(c1, 1), (c2, 2)` is 0 — all 4 vertices are pairwise distinct!
            have h01 : C (yVert c₁ (sideAvoidI c₁ i) f0) = 0 ∨ C (yVert c₂ (sideAvoidI c₂ i) f1) = 0 := by
              by_cases h1 : C (yVert c₁ (sideAvoidI c₁ i) f0) = 0
              · exact Or.inl h1
              · by_cases h2 : C (yVert c₂ (sideAvoidI c₂ i) f1) = 0
                · exact Or.inr h2
                · exact absurd ⟨by omega, by omega⟩ p01
            have h12 : C (yVert c₁ (sideAvoidI c₁ i) f1) = 0 ∨ C (yVert c₂ (sideAvoidI c₂ i) f2) = 0 := by
              by_cases h1 : C (yVert c₁ (sideAvoidI c₁ i) f1) = 0
              · exact Or.inl h1
              · by_cases h2 : C (yVert c₂ (sideAvoidI c₂ i) f2) = 0
                · exact Or.inr h2
                · exact absurd ⟨by omega, by omega⟩ p12
            rcases h01 with hA | hA <;> rcases h12 with hB | hB
            · exact absurd hB (hno_two_zero _ _ (hmemY _ _ _) (hmemY _ _ _) (hdisj_y _ _ _ _ _ _ (Or.inr (by decide))) hA)
            · exact absurd hB (hno_two_zero _ _ (hmemY _ _ _) (hmemY _ _ _) (hdisj_y _ _ _ _ _ _ (Or.inl hc_ne)) hA)
            · exact absurd hB (hno_two_zero _ _ (hmemY _ _ _) (hmemY _ _ _) (hdisj_y _ _ _ _ _ _ (Or.inl hc_ne.symm)) hA)
            · exact absurd hB (hno_two_zero _ _ (hmemY _ _ _) (hmemY _ _ _) (hdisj_y _ _ _ _ _ _ (Or.inr (by decide))) hA)
      rcases hex_b with ⟨b₁, b₂, hb_ne, hyb1, hyb2⟩
      -- Route cycle `c₁` to `b₁`, push `y → x(b₁, i) → g_i`; then route cycle `c₂` (untouched!) to `b₂`, and win!
      have hat1_c1 : total (List.finRange 6) (fun k => if C (cycV c₁ k) = 0 then 1 else 0) ≤ 1 :=
        Nat.le_trans (hcyc_empty_le c₁) (by omega)
      rcases cycle6_route_to_pair c₁ (cycIdx s₁ a₁) (cycIdx (sideAvoidI c₁ i) b₁) C
          (by rw [cycV_cycIdx]; exact hhy1) (by rw [cycV_cycIdx]; exact hyb1) hat1_c1 with
        ⟨E1, hr1, hE1y1, hE1oth⟩
      rw [cycV_cycIdx] at hE1y1
      have hdisj_c1 : ∀ (k : Fin 6), cycV c₂ k ∉ cycVerts c₁ := by
        have h : (List.finRange 3).all (fun c₁ => (List.finRange 3).all (fun c₂ => (List.finRange 6).all (fun k =>
            decide (c₁ = c₂ ∨ cycV c₂ k ∉ cycVerts c₁)))) = true := by decide
        intro k
        rcases of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
          (List.all_eq_true.mp h c₁ (List.mem_finRange c₁)) c₂ (List.mem_finRange c₂)) k (List.mem_finRange k)) with h' | h'
        · exact absurd h' hc_ne
        · exact h'
      have hx_not_c1 : ∀ a : Fin 3, xVert a i ∉ cycVerts c₁ := by
        have h : (List.finRange 3).all (fun c => (List.finRange 4).all (fun i => (List.finRange 3).all (fun a =>
            decide (xVert a i ∉ cycVerts c)))) = true := by decide
        intro a; exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
          (List.all_eq_true.mp h c₁ (List.mem_finRange c₁)) i (List.mem_finRange i)) a (List.mem_finRange a))
      rcases deliver_to_g_from_y_x c₁ b₁ i E1 hE1y1 (by rw [hE1oth _ (hx_not_c1 b₁)]; exact hallx b₁) with
        ⟨E2, hr2, hE2g, hE2oth⟩
      -- Cycle `c₂` is STILL completely equal to `C` in `E2`!
      have hE2_c2 : ∀ k : Fin 6, E2 (cycV c₂ k) = C (cycV c₂ k) := by
        intro k
        have hne3 : cycV c₂ k ≠ gVert i ∧ cycV c₂ k ≠ yVert c₁ (sideAvoidI c₁ i) b₁ ∧ cycV c₂ k ≠ xVert b₁ i := by
          have h : (List.finRange 3).all (fun c₁ => (List.finRange 3).all (fun c₂ =>
              (List.finRange 4).all (fun i => (List.finRange 3).all (fun b => (List.finRange 6).all (fun k =>
                decide (c₁ = c₂ ∨ (cycV c₂ k ≠ gVert i ∧ cycV c₂ k ≠ yVert c₁ (sideAvoidI c₁ i) b ∧ cycV c₂ k ≠ xVert b i))))))) = true := by decide
          rcases of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
            (List.all_eq_true.mp (List.all_eq_true.mp h c₁ (List.mem_finRange c₁)) c₂ (List.mem_finRange c₂))
            i (List.mem_finRange i)) b₁ (List.mem_finRange b₁)) k (List.mem_finRange k)) with h' | h'
          · exact absurd h' hc_ne
          · exact h'
        rw [hE2oth _ hne3.1 hne3.2.1 hne3.2.2, hE1oth _ (hdisj_c1 k)]
      have hE2_x2 : 1 ≤ E2 (xVert b₂ i) := by
        have hne3 : xVert b₂ i ≠ gVert i ∧ xVert b₂ i ≠ yVert c₁ (sideAvoidI c₁ i) b₁ ∧ xVert b₂ i ≠ xVert b₁ i := by
          have h : (List.finRange 3).all (fun c₁ => (List.finRange 4).all (fun i =>
              (List.finRange 3).all (fun b₁ => (List.finRange 3).all (fun b₂ =>
                decide (b₁ = b₂ ∨ (xVert b₂ i ≠ gVert i ∧ xVert b₂ i ≠ yVert c₁ (sideAvoidI c₁ i) b₁ ∧ xVert b₂ i ≠ xVert b₁ i)))))) = true := by decide
          rcases of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
            (List.all_eq_true.mp h c₁ (List.mem_finRange c₁)) i (List.mem_finRange i))
            b₁ (List.mem_finRange b₁)) b₂ (List.mem_finRange b₂)) with h' | h'
          · exact absurd h' hb_ne
          · exact h'
        rw [hE2oth _ hne3.1 hne3.2.1 hne3.2.2, hE1oth _ (hx_not_c1 b₂)]; exact hallx b₂
      have hat1_c2 : total (List.finRange 6) (fun k => if E2 (cycV c₂ k) = 0 then 1 else 0) ≤ 1 := by
        have hc := total_congr (xs := List.finRange 6)
          (f := fun k => if E2 (cycV c₂ k) = 0 then 1 else 0)
          (g := fun k => if C (cycV c₂ k) = 0 then 1 else 0)
          (fun k _ => by rw [hE2_c2 k])
        rw [hc]; exact Nat.le_trans (hcyc_empty_le c₂) (by omega)
      rcases cycle6_route_to_pair c₂ (cycIdx s₂ a₂) (cycIdx (sideAvoidI c₂ i) b₂) E2
          (by rw [hE2_c2, cycV_cycIdx]; exact hhy2) (by rw [hE2_c2, cycV_cycIdx]; exact hyb2) hat1_c2 with
        ⟨E3, hr3, hE3y2, hE3oth⟩
      rw [cycV_cycIdx] at hE3y2
      have hgx_not_c2 : gVert i ∉ cycVerts c₂ ∧ xVert b₂ i ∉ cycVerts c₂ := by
        have h : (List.finRange 3).all (fun c => (List.finRange 4).all (fun i => (List.finRange 3).all (fun a =>
            decide (gVert i ∉ cycVerts c ∧ xVert a i ∉ cycVerts c)))) = true := by decide
        exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
          (List.all_eq_true.mp h c₂ (List.mem_finRange c₂)) i (List.mem_finRange i)) b₂ (List.mem_finRange b₂))
      rcases win_from_y_x_g c₂ b₂ i E3 hE3y2
          (by rw [hE3oth _ hgx_not_c2.2]; exact hE2_x2)
          (by rw [hE3oth _ hgx_not_c2.1]; omega) with ⟨Ef, hrf, hEf⟩
      exact hfail ⟨Ef, reach_trans (reach_trans (reach_trans hr1 hr2) hr3) hrf, hEf⟩
    -- All heavy `y` vertices lie in ONE cycle `c0`!
    · -- First find at least one heavy `y` vertex (exists since `Y ≥ 23 > 18`).
      have hex_h1 : ∃ (c0 : Fin 3) (s0 : Bool) (a0 : Fin 3), 2 ≤ C (yVert c0 s0 a0) := by
        have hlenY : allYVerts.length = 18 := by decide
        have hgt : allYVerts.length * 1 < total allYVerts C := by unfold yMass at hY_ge23; omega
        rcases exists_ge_of_total_gt allYVerts C 1 hgt with ⟨v, hv, hCv⟩
        unfold allYVerts at hv
        rcases List.mem_flatMap.mp hv with ⟨c, _, hv1⟩
        rcases List.mem_flatMap.mp hv1 with ⟨s, _, hv2⟩
        rcases List.mem_map.mp hv2 with ⟨a, _, rfl⟩
        exact ⟨c, s, a, hCv⟩
      rcases hex_h1 with ⟨c0, s0, a0, hhy0⟩
      -- Subcase 2b: some side `s` of `c0` has two distinct heavy vertices!
      by_cases htwo_same : ∃ (s : Bool) (a₁ a₂ : Fin 3), a₁ ≠ a₂ ∧ 2 ≤ C (yVert c0 s a₁) ∧ 2 ≤ C (yVert c0 s a₂)
      · rcases htwo_same with ⟨s, a₁, a₂, hne, h1, h2⟩
        exact hfail (win_from_two_heavy_same_side c0 s a₁ a₂ hne C h1 h2 (by omega))
      -- Subcase 2c: there is a heavy vertex `a₂` on the OPPOSITE side `!s0` of `c0`!
      · by_cases hopp : ∃ a₂ : Fin 3, 2 ≤ C (yVert c0 (!s0) a₂)
        · rcases hopp with ⟨a₂, hhy2⟩
          -- Pick `a₃ : Fin 3` distinct from BOTH `a0` and `a₂`!
          have hex_a3 : ∃ a₃ : Fin 3, a₃ ≠ a0 ∧ a₃ ≠ a₂ := by
            have h : (List.finRange 3).all (fun x => (List.finRange 3).all (fun y =>
                (List.finRange 3).any (fun z => decide (z ≠ x ∧ z ≠ y)))) = true := by decide
            have h' := List.all_eq_true.mp (List.all_eq_true.mp h a0 (List.mem_finRange a0)) a₂ (List.mem_finRange a₂)
            rcases List.any_eq_true.mp h' with ⟨z, _, hz⟩
            exact ⟨z, of_decide_eq_true hz⟩
          rcases hex_a3 with ⟨a₃, hne30, hne32⟩
          -- At least one of `yVert c0 s0 a₃` and `yVert c0 (!s0) a₃` is occupied (since `zYCount C ≤ 1`)!
          have hor_occ : 1 ≤ C (yVert c0 s0 a₃) ∨ 1 ≤ C (yVert c0 (!s0) a₃) := by
            by_cases h1 : 1 ≤ C (yVert c0 s0 a₃)
            · exact Or.inl h1
            · by_cases h2 : 1 ≤ C (yVert c0 (!s0) a₃)
              · exact Or.inr h2
              · have hne_v : yVert c0 s0 a₃ ≠ yVert c0 (!s0) a₃ := by
                  have h : (List.finRange 3).all (fun c => [false, true].all (fun s => (List.finRange 3).all (fun a =>
                      decide (yVert c s a ≠ yVert c (!s) a)))) = true := by decide
                  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
                    (List.all_eq_true.mp h c0 (List.mem_finRange c0)) s0 (by cases s0 <;> simp)) a₃ (List.mem_finRange a₃))
                have hndY : allYVerts.Nodup := by decide
                have hm1 : yVert c0 s0 a₃ ∈ allYVerts := by
                  unfold allYVerts; rw [List.mem_flatMap]
                  exact ⟨c0, List.mem_finRange c0, List.mem_flatMap.mpr
                    ⟨s0, by cases s0 <;> simp, List.mem_map.mpr ⟨a₃, List.mem_finRange a₃, rfl⟩⟩⟩
                have hm2 : yVert c0 (!s0) a₃ ∈ allYVerts := by
                  unfold allYVerts; rw [List.mem_flatMap]
                  exact ⟨c0, List.mem_finRange c0, List.mem_flatMap.mpr
                    ⟨!s0, by cases s0 <;> simp, List.mem_map.mpr ⟨a₃, List.mem_finRange a₃, rfl⟩⟩⟩
                have hle := total_le_total (xs := allYVerts)
                  (f := fun w => (if w = yVert c0 s0 a₃ then 1 else 0) + (if w = yVert c0 (!s0) a₃ then 1 else 0))
                  (g := fun w => if C w = 0 then 1 else 0)
                  (fun w _ => by
                    by_cases e1 : w = yVert c0 s0 a₃
                    · subst e1; simp [show C (yVert c0 s0 a₃) = 0 by omega, hne_v]
                    · by_cases e2 : w = yVert c0 (!s0) a₃
                      · subst e2; simp [e1, show C (yVert c0 (!s0) a₃) = 0 by omega]
                      · simp [e1, e2])
                rw [total_add, total_ite_eq hndY hm1 1, total_ite_eq hndY hm2 1] at hle
                unfold zYCount at hzxzy; omega
          rcases hor_occ with hocc_s0 | hocc_ns0
          · -- Move `y(c0, !s0, a₂) → y(c0, s0, a₃)` (`a₂ ≠ a₃`), creating two heavy (`a0` and `a₃`) on side `s0`!
            have hadj_mv : K73Graph.adj (yVert c0 (!s0) a₂) (yVert c0 s0 a₃) := by
              have := adj_y_cycle c0 (!s0) a₂ a₃ hne32.symm
              simpa [Bool.not_not] using this
            let C₁ : Board Triple7 := fun w =>
              if w = yVert c0 (!s0) a₂ then C (yVert c0 (!s0) a₂) - 2
              else if w = yVert c0 s0 a₃ then C (yVert c0 s0 a₃) + 1 else C w
            have hne_mv : yVert c0 (!s0) a₂ ≠ yVert c0 s0 a₃ := fun h => K73Graph.irrefl _ (h ▸ hadj_mv)
            have hs : Step K73Graph C C₁ :=
              ⟨_, _, hadj_mv, hhy2, by simp [C₁]; omega, by simp [C₁, Ne.symm hne_mv],
                fun w h1 h2 => by simp [C₁, h1, h2]⟩
            have hne_0 : yVert c0 s0 a0 ≠ yVert c0 (!s0) a₂ := by
              have h : (List.finRange 3).all (fun c => [false, true].all (fun s =>
                  (List.finRange 3).all (fun a => (List.finRange 3).all (fun b =>
                    decide (yVert c s a ≠ yVert c (!s) b))))) = true := by decide
              exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
                (List.all_eq_true.mp h c0 (List.mem_finRange c0)) s0 (by cases s0 <;> simp))
                a0 (List.mem_finRange a0)) a₂ (List.mem_finRange a₂))
            have hC1_a0 : 2 ≤ C₁ (yVert c0 s0 a0) := by
              have hne_03 : yVert c0 s0 a0 ≠ yVert c0 s0 a₃ := by
                have h : (List.finRange 3).all (fun c => [false, true].all (fun s =>
                    (List.finRange 3).all (fun a => (List.finRange 3).all (fun b =>
                      decide (a = b ∨ yVert c s a ≠ yVert c s b))))) = true := by decide
                rcases of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
                  (List.all_eq_true.mp h c0 (List.mem_finRange c0)) s0 (by cases s0 <;> simp))
                  a0 (List.mem_finRange a0)) a₃ (List.mem_finRange a₃)) with h' | h'
                · exact absurd h'.symm hne30
                · exact h'
              simp [C₁, hne_0, hne_03]; exact hhy0
            have hC1_a3 : 2 ≤ C₁ (yVert c0 s0 a₃) := by simp [C₁, Ne.symm hne_mv]; omega
            have hC1_zx : zXCount C₁ = zXCount C := by
              unfold zXCount; apply total_congr; intro v hv
              have hne_x : v ≠ yVert c0 (!s0) a₂ ∧ v ≠ yVert c0 s0 a₃ := by
                have h : allXVerts.all (fun v => (List.finRange 3).all (fun c => [false, true].all (fun s =>
                    (List.finRange 3).all (fun a => decide (v ≠ yVert c s a))))) = true := by decide
                exact ⟨of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
                  (List.all_eq_true.mp h v hv) c0 (List.mem_finRange c0)) (!s0) (by cases s0 <;> simp)) a₂ (List.mem_finRange a₂)),
                  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
                  (List.all_eq_true.mp h v hv) c0 (List.mem_finRange c0)) s0 (by cases s0 <;> simp)) a₃ (List.mem_finRange a₃))⟩
              simp [C₁, hne_x.1, hne_x.2]
            rcases win_from_two_heavy_same_side c0 s0 a0 a₃ hne30.symm C₁ hC1_a0 hC1_a3 (by omega) with ⟨Ef, hrf, hEf⟩
            exact hfail ⟨Ef, reach_head hs hrf, hEf⟩
          · -- Move `y(c0, s0, a0) → y(c0, !s0, a₃)` (`a0 ≠ a₃`), creating two heavy (`a₂` and `a₃`) on side `!s0`!
            have hadj_mv : K73Graph.adj (yVert c0 s0 a0) (yVert c0 (!s0) a₃) :=
              adj_y_cycle c0 s0 a0 a₃ hne30.symm
            let C₁ : Board Triple7 := fun w =>
              if w = yVert c0 s0 a0 then C (yVert c0 s0 a0) - 2
              else if w = yVert c0 (!s0) a₃ then C (yVert c0 (!s0) a₃) + 1 else C w
            have hne_mv : yVert c0 s0 a0 ≠ yVert c0 (!s0) a₃ := fun h => K73Graph.irrefl _ (h ▸ hadj_mv)
            have hs : Step K73Graph C C₁ :=
              ⟨_, _, hadj_mv, hhy0, by simp [C₁]; omega, by simp [C₁, Ne.symm hne_mv],
                fun w h1 h2 => by simp [C₁, h1, h2]⟩
            have hne_2 : yVert c0 (!s0) a₂ ≠ yVert c0 s0 a0 := by
              have h : (List.finRange 3).all (fun c => [false, true].all (fun s =>
                  (List.finRange 3).all (fun a => (List.finRange 3).all (fun b =>
                    decide (yVert c (!s) a ≠ yVert c s b))))) = true := by decide
              exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
                (List.all_eq_true.mp h c0 (List.mem_finRange c0)) s0 (by cases s0 <;> simp))
                a₂ (List.mem_finRange a₂)) a0 (List.mem_finRange a0))
            have hC1_a2 : 2 ≤ C₁ (yVert c0 (!s0) a₂) := by
              have hne_23 : yVert c0 (!s0) a₂ ≠ yVert c0 (!s0) a₃ := by
                have h : (List.finRange 3).all (fun c => [false, true].all (fun s =>
                    (List.finRange 3).all (fun a => (List.finRange 3).all (fun b =>
                      decide (a = b ∨ yVert c s a ≠ yVert c s b))))) = true := by decide
                rcases of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
                  (List.all_eq_true.mp h c0 (List.mem_finRange c0)) (!s0) (by cases s0 <;> simp))
                  a₂ (List.mem_finRange a₂)) a₃ (List.mem_finRange a₃)) with h' | h'
                · exact absurd h'.symm hne32
                · exact h'
              simp [C₁, hne_2, hne_23]; exact hhy2
            have hC1_a3 : 2 ≤ C₁ (yVert c0 (!s0) a₃) := by simp [C₁, Ne.symm hne_mv]; omega
            have hC1_zx : zXCount C₁ = zXCount C := by
              unfold zXCount; apply total_congr; intro v hv
              have hne_x : v ≠ yVert c0 s0 a0 ∧ v ≠ yVert c0 (!s0) a₃ := by
                have h : allXVerts.all (fun v => (List.finRange 3).all (fun c => [false, true].all (fun s =>
                    (List.finRange 3).all (fun a => decide (v ≠ yVert c s a))))) = true := by decide
                exact ⟨of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
                  (List.all_eq_true.mp h v hv) c0 (List.mem_finRange c0)) s0 (by cases s0 <;> simp)) a0 (List.mem_finRange a0)),
                  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
                  (List.all_eq_true.mp h v hv) c0 (List.mem_finRange c0)) (!s0) (by cases s0 <;> simp)) a₃ (List.mem_finRange a₃))⟩
              simp [C₁, hne_x.1, hne_x.2]
            rcases win_from_two_heavy_same_side c0 (!s0) a₂ a₃ hne32.symm C₁ hC1_a2 hC1_a3 (by omega) with ⟨Ef, hrf, hEf⟩
            exact hfail ⟨Ef, reach_head hs hrf, hEf⟩
        -- Subcase 2d: `yVert c0 s0 a0` is the UNIQUE heavy `y` vertex in the entire graph!
        -- Therefore `C (yVert c0 s0 a0) ≥ Y - 17 ≥ 6`!
        · have hall_other_le1 : ∀ v ∈ allYVerts, v ≠ yVert c0 s0 a0 → C v ≤ 1 := by
            intro v hv hne
            unfold allYVerts at hv
            rcases List.mem_flatMap.mp hv with ⟨c, _, hv1⟩
            rcases List.mem_flatMap.mp hv1 with ⟨s, _, hv2⟩
            rcases List.mem_map.mp hv2 with ⟨a, _, rfl⟩
            by_cases hle : C (yVert c s a) ≤ 1
            · exact hle
            · by_cases hcc : c = c0
              · subst hcc
                by_cases hss : s = s0
                · subst hss
                  have haa : a ≠ a0 := fun h => hne (by subst h; rfl)
                  exact absurd ⟨s, a, a0, haa, by omega, hhy0⟩ htwo_same
                · have hs_eq : s = !s0 := by cases s <;> cases s0 <;> simp at hss ⊢
                  subst hs_eq
                  exact absurd ⟨a, by omega⟩ hopp
              · exact absurd ⟨c0, c, s0, s, a0, a, Ne.symm hcc, hhy0, by omega⟩ htwo_cyc
          have hge6 : 6 ≤ C (yVert c0 s0 a0) := by
            have hndY : allYVerts.Nodup := by decide
            have hlenY : allYVerts.length = 18 := by decide
            have hmem0 : yVert c0 s0 a0 ∈ allYVerts := by
              unfold allYVerts; rw [List.mem_flatMap]
              exact ⟨c0, List.mem_finRange c0, List.mem_flatMap.mpr
                ⟨s0, by cases s0 <;> simp, List.mem_map.mpr ⟨a0, List.mem_finRange a0, rfl⟩⟩⟩
            have hle := total_le_total (xs := allYVerts) (f := C)
              (g := fun v => (if v = yVert c0 s0 a0 then C (yVert c0 s0 a0) else 0) +
                             (if v = yVert c0 s0 a0 then 0 else 1))
              (fun v hv => by
                by_cases h : v = yVert c0 s0 a0
                · subst h; simp
                · simp [h, hall_other_le1 v hv h])
            have hsum17 : total allYVerts (fun v => if v = yVert c0 s0 a0 then 0 else 1) = 17 := by
              have h1 := total_add allYVerts (fun v => if v = yVert c0 s0 a0 then 1 else 0)
                (fun v => if v = yVert c0 s0 a0 then 0 else 1)
              have hc : total allYVerts (fun v => (if v = yVert c0 s0 a0 then 1 else 0) +
                  (if v = yVert c0 s0 a0 then 0 else 1)) = 18 := by
                have := total_congr (xs := allYVerts)
                  (f := fun v => (if v = yVert c0 s0 a0 then 1 else 0) + (if v = yVert c0 s0 a0 then 0 else 1))
                  (g := fun _ => 1) (fun v _ => by split <;> simp)
                rw [this, total_const, Nat.mul_one, hlenY]
              rw [total_ite_eq hndY hmem0 1] at h1; omega
            rw [total_add, total_ite_eq hndY hmem0, hsum17] at hle
            unfold yMass at hY_ge23; omega
          -- Pick `i : Fin 4` with `pairHasI c0 s0 i = false` and `1 ≤ C (xVert a0 i)` (2 choices for `i`, `zX ≤ 1`)!
          have hex_i : ∃ i : Fin 4, pairHasI c0 s0 i = false ∧ 1 ≤ C (xVert a0 i) := by
            have hex2 : ∃ i₁ i₂ : Fin 4, i₁ ≠ i₂ ∧ pairHasI c0 s0 i₁ = false ∧ pairHasI c0 s0 i₂ = false := by
              have h : (List.finRange 3).all (fun c => [false, true].all (fun s =>
                  (List.finRange 4).any (fun i₁ => (List.finRange 4).any (fun i₂ =>
                    decide (i₁ ≠ i₂ ∧ pairHasI c s i₁ = false ∧ pairHasI c s i₂ = false))))) = true := by decide
              rcases List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h c0 (List.mem_finRange c0))
                s0 (by cases s0 <;> simp)) with ⟨i₁, _, h2⟩
              rcases List.any_eq_true.mp h2 with ⟨i₂, _, h3⟩
              exact ⟨i₁, i₂, of_decide_eq_true h3⟩
            rcases hex2 with ⟨i₁, i₂, hi_ne, hp1, hp2⟩
            by_cases hx1 : 1 ≤ C (xVert a0 i₁)
            · exact ⟨i₁, hp1, hx1⟩
            · refine ⟨i₂, hp2, ?_⟩
              by_cases hx2 : 1 ≤ C (xVert a0 i₂)
              · exact hx2
              · have hne_x : xVert a0 i₁ ≠ xVert a0 i₂ := by
                  have h : (List.finRange 3).all (fun a => (List.finRange 4).all (fun i₁ => (List.finRange 4).all (fun i₂ =>
                      decide (i₁ = i₂ ∨ xVert a i₁ ≠ xVert a i₂)))) = true := by decide
                  rcases of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
                    (List.all_eq_true.mp h a0 (List.mem_finRange a0)) i₁ (List.mem_finRange i₁)) i₂ (List.mem_finRange i₂)) with h' | h'
                  · exact absurd h' hi_ne
                  · exact h'
                have hndX : allXVerts.Nodup := by decide
                have hm1 : xVert a0 i₁ ∈ allXVerts := by
                  unfold allXVerts; rw [List.mem_flatMap]
                  exact ⟨a0, List.mem_finRange a0, List.mem_map.mpr ⟨i₁, List.mem_finRange i₁, rfl⟩⟩
                have hm2 : xVert a0 i₂ ∈ allXVerts := by
                  unfold allXVerts; rw [List.mem_flatMap]
                  exact ⟨a0, List.mem_finRange a0, List.mem_map.mpr ⟨i₂, List.mem_finRange i₂, rfl⟩⟩
                have hle := total_le_total (xs := allXVerts)
                  (f := fun v => (if v = xVert a0 i₁ then 1 else 0) + (if v = xVert a0 i₂ then 1 else 0))
                  (g := fun v => if C v = 0 then 1 else 0)
                  (fun v _ => by
                    by_cases e1 : v = xVert a0 i₁
                    · subst e1; simp [show C (xVert a0 i₁) = 0 by omega, hne_x]
                    · by_cases e2 : v = xVert a0 i₂
                      · subst e2; simp [e1, show C (xVert a0 i₂) = 0 by omega]
                      · simp [e1, e2])
                rw [total_add, total_ite_eq hndX hm1 1, total_ite_eq hndX hm2 1] at hle
                unfold zXCount at hzxzy; omega
          rcases hex_i with ⟨i, hpi, hx1⟩
          -- Push 3 pebbles from `yVert c0 s0 a0` (`≥ 6`) to `xVert a0 i` (`≥ 1`), giving `≥ 4` at `xVert a0 i`,
          -- which delivers 1 pebble to `R0` along `xVert a0 i → gVert i → R0` (distance 2, `1 * 2^2 = 4`)!
          have hpush3 : Reach K73Graph (single (yVert c0 s0 a0) 6) (single (xVert a0 i) 3) :=
            reach_edge_push K73Graph (adj_y_x c0 s0 a0 i hpi) 3
          let rem : Board Triple7 := fun w => if w = yVert c0 s0 a0 then C (yVert c0 s0 a0) - 6 else C w
          have hCeq : C = addBoard (single (yVert c0 s0 a0) 6) rem := by
            funext w; unfold addBoard single rem
            by_cases hw : w = yVert c0 s0 a0
            · subst hw; simp; omega
            · simp [hw]
          let C₁ := addBoard (single (xVert a0 i) 3) rem
          have hr1 : Reach K73Graph C C₁ := by rw [hCeq]; exact reach_add_right K73Graph rem hpush3
          have hC1_x : 4 ≤ C₁ (xVert a0 i) := by
            have hne_yx : xVert a0 i ≠ yVert c0 s0 a0 := fun h => K73Graph.irrefl _ (h ▸ adj_y_x c0 s0 a0 i hpi)
            unfold C₁ addBoard single rem; simp [hne_yx]; omega
          have hw2 : WalkLen K73Graph (xVert a0 i) R0 2 :=
            .step (adj_x_g a0 i) (.step (adj_g_R0 i) (.refl R0))
          rcases delivers_of_walkLen K73Graph hw2 (k := 1) (by omega) with ⟨Ef, hrf, hEf⟩
          exact hfail ⟨Ef, reach_trans hr1 hrf, hEf⟩

/-! ## 6. Global Upper Bound, 34-Singleton Lower Bound, and Exact `π(K(7, 3)) = 35` -/

/-- Every configuration of mass `≥ 35` solves every target triple of `K(7, 3)`. -/
theorem K73_upper_35 : HasUpperPrice K73Graph 35 := by
  intro R B hmass
  rcases trim_board K73Graph B 35 hmass with ⟨B35, hle, hB35m⟩
  rcases K73_vertex_transitive R with ⟨e, heR⟩
  have hmap_m : mass K73Graph (e.mapBoard B35) = 35 := by
    rw [e.mapBoard_mass, hB35m]
  have hsol0 : Solves K73Graph (e.mapBoard B35) R0 := K73_rooted_upper_35 (e.mapBoard B35) hmap_m
  have hsolR : Solves K73Graph B35 R := by
    have hback := e.symm.map_delivers hsol0
    have hinv_b : e.symm.mapBoard (e.mapBoard B35) = B35 := by
      funext w; unfold GraphIso.mapBoard GraphIso.symm; simp [e.left_inv]
    have hinv_r : e.symm.toFun R0 = R := by
      show e.invFun R0 = R; rw [← heR, e.left_inv]
    rw [hinv_b, hinv_r] at hback
    exact hback
  exact solves_mono K73Graph hle hsolR

/-- Lower bound: the 34-singleton board placing 1 on every vertex except `R0` cannot solve `R0`. -/
def singletonBoard34 : Board Triple7 := fun v => if v = R0 then 0 else 1

theorem singletonBoard34_mass : mass K73Graph singletonBoard34 = 34 := by decide

theorem singletonBoard34_not_solves : ¬ Solves K73Graph singletonBoard34 R0 := by
  rintro ⟨E, hr, hER⟩
  have hstuck : ∀ B, Reach K73Graph singletonBoard34 B → B = singletonBoard34 := by
    intro B h; induction h with
    | refl => rfl
    | @tail X Y _ hs ih =>
      subst ih
      rcases hs with ⟨u, _, _, hge, _, _, _⟩
      unfold singletonBoard34 at hge
      split at hge <;> omega
  rw [hstuck E hr] at hER
  simp [singletonBoard34] at hER

/-- **Main Theorem of Paper G:** `π(K(7, 3)) = 35` (exact pebbling number, all 35 targets, zero external oracle). -/
theorem K73_exact_pebbling_number : HasExactPrice K73Graph 35 :=
  ⟨K73_upper_35, fun _ => ⟨R0, singletonBoard34, singletonBoard34_mass, singletonBoard34_not_solves⟩⟩

theorem K73_pi_eq_35 : piK K73Graph K73Graph_connected_and_diam3.1 1 = 35 :=
  exactGlobalKPrice_unique (piK_spec K73Graph K73Graph_connected_and_diam3.1 1) K73_exact_pebbling_number

end GraphPebbling.PaperG
