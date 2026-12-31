import SevenFillFree

/-! # Universal Subset-Contraction and Root-Block Decomposition for the rooted prism theorem (`Seven.Goal`)

This module lifts the the rooted prism theorem reduction to a higher graph-theoretic layer via **strong order
induction** and **subset contraction into the root `r`**:

1. `goal_of_minimal`: Exact strong-induction principle reducing `Seven.Goal` to minimal-order
   2-connected eccentricity-3 counterexamples.
2. `subGraph` & `order_two_prism_wins` & `block_prism_wins`: Root-block binary peeling
   decomposition. Any connected ecc-3 graph `G'` whose only possible cut-vertex is `r'` satisfies
   `π(G' □ K₂, (r', 0)) ≤ 2 * π(G', r')` whenever all strictly smaller 2-connected ecc-3 graphs do.
3. `contractGraph` & `contraction_pi_le`: Contracting any vertex subset `S ⊆ V \ {r}` into `r`
   strictly reduces the order by `|S|`, preserves `Within G' r'`, introduces no cut-vertex other
   than `r'`, and satisfies `π(G / (S ∪ {r}), r') + |S| ≤ π(G, r)` on every finite connected graph.
4. `minimal_subset_contract_absurd`: Master Protected-Absorption Contraction Theorem.
5. Universal structural consequences on EVERY minimal-order counterexample `(G, r, A, B)` to
   `Seven.Goal` (all `n, δ, s, f, j, k, |Void|`):
   - `minimal_D1_sum_le_one`: `∀ v, G.adj v r → A v + B v ≤ 1` (zero `(1,1)` sites and zero pairs
     in `D₁`).
   - `minimal_reachA1_pureA`: every vertex `u` connected to `r` by an `A ≥ 1` chain satisfies
     `A u = 1 ∧ B u = 0` (so `ReachA1 ⊆ E(B)`).
   - `minimal_reachA1_nbr_cap`: every boundary neighbor `v ∉ ReachA1 ∪ {r}` of `ReachA1` satisfies
     `A v = 0 ∧ B v ≤ 2`.
   - `minimal_D1_void_nbr_cap`: no neighbor `x` of a void `y ∼ r` satisfies `2 ≤ A x ∧ 2 ≤ B x`.
-/

open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ## 1. Strong Order-Induction Principle for `Seven.Goal` -/

/-- Strong induction on graph order for `Seven.Goal`. -/
def GoalBelow (M : Nat) : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    G.order < M → Within G r → IsKConnected G 2 →
    piRooted (Cart G K2Graph) (Cart_connected c edge_connected) (r, 0) 1 ≤
      2 * piRooted G c r 1

theorem goal_of_minimal
    (hstep : ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
      Within G r → IsKConnected G 2 → GoalBelow G.order →
      ∀ A B : Board V, 2 * piRooted G c r 1 ≤ mass G A + mass G B →
        Solves (Cart G K2Graph) (two A B) (r, 0)) :
    Goal := by
  have hall : ∀ M : Nat, GoalBelow M := by
    intro M
    induction M using Nat.strongRecOn with
    | ind M ih =>
      intro V inst G c r hlt hd hk
      have hbelow : GoalBelow G.order := ih G.order hlt
      apply piRooted_le_of_upper
      intro C hmass
      rw [← layers C]
      apply hstep V G c r hd hk hbelow (fibre C 0) (fibre C 1)
      rw [← mass_layers C]; exact hmass
  intro V inst G c r hd hk
  exact hall (G.order + 1) V G c r (by omega) hd hk

/-! ## 2. Basic Helpers on `Cart`, `Step`, `Reach`, and Induced Subgraphs -/

section SubGraphAndBlocks

variable {V : Type} [DecidableEq V]

theorem step_of_adj_move {G : Graph V} {X : Board V} {u v : V}
    (hadj : G.adj u v) (h2 : 2 ≤ X u) :
    Step G X (hop X u v) :=
  hop_step hadj h2

/-- Convert `Reach G A B` into a front-indexed step count `ReachF` for clean step-by-step lifting. -/
inductive ReachF (G : Graph V) : Nat → Board V → Board V → Prop where
  | zero (B : Board V) : ReachF G 0 B B
  | cons {n : Nat} {A B C : Board V} : Step G A B → ReachF G n B C → ReachF G (n + 1) A C

theorem reachF_tail {G : Graph V} {n : Nat} {A B C : Board V}
    (h : ReachF G n A B) (hs : Step G B C) : ReachF G (n + 1) A C := by
  induction h with
  | zero _ => exact .cons hs (.zero _)
  | cons s _ ih => exact .cons s (ih hs)

theorem reach_to_reachF {G : Graph V} {A B : Board V} (h : Reach G A B) :
    ∃ n, ReachF G n A B := by
  induction h with
  | refl => exact ⟨0, .zero _⟩
  | tail _ hs ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, reachF_tail hn hs⟩

theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 :=
  match i with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

/-- Two-board update corresponding to one step of `Cart G K2Graph`. -/
theorem cart_step_two {G : Graph V} {A B : Board V} {C' : Board (V × Fin 2)}
    (hs : Step (Cart G K2Graph) (two A B) C') :
    ∃ (x y : V) (s t : Fin 2),
      ((x = y ∧ s ≠ t) ∨ (G.adj x y ∧ s = t)) ∧
      2 ≤ two A B (x, s) ∧
      C' (x, s) + 2 = two A B (x, s) ∧
      C' (y, t) = two A B (y, t) + 1 ∧
      (∀ w, w ≠ (x, s) → w ≠ (y, t) → C' w = two A B w) := by
  rcases hs with ⟨⟨x, s⟩, ⟨y, t⟩, hadj, h2, hu, hv, hoth⟩
  refine ⟨x, y, s, t, ?_, h2, hu, hv, hoth⟩
  rcases hadj with ⟨hxy, hst⟩ | ⟨hst, hxy⟩
  · exact Or.inl ⟨hxy, hst⟩
  · exact Or.inr ⟨hxy, hst⟩

/-- Filter a list into the subtype `{v : V // P v}`. -/
def filterSub (P : V → Prop) [DecidablePred P] : List V → List {v : V // P v}
  | [] => []
  | x :: xs => if h : P x then ⟨x, h⟩ :: filterSub P xs else filterSub P xs

theorem mem_filterSub (P : V → Prop) [DecidablePred P] (l : List V) (a : {v : V // P v}) :
    a ∈ filterSub P l ↔ a.1 ∈ l := by
  induction l with
  | nil => simp [filterSub]
  | cons x xs ih =>
    by_cases hx : P x
    · simp only [filterSub, dif_pos hx, List.mem_cons, ih]
      constructor
      · rintro (rfl | h); exact Or.inl rfl; exact Or.inr h
      · rintro (h | h); exact Or.inl (Subtype.ext h); exact Or.inr h
    · simp only [filterSub, dif_neg hx, List.mem_cons, ih]
      constructor
      · intro h; exact Or.inr h
      · rintro (h | h); exact absurd (h ▸ a.2) hx; exact h

theorem nodup_filterSub (P : V → Prop) [DecidablePred P] (l : List V) (hnd : l.Nodup) :
    (filterSub P l).Nodup := by
  induction l with
  | nil => simp [filterSub]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    by_cases hx : P x
    · simp only [filterSub, dif_pos hx, List.nodup_cons, mem_filterSub]
      exact ⟨hnd.1, ih hnd.2⟩
    · simp only [filterSub, dif_neg hx]
      exact ih hnd.2

theorem length_filterSub (P : V → Prop) [DecidablePred P] (l : List V) :
    (filterSub P l).length = (l.filter (fun v => decide (P v))).length := by
  induction l with
  | nil => simp [filterSub]
  | cons x xs ih =>
    by_cases hx : P x
    · simp [filterSub, hx, ih]
    · simp [filterSub, hx, ih]

theorem total_filterSub (P : V → Prop) [DecidablePred P] (l : List V)
    (f : {v : V // P v} → Nat) :
    total (filterSub P l) f = total l (fun v => if h : P v then f ⟨v, h⟩ else 0) := by
  induction l with
  | nil => simp [filterSub, total_nil]
  | cons x xs ih =>
    by_cases hx : P x
    · simp [filterSub, hx, total_cons, ih]
    · simp [filterSub, hx, total_cons, ih]

/-- Induced subgraph of `G` on the subtype `{v : V // P v}`. -/
def subGraph (G : Graph V) (P : V → Prop) [DecidablePred P] : Graph {v : V // P v} where
  verts := filterSub P G.verts
  nodup := nodup_filterSub P G.verts G.nodup
  complete := fun a => (mem_filterSub P G.verts a).mpr (G.complete a.1)
  adj := fun x y => G.adj x.1 y.1
  irrefl := fun x => G.irrefl x.1
  symm := fun h => G.symm h

theorem subGraph_order_eq (G : Graph V) (P : V → Prop) [DecidablePred P] :
    (subGraph G P).order = (G.verts.filter (fun v => decide (P v))).length :=
  length_filterSub P G.verts

theorem subGraph_order_lt (G : Graph V) (P : V → Prop) [DecidablePred P]
    {u : V} (hu : ¬ P u) : (subGraph G P).order < G.order := by
  rw [subGraph_order_eq, filter_len_eq_total_prop]
  have hord : G.order = total G.verts (fun _ => 1) := by
    rw [total_const]; unfold Graph.order; omega
  rw [hord]
  refine total_lt (fun v _ => by by_cases h : P v <;> simp [h]) (G.complete u) ?_
  simp [hu]

/-- Total on a `subGraph` equals the restricted total on `G`. -/
theorem total_subGraph (G : Graph V) (P : V → Prop) [DecidablePred P]
    (f : {v : V // P v} → Nat) :
    total (subGraph G P).verts f =
      total G.verts (fun v => if h : P v then f ⟨v, h⟩ else 0) :=
  total_filterSub P G.verts f

/-- Extend a board on `subGraph G P` to `G` by zero outside `P`. -/
def extendBoard (P : V → Prop) [DecidablePred P] (X : Board {v : V // P v}) : Board V :=
  fun v => if h : P v then X ⟨v, h⟩ else 0

theorem mass_extendBoard (G : Graph V) (P : V → Prop) [DecidablePred P]
    (X : Board {v : V // P v}) :
    mass G (extendBoard P X) = mass (subGraph G P) X := by
  unfold mass extendBoard
  exact (total_subGraph G P X).symm

/-- Lift a single pebbling step from `subGraph G P` to `G`. -/
theorem step_extendBoard {G : Graph V} {P : V → Prop} [DecidablePred P]
    {X Y : Board {v : V // P v}} (hs : Step (subGraph G P) X Y) :
    Step G (extendBoard P X) (extendBoard P Y) := by
  rcases hs with ⟨u, v, hadj, h2, hu, hv, hoth⟩
  refine ⟨u.1, v.1, hadj, ?_, ?_, ?_, ?_⟩
  · simp [extendBoard, u.2]; exact h2
  · simp [extendBoard, u.2]; exact hu
  · simp [extendBoard, v.2]; exact hv
  · intro w hwu hwv
    by_cases hPw : P w
    · simp only [extendBoard, dif_pos hPw]
      exact hoth ⟨w, hPw⟩ (fun h => hwu (congrArg Subtype.val h))
        (fun h => hwv (congrArg Subtype.val h))
    · simp only [extendBoard, dif_neg hPw]

theorem reach_extendBoard {G : Graph V} {P : V → Prop} [DecidablePred P]
    {X Y : Board {v : V // P v}} (hr : Reach (subGraph G P) X Y) :
    Reach G (extendBoard P X) (extendBoard P Y) := by
  induction hr with
  | refl => exact .refl _
  | tail _ hs ih => exact .tail ih (step_extendBoard hs)

theorem delivers_extendBoard {G : Graph V} {P : V → Prop} [DecidablePred P]
    {X : Board {v : V // P v}} {t : {v : V // P v}} {k : Nat}
    (hd : Delivers (subGraph G P) X t k) :
    Delivers G (extendBoard P X) t.1 k := by
  obtain ⟨E, hr, hk⟩ := hd
  refine ⟨extendBoard P E, reach_extendBoard hr, ?_⟩
  simp [extendBoard, t.2]; exact hk

/-- Extend a prism board on `Cart (subGraph G P) K2Graph` to `Cart G K2Graph` by zero outside `P`. -/
def extendCart (P : V → Prop) [DecidablePred P]
    (C : Board ({v : V // P v} × Fin 2)) : Board (V × Fin 2) :=
  fun ⟨v, i⟩ => if h : P v then C (⟨v, h⟩, i) else 0

theorem step_extendCart {G : Graph V} {P : V → Prop} [DecidablePred P]
    {C D : Board ({v : V // P v} × Fin 2)} (hs : Step (Cart (subGraph G P) K2Graph) C D) :
    Step (Cart G K2Graph) (extendCart P C) (extendCart P D) := by
  rcases hs with ⟨⟨u, s⟩, ⟨v, t⟩, hadj, h2, hu, hv, hoth⟩
  refine ⟨(u.1, s), (v.1, t), ?_, ?_, ?_, ?_, ?_⟩
  · rcases hadj with ⟨huv, hst⟩ | ⟨hst, huv⟩
    · exact Or.inl ⟨congrArg Subtype.val huv, hst⟩
    · exact Or.inr ⟨hst, huv⟩
  · simp [extendCart, u.2]; exact h2
  · simp [extendCart, u.2]; exact hu
  · simp [extendCart, v.2]; exact hv
  · rintro ⟨w, j⟩ hwu hwv
    by_cases hPw : P w
    · simp only [extendCart, dif_pos hPw]
      exact hoth (⟨w, hPw⟩, j)
        (fun h => hwu (by cases h; rfl))
        (fun h => hwv (by cases h; rfl))
    · simp only [extendCart, dif_neg hPw]

theorem reach_extendCart {G : Graph V} {P : V → Prop} [DecidablePred P]
    {C D : Board ({v : V // P v} × Fin 2)} (hr : Reach (Cart (subGraph G P) K2Graph) C D) :
    Reach (Cart G K2Graph) (extendCart P C) (extendCart P D) := by
  induction hr with
  | refl => exact .refl _
  | tail _ hs ih => exact .tail ih (step_extendCart hs)

theorem solves_extendCart {G : Graph V} {P : V → Prop} [DecidablePred P]
    {C : Board ({v : V // P v} × Fin 2)} {t : {v : V // P v}}
    (hs : Solves (Cart (subGraph G P) K2Graph) C (t, 0)) :
    Solves (Cart G K2Graph) (extendCart P C) (t.1, 0) := by
  obtain ⟨E, hr, hk⟩ := hs
  refine ⟨extendCart P E, reach_extendCart hr, ?_⟩
  simp [extendCart, t.2]; exact hk

theorem solves0 {G : Graph V} {A B : Board V} {r : V} (h : Solves G A r) :
    Solves (Cart G K2Graph) (two A B) (r, 0) := by
  obtain ⟨E, hr, hEr⟩ := h
  obtain ⟨Y, hrY, hle, _⟩ := reach_lift_fibre G K2Graph 0 hr (two A B) (two_zero A B)
  have h0 : 1 ≤ Y (r, 0) := by
    have := congrFun hle r; unfold fibre at this; omega
  exact ⟨Y, hrY, h0⟩

theorem solves1 {G : Graph V} {A B : Board V} {r : V} (h : Delivers G B r 2) :
    Solves (Cart G K2Graph) (two A B) (r, 0) := by
  obtain ⟨E, hr, hEr⟩ := h
  obtain ⟨Y, hrY, hle, _⟩ := reach_lift_fibre G K2Graph 1 hr (two A B) (two_one A B)
  have h2 : 2 ≤ Y (r, 1) := by
    have := congrFun hle r; unfold fibre at this; omega
  have hadj : (Cart G K2Graph).adj (r, 1) (r, 0) :=
    Or.inl ⟨rfl, show (1 : Fin 2) ≠ 0 by decide⟩
  exact send ⟨Y, hrY, h2⟩ hadj (by decide)

/-- Direct base case: any connected graph of order `≤ 2` satisfies `π(G □ K₂, (r, 0)) ≤ 2 * π(G, r)`. -/
theorem order_le_two_prism_wins (G : Graph V) (c : Connected G) (r : V) (hord : G.order ≤ 2) :
    piRooted (Cart G K2Graph) (Cart_connected c edge_connected) (r, 0) 1 ≤
      2 * piRooted G c r 1 := by
  have hp_ge : G.order ≤ piRooted G c r 1 := piRooted_ge_order G c r
  apply piRooted_le_of_upper
  intro C hmass
  rw [← layers C]
  let A := fibre C 0
  let B := fibre C 1
  have hAB : 2 * G.order ≤ mass G A + mass G B := by
    have hml : mass (Cart G K2Graph) C = mass G A + mass G B := mass_layers (G := G) C
    omega
  by_cases ha : 1 ≤ A r
  · exact done0 ha
  by_cases hb2 : 2 ≤ B r
  · exact done1 hb2
  have hAr0 : A r = 0 := by omega
  have hBr_le1 : B r ≤ 1 := by omega
  -- If `G.order ≤ 1`, then `r` is the only vertex, so `mass A + mass B = A r + B r ≤ 1 < 2`, contradiction!
  by_cases hex : ∃ u : V, u ≠ r
  · obtain ⟨u, hur⟩ := hex
    have hall : ∀ v : V, v = r ∨ v = u := by
      intro v
      apply Classical.byContradiction; intro hne
      have hvr : v ≠ r := fun h => hne (Or.inl h)
      have hvu : v ≠ u := fun h => hne (Or.inr h)
      have h3 : 3 ≤ total G.verts (fun x => if x = r ∨ x = u ∨ x = v then 1 else 0) := by
        have hsum : total G.verts (fun x => if x = r ∨ x = u ∨ x = v then 1 else 0) =
            total G.verts (fun x => (if x = r then 1 else 0) +
              ((if x = u then 1 else 0) + (if x = v then 1 else 0))) := by
          apply total_congr; intro x _
          by_cases h1 : x = r <;> by_cases h2 : x = u <;> by_cases h3 : x = v <;>
            simp_all
        rw [hsum, total_add, total_add,
          total_ite_eq G.nodup (G.complete r) 1,
          total_ite_eq G.nodup (G.complete u) 1,
          total_ite_eq G.nodup (G.complete v) 1]
        omega
      have hle : total G.verts (fun x => if x = r ∨ x = u ∨ x = v then 1 else 0) ≤ G.order := by
        have h1 : G.order = total G.verts (fun _ => 1) := by
          rw [total_const]; unfold Graph.order; omega
        rw [h1]; apply total_le_total; intro x _; split <;> omega
      omega
    have hord2 : G.order = 2 := by
      have h2 : 2 ≤ total G.verts (fun x => if x = r ∨ x = u then 1 else 0) := by
        have hsum : total G.verts (fun x => if x = r ∨ x = u then 1 else 0) =
            total G.verts (fun x => (if x = r then 1 else 0) + (if x = u then 1 else 0)) := by
          apply total_congr; intro x _
          by_cases h1 : x = r <;> by_cases h2 : x = u <;> simp_all
        rw [hsum, total_add, total_ite_eq G.nodup (G.complete r) 1,
          total_ite_eq G.nodup (G.complete u) 1]
        omega
      have hle : total G.verts (fun x => if x = r ∨ x = u then 1 else 0) ≤ G.order := by
        have h1 : G.order = total G.verts (fun _ => 1) := by
          rw [total_const]; unfold Graph.order; omega
        rw [h1]; apply total_le_total; intro x _; split <;> omega
      omega
    have hadj : G.adj u r := by
      obtain ⟨k, hw⟩ := c u r
      cases hw with
      | refl => exact absurd rfl hur
      | @step _ z _ _ h1 h2 =>
        rcases hall z with hzr | hzu
        · rw [hzr] at h1; exact h1
        · rw [hzu] at h1; exact absurd h1 (G.irrefl u)
    have hmass_eq : ∀ X : Board V, mass G X = X r + X u := by
      intro X
      unfold mass
      have hcon : total G.verts X =
          total G.verts (fun x => (if x = r then X r else 0) + (if x = u then X u else 0)) := by
        apply total_congr; intro x _
        rcases hall x with rfl | rfl
        · simp [hur.symm]
        · simp [hur]
      rw [hcon, total_add, total_ite_eq G.nodup (G.complete r) (X r),
        total_ite_eq G.nodup (G.complete u) (X u)]
    have hAuBu : 4 ≤ A r + A u + B r + B u := by
      have h1 := hmass_eq A; have h2 := hmass_eq B; omega
    by_cases ha2 : 2 ≤ A u
    · refine hop0 hadj ha2 (done0 ?_)
      change 1 ≤ hop A u r r
      simp only [hop, if_neg hur.symm, if_true]; omega
    by_cases hb1r : B r = 1
    · have hb2u : 2 ≤ B u := by omega
      refine hop1 hadj hb2u (done1 ?_)
      change 2 ≤ hop B u r r
      simp only [hop, if_neg hur.symm, if_true]; omega
    · have hBr0 : B r = 0 := by omega
      by_cases hau1 : A u = 1
      · have hb2u : 2 ≤ B u := by omega
        refine lift1 hb2u (hop0 hadj ?_ (done0 ?_))
        · change 2 ≤ addBoard A (single u 1) u
          simp only [addBoard, single, if_true]; omega
        · change 1 ≤ hop (addBoard A (single u 1)) u r r
          simp only [hop, if_neg hur.symm, if_true]; omega
      · have hb4u : 4 ≤ B u := by omega
        have hb2u : 2 ≤ B u := by omega
        refine hop1 hadj hb2u (hop1 hadj ?_ (done1 ?_))
        · change 2 ≤ hop B u r u
          simp only [hop, if_true]; omega
        · change 2 ≤ hop (hop B u r) u r r
          simp only [hop, if_neg hur.symm, if_true]; omega
  · -- `G.order = 1`, `∀ v, v = r`
    have hall : ∀ v : V, v = r := fun v => Classical.byContradiction fun h => hex ⟨v, h⟩
    have hord1 : 1 ≤ G.order := by
      have h1 : G.order = total G.verts (fun _ => 1) := by
        rw [total_const]; unfold Graph.order; omega
      have hle := le_total_of_mem (f := fun _ : V => 1) (G.complete r)
      omega
    have hmass_eq : ∀ X : Board V, mass G X = X r := by
      intro X
      unfold mass
      have hcon : total G.verts X = total G.verts (fun x => if x = r then X r else 0) := by
        apply total_congr; intro x _; rw [hall x]; simp
      rw [hcon, total_ite_eq G.nodup (G.complete r) (X r)]
    have := hmass_eq A; have := hmass_eq B; omega

/-- Helper: if `S` is a component of `G' - r'` (no edges between `S` and `V' \ (S ∪ {r'})`),
    then gluing two losing boards on `S ∪ {r'}` and `(V' \ S)` gives a losing board on `G'`. -/
theorem glue_loses_at_root {G : Graph V} {r : V}
    (P Q : V → Prop) [DecidablePred P] [DecidablePred Q]
    (hPr : P r) (hQr : Q r)
    (hcov : ∀ v, P v ∨ Q v)
    (hdisj : ∀ v, P v → Q v → v = r)
    (hnoedge : ∀ u v, P u → u ≠ r → Q v → v ≠ r → ¬ G.adj u v)
    (L1 : Board {v : V // P v}) (L2 : Board {v : V // Q v})
    (h1 : ¬ Solves (subGraph G P) L1 ⟨r, hPr⟩)
    (h2 : ¬ Solves (subGraph G Q) L2 ⟨r, hQr⟩) :
    let L : Board V := fun v => if v = r then 0
      else if hP : P v then L1 ⟨v, hP⟩
      else if hQ : Q v then L2 ⟨v, hQ⟩ else 0
    ¬ Solves G L r := by
  intro L hwin
  obtain ⟨E, hr, hEr⟩ := hwin
  have h1r : L1 ⟨r, hPr⟩ = 0 :=
    Nat.eq_zero_of_not_pos fun hp => h1 ⟨L1, .refl _, hp⟩
  have h2r : L2 ⟨r, hQr⟩ = 0 :=
    Nat.eq_zero_of_not_pos fun hp => h2 ⟨L2, .refl _, hp⟩
  -- Induct on `ReachF G n B E` with invariant that `B` is glued from reachable `B1, B2`
  obtain ⟨n, hrf⟩ := reach_to_reachF hr
  have aux : ∀ (k : Nat) (B1 : Board {v : V // P v}) (B2 : Board {v : V // Q v}) (B : Board V),
      Reach (subGraph G P) L1 B1 → Reach (subGraph G Q) L2 B2 →
      (∀ v, v ≠ r → (∀ hP : P v, B v = B1 ⟨v, hP⟩) ∧ (∀ hQ : Q v, B v = B2 ⟨v, hQ⟩)) →
      B r = 0 →
      ReachF G k B E → False := by
    intro k
    induction k with
    | zero =>
      intro B1 B2 B _ _ _ hBr h0
      cases h0; omega
    | succ k ih =>
      intro B1 B2 B hr1 hr2 hmatch hBr hstep
      cases hstep with
      | @cons _ _ B' _ hs hrest =>
        rcases hs with ⟨u, v, hadj, h2u, hu, hv, hoth⟩
        have hur : u ≠ r := fun h => by subst h; omega
        rcases hcov u with hPu | hQu
        · -- `u ∈ P \ {r}`, so `v ∈ P` (cannot be in `Q \ {r}`)
          have hPv : P v := by
            by_cases hvr : v = r
            · subst hvr; exact hPr
            · rcases hcov v with h | h
              · exact h
              · exact absurd hadj (hnoedge u v hPu hur h hvr)
          let B1' : Board {x : V // P x} :=
            fun x => if x = ⟨u, hPu⟩ then B1 ⟨u, hPu⟩ - 2
                     else if x = ⟨v, hPv⟩ then B1 ⟨v, hPv⟩ + 1 else B1 x
          have hB1u : B u = B1 ⟨u, hPu⟩ := (hmatch u hur).1 hPu
          have huv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
          have hstep1 : Step (subGraph G P) B1 B1' := by
            refine ⟨⟨u, hPu⟩, ⟨v, hPv⟩, hadj, by omega, ?_, ?_, ?_⟩
            · simp [B1']; omega
            · have hne : (⟨v, hPv⟩ : {x // P x}) ≠ ⟨u, hPu⟩ := fun h => huv (congrArg Subtype.val h).symm
              simp [B1', hne]
            · intro w hwu hwv; simp [B1', hwu, hwv]
          have hr1' : Reach (subGraph G P) L1 B1' := .tail hr1 hstep1
          by_cases hvr : v = r
          · subst v
            apply h1 ⟨B1', hr1', ?_⟩
            have hne : (⟨r, hPv⟩ : {x // P x}) ≠ ⟨u, hPu⟩ := fun h => hur (congrArg Subtype.val h).symm
            have hreq : (⟨r, hPr⟩ : {x // P x}) = ⟨r, hPv⟩ := rfl
            rw [hreq]; simp [B1', hne]
          · refine ih B1' B2 B' hr1' hr2 ?_ (by rw [hoth r hur.symm (Ne.symm hvr)]; exact hBr) hrest
            intro w hwr
            have hB1v : B v = B1 ⟨v, hPv⟩ := (hmatch v hvr).1 hPv
            constructor
            · intro hPw
              by_cases hwu : w = u
              · subst w; simp only [B1', if_true]; omega
              by_cases hwv : w = v
              · subst w
                have hne : (⟨v, hPw⟩ : {x // P x}) ≠ ⟨u, hPu⟩ := fun h => huv (congrArg Subtype.val h).symm
                simp only [B1', if_neg hne, if_true]; omega
              · have hne1 : (⟨w, hPw⟩ : {x // P x}) ≠ ⟨u, hPu⟩ := fun h => hwu (congrArg Subtype.val h)
                have hne2 : (⟨w, hPw⟩ : {x // P x}) ≠ ⟨v, hPv⟩ := fun h => hwv (congrArg Subtype.val h)
                simp only [B1', if_neg hne1, if_neg hne2]
                rw [hoth w hwu hwv]; exact (hmatch w hwr).1 hPw
            · intro hQw
              have hwu : w ≠ u := fun h => hur (hdisj u hPu (h ▸ hQw))
              have hwv : w ≠ v := fun h => hvr (hdisj v hPv (h ▸ hQw))
              rw [hoth w hwu hwv]; exact (hmatch w hwr).2 hQw
        · -- `u ∈ Q \ {r}`, symmetric
          have hQv : Q v := by
            by_cases hvr : v = r
            · subst hvr; exact hQr
            · rcases hcov v with h | h
              · exact absurd (G.symm hadj) (hnoedge v u h hvr hQu hur)
              · exact h
          let B2' : Board {x : V // Q x} :=
            fun x => if x = ⟨u, hQu⟩ then B2 ⟨u, hQu⟩ - 2
                     else if x = ⟨v, hQv⟩ then B2 ⟨v, hQv⟩ + 1 else B2 x
          have hB2u : B u = B2 ⟨u, hQu⟩ := (hmatch u hur).2 hQu
          have huv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
          have hstep2 : Step (subGraph G Q) B2 B2' := by
            refine ⟨⟨u, hQu⟩, ⟨v, hQv⟩, hadj, by omega, ?_, ?_, ?_⟩
            · simp [B2']; omega
            · have hne : (⟨v, hQv⟩ : {x // Q x}) ≠ ⟨u, hQu⟩ := fun h => huv (congrArg Subtype.val h).symm
              simp [B2', hne]
            · intro w hwu hwv; simp [B2', hwu, hwv]
          have hr2' : Reach (subGraph G Q) L2 B2' := .tail hr2 hstep2
          by_cases hvr : v = r
          · subst v
            apply h2 ⟨B2', hr2', ?_⟩
            have hne : (⟨r, hQv⟩ : {x // Q x}) ≠ ⟨u, hQu⟩ := fun h => hur (congrArg Subtype.val h).symm
            have hreq : (⟨r, hQr⟩ : {x // Q x}) = ⟨r, hQv⟩ := rfl
            rw [hreq]; simp [B2', hne]
          · refine ih B1 B2' B' hr1 hr2' ?_ (by rw [hoth r hur.symm (Ne.symm hvr)]; exact hBr) hrest
            intro w hwr
            have hB2v : B v = B2 ⟨v, hQv⟩ := (hmatch v hvr).2 hQv
            constructor
            · intro hPw
              have hwu : w ≠ u := fun h => hur (hdisj u (h ▸ hPw) hQu)
              have hwv : w ≠ v := fun h => hvr (hdisj v (h ▸ hPw) hQv)
              rw [hoth w hwu hwv]; exact (hmatch w hwr).1 hPw
            · intro hQw
              by_cases hwu : w = u
              · subst w; simp only [B2', if_true]; omega
              by_cases hwv : w = v
              · subst w
                have hne : (⟨v, hQw⟩ : {x // Q x}) ≠ ⟨u, hQu⟩ := fun h => huv (congrArg Subtype.val h).symm
                simp only [B2', if_neg hne, if_true]; omega
              · have hne1 : (⟨w, hQw⟩ : {x // Q x}) ≠ ⟨u, hQu⟩ := fun h => hwu (congrArg Subtype.val h)
                have hne2 : (⟨w, hQw⟩ : {x // Q x}) ≠ ⟨v, hQv⟩ := fun h => hwv (congrArg Subtype.val h)
                simp only [B2', if_neg hne1, if_neg hne2]
                rw [hoth w hwu hwv]; exact (hmatch w hwr).2 hQw
  refine aux n L1 L2 L (.refl _) (.refl _) ?_ (by simp [L]) hrf
  intro v hvr
  constructor
  · intro hPv; simp [L, hvr, hPv]
  · intro hQv
    have hnP : ¬ P v := fun hPv => hvr (hdisj v hPv hQv)
    simp [L, hvr, hnP, hQv]

/-- Helper: restrict a `WalkAvoid G S a b` to `subGraph G P` by shortcutting through `r`
    whenever `P` is closed under adjacency away from `r`. -/
theorem walkAvoid_subGraph_of_closed {G : Graph V} {r : V}
    (P : V → Prop) [DecidablePred P] (hPr : P r)
    (hclosed : ∀ u v, P u → u ≠ r → G.adj u v → P v)
    {w : V} (hPw : P w) (_hwr : w ≠ r)
    {a b : {v : V // P v}} (_haw : a.1 ≠ w) (_hbw : b.1 ≠ w)
    (hw : WalkAvoid G [w] a.1 b.1) :
    WalkAvoid (subGraph G P) [⟨w, hPw⟩] a b := by
  have notmem_w : ∀ (u : V) (hPu : P u), u ∉ ([w] : List V) →
      (⟨u, hPu⟩ : {v : V // P v}) ∉ ([⟨w, hPw⟩] : List {v : V // P v}) := by
    intro u hPu hu hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hmem
    exact hu (congrArg Subtype.val hmem)
  -- First, any walk from `x` (`P x`) to `r` in `G - w` stays in `P` until its first hit of `r`
  have to_r_aux : ∀ (x y : V), WalkAvoid G [w] x y → y = r → ∀ (hPx : P x),
      WalkAvoid (subGraph G P) [⟨w, hPw⟩] ⟨x, hPx⟩ ⟨r, hPr⟩ := by
    intro x y hwalk
    induction hwalk with
    | @refl u hu =>
      intro hur hPu
      subst u
      exact .refl (notmem_w r hPu hu)
    | @step u v z hu hadj _ ih =>
      intro hzr hPu
      by_cases hur : u = r
      · subst u
        exact .refl (notmem_w r hPu hu)
      · have hPv : P v := hclosed u v hPu hur hadj
        have hadj' : (subGraph G P).adj ⟨u, hPu⟩ ⟨v, hPv⟩ := hadj
        exact .step (notmem_w u hPu hu) hadj' (ih hzr hPv)
  -- Either `hw` never leaves `P`, or it leaves `P` at `r` and returns to `P` via `r`!
  have direct_or_r_aux : ∀ (x y : V), WalkAvoid G [w] x y → y = b.1 → ∀ (hPx : P x),
      WalkAvoid (subGraph G P) [⟨w, hPw⟩] ⟨x, hPx⟩ b ∨
      (WalkAvoid (subGraph G P) [⟨w, hPw⟩] ⟨x, hPx⟩ ⟨r, hPr⟩ ∧ WalkAvoid G [w] r b.1) := by
    intro x y hwalk
    induction hwalk with
    | @refl u hu =>
      intro hub hPu
      have heq : (⟨u, hPu⟩ : {v : V // P v}) = b := Subtype.ext hub
      rw [heq]
      exact Or.inl (.refl (notmem_w b.1 b.2 (hub ▸ hu)))
    | @step u v z hu hadj hrest ih =>
      intro hzb hPu
      by_cases hur : u = r
      · subst u
        right
        exact ⟨.refl (notmem_w r hPu hu), hzb ▸ .step hu hadj hrest⟩
      · have hPv : P v := hclosed u v hPu hur hadj
        have hadj' : (subGraph G P).adj ⟨u, hPu⟩ ⟨v, hPv⟩ := hadj
        rcases ih hzb hPv with hdir | ⟨hxr, hrb⟩
        · exact Or.inl (.step (notmem_w u hPu hu) hadj' hdir)
        · exact Or.inr ⟨.step (notmem_w u hPu hu) hadj' hxr, hrb⟩
  rcases direct_or_r_aux a.1 b.1 hw rfl a.2 with hdir | ⟨har, hrb⟩
  · exact hdir
  · have hbr : WalkAvoid (subGraph G P) [⟨w, hPw⟩] b ⟨r, hPr⟩ :=
      to_r_aux b.1 r (walkAvoid_symm hrb) rfl b.2
    exact walkAvoid_trans har (walkAvoid_symm hbr)

/-- Helper: shorten a `WalkLen G x r k` to a `WalkLen (subGraph G P) ⟨x, hPx⟩ ⟨r, hPr⟩ k'`
    with `k' ≤ k` whenever `P` is closed under adjacency away from `r`. -/
theorem walkLen_subGraph_of_closed {G : Graph V} {r : V}
    (P : V → Prop) [DecidablePred P] (hPr : P r)
    (hclosed : ∀ u v, P u → u ≠ r → G.adj u v → P v)
    {x : V} (hPx : P x) {k : Nat} (hw : WalkLen G x r k) :
    ∃ k', k' ≤ k ∧ WalkLen (subGraph G P) ⟨x, hPx⟩ ⟨r, hPr⟩ k' := by
  have aux : ∀ (u y : V) (m : Nat), WalkLen G u y m → y = r → ∀ (hPu : P u),
      ∃ m', m' ≤ m ∧ WalkLen (subGraph G P) ⟨u, hPu⟩ ⟨r, hPr⟩ m' := by
    intro u y m hwalk
    induction hwalk with
    | @refl u =>
      intro hur hPu
      subst u
      exact ⟨0, Nat.le_refl 0, .refl _⟩
    | @step u v z m' hadj _ ih =>
      intro hzr hPu
      by_cases hur : u = r
      · subst u; exact ⟨0, Nat.zero_le _, .refl _⟩
      · have hPv : P v := hclosed u v hPu hur hadj
        have hadj' : (subGraph G P).adj ⟨u, hPu⟩ ⟨v, hPv⟩ := hadj
        obtain ⟨t, ht, hwt⟩ := ih hzr hPv
        exact ⟨t + 1, by omega, .step hadj' hwt⟩
  exact aux x r k hw rfl hPx

/-- **Root-Block Binary Peeling Theorem:**
    If `G'` is connected, `Within G' r'`, and `G' - w` is connected for every `w ≠ r'`
    (so `r'` is the only possible cut-vertex of `G'`), and `GoalBelow M` holds with `G'.order < M`,
    then `π(G' □ K₂, (r', 0)) ≤ 2 * π(G', r')`! -/
theorem block_prism_wins {M : Nat} (hbelow : GoalBelow M) :
    ∀ (n : Nat) (W : Type) [DecidableEq W] (H : Graph W) (cH : Connected H) (rH : W),
      H.order = n → H.order < M → Within H rH →
      (∀ w : W, w ≠ rH → ∀ u v : W, u ≠ w → v ≠ w → WalkAvoid H [w] u v) →
      piRooted (Cart H K2Graph) (Cart_connected cH edge_connected) (rH, 0) 1 ≤
        2 * piRooted H cH rH 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W inst H cH rH hord hlt hd hnocut
    classical
    by_cases hle2 : H.order ≤ 2
    · exact order_le_two_prism_wins H cH rH hle2
    -- Now `3 ≤ H.order`; pick any `v₀ ≠ rH`
    have hex_v0 : ∃ v₀ : W, v₀ ≠ rH := by
      apply Classical.byContradiction; intro hno
      have hall : ∀ v : W, v = rH := fun v => Classical.byContradiction fun h => hno ⟨v, h⟩
      have hle1 : H.order ≤ 1 := by
        have h1 : H.order = total H.verts (fun _ => 1) := by
          rw [total_const]; unfold Graph.order; omega
        have h2 : total H.verts (fun _ => 1) = total H.verts (fun x => if x = rH then 1 else 0) :=
          total_congr fun x _ => by rw [hall x]; simp
        rw [h1, h2, total_ite_eq H.nodup (H.complete rH) 1]
        omega
      omega
    obtain ⟨v₀, hv0r⟩ := hex_v0
    -- Case 1: `H - rH` is connected -> `H` is 2-connected -> done by `GoalBelow M`!
    by_cases hconn_r : ∀ u : W, u ≠ rH → WalkAvoid H [rH] v₀ u
    · have hk2 : IsKConnected H 2 := by
        refine ⟨by omega, fun S hS u v hu hv => ?_⟩
        cases S with
        | nil =>
          obtain ⟨k, hwk⟩ := cH u v
          clear hS hu hv
          induction hwk with
          | refl => exact .refl (by simp)
          | step hadj _ ihw => exact .step (by simp) hadj ihw
        | cons w tl =>
          cases tl with
          | nil =>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
            by_cases hwr : w = rH
            · subst w
              exact walkAvoid_trans (walkAvoid_symm (hconn_r u hu)) (hconn_r v hv)
            · exact hnocut w hwr u v hu hv
          | cons _ _ => simp at hS; omega
      exact hbelow W H cH rH hlt hd hk2
    -- Case 2: `H - rH` is disconnected! Split into `P` (comp of `v₀` + `rH`) and `Q` (rest + `rH`)
    have hex_u0 : ∃ u₀ : W, u₀ ≠ rH ∧ ¬ WalkAvoid H [rH] v₀ u₀ := by
      apply Classical.byContradiction; intro hno
      apply hconn_r; intro u hur
      apply Classical.byContradiction; intro hna
      exact hno ⟨u, hur, hna⟩
    obtain ⟨u₀, hu0r, hu0_not⟩ := hex_u0
    let P : W → Prop := fun x => x = rH ∨ WalkAvoid H [rH] v₀ x
    let Q : W → Prop := fun x => x = rH ∨ ¬ WalkAvoid H [rH] v₀ x
    have hPr : P rH := Or.inl rfl
    have hQr : Q rH := Or.inl rfl
    have hcov : ∀ v, P v ∨ Q v := fun v => by
      by_cases h : WalkAvoid H [rH] v₀ v
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
    have hdisj : ∀ v, P v → Q v → v = rH := by
      intro v hP hQ
      rcases hP with rfl | h1
      · rfl
      · rcases hQ with rfl | h2
        · rfl
        · exact absurd h1 h2
    have hPclosed : ∀ u v, P u → u ≠ rH → H.adj u v → P v := by
      intro u v hPu hur hadj
      by_cases hvr : v = rH
      · exact Or.inl hvr
      · rcases hPu with rfl | hw
        · exact absurd rfl hur
        · exact Or.inr (walkAvoid_trans hw (.step (by simp [hur]) hadj (.refl (by simp [hvr]))))
    have hQclosed : ∀ u v, Q u → u ≠ rH → H.adj u v → Q v := by
      intro u v hQu hur hadj
      by_cases hvr : v = rH
      · exact Or.inl hvr
      · rcases hQu with rfl | hnw
        · exact absurd rfl hur
        · right; intro hwalk
          exact hnw (walkAvoid_trans hwalk (.step (by simp [hvr]) (H.symm hadj) (.refl (by simp [hur]))))
    have hnoedge : ∀ u v, P u → u ≠ rH → Q v → v ≠ rH → ¬ H.adj u v := by
      intro u v hPu hur hQv hvr hadj
      exact hvr (hdisj v (hPclosed u v hPu hur hadj) hQv)
    let H1 := subGraph H P
    let H2 := subGraph H Q
    let r1 : {x : W // P x} := ⟨rH, hPr⟩
    let r2 : {x : W // Q x} := ⟨rH, hQr⟩
    have hord1_lt : H1.order < H.order :=
      subGraph_order_lt H P (u := u₀) (fun h => by rcases h with h | h; exact hu0r h; exact hu0_not h)
    have hord2_lt : H2.order < H.order :=
      subGraph_order_lt H Q (u := v₀) (fun h => by
        rcases h with h | h
        · exact hv0r h
        · exact h (.refl (by simp [hv0r])))
    have hd1 : Within H1 r1 := fun ⟨x, hPx⟩ => by
      obtain ⟨k, hk, hwk⟩ := hd x
      obtain ⟨k', hk', hwk'⟩ := walkLen_subGraph_of_closed P hPr hPclosed hPx hwk
      exact ⟨k', by omega, hwk'⟩
    have hd2 : Within H2 r2 := fun ⟨x, hQx⟩ => by
      obtain ⟨k, hk, hwk⟩ := hd x
      obtain ⟨k', hk', hwk'⟩ := walkLen_subGraph_of_closed Q hQr hQclosed hQx hwk
      exact ⟨k', by omega, hwk'⟩
    have c1 : Connected H1 := fun a b => by
      obtain ⟨ka, _, hwa⟩ := hd1 a
      obtain ⟨kb, _, hwb⟩ := hd1 b
      exact ⟨ka + kb, walkLen_trans hwa (walkLen_symm hwb)⟩
    have c2 : Connected H2 := fun a b => by
      obtain ⟨ka, _, hwa⟩ := hd2 a
      obtain ⟨kb, _, hwb⟩ := hd2 b
      exact ⟨ka + kb, walkLen_trans hwa (walkLen_symm hwb)⟩
    have hnocut1 : ∀ w : {x : W // P x}, w ≠ r1 → ∀ a b, a ≠ w → b ≠ w → WalkAvoid H1 [w] a b := by
      intro w hwr a b haw hbw
      have hwr' : w.1 ≠ rH := fun h => hwr (Subtype.ext h)
      have haw' : a.1 ≠ w.1 := fun h => haw (Subtype.ext h)
      have hbw' : b.1 ≠ w.1 := fun h => hbw (Subtype.ext h)
      exact walkAvoid_subGraph_of_closed P hPr hPclosed w.2 hwr' haw' hbw'
        (hnocut w.1 hwr' a.1 b.1 haw' hbw')
    have hnocut2 : ∀ w : {x : W // Q x}, w ≠ r2 → ∀ a b, a ≠ w → b ≠ w → WalkAvoid H2 [w] a b := by
      intro w hwr a b haw hbw
      have hwr' : w.1 ≠ rH := fun h => hwr (Subtype.ext h)
      have haw' : a.1 ≠ w.1 := fun h => haw (Subtype.ext h)
      have hbw' : b.1 ≠ w.1 := fun h => hbw (Subtype.ext h)
      exact walkAvoid_subGraph_of_closed Q hQr hQclosed w.2 hwr' haw' hbw'
        (hnocut w.1 hwr' a.1 b.1 haw' hbw')
    have hIH1 := ih H1.order (by omega) {x : W // P x} H1 c1 r1 rfl (by omega) hd1 hnocut1
    have hIH2 := ih H2.order (by omega) {x : W // Q x} H2 c2 r2 rfl (by omega) hd2 hnocut2
    -- Super-additivity: `p1 + p2 ≤ p + 1`
    let p1 := piRooted H1 c1 r1 1
    let p2 := piRooted H2 c2 r2 1
    let p := piRooted H cH rH 1
    have hp1_pos : 1 ≤ p1 := piRooted_ge_order H1 c1 r1 |> Nat.le_trans (by
      have h1 : H1.order = total H1.verts (fun _ => 1) := by
        rw [total_const]; unfold Graph.order; omega
      have hle := le_total_of_mem (f := fun _ => 1) (H1.complete r1)
      omega)
    have hp2_pos : 1 ≤ p2 := piRooted_ge_order H2 c2 r2 |> Nat.le_trans (by
      have h1 : H2.order = total H2.verts (fun _ => 1) := by
        rw [total_const]; unfold Graph.order; omega
      have hle := le_total_of_mem (f := fun _ => 1) (H2.complete r2)
      omega)
    have hglue_pi : p1 + p2 ≤ p + 1 := by
      obtain ⟨L1, hm1, hlose1⟩ := (piRooted_spec H1 c1 r1 1).2 (by omega)
      obtain ⟨L2, hm2, hlose2⟩ := (piRooted_spec H2 c2 r2 1).2 (by omega)
      have hL1r : L1 r1 = 0 := Nat.eq_zero_of_not_pos fun hp => hlose1 ⟨L1, .refl _, hp⟩
      have hL2r : L2 r2 = 0 := Nat.eq_zero_of_not_pos fun hp => hlose2 ⟨L2, .refl _, hp⟩
      let L : Board W := fun v => if v = rH then 0
        else if hP : P v then L1 ⟨v, hP⟩
        else if hQ : Q v then L2 ⟨v, hQ⟩ else 0
      have hLlose : ¬ Solves H L rH :=
        glue_loses_at_root P Q hPr hQr hcov hdisj hnoedge L1 L2 hlose1 hlose2
      have hLmass : mass H L = mass H1 L1 + mass H2 L2 := by
        unfold mass
        rw [total_subGraph H P L1, total_subGraph H Q L2, ← total_add]
        apply total_congr; intro v _
        by_cases hvr : v = rH
        · subst v
          simp only [L, if_true, dif_pos hPr, dif_pos hQr]
          change 0 = L1 r1 + L2 r2
          omega
        · rcases hcov v with hPv | hQv
          · have hnQ : ¬ Q v := fun hQ => hvr (hdisj v hPv hQ)
            simp [L, hvr, hPv, hnQ]
          · have hnP : ¬ P v := fun hP => hvr (hdisj v hP hQv)
            simp [L, hvr, hnP, hQv]
      have hltp : mass H L < p := piRooted_gt_of_fail H cH rH 1 hLlose
      omega
    -- Now prove the prism bound on `H`!
    apply piRooted_le_of_upper
    intro C hmass
    rw [← layers C]
    let A := fibre C 0
    let B := fibre C 1
    have hAB : 2 * p ≤ mass H A + mass H B := by
      have hml : mass (Cart H K2Graph) C = mass H A + mass H B := mass_layers (G := H) C
      omega
    by_cases ha : 1 ≤ A rH
    · exact done0 ha
    by_cases hb2 : 2 ≤ B rH
    · exact done1 hb2
    by_cases hb1 : B rH = 1
    · -- `B rH = 1`, so `mass A + mass (less B rH 1) ≥ 2p - 1`, hence either `A` wins or `B - 1_r` delivers 1 to `r`.
      have hBm : mass H (less B rH 1) + 1 = mass H B := mass_less (G := H) (by omega)
      by_cases hAp : p ≤ mass H A
      · exact solves0 ((piRooted_spec H cH rH 1).1 A hAp)
      · have hBp : p ≤ mass H (less B rH 1) := by omega
        have hdel1 : Delivers H (less B rH 1) rH 1 := (piRooted_spec H cH rH 1).1 _ hBp
        have hdel_r : Delivers H (single rH 1) rH 1 := ⟨single rH 1, .refl _, by simp [single]⟩
        have hdel2 : Delivers H B rH 2 := by
          have hadd : addBoard (less B rH 1) (single rH 1) = B := by
            funext v; by_cases hv : v = rH
            · subst v; simp [addBoard, less, single, hb1]
            · simp [addBoard, less, single, hv]
          rw [← hadd]; exact plus hdel1 hdel_r
        exact solves1 hdel2
    -- Case `A rH = 0` and `B rH = 0`: restrict `(A, B)` to `H1` and `H2`.
    have hAr0 : A rH = 0 := by omega
    have hBr0 : B rH = 0 := by omega
    let A1 : Board {x : W // P x} := fun x => A x.1
    let B1 : Board {x : W // P x} := fun x => B x.1
    let A2 : Board {x : W // Q x} := fun x => A x.1
    let B2 : Board {x : W // Q x} := fun x => B x.1
    have hmass_split : ∀ X : Board W, X rH = 0 →
        mass H X = mass H1 (fun x => X x.1) + mass H2 (fun x => X x.1) := by
      intro X hXr
      unfold mass
      rw [total_subGraph H P (fun x => X x.1), total_subGraph H Q (fun x => X x.1), ← total_add]
      apply total_congr; intro v _
      by_cases hvr : v = rH
      · subst v; simp [hPr, hQr, hXr]
      · rcases hcov v with hPv | hQv
        · have hnQ : ¬ Q v := fun hQ => hvr (hdisj v hPv hQ)
          simp [hPv, hnQ]
        · have hnP : ¬ P v := fun hP => hvr (hdisj v hP hQv)
          simp [hnP, hQv]
    have hmA : mass H A = mass H1 A1 + mass H2 A2 := hmass_split A hAr0
    have hmB : mass H B = mass H1 B1 + mass H2 B2 := hmass_split B hBr0
    have hsum12 : (mass H1 A1 + mass H1 B1) + (mass H2 A2 + mass H2 B2) ≥ 2 * p1 + 2 * p2 - 2 := by
      omega
    -- Helper to lift a win on `H1` or `H2`
    have lift1_win : Solves (Cart H1 K2Graph) (two A1 B1) (r1, 0) →
        Solves (Cart H K2Graph) (two A B) (rH, 0) := fun hw => by
      refine solves_mono _ ?_ (solves_extendCart hw)
      rintro ⟨v, i⟩
      by_cases hPv : P v
      · simp only [extendCart, dif_pos hPv]
        rcases fin2_cases i with rfl | rfl <;> simp [two, A1, B1]
      · simp only [extendCart, dif_neg hPv]; exact Nat.zero_le _
    have lift2_win : Solves (Cart H2 K2Graph) (two A2 B2) (r2, 0) →
        Solves (Cart H K2Graph) (two A B) (rH, 0) := fun hw => by
      refine solves_mono _ ?_ (solves_extendCart hw)
      rintro ⟨v, i⟩
      by_cases hQv : Q v
      · simp only [extendCart, dif_pos hQv]
        rcases fin2_cases i with rfl | rfl <;> simp [two, A2, B2]
      · simp only [extendCart, dif_neg hQv]; exact Nat.zero_le _
    by_cases h1big : 2 * p1 ≤ mass H1 A1 + mass H1 B1
    · apply lift1_win
      apply (piRooted_spec (Cart H1 K2Graph) (Cart_connected c1 edge_connected) (r1, 0) 1).1
      rw [mass_cart_K2, two_zero, two_one]; exact Nat.le_trans hIH1 h1big
    by_cases h2big : 2 * p2 ≤ mass H2 A2 + mass H2 B2
    · apply lift2_win
      apply (piRooted_spec (Cart H2 K2Graph) (Cart_connected c2 edge_connected) (r2, 0) 1).1
      rw [mass_cart_K2, two_zero, two_one]; exact Nat.le_trans hIH2 h2big
    -- Both are `2*p_i - 1`: each either solves `A` directly or delivers 1 in `B`!
    by_cases hA1 : p1 ≤ mass H1 A1
    · exact lift1_win (solves0 ((piRooted_spec H1 c1 r1 1).1 A1 hA1))
    by_cases hA2 : p2 ≤ mass H2 A2
    · exact lift2_win (solves0 ((piRooted_spec H2 c2 r2 1).1 A2 hA2))
    have hB1 : p1 ≤ mass H1 B1 := by omega
    have hB2 : p2 ≤ mass H2 B2 := by omega
    have hd1B : Delivers H (extendBoard P B1) rH 1 :=
      delivers_extendBoard ((piRooted_spec H1 c1 r1 1).1 B1 hB1)
    have hd2B : Delivers H (extendBoard Q B2) rH 1 :=
      delivers_extendBoard ((piRooted_spec H2 c2 r2 1).1 B2 hB2)
    have hleB : leBoard (addBoard (extendBoard P B1) (extendBoard Q B2)) B := by
      intro v
      by_cases hvr : v = rH
      · subst v; simp [addBoard, extendBoard, hPr, hQr, B1, B2, hBr0]
      · rcases hcov v with hPv | hQv
        · have hnQ : ¬ Q v := fun hQ => hvr (hdisj v hPv hQ)
          simp [addBoard, extendBoard, hPv, hnQ, B1]
        · have hnP : ¬ P v := fun hP => hvr (hdisj v hP hQv)
          simp [addBoard, extendBoard, hnP, hQv, B2]
    exact solves1 (delivers_mono H hleB (plus hd1B hd2B))

end SubGraphAndBlocks

/-! ## 3. Universal Subset Contraction into `r` (`contractGraph`, `contraction_pi_le`) -/

section Contraction

variable {V : Type} [DecidableEq V]

/-- Contract a nonempty (or arbitrary) subset `S ⊆ V \ {r}` into the root `r`.
    Vertices are `{v : V // ¬ S v}`, with `⟨r, hnr⟩` representing the merged root `S ∪ {r}`. -/
def contractGraph (G : Graph V) (r : V) (S : V → Prop) [DecidablePred S] (_hnr : ¬ S r) :
    Graph {v : V // ¬ S v} where
  verts := (subGraph G (fun v => ¬ S v)).verts
  nodup := (subGraph G (fun v => ¬ S v)).nodup
  complete := (subGraph G (fun v => ¬ S v)).complete
  adj := fun x y =>
    x ≠ y ∧
    ((x.1 = r ∧ (G.adj r y.1 ∨ ∃ s, S s ∧ G.adj s y.1)) ∨
     (y.1 = r ∧ (G.adj x.1 r ∨ ∃ s, S s ∧ G.adj x.1 s)) ∨
     (x.1 ≠ r ∧ y.1 ≠ r ∧ G.adj x.1 y.1))
  irrefl := fun x h => h.1 rfl
  symm := by
    intro x y ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨hxr, hadj⟩ | ⟨hyr, hadj⟩ | ⟨hxr, hyr, hadj⟩
    · right; left; refine ⟨hxr, ?_⟩
      rcases hadj with h1 | ⟨s, hSs, h1⟩
      · exact Or.inl (G.symm h1)
      · exact Or.inr ⟨s, hSs, G.symm h1⟩
    · left; refine ⟨hyr, ?_⟩
      rcases hadj with h1 | ⟨s, hSs, h1⟩
      · exact Or.inl (G.symm h1)
      · exact Or.inr ⟨s, hSs, G.symm h1⟩
    · right; right; exact ⟨hyr, hxr, G.symm hadj⟩

/-- Count of vertices in `S`. -/
def countPred (G : Graph V) (S : V → Prop) [DecidablePred S] : Nat :=
  total G.verts (fun v => if S v then 1 else 0)

theorem contractGraph_order (G : Graph V) (r : V) (S : V → Prop) [DecidablePred S] (hnr : ¬ S r) :
    (contractGraph G r S hnr).order + countPred G S = G.order := by
  change (subGraph G (fun v => ¬ S v)).order + countPred G S = G.order
  rw [subGraph_order_eq, filter_len_eq_total_prop]
  unfold countPred
  rw [← total_add]
  have h1 : G.order = total G.verts (fun _ => 1) := by
    rw [total_const]; unfold Graph.order; omega
  rw [h1]
  apply total_congr; intro v _
  by_cases h : S v <;> simp [h]

theorem contractGraph_order_lt (G : Graph V) (r : V) (S : V → Prop) [DecidablePred S] (hnr : ¬ S r)
    {s₀ : V} (hs0 : S s₀) : (contractGraph G r S hnr).order < G.order := by
  have heq := contractGraph_order G r S hnr
  have hpos : 1 ≤ countPred G S := by
    unfold countPred
    have hle := le_total_of_mem (f := fun v => if S v then 1 else 0) (G.complete s₀)
    simpa [hs0] using hle
  omega

/-- Projection map `V → {v : V // ¬ S v}` sending `S ∪ {r}` to `⟨r, hnr⟩`. -/
def projV (r : V) (S : V → Prop) [DecidablePred S] (hnr : ¬ S r) (v : V) : {x : V // ¬ S x} :=
  if h : S v then ⟨r, hnr⟩ else ⟨v, h⟩

theorem projV_adj_or_eq {G : Graph V} {r : V} {S : V → Prop} [DecidablePred S] (hnr : ¬ S r)
    {u v : V} (hadj : G.adj u v) :
    projV r S hnr u = projV r S hnr v ∨
    (contractGraph G r S hnr).adj (projV r S hnr u) (projV r S hnr v) := by
  by_cases hSu : S u <;> by_cases hSv : S v
  · left; simp [projV, hSu, hSv]
  · by_cases hvr : v = r
    · subst hvr; left; simp [projV, hSu, hSv]
    · right
      simp only [projV, dif_pos hSu, dif_neg hSv]
      refine ⟨fun h => hvr (congrArg Subtype.val h).symm, Or.inl ⟨rfl, Or.inr ⟨u, hSu, hadj⟩⟩⟩
  · by_cases hur : u = r
    · subst hur; left; simp [projV, hSu, hSv]
    · right
      simp only [projV, dif_neg hSu, dif_pos hSv]
      refine ⟨fun h => hur (congrArg Subtype.val h), Or.inr (Or.inl ⟨rfl, Or.inr ⟨v, hSv, hadj⟩⟩)⟩
  · have huv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
    right
    simp only [projV, dif_neg hSu, dif_neg hSv]
    refine ⟨fun h => huv (congrArg Subtype.val h), ?_⟩
    by_cases hur : u = r
    · subst hur; exact Or.inl ⟨rfl, Or.inl hadj⟩
    by_cases hvr : v = r
    · subst hvr; exact Or.inr (Or.inl ⟨rfl, Or.inl hadj⟩)
    · exact Or.inr (Or.inr ⟨hur, hvr, hadj⟩)

theorem contractGraph_within {G : Graph V} {r : V} (S : V → Prop) [DecidablePred S] (hnr : ¬ S r)
    (hd : Within G r) : Within (contractGraph G r S hnr) ⟨r, hnr⟩ := by
  intro ⟨x, hnx⟩
  obtain ⟨k, hk, hwk⟩ := hd x
  have aux : ∀ (u y : V) (m : Nat), WalkLen G u y m → y = r →
      ∃ m', m' ≤ m ∧ WalkLen (contractGraph G r S hnr) (projV r S hnr u) ⟨r, hnr⟩ m' := by
    intro u y m hw
    induction hw with
    | @refl a =>
      intro har
      subst a
      refine ⟨0, Nat.le_refl 0, ?_⟩
      simp [projV, hnr]; exact .refl _
    | @step a b _ m' hadj _ ih =>
      intro hyr
      obtain ⟨t, ht, hwt⟩ := ih hyr
      rcases projV_adj_or_eq hnr hadj with heq | hadj'
      · rw [heq]; exact ⟨t, by omega, hwt⟩
      · exact ⟨t + 1, by omega, .step hadj' hwt⟩
  obtain ⟨k', hk', hwk'⟩ := aux x r k hwk rfl
  have hpx : projV r S hnr x = ⟨x, hnx⟩ := by simp [projV, hnx]
  rw [hpx] at hwk'
  exact ⟨k', by omega, hwk'⟩

theorem contractGraph_connected {G : Graph V} {r : V} (S : V → Prop) [DecidablePred S] (hnr : ¬ S r)
    (c : Connected G) : Connected (contractGraph G r S hnr) := by
  intro ⟨a, hna⟩ ⟨b, hnb⟩
  obtain ⟨k, hwk⟩ := c a b
  have aux : ∀ {u v : V} {m : Nat}, WalkLen G u v m →
      ∃ m', WalkLen (contractGraph G r S hnr) (projV r S hnr u) (projV r S hnr v) m' := by
    intro u v m hw
    induction hw with
    | refl => exact ⟨0, .refl _⟩
    | @step x y z _ hadj _ ih =>
      obtain ⟨t, hwt⟩ := ih
      rcases projV_adj_or_eq hnr hadj with heq | hadj'
      · rw [heq]; exact ⟨t, hwt⟩
      · exact ⟨t + 1, .step hadj' hwt⟩
  obtain ⟨m', hwm'⟩ := aux hwk
  have hpa : projV r S hnr a = ⟨a, hna⟩ := by simp [projV, hna]
  have hpb : projV r S hnr b = ⟨b, hnb⟩ := by simp [projV, hnb]
  rw [hpa, hpb] at hwm'
  exact ⟨m', hwm'⟩

/-- Contracting `S` into `r` on a 2-connected graph `G` creates NO cut-vertex other than `⟨r, hnr⟩`. -/
theorem contractGraph_no_other_cut {G : Graph V} {r : V} (S : V → Prop) [DecidablePred S]
    (hnr : ¬ S r) (hk : IsKConnected G 2) :
    ∀ w : {v : V // ¬ S v}, w ≠ ⟨r, hnr⟩ →
      ∀ a b : {v : V // ¬ S v}, a ≠ w → b ≠ w →
        WalkAvoid (contractGraph G r S hnr) [w] a b := by
  intro w hwr a b haw hbw
  have hwr' : w.1 ≠ r := fun h => hwr (Subtype.ext h)
  have haw' : a.1 ≠ w.1 := fun h => haw (Subtype.ext h)
  have hbw' : b.1 ≠ w.1 := fun h => hbw (Subtype.ext h)
  have hwalk := hk.2 [w.1] (by simp) a.1 b.1 (by simp [haw']) (by simp [hbw'])
  have aux : ∀ {u v : V}, WalkAvoid G [w.1] u v →
      WalkAvoid (contractGraph G r S hnr) [w] (projV r S hnr u) (projV r S hnr v) := by
    intro u v hw
    induction hw with
    | @refl x hx =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      apply WalkAvoid.refl
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      intro heq
      by_cases hSx : S x
      · simp [projV, hSx] at heq; exact hwr heq.symm
      · simp [projV, hSx] at heq; exact hx (congrArg Subtype.val heq)
    | @step x y z hx hadj _ ih =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases projV_adj_or_eq hnr hadj with heq | hadj'
      · rw [heq]; exact ih
      · refine .step ?_ hadj' ih
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        intro heq
        by_cases hSx : S x
        · simp [projV, hSx] at heq; exact hwr heq.symm
        · simp [projV, hSx] at heq; exact hx (congrArg Subtype.val heq)
  have hpa : projV r S hnr a.1 = a := by simp [projV, a.2]
  have hpb : projV r S hnr b.1 = b := by simp [projV, b.2]
  simpa [hpa, hpb] using aux hwalk

/-- **Universal Contraction Lemma (`π(G / (S ∪ {r}), r') + |S| ≤ π(G, r)`):**
    Holds for EVERY finite connected graph `G`, root `r`, and vertex subset `S ⊆ V \ {r}`! -/
theorem contraction_pi_le (G : Graph V) (c : Connected G) (r : V)
    (S : V → Prop) [DecidablePred S] (hnr : ¬ S r) :
    piRooted (contractGraph G r S hnr) (contractGraph_connected S hnr c) ⟨r, hnr⟩ 1 +
      countPred G S ≤ piRooted G c r 1 := by
  let G' := contractGraph G r S hnr
  let c' := contractGraph_connected S hnr c
  let r' : {v : V // ¬ S v} := ⟨r, hnr⟩
  have hp_ge : countPred G S ≤ piRooted G c r 1 := by
    have h1 := piRooted_ge_order G c r
    have h2 := contractGraph_order G r S hnr
    omega
  -- Show `HasRootedUpper G' r' 1 (piRooted G c r 1 - countPred G S)`
  suffices hup : piRooted G' c' r' 1 ≤ piRooted G c r 1 - countPred G S by
    change piRooted G' c' r' 1 + countPred G S ≤ piRooted G c r 1; omega
  apply piRooted_le_of_upper
  intro X' hmass'
  by_cases hr1 : 1 ≤ X' r'
  · exact ⟨X', .refl _, hr1⟩
  have hXr0 : X' r' = 0 := by omega
  -- Lift `X'` to `G` by placing `1` on every `s ∈ S`, `0` on `r`, and `X'` elsewhere
  let X : Board V := fun v => if h : S v then 1 else X' ⟨v, h⟩
  have hmassX : mass G X = mass G' X' + countPred G S := by
    unfold mass G' contractGraph countPred
    rw [total_subGraph G (fun v => ¬ S v) X', ← total_add]
    apply total_congr; intro v _
    by_cases hSv : S v
    · simp [X, hSv]
    · simp [X, hSv]
  have hwinG : Solves G X r := (piRooted_spec G c r 1).1 X (by omega)
  obtain ⟨E, hr, hEr⟩ := hwinG
  obtain ⟨n, hrf⟩ := reach_to_reachF hr
  -- Induct on `ReachF G n B E`: as long as `B r = 0` and `∀ s ∈ S, B s = 1`, no step leaves `S ∪ {r}`
  have aux : ∀ (k : Nat) (B : Board V) (B' : Board {v : V // ¬ S v}),
      B r = 0 → (∀ s, S s → B s = 1) →
      (∀ x : {v : V // ¬ S v}, B' x = B x.1) →
      ReachF G k B E → Solves G' B' r' := by
    intro k
    induction k with
    | zero =>
      intro B B' hBr _ _ h0
      cases h0; omega
    | succ k ih =>
      intro B B' hBr hBS hmatch hstep
      cases hstep with
      | @cons _ _ B1 _ hs hrest =>
        rcases hs with ⟨u, v, hadj, h2u, hu, hv, hoth⟩
        have hur : u ≠ r := fun h => by subst h; omega
        have hnSu : ¬ S u := fun h => by have := hBS u h; omega
        have h2u' : 2 ≤ B' ⟨u, hnSu⟩ := by rw [hmatch]; exact h2u
        by_cases hdest : v = r ∨ S v
        · -- Step `u → v` enters `S ∪ {r}` -> projects to `⟨u, hnSu⟩ → r'` in `G'`, winning!
          have hadj' : G'.adj ⟨u, hnSu⟩ r' := by
            refine ⟨fun h => hur (congrArg Subtype.val h), Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
            rcases hdest with rfl | hSv
            · exact Or.inl hadj
            · exact Or.inr ⟨v, hSv, hadj⟩
          refine ⟨hop B' ⟨u, hnSu⟩ r', reach_step (hop_step hadj' h2u'), ?_⟩
          have hne : r' ≠ ⟨u, hnSu⟩ := fun h => hur (congrArg Subtype.val h).symm
          simp [hop, hne]
        · -- Step `u → v` stays outside `S ∪ {r}` -> replay in `G'` and apply IH!
          have hvr : v ≠ r := fun h => hdest (Or.inl h)
          have hnSv : ¬ S v := fun h => hdest (Or.inr h)
          have huv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
          have hadj' : G'.adj ⟨u, hnSu⟩ ⟨v, hnSv⟩ :=
            ⟨fun h => huv (congrArg Subtype.val h), Or.inr (Or.inr ⟨hur, hvr, hadj⟩)⟩
          let B1' : Board {x : V // ¬ S x} := hop B' ⟨u, hnSu⟩ ⟨v, hnSv⟩
          have hstep' : Step G' B' B1' := hop_step hadj' h2u'
          have hsol1 : Solves G' B1' r' := by
            refine ih B1 B1' ?_ ?_ ?_ hrest
            · rw [hoth r hur.symm hvr.symm]; exact hBr
            · intro s hSs
              have hsu : s ≠ u := fun h => hnSu (h ▸ hSs)
              have hsv : s ≠ v := fun h => hnSv (h ▸ hSs)
              rw [hoth s hsu hsv]; exact hBS s hSs
            · intro ⟨x, hnx⟩
              by_cases hxu : x = u
              · subst x
                have heq : (⟨u, hnx⟩ : {w // ¬ S w}) = ⟨u, hnSu⟩ := rfl
                have hmu : B' ⟨u, hnSu⟩ = B u := hmatch ⟨u, hnSu⟩
                simp only [B1', hop, heq, if_true]; omega
              by_cases hxv : x = v
              · subst x
                have heq : (⟨v, hnx⟩ : {w // ¬ S w}) = ⟨v, hnSv⟩ := rfl
                have hne : (⟨v, hnSv⟩ : {w // ¬ S w}) ≠ ⟨u, hnSu⟩ := fun h => huv (congrArg Subtype.val h).symm
                have hmv : B' ⟨v, hnSv⟩ = B v := hmatch ⟨v, hnSv⟩
                simp only [B1', hop, heq, if_neg hne, if_true]; omega
              · have hne1 : (⟨x, hnx⟩ : {w // ¬ S w}) ≠ ⟨u, hnSu⟩ := fun h => hxu (congrArg Subtype.val h)
                have hne2 : (⟨x, hnx⟩ : {w // ¬ S w}) ≠ ⟨v, hnSv⟩ := fun h => hxv (congrArg Subtype.val h)
                simp only [B1', hop, if_neg hne1, if_neg hne2]
                rw [hoth x hxu hxv]; exact hmatch ⟨x, hnx⟩
          exact Solves.of_step hstep' hsol1
  refine aux n X X' ?_ ?_ ?_ hrf
  · simp only [X, dif_neg hnr]; exact hXr0
  · intro s hSs; simp [X, hSs]
  · intro ⟨x, hnx⟩; simp [X, hnx]

/-! ## 4. Master Protected-Absorption Subset Contraction Theorem -/

/-- Protected-Absorption criteria for contracting `S` into `r` on `(A₀, B₀)` with a protected
    Layer-0 set `P` (`P ∩ (S ∪ {r}) = ∅`, `∀ z ∈ P, 1 ≤ A₀ z`). -/
structure ProtectedAbsorb (G : Graph V) (r : V)
    (S P : V → Prop) (A₀ B₀ : Board V) : Prop where
  nrS : ¬ S r
  nrP : ¬ P r
  disjSP : ∀ x, S x → ¬ P x
  initP : ∀ z, P z → 1 ≤ A₀ z
  -- Reaching `2` on any `z ∈ P` in Layer 0 while `A ≥ 1` on `P` immediately wins `(r, 0)`.
  winP : ∀ A B : Board V, (∀ z, P z → 1 ≤ A z) → (∃ z, P z ∧ 2 ≤ A z) →
    Solves (Cart G K2Graph) (two A B) (r, 0)
  -- Any arrival at `(s, 0)` (`s ∈ S`) wins `(r, 0)` when `A ≥ A₀, B ≥ B₀` on `S` and `A ≥ 1` on `P`.
  absorb0 : ∀ (A B : Board V) (s : V), S s →
    (∀ x, S x → A₀ x ≤ A x ∧ B₀ x ≤ B x) → (∀ z, P z → 1 ≤ A z) →
    Solves (Cart G K2Graph) (two (addBoard A (single s 1)) B) (r, 0)
  -- An arrival at `(s, 1)` together with `1` pebble at `(r, 1)` wins `(r, 0)`.
  absorb1r : ∀ (A B : Board V) (s : V), S s →
    (∀ x, S x → A₀ x ≤ A x ∧ B₀ x ≤ B x) → (∀ z, P z → 1 ≤ A z) →
    1 ≤ B r →
    Solves (Cart G K2Graph) (two A (addBoard B (single s 1))) (r, 0)
  -- Two arrivals at `S × {1}` (same or distinct `s₁, s₂ ∈ S`) win `(r, 0)`.
  absorb11 : ∀ (A B : Board V) (s₁ s₂ : V), S s₁ → S s₂ →
    (∀ x, S x → A₀ x ≤ A x ∧ B₀ x ≤ B x) → (∀ z, P z → 1 ≤ A z) →
    Solves (Cart G K2Graph) (two A (addBoard (addBoard B (single s₁ 1)) (single s₂ 1))) (r, 0)

/-- Stronger (simpler) sufficient condition: EVERY single arrival at `(s, 0)` OR `(s, 1)` wins. -/
theorem protectedAbsorb_of_single {G : Graph V} {r : V}
    {S P : V → Prop} {A₀ B₀ : Board V}
    (nrS : ¬ S r) (nrP : ¬ P r) (disjSP : ∀ x, S x → ¬ P x)
    (initP : ∀ z, P z → 1 ≤ A₀ z)
    (winP : ∀ A B : Board V, (∀ z, P z → 1 ≤ A z) → (∃ z, P z ∧ 2 ≤ A z) →
      Solves (Cart G K2Graph) (two A B) (r, 0))
    (abs0 : ∀ (A B : Board V) (s : V), S s →
      (∀ x, S x → A₀ x ≤ A x ∧ B₀ x ≤ B x) → (∀ z, P z → 1 ≤ A z) →
      Solves (Cart G K2Graph) (two (addBoard A (single s 1)) B) (r, 0))
    (abs1 : ∀ (A B : Board V) (s : V), S s →
      (∀ x, S x → A₀ x ≤ A x ∧ B₀ x ≤ B x) → (∀ z, P z → 1 ≤ A z) →
      Solves (Cart G K2Graph) (two A (addBoard B (single s 1))) (r, 0)) :
    ProtectedAbsorb G r S P A₀ B₀ where
  nrS := nrS
  nrP := nrP
  disjSP := disjSP
  initP := initP
  winP := winP
  absorb0 := abs0
  absorb1r := fun A B s hS hAB hP _ => abs1 A B s hS hAB hP
  absorb11 := fun A B s₁ s₂ hS1 _ hAB hP => by
    refine solves_mono _ ?_ (abs1 A B s₁ hS1 hAB hP)
    rintro ⟨v, i⟩
    rcases fin2_cases i with rfl | rfl
    · simp [two]
    · simp [two, addBoard]

/-- Lifting a win on `Cart (contractGraph G r S hnr) K2Graph` back to `Cart G K2Graph`
    under `ProtectedAbsorb G r S P A₀ B₀`. -/
theorem lift_contract_solves {G : Graph V} {r : V}
    {S P : V → Prop} [DecidablePred S] [DecidablePred P]
    {A₀ B₀ : Board V} (hpa : ProtectedAbsorb G r S P A₀ B₀)
    (hwin' : Solves (Cart (contractGraph G r S hpa.nrS) K2Graph)
      (two (fun x : {v : V // ¬ S v} => A₀ x.1) (fun x : {v : V // ¬ S v} => B₀ x.1))
      (⟨r, hpa.nrS⟩, 0)) :
    Solves (Cart G K2Graph) (two A₀ B₀) (r, 0) := by
  let G' := contractGraph G r S hpa.nrS
  let r' : {v : V // ¬ S v} := ⟨r, hpa.nrS⟩
  obtain ⟨E', hr', hEr'⟩ := hwin'
  obtain ⟨n, hrf'⟩ := reach_to_reachF hr'
  -- Track whether an earlier Layer-1 arrival into `r'` was redirected to some `s₁ ∈ S` (`q = some s₁`)
  have aux : ∀ (k : Nat) (A B : Board V) (A' B' : Board {v : V // ¬ S v}) (q : Option {s : V // S s}),
      (∀ x, S x → A₀ x ≤ A x ∧ B₀ x ≤ B x) →
      (∀ z, P z → 1 ≤ A z) →
      (∀ x : {v : V // ¬ S v}, x ≠ r' → A' x = A x.1 ∧ B' x = B x.1) →
      A' r' = A r →
      (match q with
        | none => B' r' = B r
        | some ⟨s₁, _⟩ => B' r' = 1 ∧ B₀ s₁ + 1 ≤ B s₁) →
      ReachF (Cart G' K2Graph) k (two A' B') E' →
      Solves (Cart G K2Graph) (two A B) (r, 0) := by
    intro k
    induction k with
    | zero =>
      intro A B A' B' _ _ _ _ hAr _ h0
      cases h0
      simp [two] at hEr'
      change A' ⟨r, hpa.nrS⟩ = A r at hAr
      exact done0 (by omega)
    | succ k ih =>
      intro A B A' B' q hSge hP1 hmatch hAr hBr hstep
      by_cases har1 : 1 ≤ A r
      · exact done0 har1
      by_cases hbr2 : 2 ≤ B r
      · exact done1 hbr2
      by_cases hP2 : ∃ z, P z ∧ 2 ≤ A z
      · exact hpa.winP A B hP1 hP2
      have hAr0 : A r = 0 := by omega
      have hA'r0 : A' r' = 0 := by omega
      have hB'r_le1 : B' r' ≤ 1 := by
        cases q with
        | none => omega
        | some _ => omega
      cases hstep with
      | @cons _ _ C1' _ hs hrest =>
        obtain ⟨x, y, s, t, hadj', h2x', hcx, hcy, hoth⟩ := cart_step_two hs
        -- First show `x ≠ r'` because `A' r' = 0` and `B' r' ≤ 1`!
        have hxr' : x ≠ r' := by
          intro h; subst h
          rcases fin2_cases s with rfl | rfl <;> simp [two] at h2x' <;> omega
        have hxr : x.1 ≠ r := fun h => hxr' (Subtype.ext h)
        have hmx := hmatch x hxr'
        -- Also if `s = 0` and `P x.1`, then `A x.1 ≥ 2`, contradicting `hP2`!
        have hnotPx0 : ¬ (s = 0 ∧ P x.1) := by
          rintro ⟨rfl, hPx⟩
          simp [two] at h2x'
          exact hP2 ⟨x.1, hPx, by omega⟩
        -- Rewrite `C1'` as `two A1' B1'`
        let A1' : Board {v : V // ¬ S v} := fibre C1' 0
        let B1' : Board {v : V // ¬ S v} := fibre C1' 1
        have hC1' : C1' = two A1' B1' := (layers C1').symm
        rw [hC1'] at hrest
        -- Helper: exact values of `A1', B1'`
        have hstep_val : ∀ u : {v : V // ¬ S v}, ∀ j : Fin 2,
            two A1' B1' (u, j) =
              if (u, j) = (x, s) then two A' B' (x, s) - 2
              else if (u, j) = (y, t) then two A' B' (y, t) + 1
              else two A' B' (u, j) := by
          intro u j
          have hxy_ne : (x, s) ≠ (y, t) := by
            intro heq
            rcases hadj' with ⟨_, hst⟩ | ⟨hadjG, _⟩
            · exact hst (congrArg Prod.snd heq)
            · have hxy : x = y := congrArg Prod.fst heq
              exact G'.irrefl x (hxy ▸ hadjG)
          by_cases h1 : (u, j) = (x, s)
          · rw [if_pos h1, ← hC1', h1]; omega
          by_cases h2 : (u, j) = (y, t)
          · rw [if_neg h1, if_pos h2, ← hC1', h2]; exact hcy
          · rw [if_neg h1, if_neg h2, ← hC1']; exact hoth (u, j) h1 h2
        -- Case A: `y ≠ r'` -> mirror the exact move `(x.1, s) → (y.1, t)` in `Cart G K2Graph`!
        by_cases hyr' : y ≠ r'
        · have hyr : y.1 ≠ r := fun h => hyr' (Subtype.ext h)
          have hmy := hmatch y hyr'
          have hadjG : (Cart G K2Graph).adj (x.1, s) (y.1, t) := by
            rcases hadj' with ⟨hxy, hst⟩ | ⟨hadj_g', hst⟩
            · exact Or.inl ⟨congrArg Subtype.val hxy, hst⟩
            · rcases hadj_g'.2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, h1⟩
              · exact absurd h1 hxr
              · exact absurd h1 hyr
              · exact Or.inr ⟨hst, h1⟩
          have h2xG : 2 ≤ two A B (x.1, s) := by
            rcases fin2_cases s with rfl | rfl <;> simp [two] at h2x' ⊢ <;> omega
          let C1 : Board (V × Fin 2) := hop (two A B) (x.1, s) (y.1, t)
          let A1 : Board V := fibre C1 0
          let B1 : Board V := fibre C1 1
          have hstG : Step (Cart G K2Graph) (two A B) (two A1 B1) := by
            rw [layers C1]; exact hop_step hadjG h2xG
          refine Solves.of_step hstG (ih A1 B1 A1' B1' q ?_ ?_ ?_ ?_ ?_ hrest)
          · intro w hSw
            have hwx : w ≠ x.1 := fun h => x.2 (h ▸ hSw)
            have hwy : w ≠ y.1 := fun h => y.2 (h ▸ hSw)
            have ha1 : A1 w = A w := by
              change hop (two A B) (x.1, s) (y.1, t) (w, 0) = A w
              simp [hop, hwx, hwy, two]
            have hb1 : B1 w = B w := by
              change hop (two A B) (x.1, s) (y.1, t) (w, 1) = B w
              simp [hop, hwx, hwy, two]
            have := hSge w hSw; omega
          · intro z hPz
            have hne_xs : (z, (0 : Fin 2)) ≠ (x.1, s) := by
              intro h; cases h; exact hnotPx0 ⟨rfl, hPz⟩
            have ha1 : A z ≤ A1 z := by
              change A z ≤ hop (two A B) (x.1, s) (y.1, t) (z, 0)
              simp only [hop, if_neg hne_xs]
              split <;> simp [two]
            have := hP1 z hPz; omega
          · intro u hur'
            have hmu := hmatch u hur'
            have heq_f : ∀ j : Fin 2, two A1' B1' (u, j) = two A1 B1 (u.1, j) := by
              intro j
              rw [hstep_val u j]
              have hc : two A1 B1 (u.1, j) = hop (two A B) (x.1, s) (y.1, t) (u.1, j) := by
                rw [layers C1]
              rw [hc]
              by_cases h1 : (u, j) = (x, s)
              · have h1' : (u.1, j) = (x.1, s) := by cases h1; rfl
                rw [if_pos h1, hop, if_pos h1']
                cases h1; rcases fin2_cases s with rfl | rfl <;> simp [two] <;> omega
              · have h1' : (u.1, j) ≠ (x.1, s) := fun h => by
                  rcases Prod.mk.inj h with ⟨h1v, h2s⟩
                  exact h1 (Prod.ext (Subtype.ext h1v) h2s)
                rw [if_neg h1, hop, if_neg h1']
                by_cases h2 : (u, j) = (y, t)
                · have h2' : (u.1, j) = (y.1, t) := by cases h2; rfl
                  rw [if_pos h2, if_pos h2']
                  cases h2; rcases fin2_cases t with rfl | rfl <;> simp [two] <;> omega
                · have h2' : (u.1, j) ≠ (y.1, t) := fun h => by
                    rcases Prod.mk.inj h with ⟨h1v, h2s⟩
                    exact h2 (Prod.ext (Subtype.ext h1v) h2s)
                  rw [if_neg h2, if_neg h2']
                  rcases fin2_cases j with rfl | rfl <;> simp [two] <;> omega
            exact ⟨by simpa [two] using heq_f 0, by simpa [two] using heq_f 1⟩
          · have h1 := hstep_val r' 0
            have hne1 : (r', (0 : Fin 2)) ≠ (x, s) := fun h => hxr' (congrArg Prod.fst h).symm
            have hne2 : (r', (0 : Fin 2)) ≠ (y, t) := fun h => hyr' (congrArg Prod.fst h).symm
            rw [if_neg hne1, if_neg hne2] at h1
            have h2 : A1 r = A r := by
              change hop (two A B) (x.1, s) (y.1, t) (r, 0) = A r
              simp [hop, hxr.symm, hyr.symm, two]
            simp [two] at h1; omega
          · have h1 := hstep_val r' 1
            have hne1 : (r', (1 : Fin 2)) ≠ (x, s) := fun h => hxr' (congrArg Prod.fst h).symm
            have hne2 : (r', (1 : Fin 2)) ≠ (y, t) := fun h => hyr' (congrArg Prod.fst h).symm
            rw [if_neg hne1, if_neg hne2] at h1
            simp [two] at h1
            cases q with
            | none =>
              have h2 : B1 r = B r := by
                change hop (two A B) (x.1, s) (y.1, t) (r, 1) = B r
                simp [hop, hxr.symm, hyr.symm, two]
              omega
            | some qs =>
              rcases qs with ⟨s₁, hSs1⟩
              have hs1x : s₁ ≠ x.1 := fun h => x.2 (h ▸ hSs1)
              have hs1y : s₁ ≠ y.1 := fun h => y.2 (h ▸ hSs1)
              have h2 : B1 s₁ = B s₁ := by
                change hop (two A B) (x.1, s) (y.1, t) (s₁, 1) = B s₁
                simp [hop, hs1x, hs1y, two]
              exact ⟨by omega, by omega⟩
        -- Case B: `y = r'`! Then `s = t` and `G'.adj x r'`, so `G.adj x.1 r ∨ ∃ v, S v ∧ G.adj x.1 v`!
        · have hyr_eq : y = r' := Classical.byContradiction hyr'
          subst y
          have hst : s = t := by
            rcases hadj' with ⟨hxy, _⟩ | ⟨_, hst⟩
            · exact absurd hxy hxr'
            · exact hst
          subst t
          have hadj_or : G.adj x.1 r ∨ ∃ v, S v ∧ G.adj x.1 v := by
            rcases hadj' with ⟨hxy, _⟩ | ⟨hg', _⟩
            · exact absurd hxy hxr'
            · rcases hg'.2 with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h1, _⟩
              · exact absurd h1 hxr
              · exact h2
              · exact absurd rfl h1
          have h2xG : 2 ≤ two A B (x.1, s) := by
            rcases fin2_cases s with rfl | rfl <;> simp [two] at h2x' ⊢ <;> omega
          -- Subcase B1: `G.adj x.1 r` -> execute `(x.1, s) → (r, s)` in `Cart G K2Graph`!
          rcases hadj_or with hadj_r | ⟨v, hSv, hadj_v⟩
          · rcases fin2_cases s with rfl | rfl
            · -- `(x.1, 0) → (r, 0)` wins immediately!
              refine hop0 hadj_r (by simpa [two] using h2xG) (done0 ?_)
              simp [hop, hxr.symm]
            · -- `(x.1, 1) → (r, 1)`:
              cases q with
              | some qs =>
                -- Already had `B₀ s₁ + 1 ≤ B s₁` AND now `B r` becomes `≥ 1` -> `absorb1r` wins!
                rcases qs with ⟨s₁, hSs1⟩
                rcases hBr with ⟨_, hB0s1⟩
                have hs1x : s₁ ≠ x.1 := fun h => x.2 (h ▸ hSs1)
                have h2xB : 2 ≤ B x.1 := by simpa [two] using h2xG
                refine hop1 hadj_r h2xB ?_
                let B_base : Board V := fun w =>
                  if w = s₁ then B₀ s₁ else hop B x.1 r w
                have hle : leBoard (two A (addBoard B_base (single s₁ 1))) (two A (hop B x.1 r)) := by
                  rintro ⟨w, j⟩
                  rcases fin2_cases j with rfl | rfl
                  · simp [two]
                  · simp only [two, addBoard, single, B_base]
                    by_cases hws : w = s₁
                    · subst w
                      have hs1r : s₁ ≠ r := fun h => hpa.nrS (h ▸ hSs1)
                      simp [hop, hs1x, hs1r]; omega
                    · simp [hws]
                refine solves_mono _ hle (hpa.absorb1r A B_base s₁ hSs1 ?_ hP1 ?_)
                · intro w hSw
                  refine ⟨(hSge w hSw).1, ?_⟩
                  by_cases hws : w = s₁
                  · subst w; simp [B_base]
                  · have hwx : w ≠ x.1 := fun h => x.2 (h ▸ hSw)
                    have hwr : w ≠ r := fun h => hpa.nrS (h ▸ hSw)
                    simp only [B_base, if_neg hws, hop, if_neg hwx, if_neg hwr]
                    exact (hSge w hSw).2
                · have hrs1 : r ≠ s₁ := fun h => hpa.nrS (h ▸ hSs1)
                  simp only [B_base, if_neg hrs1, hop, if_neg hxr.symm, if_true]; omega
              | none =>
                -- `q = none`: either `B r = 1` (now `B1 r = 2` -> wins!) or `B r = 0` (continue with IH!)
                have h2xB : 2 ≤ B x.1 := by simpa [two] using h2xG
                refine hop1 hadj_r h2xB (ih A (hop B x.1 r) A1' B1' none ?_ hP1 ?_ ?_ ?_ hrest)
                · intro w hSw
                  have hwx : w ≠ x.1 := fun h => x.2 (h ▸ hSw)
                  have hwr : w ≠ r := fun h => hpa.nrS (h ▸ hSw)
                  simp only [hop, if_neg hwx, if_neg hwr]; exact hSge w hSw
                · intro u hur'
                  have hmu := hmatch u hur'
                  have h0 := hstep_val u 0
                  have h1 := hstep_val u 1
                  have hne01 : (u, (0 : Fin 2)) ≠ (x, 1) := by intro h; cases h
                  have hne02 : (u, (0 : Fin 2)) ≠ (r', 1) := by intro h; cases h
                  rw [if_neg hne01, if_neg hne02] at h0
                  have hne12 : (u, (1 : Fin 2)) ≠ (r', 1) := fun h => hur' (congrArg Prod.fst h)
                  rw [if_neg hne12] at h1
                  constructor
                  · simpa [two] using h0.trans hmu.1
                  · by_cases hux : u = x
                    · subst u; simp [two, hop] at h1 ⊢; omega
                    · have hux' : u.1 ≠ x.1 := fun h => hux (Subtype.ext h)
                      have hur'' : u.1 ≠ r := fun h => hur' (Subtype.ext h)
                      have hne11 : (u, (1 : Fin 2)) ≠ (x, 1) := fun h => hux (congrArg Prod.fst h)
                      rw [if_neg hne11] at h1
                      simp [two, hop, hux', hur''] at h1 ⊢; omega
                · have h0 := hstep_val r' 0
                  have hne01 : (r', (0 : Fin 2)) ≠ (x, 1) := by intro h; cases h
                  have hne02 : (r', (0 : Fin 2)) ≠ (r', 1) := by intro h; cases h
                  rw [if_neg hne01, if_neg hne02] at h0
                  simpa [two] using h0.trans hAr
                · have h1 := hstep_val r' 1
                  have hne11 : (r', (1 : Fin 2)) ≠ (x, 1) := fun h => hxr' (congrArg Prod.fst h).symm
                  rw [if_neg hne11, if_pos rfl] at h1
                  simp [two, hop, hxr.symm] at h1 ⊢; omega
          -- Subcase B2: `∃ v, S v ∧ G.adj x.1 v` -> execute `(x.1, s) → (v, s)` in `Cart G K2Graph`!
          · have hxv : x.1 ≠ v := fun h => G.irrefl x.1 (h ▸ hadj_v)
            rcases fin2_cases s with rfl | rfl
            · -- `(x.1, 0) → (v, 0)` -> immediate delivery by `absorb0`!
              have h2xA : 2 ≤ A x.1 := by simpa [two] using h2xG
              refine hop0 hadj_v h2xA ?_
              let A_base : Board V := less A x.1 2
              have heq : hop A x.1 v = addBoard A_base (single v 1) := by
                funext w
                by_cases hwx : w = x.1
                · subst w; simp [hop, addBoard, A_base, less, single, hxv]
                by_cases hwv : w = v
                · subst w; simp [hop, addBoard, A_base, less, single, hxv.symm]
                · simp [hop, addBoard, A_base, less, single, hwx, hwv]
              rw [heq]
              refine hpa.absorb0 A_base B v hSv ?_ ?_
              · intro w hSw
                have hwx : w ≠ x.1 := fun h => x.2 (h ▸ hSw)
                simp only [A_base, less, if_neg hwx]; exact hSge w hSw
              · intro z hPz
                have hzx : z ≠ x.1 := fun h => hnotPx0 ⟨rfl, h ▸ hPz⟩
                simp only [A_base, less, if_neg hzx]; exact hP1 z hPz
            · -- `(x.1, 1) → (v, 1)`!
              have h2xB : 2 ≤ B x.1 := by simpa [two] using h2xG
              refine hop1 hadj_v h2xB ?_
              cases q with
              | some qs =>
                -- Already had `s₁ ∈ S` boosted by `+1`, and now `v ∈ S` gets `+1` -> `absorb11` wins!
                rcases qs with ⟨s₁, hSs1⟩
                rcases hBr with ⟨_, hB0s1⟩
                have hs1x : s₁ ≠ x.1 := fun h => x.2 (h ▸ hSs1)
                let B_base : Board V := fun w =>
                  if w = s₁ then B₀ s₁ else less B x.1 2 w
                have hle : leBoard (two A (addBoard (addBoard B_base (single s₁ 1)) (single v 1)))
                    (two A (hop B x.1 v)) := by
                  rintro ⟨w, j⟩
                  rcases fin2_cases j with rfl | rfl
                  · simp [two]
                  · simp only [two, addBoard, single, B_base, less, hop]
                    by_cases hwx : w = x.1
                    · subst w
                      simp [hs1x.symm, hxv]
                    · by_cases hws : w = s₁ <;> by_cases hwv : w = v <;> simp_all <;> omega
                refine solves_mono _ hle (hpa.absorb11 A B_base s₁ v hSs1 hSv ?_ hP1)
                intro w hSw
                have hwx : w ≠ x.1 := fun h => x.2 (h ▸ hSw)
                refine ⟨(hSge w hSw).1, ?_⟩
                by_cases hws : w = s₁
                · subst w; simp [B_base]
                · simp only [B_base, if_neg hws, less, if_neg hwx]; exact (hSge w hSw).2
              | none =>
                by_cases hbr1 : 1 ≤ B r
                · -- `B r ≥ 1` and `v ∈ S` just got `+1` -> `absorb1r` wins!
                  let B_base : Board V := less B x.1 2
                  have heq : hop B x.1 v = addBoard B_base (single v 1) := by
                    funext w
                    by_cases hwx : w = x.1
                    · subst w; simp [hop, addBoard, B_base, less, single, hxv]
                    by_cases hwv : w = v
                    · subst w; simp [hop, addBoard, B_base, less, single, hxv.symm]
                    · simp [hop, addBoard, B_base, less, single, hwx, hwv]
                  rw [heq]
                  refine hpa.absorb1r A B_base v hSv ?_ hP1 ?_
                  · intro w hSw
                    have hwx : w ≠ x.1 := fun h => x.2 (h ▸ hSw)
                    simp only [B_base, less, if_neg hwx]; exact hSge w hSw
                  · simp only [B_base, less, if_neg hxr.symm]; exact hbr1
                · -- `B r = 0` and `q = none`: transition to `q = some ⟨v, hSv⟩` and continue with IH!
                  have hBr0 : B r = 0 := by omega
                  have hB'r0 : B' r' = 0 := by omega
                  refine ih A (hop B x.1 v) A1' B1' (some ⟨v, hSv⟩) ?_ hP1 ?_ ?_ ?_ hrest
                  · intro w hSw
                    have hwx : w ≠ x.1 := fun h => x.2 (h ▸ hSw)
                    refine ⟨(hSge w hSw).1, ?_⟩
                    by_cases hwv : w = v
                    · subst w; simp only [hop, if_neg hwx, if_true]; have := (hSge v hSv).2; omega
                    · simp only [hop, if_neg hwx, if_neg hwv]; exact (hSge w hSw).2
                  · intro u hur'
                    have hmu := hmatch u hur'
                    have h0 := hstep_val u 0
                    have h1 := hstep_val u 1
                    have hne01 : (u, (0 : Fin 2)) ≠ (x, 1) := by intro h; cases h
                    have hne02 : (u, (0 : Fin 2)) ≠ (r', 1) := by intro h; cases h
                    rw [if_neg hne01, if_neg hne02] at h0
                    have hne12 : (u, (1 : Fin 2)) ≠ (r', 1) := fun h => hur' (congrArg Prod.fst h)
                    rw [if_neg hne12] at h1
                    have huv_ne : u.1 ≠ v := fun h => u.2 (h ▸ hSv)
                    constructor
                    · simpa [two] using h0.trans hmu.1
                    · by_cases hux : u = x
                      · subst u; simp [two, hop] at h1 ⊢; omega
                      · have hux' : u.1 ≠ x.1 := fun h => hux (Subtype.ext h)
                        have hne11 : (u, (1 : Fin 2)) ≠ (x, 1) := fun h => hux (congrArg Prod.fst h)
                        rw [if_neg hne11] at h1
                        simp [two, hop, hux', huv_ne] at h1 ⊢; omega
                  · have h0 := hstep_val r' 0
                    have hne01 : (r', (0 : Fin 2)) ≠ (x, 1) := by intro h; cases h
                    have hne02 : (r', (0 : Fin 2)) ≠ (r', 1) := by intro h; cases h
                    rw [if_neg hne01, if_neg hne02] at h0
                    simpa [two] using h0.trans hAr
                  · have h1 := hstep_val r' 1
                    have hne11 : (r', (1 : Fin 2)) ≠ (x, 1) := fun h => hxr' (congrArg Prod.fst h).symm
                    rw [if_neg hne11, if_pos rfl] at h1
                    simp [two] at h1
                    refine ⟨by omega, ?_⟩
                    simp only [hop, if_neg hxv.symm, if_true]
                    have := (hSge v hSv).2; omega
  refine aux n A₀ B₀ _ _ none (fun _ _ => ⟨Nat.le_refl _, Nat.le_refl _⟩) hpa.initP
    (fun _ _ => ⟨rfl, rfl⟩) rfl rfl hrf'

/-- **Master Subset Contraction Theorem:**
    On a minimal-order counterexample `(G, r, A, B)` to `Seven.Goal` (i.e., `GoalBelow G.order`),
    if ANY nonempty `S ⊆ V \ {r}` satisfies `ProtectedAbsorb G r S P A B` with budget
    `∑_{s ∈ S} (A s + B s) ≤ 2 * |S|`, then `(two A B)` ALREADY solves `(r, 0)`! -/
theorem minimal_subset_contract_wins {G : Graph V} {c : Connected G} {r : V}
    (hd : Within G r) (hk : IsKConnected G 2) (hbelow : GoalBelow G.order)
    {A B : Board V} (hbig : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (S P : V → Prop) [DecidablePred S] [DecidablePred P]
    {s₀ : V} (hs0 : S s₀)
    (hpa : ProtectedAbsorb G r S P A B)
    (hbud : total G.verts (fun v => if S v then A v + B v else 0) ≤ 2 * countPred G S) :
    Solves (Cart G K2Graph) (two A B) (r, 0) := by
  let G' := contractGraph G r S hpa.nrS
  let c' := contractGraph_connected S hpa.nrS c
  let r' : {v : V // ¬ S v} := ⟨r, hpa.nrS⟩
  have hord_lt : G'.order < G.order := contractGraph_order_lt G r S hpa.nrS hs0
  have hd' : Within G' r' := contractGraph_within S hpa.nrS hd
  have hnocut' : ∀ w : {v : V // ¬ S v}, w ≠ r' → ∀ a b, a ≠ w → b ≠ w → WalkAvoid G' [w] a b :=
    contractGraph_no_other_cut S hpa.nrS hk
  have hprism' := block_prism_wins hbelow G'.order {v : V // ¬ S v} G' c' r' rfl hord_lt hd' hnocut'
  have hpi_le : piRooted G' c' r' 1 + countPred G S ≤ piRooted G c r 1 :=
    contraction_pi_le G c r S hpa.nrS
  let A' : Board {v : V // ¬ S v} := fun x => A x.1
  let B' : Board {v : V // ¬ S v} := fun x => B x.1
  have hmass_eq : mass G' A' + mass G' B' +
      total G.verts (fun v => if S v then A v + B v else 0) = mass G A + mass G B := by
    unfold mass G' contractGraph
    rw [total_subGraph G (fun v => ¬ S v) A', total_subGraph G (fun v => ¬ S v) B',
      ← total_add, ← total_add, ← total_add]
    apply total_congr; intro v _
    by_cases hSv : S v <;> simp [A', B', hSv] <;> omega
  have hbig' : 2 * piRooted G' c' r' 1 ≤ mass (Cart G' K2Graph) (two A' B') := by
    rw [mass_cart_K2, two_zero, two_one]; omega
  have hwin' : Solves (Cart G' K2Graph) (two A' B') (r', 0) :=
    (piRooted_spec (Cart G' K2Graph) (Cart_connected c' edge_connected) (r', 0) 1).1 _
      (Nat.le_trans hprism' hbig')
  exact lift_contract_solves hpa hwin'

/-! ## 5. Universal Structural Consequences on Minimal Counterexamples -/

/-- Exact-length Layer-0 `1`-chain to `r`: `u = z₀ ∼ z₁ ∼ ... ∼ zₖ = r` with `1 ≤ A zᵢ`
    for `0 ≤ i < k` and `zᵢ ≠ r`. -/
inductive ReachA1Len (G : Graph V) (r : V) (A : Board V) : Nat → V → Prop where
  | adj {u : V} : G.adj u r → 1 ≤ A u → ReachA1Len G r A 1 u
  | step {k : Nat} {u v : V} : u ≠ r → 1 ≤ A u → G.adj u v →
      ReachA1Len G r A k v → ReachA1Len G r A (k + 1) u

/-- Layer-0 `1`-chain reachability to `r`. -/
def ReachA1 (G : Graph V) (r : V) (A : Board V) (u : V) : Prop :=
  ∃ k, ReachA1Len G r A k u

theorem reachA1Len_ne_r {G : Graph V} {r : V} {A : Board V} {k : Nat} {u : V}
    (h : ReachA1Len G r A k u) : u ≠ r := by
  cases h with
  | adj hadj _ => exact fun heq => G.irrefl r (heq ▸ hadj)
  | step hne _ _ _ => exact hne

theorem reachA1Len_pos {G : Graph V} {r : V} {A : Board V} {k : Nat} {u : V}
    (h : ReachA1Len G r A k u) : 1 ≤ A u := by
  cases h with
  | adj _ hp => exact hp
  | step _ hp _ _ => exact hp

theorem reachA1_ne_r {G : Graph V} {r : V} {A : Board V} {u : V} (h : ReachA1 G r A u) : u ≠ r :=
  let ⟨_, hk⟩ := h; reachA1Len_ne_r hk

theorem reachA1_pos {G : Graph V} {r : V} {A : Board V} {u : V} (h : ReachA1 G r A u) : 1 ≤ A u :=
  let ⟨_, hk⟩ := h; reachA1Len_pos hk

/-- Extract a simple (loop-free) protected Layer-0 chain `L` strictly between `u` and `r`
    from any `ReachA1Len G r A k u`. -/
theorem reachA1Len_to_chain {G : Graph V} {r : V} {A : Board V} :
    ∀ {k : Nat} {u : V}, ReachA1Len G r A k u →
      ∃ L : List V, L.Nodup ∧ u ∉ L ∧ r ∉ L ∧
        (∀ z ∈ L, ∃ m, m < k ∧ ReachA1Len G r A m z) ∧
        (∀ z ∈ L, 1 ≤ A z) ∧
        (∀ (A' B' : Board V), (∀ z ∈ L, 1 ≤ A' z) →
          (2 ≤ A' u ∨ ∃ z ∈ L, 2 ≤ A' z) →
          Solves (Cart G K2Graph) (two A' B') (r, 0)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro u hu
    cases hu with
    | @adj u hadj _ =>
      have hur : u ≠ r := fun h => G.irrefl r (h ▸ hadj)
      refine ⟨[], List.nodup_nil, by simp, by simp, by simp, by simp, fun A' B' _ h2 => ?_⟩
      rcases h2 with h2u | ⟨z, hz, _⟩
      · exact hop0 hadj h2u (done0 (by simp [hop, hur.symm]))
      · simp at hz
    | @step k' u v hur _ hadj hv =>
      obtain ⟨L, hnd, hvL, hrL, hltL, hAL, hwinL⟩ := ih k' (by omega) hv
      have hvr : v ≠ r := reachA1Len_ne_r hv
      have huv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
      by_cases huL : u ∈ L
      · obtain ⟨m, hm, hum⟩ := hltL u huL
        obtain ⟨L', hnd', huL', hrL', hltL', hAL', hwinL'⟩ := ih m (by omega) hum
        exact ⟨L', hnd', huL', hrL', fun z hz => let ⟨t, ht, htz⟩ := hltL' z hz; ⟨t, by omega, htz⟩,
          hAL', hwinL'⟩
      · refine ⟨v :: L, List.nodup_cons.mpr ⟨hvL, hnd⟩,
          by simp [huv, huL], by simp [hvr.symm, hrL], ?_, ?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hzL
          · exact ⟨k', by omega, hv⟩
          · obtain ⟨m, hm, hzm⟩ := hltL z hzL
            exact ⟨m, by omega, hzm⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hzL
          · exact reachA1Len_pos hv
          · exact hAL z hzL
        · intro A' B' h1L h2
          have h1v : 1 ≤ A' v := h1L v List.mem_cons_self
          have h1tail : ∀ z ∈ L, 1 ≤ A' z := fun z hz => h1L z (List.mem_cons_of_mem v hz)
          rcases h2 with h2u | ⟨z, hz, h2z⟩
          · refine hop0 hadj h2u (hwinL (hop A' u v) B' ?_ (Or.inl ?_))
            · intro w hw
              have hwu : w ≠ u := fun h => huL (h ▸ hw)
              simp only [hop, if_neg hwu]; split <;> have := h1tail w hw <;> omega
            · simp only [hop, if_neg huv.symm, if_true]; omega
          · rcases List.mem_cons.mp hz with rfl | hzL
            · exact hwinL A' B' h1tail (Or.inl h2z)
            · exact hwinL A' B' h1tail (Or.inr ⟨z, hzL, h2z⟩)

theorem reachA1_pair_wins {G : Graph V} {r : V} {A B : Board V} {u : V}
    (h : ReachA1 G r A u) (h2 : 2 ≤ A u) :
    Solves (Cart G K2Graph) (two A B) (r, 0) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨L, _, _, _, _, hAL, hwinL⟩ := reachA1Len_to_chain hk
  exact hwinL A B hAL (Or.inl h2)

/-- **Universal `ReachA1` Pure-A Theorem (all minimal counterexamples to `Seven.Goal`):**
    On any minimal-order counterexample `(G, r, A, B)` to `Seven.Goal`, EVERY vertex `u`
    reachable from `r` through `A ≥ 1` sites satisfies `A u = 1 ∧ B u = 0`!
    In particular `ReachA1 G r A ⊆ E(B)` (every site on an `A ≥ 1` chain to `r` is empty in `B`). -/
theorem minimal_reachA1_pureA {G : Graph V} {c : Connected G} {r : V}
    (hd : Within G r) (hk : IsKConnected G 2) (hbelow : GoalBelow G.order)
    {A B : Board V} (hbig : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    {u : V} (hu : ReachA1 G r A u) :
    A u = 1 ∧ B u = 0 := by
  have hAu_pos : 1 ≤ A u := reachA1_pos hu
  have hAu_le1 : A u ≤ 1 := Nat.le_of_not_gt fun h2 => bad (reachA1_pair_wins hu h2)
  have hAu1 : A u = 1 := by omega
  refine ⟨hAu1, ?_⟩
  apply Nat.eq_zero_of_not_pos; intro hBu_pos
  -- If `B u ≥ 2`, cross `(u, 1) → (u, 0)` gives `A u = 2` and wins immediately!
  by_cases hBu2 : 2 ≤ B u
  · apply bad
    obtain ⟨k, hku⟩ := hu
    obtain ⟨L, _, huL, _, _, hAL, hwinL⟩ := reachA1Len_to_chain hku
    refine lift1 hBu2 (hwinL _ _ ?_ (Or.inl ?_))
    · intro z hz
      have hzu : z ≠ u := fun h => huL (h ▸ hz)
      simp only [addBoard, single, if_neg hzu]; have := hAL z hz; omega
    · simp [addBoard, single, hAu1]
  -- Case `A u = 1` and `B u = 1`: contract `S = {u}` into `r` with protected set `P = L`.
  have hBu1 : B u = 1 := by omega
  obtain ⟨k, hku⟩ := hu
  obtain ⟨L, _, huL, hrL, _, hAL, hwinL⟩ := reachA1Len_to_chain hku
  have hur : u ≠ r := reachA1Len_ne_r hku
  let S : V → Prop := fun x => x = u
  let P : V → Prop := fun x => x ∈ L
  have hpa : ProtectedAbsorb G r S P A B := by
    refine protectedAbsorb_of_single (fun h => hur h.symm) hrL
      (fun x hSx hPx => huL (hSx ▸ hPx)) hAL
      (fun A' B' hP1 ⟨z, hz, h2z⟩ => hwinL A' B' hP1 (Or.inr ⟨z, hz, h2z⟩)) ?_ ?_
    · -- Arrival at `(u, 0)`: `A' u + 1 ≥ 2` -> wins via `hwinL`!
      intro A' B' s hSs hAB hP1
      have hsu : s = u := hSs
      subst s
      refine hwinL _ B' ?_ (Or.inl ?_)
      · intro z hz
        simp only [addBoard]; have := hP1 z hz; omega
      · simp only [addBoard, single, if_true]; have := (hAB u rfl).1; omega
    · -- Arrival at `(u, 1)`: `B' u + 1 ≥ 2` -> cross `(u, 1) → (u, 0)` -> `A' u + 1 ≥ 2` -> wins via `hwinL`!
      intro A' B' s hSs hAB hP1
      have hsu : s = u := hSs
      subst s
      have h2B : 2 ≤ addBoard B' (single u 1) u := by
        simp only [addBoard, single, if_true]; have := (hAB u rfl).2; omega
      refine lift1 h2B (hwinL _ _ ?_ (Or.inl ?_))
      · intro z hz
        simp only [addBoard]; have := hP1 z hz; omega
      · simp only [addBoard, single, if_true]; have := (hAB u rfl).1; omega
  have hbud : total G.verts (fun v => if S v then A v + B v else 0) ≤ 2 * countPred G S := by
    unfold countPred S
    have h1 : total G.verts (fun v => if v = u then A v + B v else 0) =
        total G.verts (fun v => if v = u then A u + B u else 0) :=
      total_congr fun v _ => by by_cases h : v = u <;> simp [h]
    rw [h1, total_ite_eq G.nodup (G.complete u) (A u + B u),
      total_ite_eq G.nodup (G.complete u) 1]
    omega
  exact bad (minimal_subset_contract_wins hd hk hbelow hbig S P rfl hpa hbud)

/-- **Universal `D₁` Disjointness & Cap Theorem (all minimal counterexamples to `Seven.Goal`):**
    On any minimal-order counterexample `(G, r, A, B)` to `Seven.Goal`, EVERY neighbor `v ∼ r`
    satisfies **`A v + B v ≤ 1`** (so every `v ∈ D₁` is `(0, 0)`, `(1, 0)`, or `(0, 1)` —
    ZERO `(1, 1)` sites and ZERO pairs in `D₁`)! -/
theorem minimal_D1_sum_le_one {G : Graph V} {c : Connected G} {r : V}
    (hd : Within G r) (hk : IsKConnected G 2) (hbelow : GoalBelow G.order)
    {A B : Board V} (hbig : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    {v : V} (hadj : G.adj v r) :
    A v + B v ≤ 1 := by
  by_cases ha1 : 1 ≤ A v
  · have h := minimal_reachA1_pureA hd hk hbelow hbig bad ⟨1, .adj hadj ha1⟩
    omega
  -- `A v = 0`: show `B v ≤ 1` (since `B v ≥ 2` at `v ∼ r` wins at cost `2`, violating `pairs_bound`!)
  have hAv0 : A v = 0 := by omega
  apply Nat.le_of_not_gt; intro hgt
  have hBv2 : 2 ≤ B v := by omega
  have up := (piRooted_spec G c r 1).1
  have hgap := gap_pos up bad hbig
  -- `pairSum G B ≥ 1` since `2 ≤ B v`
  have hpf1 : 1 ≤ pairSum G B := by
    unfold pairSum
    have hle := le_total_of_mem (f := fun x => B x / 2) (G.complete v)
    omega
  -- `single v 2` is a winning sub-board of `B + halfFloor A` of mass `2`!
  have hvr : v ≠ r := fun h => G.irrefl r (h ▸ hadj)
  have hwinW : Solves G (single v 2) r := by
    refine ⟨hop (single v 2) v r, reach_step (hop_step hadj (by simp [single])), ?_⟩
    simp [hop, hvr.symm]
  have hleW : leBoard (single v 2) (addBoard B (halfFloor A)) := by
    intro x; by_cases hx : x = v
    · subst hx; simp [single, addBoard]; omega
    · simp [single, hx]
  have hpb := pairs_bound up bad hgap hleW hwinW
  rw [mass_single] at hpb
  omega

/-- **Universal `ReachA1` Boundary Cap Theorem:**
    On any minimal-order counterexample `(G, r, A, B)` to `Seven.Goal`, every vertex `v ≠ r`
    outside `ReachA1` that is adjacent to some `u ∈ ReachA1` satisfies **`A v = 0 ∧ B v ≤ 2`**! -/
theorem minimal_reachA1_nbr_cap {G : Graph V} {c : Connected G} {r : V}
    (hd : Within G r) (hk : IsKConnected G 2) (hbelow : GoalBelow G.order)
    {A B : Board V} (hbig : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    {u v : V} (hu : ReachA1 G r A u) (hadj : G.adj u v)
    (hvr : v ≠ r) (hnv : ¬ ReachA1 G r A v) :
    A v = 0 ∧ B v ≤ 2 := by
  have hAv0 : A v = 0 := by
    apply Nat.eq_zero_of_not_pos; intro hpos
    obtain ⟨k, hku⟩ := hu
    exact hnv ⟨k + 1, .step hvr hpos (G.symm hadj) hku⟩
  refine ⟨hAv0, Nat.le_of_not_gt fun hBv3 => ?_⟩
  have hAuBu := minimal_reachA1_pureA hd hk hbelow hbig bad hu
  obtain ⟨k, hku⟩ := hu
  obtain ⟨L, _, huL, hrL, hltL, hAL, hwinL⟩ := reachA1Len_to_chain hku
  have hur : u ≠ r := reachA1Len_ne_r hku
  have huv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
  have hvL : v ∉ L := fun hv => by
    have hpos := hAL v hv; omega
  -- If `B v ≥ 4`: cross `(v, 1) → (v, 0)` twice, then `(v, 0) → (u, 0)` gives `A u = 2` -> wins!
  by_cases hBv4 : 4 ≤ B v
  · apply bad
    refine lift1 (by omega : 2 ≤ B v)
      (lift1 (by simp [less]; omega : 2 ≤ less B v 2 v)
        (hop0 (G.symm hadj) (by simp [addBoard, single] : 2 ≤ addBoard (addBoard A (single v 1)) (single v 1) v)
          (hwinL _ _ ?_ (Or.inl ?_))))
    · intro z hz
      have hzv : z ≠ v := fun h => hvL (h ▸ hz)
      have hzu : z ≠ u := fun h => huL (h ▸ hz)
      simp only [hop, if_neg hzv, if_neg hzu, addBoard, single]; have := hAL z hz; omega
    · simp only [hop, if_true, addBoard, single, if_neg huv, hAuBu.1]; omega
  -- Now `A u = 1, B u = 0, A v = 0, B v = 3`, total mass `4 = 2 * |{u, v}|`!
  -- Contract `S = {u, v}` into `r` with protected set `P = L`!
  have hBv3' : B v = 3 := by omega
  let S : V → Prop := fun x => x = u ∨ x = v
  let P : V → Prop := fun x => x ∈ L
  have hnrS : ¬ S r := by rintro (h | h); exact hur h.symm; exact hvr h.symm
  have hpa : ProtectedAbsorb G r S P A B := by
    refine protectedAbsorb_of_single hnrS hrL
      (fun x hSx hPx => by rcases hSx with rfl | rfl; exact huL hPx; exact hvL hPx)
      hAL (fun A' B' hP1 ⟨z, hz, h2z⟩ => hwinL A' B' hP1 (Or.inr ⟨z, hz, h2z⟩)) ?_ ?_
    · -- Arrival at `(s, 0)` for `s ∈ {u, v}`:
      intro A' B' s hSs hAB hP1
      rcases hSs with hsu | hsv
      · subst s
        refine hwinL _ B' (fun z hz => by simp only [addBoard]; have := hP1 z hz; omega) (Or.inl ?_)
        simp only [addBoard, single, if_true]; have := (hAB u (Or.inl rfl)).1; omega
      · subst s
        have h2Bv : 2 ≤ B' v := by have := (hAB v (Or.inr rfl)).2; omega
        refine lift1 h2Bv (hop0 (G.symm hadj) (by simp [addBoard, single])
          (hwinL _ _ ?_ (Or.inl ?_)))
        · intro z hz
          have hzv : z ≠ v := fun h => hvL (h ▸ hz)
          have hzu : z ≠ u := fun h => huL (h ▸ hz)
          simp only [hop, if_neg hzv, if_neg hzu, addBoard, single]; have := hP1 z hz; omega
        · simp only [hop, if_neg huv, if_true, addBoard, single]
          have := (hAB u (Or.inl rfl)).1; omega
    · -- Arrival at `(s, 1)` for `s ∈ {u, v}`:
      intro A' B' s hSs hAB hP1
      rcases hSs with hsu | hsv
      · subst s
        have h2Bv : 2 ≤ addBoard B' (single u 1) v := by
          simp only [addBoard, single, if_neg huv.symm]; have := (hAB v (Or.inr rfl)).2; omega
        refine hop1 (G.symm hadj) h2Bv (lift1 (v := u) (by simp [hop, huv, addBoard, single])
          (hwinL _ _ ?_ (Or.inl ?_)))
        · intro z hz
          simp only [addBoard]; have := hP1 z hz; omega
        · simp only [addBoard, single, if_true]; have := (hAB u (Or.inl rfl)).1; omega
      · subst s
        have h4Bv : 4 ≤ addBoard B' (single v 1) v := by
          simp only [addBoard, single, if_true]; have := (hAB v (Or.inr rfl)).2; omega
        refine lift1 (v := v) (by omega) (lift1 (v := v) (by simp [less]; omega)
          (hop0 (G.symm hadj) (by simp [addBoard, single]) (hwinL _ _ ?_ (Or.inl ?_))))
        · intro z hz
          have hzv : z ≠ v := fun h => hvL (h ▸ hz)
          have hzu : z ≠ u := fun h => huL (h ▸ hz)
          simp only [hop, if_neg hzv, if_neg hzu, addBoard, single]; have := hP1 z hz; omega
        · simp only [hop, if_neg huv, if_true, addBoard, single]
          have := (hAB u (Or.inl rfl)).1; omega
  have hbud : total G.verts (fun w => if S w then A w + B w else 0) ≤ 2 * countPred G S := by
    unfold countPred S
    have h1 : total G.verts (fun w => if w = u ∨ w = v then A w + B w else 0) =
        total G.verts (fun w => (if w = u then A u + B u else 0) + (if w = v then A v + B v else 0)) :=
      total_congr fun w _ => by
        by_cases h1 : w = u <;> by_cases h2 : w = v <;> simp_all
    have h2 : total G.verts (fun w => if w = u ∨ w = v then 1 else 0) =
        total G.verts (fun w => (if w = u then 1 else 0) + (if w = v then 1 else 0)) :=
      total_congr fun w _ => by
        by_cases h1 : w = u <;> by_cases h2 : w = v <;> simp_all
    rw [h1, total_add, total_ite_eq G.nodup (G.complete u) (A u + B u),
      total_ite_eq G.nodup (G.complete v) (A v + B v),
      h2, total_add, total_ite_eq G.nodup (G.complete u) 1,
      total_ite_eq G.nodup (G.complete v) 1]
    omega
  exact bad (minimal_subset_contract_wins hd hk hbelow hbig S P (Or.inl rfl) hpa hbud)

/-- **Universal `D₁`-Void Neighbor Cap Theorem:**
    On any minimal-order counterexample `(G, r, A, B)` to `Seven.Goal`, if `y ∼ r` is a void
    (`A y = 0 ∧ B y = 0`) and `x ∼ y`, then `¬ (2 ≤ A x ∧ 2 ≤ B x)` (and `A x ≤ 3`)! -/
theorem minimal_D1_void_nbr_cap {G : Graph V} {c : Connected G} {r : V}
    (hd : Within G r) (hk : IsKConnected G 2) (hbelow : GoalBelow G.order)
    {A B : Board V} (hbig : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    {y x : V} (hyr : G.adj y r) (hAy : A y = 0) (hBy : B y = 0)
    (hxy : G.adj x y) :
    ¬ (2 ≤ A x ∧ 2 ≤ B x) := by
  rintro ⟨hAx2, hBx2⟩
  have hy_ne_r : y ≠ r := fun h => G.irrefl r (h ▸ hyr)
  have hx_ne_y : x ≠ y := fun h => G.irrefl x (h ▸ hxy)
  have hx_ne_r : x ≠ r := by
    intro h; subst h
    exact bad (done0 (by omega))
  -- If `A x ≥ 4`: push `x → y` twice in Layer 0, then `y → r` -> wins!
  by_cases hAx4 : 4 ≤ A x
  · apply bad
    refine hop0 hxy (by omega) (hop0 hxy (by simp [hop]; omega)
      (hop0 hyr (by simp [hop, hx_ne_y.symm]) (done0 (by simp [hop, hy_ne_r.symm]))))
  -- If `A x = 3`: cross `(x, 1) → (x, 0)` gives `A x = 4`, then push `x → y` twice -> wins!
  by_cases hAx3 : 3 ≤ A x
  · apply bad
    refine lift1 hBx2 (hop0 hxy (by simp [addBoard, single]; omega)
      (hop0 hxy (by simp [hop, addBoard, single]; omega)
        (hop0 hyr (by simp [hop, hx_ne_y.symm, addBoard, single])
          (done0 (by simp [hop, hy_ne_r.symm])))))
  -- If `B x ≥ 4`: cross `(x, 1) → (x, 0)` twice gives `A x ≥ 4`, then push `x → y` twice -> wins!
  by_cases hBx4 : 4 ≤ B x
  · apply bad
    refine lift1 (by omega : 2 ≤ B x) (lift1 (by simp [less]; omega : 2 ≤ less B x 2 x)
      (hop0 hxy (by simp [addBoard, single])
        (hop0 hxy (by simp [hop, addBoard, single]; omega)
          (hop0 hyr (by simp [hop, hx_ne_y.symm, addBoard, single])
            (done0 (by simp [hop, hy_ne_r.symm]))))))
  -- If `B x = 3` (with `A x = 2`): `B + halfFloor A` has `4` pebbles on `x`, which solves `r`
  -- at cost `4`, contradicting `pairs_bound` (`f + j + s < 4` forces `f = 1, s = 1`, hence `o(B) ≥ p ≥ n`,
  -- impossible since `B r = 0` and `B y = 0`)!
  by_cases hBx3 : B x = 3
  · have up := (piRooted_spec G c r 1).1
    have hgap := gap_pos up bad hbig
    have hBr0 : B r = 0 := B_root_zero up hbig bad
    have hp_ge : G.order ≤ piRooted G c r 1 := piRooted_ge_order G c r
    have hpf1 : 1 ≤ pairSum G B := by
      unfold pairSum; have := le_total_of_mem (f := fun v => B v / 2) (G.complete x); omega
    have hj1 : 1 ≤ pairSum G A := by
      unfold pairSum; have := le_total_of_mem (f := fun v => A v / 2) (G.complete x); omega
    have hwinW : Solves G (single x 4) r := by
      refine ⟨hop (hop (hop (single x 4) x y) x y) y r,
        .tail (.tail (reach_step (hop_step hxy (by simp [single])))
          (hop_step hxy (by simp [hop, single])))
          (hop_step hyr (by simp [hop, single, hx_ne_y.symm])), ?_⟩
      simp [hop, hy_ne_r.symm]
    have hleW : leBoard (single x 4) (addBoard B (halfFloor A)) := by
      intro v; by_cases hv : v = x
      · subst hv; simp [single, addBoard, halfFloor]; omega
      · simp [single, hv]
    have hpb := pairs_bound up bad hgap hleW hwinW
    rw [mass_single] at hpb
    -- `pairSum G B = 1`, so `piRooted G c r 1 ≤ oddCount G B`, impossible since `B r = 0`!
    have hodd_lt : oddCount G B + 1 ≤ G.order := by
      have he := evenCount_add_oddCount G B
      have h1 : 1 ≤ evenCount G B := by
        unfold evenCount
        have hle := le_total_of_mem (f := fun v => if B v % 2 = 0 then 1 else 0) (G.complete r)
        simpa [hBr0] using hle
      omega
    omega
  -- Remaining case: `A x = 2 ∧ B x = 2`! Contract `S = {y, x}` into `r` (`mass S = 4 = 2 * |S|`, `P = ∅`)!
  have hAx2' : A x = 2 := by omega
  have hBx2' : B x = 2 := by omega
  let S : V → Prop := fun v => v = y ∨ v = x
  let P : V → Prop := fun _ => False
  have hnrS : ¬ S r := by rintro (h | h); exact hy_ne_r h.symm; exact hx_ne_r h.symm
  have hpa : ProtectedAbsorb G r S P A B := by
    refine ⟨hnrS, id, fun _ _ h => h, fun _ h => h.elim, fun _ _ _ ⟨_, h, _⟩ => h.elim, ?_, ?_, ?_⟩
    · -- `absorb0`: arrival at `(s, 0)` (`s ∈ {y, x}`)
      intro A' B' s hSs hAB _
      have hAx' : 2 ≤ A' x := by have := (hAB x (Or.inr rfl)).1; omega
      have hBx' : 2 ≤ B' x := by have := (hAB x (Or.inr rfl)).2; omega
      rcases hSs with hsy | hsx
      · subst s
        refine hop0 hxy (by simp [addBoard, single, hx_ne_y]; omega)
          (hop0 hyr (by simp [hop, addBoard, single, hx_ne_y.symm])
            (done0 (by simp [hop, hy_ne_r.symm])))
      · subst s
        refine lift1 hBx'
          (hop0 hxy (by simp [addBoard, single])
            (hop0 hxy (by simp [hop, addBoard, single]; omega)
              (hop0 hyr (by simp [hop, addBoard, single, hx_ne_y.symm])
                (done0 (by simp [hop, hy_ne_r.symm])))))
    · -- `absorb1r`: `1 ≤ B' r` and arrival at `(s, 1)` (`s ∈ {y, x}`)
      intro A' B' s hSs hAB _ hBr1
      have hAx' : 2 ≤ A' x := by have := (hAB x (Or.inr rfl)).1; omega
      have hBx' : 2 ≤ B' x := by have := (hAB x (Or.inr rfl)).2; omega
      rcases hSs with hsy | hsx
      · subst s
        refine hop1 hxy (by simp [addBoard, single, hx_ne_y]; omega)
          (hop1 hyr (by simp [hop, addBoard, single, hx_ne_y.symm])
            (done1 (by simp [hop, addBoard, single, hy_ne_r.symm, hx_ne_r.symm]; omega)))
      · subst s
        refine lift0 hAx'
          (hop1 hxy (by simp [addBoard, single])
            (hop1 hxy (by simp [hop, addBoard, single]; omega)
              (hop1 hyr (by simp [hop, addBoard, single, hx_ne_y.symm])
                (done1 (by simp [hop, addBoard, single, hy_ne_r.symm, hx_ne_r.symm]; omega)))))
    · -- `absorb11`: two arrivals at `(s₁, 1)` and `(s₂, 1)` (`s₁, s₂ ∈ {y, x}`)
      intro A' B' s₁ s₂ hS1 hS2 hAB _
      have hAx' : 2 ≤ A' x := by have := (hAB x (Or.inr rfl)).1; omega
      have hBx' : 2 ≤ B' x := by have := (hAB x (Or.inr rfl)).2; omega
      have win_y1 : ∀ B'' : Board V, 2 ≤ B'' x → 1 ≤ B'' y →
          Solves (Cart G K2Graph) (two A' B'') (r, 0) := by
        intro B'' h2Bx h1By
        refine hop1 hxy h2Bx
          (lift1 (v := y) (by simp [hop, hx_ne_y.symm]; omega)
            (hop0 hxy (by simp [addBoard, single, hx_ne_y]; omega)
              (hop0 hyr (by simp [hop, addBoard, single, hx_ne_y.symm])
                (done0 (by simp [hop, hy_ne_r.symm])))))
      rcases hS1 with h1y | h1x
      · subst s₁
        exact win_y1 _ (by simp [addBoard, single]; omega) (by simp [addBoard, single]; omega)
      · subst s₁
        rcases hS2 with h2y | h2x
        · subst s₂
          exact win_y1 _ (by simp [addBoard, single]; omega) (by simp [addBoard, single])
        · subst s₂
          have h4Bx : 4 ≤ addBoard (addBoard B' (single x 1)) (single x 1) x := by
            simp [addBoard, single]; omega
          refine lift1 (v := x) (by omega) (lift1 (v := x) (by simp [less]; omega)
            (hop0 hxy (by simp [addBoard, single])
              (hop0 hxy (by simp [hop, addBoard, single]; omega)
                (hop0 hyr (by simp [hop, addBoard, single, hx_ne_y.symm])
                  (done0 (by simp [hop, hy_ne_r.symm]))))))
  have hbud : total G.verts (fun w => if S w then A w + B w else 0) ≤ 2 * countPred G S := by
    unfold countPred S
    have h1 : total G.verts (fun w => if w = y ∨ w = x then A w + B w else 0) =
        total G.verts (fun w => (if w = y then A y + B y else 0) + (if w = x then A x + B x else 0)) :=
      total_congr fun w _ => by
        by_cases h1 : w = y <;> by_cases h2 : w = x <;> simp_all
    have h2 : total G.verts (fun w => if w = y ∨ w = x then 1 else 0) =
        total G.verts (fun w => (if w = y then 1 else 0) + (if w = x then 1 else 0)) :=
      total_congr fun w _ => by
        by_cases h1 : w = y <;> by_cases h2 : w = x <;> simp_all
    rw [h1, total_add, total_ite_eq G.nodup (G.complete y) (A y + B y),
      total_ite_eq G.nodup (G.complete x) (A x + B x),
      h2, total_add, total_ite_eq G.nodup (G.complete y) 1,
      total_ite_eq G.nodup (G.complete x) 1]
    omega
  exact bad (minimal_subset_contract_wins hd hk hbelow hbig S P (Or.inl rfl) hpa hbud)

end Contraction

end Seven
