/-
Paper E: Positive Cartesian Products — Part 2 (`PaperE_PositiveProducts.lean`)

Proves:
  1. Odd-2PP `(G, a)` against stars `K_{1,m}` (center) and complete graphs `K_n`
     (`thm_odd2pp_star_center`, `thm_odd2pp_Kn`).
  2. Universal 3-stage `HVH` closure of ALL odd-2PP `(G, a)`
     against `C_4(0)`, `K_{1,r}(leaf)` (`r ≥ 2`), and `P_3(0)`
     (`thm_odd2pp_C4`, `thm_odd2pp_K1r_leaf`, `thm_odd2pp_P3`).
  3. `C_{2P}` and `C_{int}` closure, spanning `K_{r,s}`, single-far Class-0 products, and `L_{10}^2 ≤ 144`:
     - `thm_C2P_class0_and_odd2pp`: every `(F, s) ∈ C_{2P}` is connected, Class 0, and odd-2PP;
     - `thm_C2P_odd2pp`: `(F, s) ∈ C_{2P}` × ANY connected rooted odd-2PP `(H, b)` closes at `|F| * q`;
     - `thm_C2P_product`: `(F, s), (J, t) ∈ C_{2P}` ⇒ `π(F □ J, (s, t)) = |F| * |J|`;
     - `thm_Cint_product`: `(F, s), (J, t) ∈ C_{int}` ⇒ `π(F □ J, (s, t)) = |F| * |J|`;
     - `thm_odd2pp_spanning_Krs`: odd-2PP `(G, a)` × ANY spanning supergraph `H ⊇ K_{r,s}` (`r, s ≥ 2`);
     - `thm_single_far_class0_product`: two single-far Class-0 factors ⇒ `π(F □ J, (s, t)) = |F| * |J|`;
     - `thm_L10_sq_le_144`: `π(L_{10} □ L_{10}, (0, 0)) ≤ 144` via `F_{12} = P_3(1) □ Q_2 → (L_{10}, 0)`.
  4. `K_{2,m}`, `D_m`, `D_4 □ D_4 = 64`, and `D_4 □ W_s`:
     - `thm_K2m_odd2pp` & `thm_Dm_odd2pp`: `K_{2,m} □ H` and `D_m □ H` against ALL odd-2PP `H`;
     - `thm_D4_odd2pp`: `π(D_4, a) = 8` and `(D_4, a)` is rooted odd-2PP;
     - `thm_D4_sq_64`: `π(D_4 □ D_4, (a, a)) = 64`;
     - `thm_D4_Ws_bound` & `thm_D4_W_le_56`: `π(D_4 □ W_s, (a, o)) ≤ 8 * (3 * s + 1)` and `π(D_4 □ W, (a, o)) ≤ 56`.

Pure Lean 4.34.1 (no Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Imports `PebblingCore`, `PaperD_TwoPebbling`, `PaperE_PositiveProducts_Part1`.
-/

import PebblingCore
import PaperD_TwoPebbling
import PaperE_PositiveProducts_Part1

open GraphPebbling.Core
open GraphPebbling.PaperD

namespace GraphPebbling.PaperE

section PositiveProductsPart2

noncomputable local instance (priority := low) classicalDecidableP2 (P : Prop) : Decidable P :=
  Classical.propDecidable P

/-! ## 0. Multi-Fibre Helpers on `Cart F H` -/

private theorem nodup_singleton {α : Type} (x : α) : ([x] : List α).Nodup :=
  List.nodup_cons.mpr ⟨(fun h => by cases h), List.nodup_nil⟩

private theorem nodup_filter {α : Type} (p : α → Bool) : ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: xs, h => by
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    split
    · rw [List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, nodup_filter p h.2⟩
    · exact nodup_filter p h.2

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: xs, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.Mem.head _)
    let l₂' := l₂.filter (fun x => decide (x ≠ a))
    have hsub' : ∀ x ∈ xs, x ∈ l₂' := fun x hx =>
      List.mem_filter.mpr ⟨hsub x (List.Mem.tail a hx), decide_eq_true (fun heq => hnd.1 (heq ▸ hx))⟩
    have hlen : l₂'.length + 1 ≤ l₂.length := by
      have haux : ∀ m : List α, a ∈ m → (m.filter (fun x => decide (x ≠ a))).length + 1 ≤ m.length := by
        intro m hm; induction m with
        | nil => cases hm
        | cons y ys ihy =>
          by_cases hya : y = a
          · subst hya
            simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
            exact Nat.succ_le_succ (List.length_filter_le _ _)
          · have hay : a ∈ ys := by rcases List.mem_cons.mp hm with rfl | h; exact absurd rfl hya; exact h
            simp only [List.filter_cons, decide_eq_true hya, ↓reduceIte, List.length_cons]
            have := ihy hay; omega
      exact haux l₂ ha
    have ih := nodup_length_le_of_subset hnd.2 hsub'
    simp only [List.length_cons]; omega

/-- Row fibre `rowFibre C u : Board W := fun w => C (u, w)` on `Cart F H`. -/
def rowFibre {V W : Type} (C : Board (V × W)) (u : V) : Board W := fun w => C (u, w)

/-- Mass of `Cart F H` equals the sum of row-fibre masses over `F.verts`. -/
theorem mass_cart_eq_sum_rows {V W : Type} (F : Graph V) (H : Graph W) (C : Board (V × W)) :
    mass (Cart F H) C = total F.verts (fun u => mass H (rowFibre C u)) := by
  unfold mass Cart rowFibre
  have haux : ∀ l : List V,
      total (l.flatMap (fun u => H.verts.map (fun w => (u, w)))) C =
      total l (fun u => total H.verts (fun w => C (u, w))) := by
    intro l; induction l with
    | nil => rfl
    | cons a rest ih =>
      rw [List.flatMap_cons, total_append, total_cons, ih]
      congr 1
      have hmap : ∀ m : List W, total (m.map (fun w => (a, w))) C = total m (fun w => C (a, w)) := by
        intro m; induction m with
        | nil => rfl
        | cons b t iht => simp only [List.map_cons, total_cons, iht]
      exact hmap H.verts
  exact haux F.verts

/-- Sweep ALL pairs from a list `xs` of neighbors of `a` directly into `a` (preserving `a`'s board + adding pairs). -/
theorem reach_sweep_list_to_root {V W : Type} [DecidableEq V] [DecidableEq W]
    (F : Graph V) (H : Graph W) (a : V) (xs : List V) (hnd : xs.Nodup)
    (hxs : ∀ u ∈ xs, F.adj u a) (C : Board (V × W)) :
    ∃ C' : Board (V × W),
      Reach (Cart F H) C C' ∧
      mass H (rowFibre C' a) = mass H (rowFibre C a) + total xs (fun u => pairSum H (rowFibre C u)) ∧
      (∀ u, u ∉ xs → u ≠ a → ∀ w, C' (u, w) = C (u, w)) := by
  induction xs generalizing C with
  | nil =>
    exact ⟨C, .refl C, by simp [total], fun _ _ _ _ => rfl⟩
  | cons u rest ih =>
    rw [List.nodup_cons] at hnd
    have hadj : F.adj u a := hxs u (List.Mem.head rest)
    have hua : u ≠ a := fun h => F.irrefl a (h ▸ hadj)
    let A : Board W := halfBoard (rowFibre C u)
    have h2A : ∀ w, 2 * A w ≤ C (u, w) := fun w => by dsimp only [A, halfBoard, rowFibre]; omega
    rcases reach_push_fibre_sub F H hadj C A h2A with ⟨C1, hr1, hC1_u, hC1_a, hC1_o⟩
    rcases ih hnd.2 (fun x hx => hxs x (List.Mem.tail u hx)) C1 with ⟨C2, hr2, hC2_a, hC2_o⟩
    have hrest_eq : total rest (fun x => pairSum H (rowFibre C1 x)) =
        total rest (fun x => pairSum H (rowFibre C x)) :=
      total_congr (fun x hx => by
        have hxu : x ≠ u := fun h => hnd.1 (h ▸ hx)
        have hxa : x ≠ a := fun h => F.irrefl a (h ▸ hxs x (List.Mem.tail u hx))
        congr 1; funext w; exact hC1_o x w hxu hxa)
    have hC1_a_mass : mass H (rowFibre C1 a) = mass H (rowFibre C a) + pairSum H (rowFibre C u) := by
      have h1 : rowFibre C1 a = addBoard (rowFibre C a) A := funext (fun w => hC1_a w)
      rw [h1, mass_add, mass_halfBoard]
    refine ⟨C2, reach_trans hr1 hr2, ?_, ?_⟩
    · rw [hC2_a, hC1_a_mass, hrest_eq, total_cons]; omega
    · intro x hxn hxa w
      have hxu : x ≠ u := fun h => hxn (h ▸ List.Mem.head rest)
      have hxr : x ∉ rest := fun h => hxn (List.Mem.tail u h)
      rw [hC2_o x hxr hxa w, hC1_o x w hxu hxa]

/-- Partial-push contradiction helper on an edge `F.adj u v` with `F.adj v a` (used across `C_4`, `K_{1,r}`,
    `C_4`-petal peeling, and `D_m`!):
    if `(H, b)` is connected rooted odd-2PP at `q`, `mass H C_v < q`, and `mass H C_v + ceilHalfMass H C_u ≥ 2*q + 1`,
    then `Delivers (Cart F H) C (a, b) 1`! -/
theorem partial_push_win_2step {V W : Type} [DecidableEq V] [DecidableEq W]
    (F : Graph V) (H : Graph W) (hHconn : Connected H) (b : W) (q : Nat)
    (hHup : HasRootedUpper H b 1 q) (hHodd : HasRootedOddTPP H b q 2)
    {u v a : V} (huv : F.adj u v) (hva : F.adj v a) (C : Board (V × W))
    (hvm : mass H (rowFibre C v) < q)
    (hsum : 2 * q + 1 ≤ mass H (rowFibre C v) + ceilHalfMass H (rowFibre C u)) :
    Delivers (Cart F H) C (a, b) 1 := by
  have hord : H.order ≤ q := order_le_of_rootedUpper H hHconn b q hHup
  have hodd_u : oddCount H (rowFibre C u) ≤ q := Nat.le_trans (oddCount_le_order H _) hord
  have hps_u := ceilHalfMass_eq_pairSum_add_odd H (rowFibre C u)
  let t := q - mass H (rowFibre C v)
  have ht_le : t ≤ mass H (halfBoard (rowFibre C u)) := by
    rw [mass_halfBoard]; dsimp only [t]; omega
  rcases trim_board H (halfBoard (rowFibre C u)) t ht_le with ⟨A, hAle, hAm⟩
  have h2A : ∀ w, 2 * A w ≤ C (u, w) := fun w => by
    have := hAle w; unfold halfBoard rowFibre at this; omega
  rcases reach_push_fibre_sub F H huv C A h2A with ⟨C1, hr1, hC1_u, hC1_v, _⟩
  -- Fibre `u` still has `ceilHalfMass ≥ q + 1` → delivers 2 to `(u, b)` → 1 to `(v, b)`!
  have hce_u' : q + 1 ≤ ceilHalfMass H (rowFibre C1 u) := by
    have heq : rowFibre C1 u = fun w => rowFibre C u w - 2 * A w := funext hC1_u
    rw [heq]
    have hsub := ceilHalfMass_sub_two_mul H (rowFibre C u) A (fun w => h2A w)
    dsimp only [t] at hAm; omega
  have hdu : Delivers H (fun w => C1 (u, w)) b 2 := oddTPP2_of_ceilHalf hHodd hce_u'
  rcases delivers_push_across_edge F H huv b C1 1 hdu with ⟨C2, hr2, hC2_vb, hC2_o⟩
  -- Fibre `v` received `A` (mass `q`) PLUS `1` at `(v, b)` → delivers `2` to `(v, b)` → `1` to `(a, b)`!
  let Bv : Board W := fun w => rowFibre C v w + A w
  have hBv_m : mass H Bv = q := by
    have := mass_add H (rowFibre C v) A; unfold addBoard at this; dsimp only [Bv, t] at hAm ⊢; omega
  have hdv : Delivers H Bv b 1 := hHup Bv (by omega)
  have hne_uv : u ≠ v := fun h => F.irrefl v (h ▸ huv)
  have hC2_split : leBoard (addBoard (fun p => if p.1 = v then Bv p.2 else 0) (single (v, b) 1)) C2 := fun p => by
    unfold addBoard single; rcases p with ⟨x, w⟩
    by_cases hx : x = v
    · subst x; simp only [↓reduceIte]
      by_cases hw : w = b
      · subst w; simp only [↓reduceIte]; rw [hC2_vb, hC1_v b]; exact Nat.le_refl _
      · have hne : (v, w) ≠ (v, b) := fun h => hw (congrArg Prod.snd h)
        simp only [hne, ↓reduceIte, Nat.add_zero]
        rw [hC2_o v w (Ne.symm hne_uv) hne, hC1_v w]; exact Nat.le_refl _
    · have hne : (x, w) ≠ (v, b) := fun h => hx (congrArg Prod.fst h)
      simp only [hx, hne, ↓reduceIte, Nat.zero_add]; exact Nat.zero_le _
  rcases delivers_lift_fibre_right F H v b 1 (fun p => if p.1 = v then Bv p.2 else 0)
    (by change Delivers H (fun w => if v = v then Bv w else 0) b 1
        have heq : (fun w => if v = v then Bv w else 0) = Bv := funext (fun _ => by simp)
        rw [heq]; exact hdv) with ⟨Ev, hrEv, hEvb⟩
  have hcomb := reach_add_right (Cart F H) (single (v, b) 1) hrEv
  rcases reach_mono (Cart F H) hC2_split hcomb with ⟨C3, hr3, hC3⟩
  have hge2 : 2 ≤ C3 (v, b) := by have := hC3 (v, b); unfold addBoard single at this; simp at this; omega
  have hle_s : leBoard (single (v, b) 2) C3 := fun p => by
    unfold single; split; · next h => subst h; exact hge2
    · exact Nat.zero_le _
  rcases reach_mono (Cart F H) hle_s (reach_edge_push (Cart F H) (Or.inr ⟨rfl, hva⟩ : (Cart F H).adj (v, b) (a, b)) 1) with ⟨Ef, hrEf, hEf⟩
  exact ⟨Ef, reach_trans (reach_trans (reach_trans hr1 hr2) hr3) hrEf,
    by have := hEf (a, b); simp [single] at this; exact this⟩

/-- Immediate collision helper: if `F.adj u v`, `F.adj v a`, `ceilHalfMass H (rowFibre C u) ≥ q + 1`,
    and `mass H (rowFibre C v) ≥ q`, then `Delivers (Cart F H) C (a, b) 1`! -/
theorem collision_win_2step {V W : Type} [DecidableEq V] [DecidableEq W]
    (F : Graph V) (H : Graph W) (b : W) (q : Nat)
    (hHup : HasRootedUpper H b 1 q) (hHodd : HasRootedOddTPP H b q 2)
    {u v a : V} (huv : F.adj u v) (hva : F.adj v a) (C : Board (V × W))
    (hu : q + 1 ≤ ceilHalfMass H (rowFibre C u))
    (hv : q ≤ mass H (rowFibre C v)) :
    Delivers (Cart F H) C (a, b) 1 := by
  have hne_uv : u ≠ v := fun h => F.irrefl v (h ▸ huv)
  have hdu : Delivers H (fun w => C (u, w)) b 2 := oddTPP2_of_ceilHalf hHodd hu
  rcases delivers_push_across_edge F H huv b C 1 hdu with ⟨C1, hr1, hC1_vb, hC1_o⟩
  have hdv : Delivers H (rowFibre C v) b 1 := hHup (rowFibre C v) hv
  have hC1_split : leBoard (addBoard (fun p => if p.1 = v then rowFibre C v p.2 else 0) (single (v, b) 1)) C1 := fun p => by
    unfold addBoard single; rcases p with ⟨x, w⟩
    by_cases hx : x = v
    · subst x; simp only [↓reduceIte]
      by_cases hw : w = b
      · subst w; simp only [↓reduceIte]; rw [hC1_vb]; exact Nat.le_refl _
      · have hne : (v, w) ≠ (v, b) := fun h => hw (congrArg Prod.snd h)
        simp only [hne, ↓reduceIte, Nat.add_zero]
        rw [hC1_o v w (Ne.symm hne_uv) hne]; exact Nat.le_refl _
    · have hne : (x, w) ≠ (v, b) := fun h => hx (congrArg Prod.fst h)
      simp only [hx, hne, ↓reduceIte, Nat.zero_add]; exact Nat.zero_le _
  rcases delivers_lift_fibre_right F H v b 1 (fun p => if p.1 = v then rowFibre C v p.2 else 0)
    (by change Delivers H (fun w => if v = v then rowFibre C v w else 0) b 1
        have heq : (fun w => if v = v then rowFibre C v w else 0) = rowFibre C v := funext (fun _ => by simp)
        rw [heq]; exact hdv) with ⟨Ev, hrEv, hEvb⟩
  have hcomb := reach_add_right (Cart F H) (single (v, b) 1) hrEv
  rcases reach_mono (Cart F H) hC1_split hcomb with ⟨C2, hr2, hC2⟩
  have hge2 : 2 ≤ C2 (v, b) := by have := hC2 (v, b); unfold addBoard single at this; simp at this; omega
  have hle_s : leBoard (single (v, b) 2) C2 := fun p => by
    unfold single; split; · next h => subst h; exact hge2
    · exact Nat.zero_le _
  rcases reach_mono (Cart F H) hle_s (reach_edge_push (Cart F H) (Or.inr ⟨rfl, hva⟩ : (Cart F H).adj (v, b) (a, b)) 1) with ⟨Ef, hrEf, hEf⟩
  exact ⟨Ef, reach_trans (reach_trans hr1 hr2) hrEf,
    by have := hEf (a, b); simp [single] at this; exact this⟩

/-- Two-sender collision helper: if `u₁ ≠ u₂` both hit `v` (`F.adj u₁ v`, `F.adj u₂ v`, `F.adj v a`)
    and BOTH have `ceilHalfMass ≥ q + 1`, then `Delivers (Cart F H) C (a, b) 1`! -/
theorem two_sender_collision_win {V W : Type} [DecidableEq V] [DecidableEq W]
    (F : Graph V) (H : Graph W) (b : W) (q : Nat)
    (hHodd : HasRootedOddTPP H b q 2)
    {u₁ u₂ v a : V} (hne12 : u₁ ≠ u₂) (h1v : F.adj u₁ v) (h2v : F.adj u₂ v) (hva : F.adj v a)
    (C : Board (V × W))
    (h1 : q + 1 ≤ ceilHalfMass H (rowFibre C u₁))
    (h2 : q + 1 ≤ ceilHalfMass H (rowFibre C u₂)) :
    Delivers (Cart F H) C (a, b) 1 := by
  have hne1v : u₁ ≠ v := fun h => F.irrefl v (h ▸ h1v)
  have hne2v : u₂ ≠ v := fun h => F.irrefl v (h ▸ h2v)
  rcases delivers_push_across_edge F H h1v b C 1 (oddTPP2_of_ceilHalf hHodd h1) with ⟨C1, hr1, hC1_vb, hC1_o⟩
  have hC1_u2 : rowFibre C1 u₂ = rowFibre C u₂ := funext (fun w =>
    hC1_o u₂ w (Ne.symm hne12) (fun h => hne2v (congrArg Prod.fst h)))
  have hd2 : Delivers H (fun w => C1 (u₂, w)) b 2 := by
    have : (fun w => C1 (u₂, w)) = rowFibre C u₂ := hC1_u2
    rw [this]; exact oddTPP2_of_ceilHalf hHodd h2
  rcases delivers_push_across_edge F H h2v b C1 1 hd2 with ⟨C2, hr2, hC2_vb, _⟩
  have hge2 : 2 ≤ C2 (v, b) := by omega
  have hle_s : leBoard (single (v, b) 2) C2 := fun p => by
    unfold single; split; · next h => subst h; exact hge2
    · exact Nat.zero_le _
  rcases reach_mono (Cart F H) hle_s (reach_edge_push (Cart F H) (Or.inr ⟨rfl, hva⟩ : (Cart F H).adj (v, b) (a, b)) 1) with ⟨Ef, hrEf, hEf⟩
  exact ⟨Ef, reach_trans (reach_trans hr1 hr2) hrEf,
    by have := hEf (a, b); simp [single] at this; exact this⟩

/-- Direct 1-step neighbor win: if `F.adj u a` and `ceilHalfMass H (rowFibre C u) ≥ q + 1`, then wins `(a, b)`! -/
theorem neighbor_odd2pp_win {V W : Type} [DecidableEq V] [DecidableEq W]
    (F : Graph V) (H : Graph W) (b : W) (q : Nat)
    (hHodd : HasRootedOddTPP H b q 2) {u a : V} (hua : F.adj u a) (C : Board (V × W))
    (hu : q + 1 ≤ ceilHalfMass H (rowFibre C u)) :
    Delivers (Cart F H) C (a, b) 1 := by
  rcases delivers_push_across_edge F H hua b C 1 (oddTPP2_of_ceilHalf hHodd hu) with ⟨C1, hr1, hC1_ab, _⟩
  exact ⟨C1, hr1, by omega⟩

/-! ## 1. Odd-2PP `(G, a)` against Stars `K_{1,m}` (Center) and Complete Graphs `K_n` -/

/-- **Universal-Root Star / Clique Product (`thm_odd2pp_star_center`):**
    If `(H, b)` is connected rooted odd-2PP at `q`, and `F` has a universal root `a` (`∀ u ≠ a, F.adj u a`),
    then `HasRootedUpper (Cart F H) (a, b) 1 (F.order * q)`! -/
theorem thm_odd2pp_universal_root {V W : Type} [DecidableEq V] [DecidableEq W]
    (F : Graph V) (a : V) (huniv : ∀ u : V, u ≠ a → F.adj u a)
    (H : Graph W) (b : W) (q : Nat)
    (hHup : HasRootedUpper H b 1 q) (hHodd : HasRootedOddTPP H b q 2) :
    HasRootedUpper (Cart F H) (a, b) 1 (F.order * q) := by
  intro C hCm
  by_cases hbig : ∃ u : V, u ≠ a ∧ q + 1 ≤ ceilHalfMass H (rowFibre C u)
  · rcases hbig with ⟨u, hua, hu⟩
    exact neighbor_odd2pp_win F H b q hHodd (huniv u hua) C hu
  · -- Every `u ≠ a` has `ceilHalfMass H (rowFibre C u) ≤ q`: sweep ALL `u ≠ a` directly into `a`!
    let xs := F.verts.filter (fun u => decide (u ≠ a))
    have hnd : xs.Nodup := nodup_filter _ F.nodup
    have hxs_adj : ∀ u ∈ xs, F.adj u a := fun u hu =>
      huniv u (of_decide_eq_true (List.mem_filter.mp hu).2)
    rcases reach_sweep_list_to_root F H a xs hnd hxs_adj C with ⟨C', hr', hCa_m, _⟩
    have hsplit_all : ∀ l : List V, l.Nodup → a ∈ l →
        total l (fun u => mass H (rowFibre C u)) =
        mass H (rowFibre C a) + total (l.filter (fun u => decide (u ≠ a))) (fun u => mass H (rowFibre C u)) := by
      intro l hnd' hmem; induction l with
      | nil => cases hmem
      | cons x rest ih =>
        rw [List.nodup_cons] at hnd'
        by_cases hxa : x = a
        · subst hxa
          have hfilt : rest.filter (fun u => decide (u ≠ x)) = rest :=
            List.filter_eq_self.mpr (fun y hy => decide_eq_true (fun heq => hnd'.1 (heq ▸ hy)))
          simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
            total_cons, hfilt]
        · have hmem' : a ∈ rest := by
            rcases List.mem_cons.mp hmem with rfl | hr
            · exact absurd rfl hxa
            · exact hr
          simp only [List.filter_cons, decide_eq_true hxa, ↓reduceIte, total_cons]
          have := ih hnd'.2 hmem'; omega
    have hmass_split := hsplit_all F.verts F.nodup (F.complete a)
    rw [mass_cart_eq_sum_rows] at hCm
    have hxs_len : xs.length + 1 = F.order := by
      have hlen : ∀ l : List V, l.Nodup → a ∈ l →
          (l.filter (fun u => decide (u ≠ a))).length + 1 = l.length := by
        intro l hnd' hmem; induction l with
        | nil => cases hmem
        | cons x rest ih =>
          rw [List.nodup_cons] at hnd'
          by_cases hxa : x = a
          · subst hxa
            have hfilt : rest.filter (fun u => decide (u ≠ x)) = rest :=
              List.filter_eq_self.mpr (fun y hy => decide_eq_true (fun heq => hnd'.1 (heq ▸ hy)))
            simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
              List.length_cons, hfilt]
          · have hmem' : a ∈ rest := by
              rcases List.mem_cons.mp hmem with rfl | hr; exact absurd rfl hxa; exact hr
            simp only [List.filter_cons, decide_eq_true hxa, ↓reduceIte, List.length_cons]
            have := ih hnd'.2 hmem'; omega
      exact hlen F.verts F.nodup (F.complete a)
    have hps_ge : total xs (fun u => mass H (rowFibre C u)) ≤
        total xs (fun u => pairSum H (rowFibre C u)) + xs.length * q := by
      have h1 : total xs (fun u => mass H (rowFibre C u)) ≤
          total xs (fun u => pairSum H (rowFibre C u) + q) :=
        total_le_total (fun u hu => by
          have hua : u ≠ a := of_decide_eq_true (List.mem_filter.mp hu).2
          have hle : ceilHalfMass H (rowFibre C u) ≤ q := by
            by_cases h : ceilHalfMass H (rowFibre C u) ≤ q; exact h
            exact absurd ⟨u, hua, by omega⟩ hbig
          have hm := mass_eq_two_pairSum_add_odd H (rowFibre C u)
          have hc := ceilHalfMass_eq_pairSum_add_odd H (rowFibre C u)
          omega)
      rw [total_add, total_const] at h1; exact h1
    have hCa_ge : q ≤ mass H (rowFibre C' a) := by
      have hmul : F.order * q = xs.length * q + q := by
        rw [← hxs_len, Nat.add_mul, Nat.one_mul]
      dsimp only [xs] at hps_ge hCa_m hmul; omega
    rcases delivers_lift_fibre_right F H a b 1 C' (hHup (rowFibre C' a) hCa_ge) with ⟨Ef, hrEf, hEfb⟩
    exact ⟨Ef, reach_trans hr' hrEf, hEfb⟩

/-- **Odd-2PP vs. Complete Graphs & Star Centers (`thm_odd2pp_Kn` & `thm_odd2pp_star_center`):**
    For EVERY rooted odd-2PP `(G, a)` at `p` and EVERY `m` (`StarGraph m`) or `n ≥ 1` (`CompleteGraph n`),
    `π(G □ K_{1,m}, (a, 0)) ≤ (m + 1) * p` and `π(G □ K_n, (a, 0)) ≤ n * p`! -/
theorem thm_odd2pp_star_center {V : Type} [DecidableEq V] (G : Graph V) (a : V) (p : Nat)
    (hup : HasRootedUpper G a 1 p) (hodd : HasRootedOddTPP G a p 2) (m : Nat) :
    HasRootedUpper (Cart G (StarGraph m)) (a, ⟨0, Nat.zero_lt_succ m⟩) 1 ((m + 1) * p) := by
  have huniv : ∀ u : Fin (m + 1), u ≠ ⟨0, Nat.zero_lt_succ m⟩ → (StarGraph m).adj u ⟨0, Nat.zero_lt_succ m⟩ :=
    fun u hu => Or.inr ⟨rfl, fun h => hu (Fin.ext h)⟩
  have h1 := thm_odd2pp_universal_root (StarGraph m) ⟨0, Nat.zero_lt_succ m⟩ huniv G a p hup hodd
  have hord : (StarGraph m).order = m + 1 := List.length_finRange
  rw [hord] at h1
  exact hasRootedUpper_cart_symm (StarGraph m) G ⟨0, Nat.zero_lt_succ m⟩ a 1 ((m + 1) * p) h1

theorem thm_odd2pp_Kn {V : Type} [DecidableEq V] (G : Graph V) (a : V) (p : Nat)
    (hup : HasRootedUpper G a 1 p) (hodd : HasRootedOddTPP G a p 2) (n : Nat) (hn : 1 ≤ n) :
    HasRootedUpper (Cart G (CompleteGraph n)) (a, ⟨0, hn⟩) 1 (n * p) := by
  have huniv : ∀ u : Fin n, u ≠ ⟨0, hn⟩ → (CompleteGraph n).adj u ⟨0, hn⟩ := fun u hu => hu
  have h1 := thm_odd2pp_universal_root (CompleteGraph n) ⟨0, hn⟩ huniv G a p hup hodd
  have hord : (CompleteGraph n).order = n := List.length_finRange
  rw [hord] at h1
  exact hasRootedUpper_cart_symm (CompleteGraph n) G ⟨0, hn⟩ a 1 (n * p) h1

/-! ## 2. Odd-2PP against `C_4(0)`, `K_{1,r}(leaf)`, and `P_3(0)` -/

/-- The 4-cycle `C_4` on `Fin 4`: `0-1-2-3-0`. -/
def C4Graph : Graph (Fin 4) where
  verts := List.finRange 4
  nodup := List.nodup_finRange 4
  complete := List.mem_finRange
  adj := fun u v =>
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3)
  irrefl := fun u => by
    match u with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp
  symm := fun {u v} h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- **Odd-2PP vs. `C_4(0)` (`thm_odd2pp_C4`):**
    For EVERY connected rooted odd-2PP `(G, a)` at `p`, `π(G □ C_4, (a, 0)) ≤ 4 * p`! -/
theorem thm_odd2pp_C4 {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (a : V) (p : Nat) (hup : HasRootedUpper G a 1 p) (hodd : HasRootedOddTPP G a p 2) :
    HasRootedUpper (Cart G C4Graph) (a, 0) 1 (4 * p) := by
  -- Work in `Cart C4Graph G` rooted at `(0, a)` via `hasRootedUpper_cart_symm`!
  apply hasRootedUpper_cart_symm C4Graph G 0 a 1 (4 * p)
  intro C hCm
  have hmass : mass (Cart C4Graph G) C =
      mass G (rowFibre C 0) + mass G (rowFibre C 1) + mass G (rowFibre C 2) + mass G (rowFibre C 3) := by
    rw [mass_cart_eq_sum_rows]; change total [0, 1, 2, 3] _ = _; simp [total]; omega
  have e21 : C4Graph.adj 2 1 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have e23 : C4Graph.adj 2 3 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have e10 : C4Graph.adj 1 0 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have e30 : C4Graph.adj 3 0 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
  -- Check direct wins via sweeping `2 → 1` then `{1, 3} → 0` (and symmetrically `2 → 3` then `{3, 1} → 0`)!
  let C1' : Board V := addBoard (rowFibre C 1) (halfBoard (rowFibre C 2))
  let C3' : Board V := addBoard (rowFibre C 3) (halfBoard (rowFibre C 2))
  -- Helper: if `mass C_0 + pairSum C1' + pairSum C_3 ≥ p` OR `ceilHalfMass C1' ≥ p + 1`, then wins!
  have hdir1 : p ≤ mass G (rowFibre C 0) + pairSum G C1' + pairSum G (rowFibre C 3) ∨
      p + 1 ≤ ceilHalfMass G C1' → Delivers (Cart C4Graph G) C (0, a) 1 := by
    intro h
    rcases reach_push_fibre_sub C4Graph G e21 C (halfBoard (rowFibre C 2))
      (fun w => by unfold halfBoard rowFibre; omega) with ⟨D1, hr1, _, hD1_1, hD1_o⟩
    have hD1_1eq : rowFibre D1 1 = C1' := funext (fun w => hD1_1 w)
    have hD1_0eq : rowFibre D1 0 = rowFibre C 0 := funext (fun w => hD1_o 0 w (by decide) (by decide))
    have hD1_3eq : rowFibre D1 3 = rowFibre C 3 := funext (fun w => hD1_o 3 w (by decide) (by decide))
    rcases h with hhv | h1big
    · rcases reach_sweep_list_to_root C4Graph G 0 [1, 3] (by decide)
        (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx2; exact e10
                        rcases List.mem_cons.mp hx2 with rfl | hx3; exact e30; cases hx3) D1 with ⟨D2, hr2, hD2_0, _⟩
      simp only [total_cons, total_nil, Nat.add_zero, hD1_0eq, hD1_1eq, hD1_3eq] at hD2_0
      rcases delivers_lift_fibre_right C4Graph G 0 a 1 D2 (hup (rowFibre D2 0) (by omega)) with ⟨Ef, hrEf, hEfa⟩
      exact ⟨Ef, reach_trans (reach_trans hr1 hr2) hrEf, hEfa⟩
    · rcases neighbor_odd2pp_win C4Graph G a p hodd e10 D1 (hD1_1eq ▸ h1big) with ⟨Ef, hrEf, hEfa⟩
      exact ⟨Ef, reach_trans hr1 hrEf, hEfa⟩
  have hdir3 : p ≤ mass G (rowFibre C 0) + pairSum G C3' + pairSum G (rowFibre C 1) ∨
      p + 1 ≤ ceilHalfMass G C3' → Delivers (Cart C4Graph G) C (0, a) 1 := by
    intro h
    rcases reach_push_fibre_sub C4Graph G e23 C (halfBoard (rowFibre C 2))
      (fun w => by unfold halfBoard rowFibre; omega) with ⟨D1, hr1, _, hD1_3, hD1_o⟩
    have hD1_3eq : rowFibre D1 3 = C3' := funext (fun w => hD1_3 w)
    have hD1_0eq : rowFibre D1 0 = rowFibre C 0 := funext (fun w => hD1_o 0 w (by decide) (by decide))
    have hD1_1eq : rowFibre D1 1 = rowFibre C 1 := funext (fun w => hD1_o 1 w (by decide) (by decide))
    rcases h with hhv | h3big
    · rcases reach_sweep_list_to_root C4Graph G 0 [3, 1] (by decide)
        (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx2; exact e30
                        rcases List.mem_cons.mp hx2 with rfl | hx3; exact e10; cases hx3) D1 with ⟨D2, hr2, hD2_0, _⟩
      simp only [total_cons, total_nil, Nat.add_zero, hD1_0eq, hD1_3eq, hD1_1eq] at hD2_0
      rcases delivers_lift_fibre_right C4Graph G 0 a 1 D2 (hup (rowFibre D2 0) (by omega)) with ⟨Ef, hrEf, hEfa⟩
      exact ⟨Ef, reach_trans (reach_trans hr1 hr2) hrEf, hEfa⟩
    · rcases neighbor_odd2pp_win C4Graph G a p hodd e30 D1 (hD1_3eq ▸ h3big) with ⟨Ef, hrEf, hEfa⟩
      exact ⟨Ef, reach_trans hr1 hrEf, hEfa⟩
  by_cases h1 : p ≤ mass G (rowFibre C 0) + pairSum G C1' + pairSum G (rowFibre C 3) ∨ p + 1 ≤ ceilHalfMass G C1'
  · exact hdir1 h1
  · by_cases h3 : p ≤ mass G (rowFibre C 0) + pairSum G C3' + pairSum G (rowFibre C 1) ∨ p + 1 ≤ ceilHalfMass G C3'
    · exact hdir3 h3
    · by_cases h1n : p + 1 ≤ ceilHalfMass G (rowFibre C 1)
      · exact neighbor_odd2pp_win C4Graph G a p hodd e10 C h1n
      · by_cases h3n : p + 1 ≤ ceilHalfMass G (rowFibre C 3)
        · exact neighbor_odd2pp_win C4Graph G a p hodd e30 C h3n
        · -- Now extract inequality (A) from `¬ h1` and `¬ h3`!
          have hmC1' : mass G C1' = mass G (rowFibre C 1) + pairSum G (rowFibre C 2) := by
            rw [mass_add, mass_halfBoard]
          have hmC3' : mass G C3' = mass G (rowFibre C 3) + pairSum G (rowFibre C 2) := by
            rw [mass_add, mass_halfBoard]
          have hsp1' := mass_eq_two_pairSum_add_odd G C1'
          have hce1' := ceilHalfMass_eq_pairSum_add_odd G C1'
          have hsp3' := mass_eq_two_pairSum_add_odd G C3'
          have hce3' := ceilHalfMass_eq_pairSum_add_odd G C3'
          have hsp1 := mass_eq_two_pairSum_add_odd G (rowFibre C 1)
          have hce1 := ceilHalfMass_eq_pairSum_add_odd G (rowFibre C 1)
          have hsp2 := mass_eq_two_pairSum_add_odd G (rowFibre C 2)
          have hce2 := ceilHalfMass_eq_pairSum_add_odd G (rowFibre C 2)
          have hsp3 := mass_eq_two_pairSum_add_odd G (rowFibre C 3)
          have hce3 := ceilHalfMass_eq_pairSum_add_odd G (rowFibre C 3)
          -- From `¬ h1`: `mass C_0 + mass C_1 + pairSum C_2 + pairSum C_3 ≤ 2*p - 1`
          have hA1 : mass G (rowFibre C 0) + mass G (rowFibre C 1) + pairSum G (rowFibre C 2) + pairSum G (rowFibre C 3) ≤ 2 * p - 1 := by
            have a1 : mass G (rowFibre C 0) + pairSum G C1' + pairSum G (rowFibre C 3) ≤ p - 1 := by
              by_cases hc : mass G (rowFibre C 0) + pairSum G C1' + pairSum G (rowFibre C 3) ≤ p - 1
              · exact hc
              · exfalso; exact h1 (Or.inl (by omega))
            have a2 : ceilHalfMass G C1' ≤ p := by
              by_cases hc : ceilHalfMass G C1' ≤ p; exact hc; exfalso; exact h1 (Or.inr (by omega))
            omega
          have hA3 : mass G (rowFibre C 0) + mass G (rowFibre C 3) + pairSum G (rowFibre C 2) + pairSum G (rowFibre C 1) ≤ 2 * p - 1 := by
            have a1 : mass G (rowFibre C 0) + pairSum G C3' + pairSum G (rowFibre C 1) ≤ p - 1 := by
              by_cases hc : mass G (rowFibre C 0) + pairSum G C3' + pairSum G (rowFibre C 1) ≤ p - 1
              · exact hc
              · exfalso; exact h3 (Or.inl (by omega))
            have a2 : ceilHalfMass G C3' ≤ p := by
              by_cases hc : ceilHalfMass G C3' ≤ p; exact hc; exfalso; exact h3 (Or.inr (by omega))
            omega
          -- Hence `ceilHalfMass C_2 ≥ p + 1`!
          have h2big : p + 1 ≤ ceilHalfMass G (rowFibre C 2) := by omega
          by_cases hm1 : p ≤ mass G (rowFibre C 1)
          · exact collision_win_2step C4Graph G a p hup hodd e21 e10 C h2big hm1
          · by_cases hm3 : p ≤ mass G (rowFibre C 3)
            · exact collision_win_2step C4Graph G a p hup hodd e23 e30 C h2big hm3
            · by_cases hpp1 : 2 * p + 1 ≤ mass G (rowFibre C 1) + ceilHalfMass G (rowFibre C 2)
              · exact partial_push_win_2step C4Graph G hconn a p hup hodd e21 e10 C (by omega) hpp1
              · by_cases hpp3 : 2 * p + 1 ≤ mass G (rowFibre C 3) + ceilHalfMass G (rowFibre C 2)
                · exact partial_push_win_2step C4Graph G hconn a p hup hodd e23 e30 C (by omega) hpp3
                · -- Contradiction by exact margin `+2` (`(A)` vs `(B)`)!
                  omega

/-- Star `K_{1, r}` (`r ≥ 1`) rooted at a leaf `0`, with center `1` and far leaves `2..r`
    (`r + 1` vertices total; at `r = 2`, this is literally `P_3` rooted at endpoint `0`!). -/
def StarLeafGraph (r : Nat) : Graph (Fin (r + 1)) where
  verts := List.finRange (r + 1)
  nodup := List.nodup_finRange (r + 1)
  complete := List.mem_finRange
  adj := fun u v => (u.val = 1 ∧ v.val ≠ 1) ∨ (v.val = 1 ∧ u.val ≠ 1)
  irrefl := fun u h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1
  symm := fun h => h.symm

/-- **Odd-2PP vs. Leaf-Rooted Stars (`thm_odd2pp_K1r_leaf`):**
    For EVERY connected rooted odd-2PP `(G, a)` at `p` and EVERY `r ≥ 2`,
    `π(G □ K_{1,r}, (a, leaf)) ≤ (r + 2) * p`! (At `r = 2`: `π(G □ P_3, (a, 0)) ≤ 4 * p`!) -/
theorem thm_odd2pp_K1r_leaf {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (a : V) (p : Nat) (hup : HasRootedUpper G a 1 p) (hodd : HasRootedOddTPP G a p 2)
    (r : Nat) (hr : 2 ≤ r) :
    HasRootedUpper (Cart G (StarLeafGraph r)) (a, ⟨0, by omega⟩) 1 ((r + 2) * p) := by
  let v0 : Fin (r + 1) := ⟨0, by omega⟩
  let v1 : Fin (r + 1) := ⟨1, by omega⟩
  apply hasRootedUpper_cart_symm (StarLeafGraph r) G v0 a 1 ((r + 2) * p)
  intro C hCm
  have e10 : (StarLeafGraph r).adj v1 v0 := Or.inl ⟨rfl, by dsimp only [v0]; omega⟩
  let far := (StarLeafGraph r).verts.filter (fun j => decide (2 ≤ j.val))
  have hfar_nd : far.Nodup := nodup_filter _ (StarLeafGraph r).nodup
  have hfar_adj : ∀ j ∈ far, (StarLeafGraph r).adj j v1 := fun j hj =>
    Or.inr ⟨rfl, by have := of_decide_eq_true (List.mem_filter.mp hj).2; omega⟩
  have hfar_len : far.length = r - 1 := by
    -- `verts` has `r + 1` elements: `0`, `1`, and `r - 1` elements with `val ≥ 2`!
    have hsplit : ∀ (l : List (Fin (r + 1))), l.Nodup → v0 ∈ l → v1 ∈ l →
        (l.filter (fun j => decide (2 ≤ j.val))).length + 2 = l.length := by
      intro l hnd h0 h1; induction l with
      | nil => cases h0
      | cons x rest ih =>
        rw [List.nodup_cons] at hnd
        by_cases hx0 : x = v0
        · subst hx0
          have h1r : v1 ∈ rest := by
            rcases List.mem_cons.mp h1 with h | h; exact absurd (congrArg Fin.val h) (by dsimp only [v0, v1]; omega); exact h
          have haux : ∀ m : List (Fin (r + 1)), m.Nodup → v0 ∉ m → v1 ∈ m →
              (m.filter (fun j => decide (2 ≤ j.val))).length + 1 = m.length := by
            intro m hm h0n h1m; induction m with
            | nil => cases h1m
            | cons y ys ihy =>
              rw [List.nodup_cons] at hm
              by_cases hy1 : y = v1
              · subst hy1
                have hf : ys.filter (fun j => decide (2 ≤ j.val)) = ys :=
                  List.filter_eq_self.mpr (fun z hz => decide_eq_true (by
                    have hz0 : z ≠ v0 := fun h => h0n (List.Mem.tail _ (h ▸ hz))
                    have hz1 : z ≠ v1 := fun h => hm.1 (h ▸ hz)
                    have : z.val ≠ 0 := fun h => hz0 (Fin.ext h)
                    have : z.val ≠ 1 := fun h => hz1 (Fin.ext h)
                    omega))
                simp only [List.filter_cons, List.length_cons, hf]; dsimp only [v1]; simp
              · have h1y : v1 ∈ ys := by rcases List.mem_cons.mp h1m with h | h; exact absurd h.symm hy1; exact h
                have hy2 : 2 ≤ y.val := by
                  have hy0 : y ≠ v0 := fun h => h0n (h ▸ List.Mem.head ys)
                  have : y.val ≠ 0 := fun h => hy0 (Fin.ext h)
                  have : y.val ≠ 1 := fun h => hy1 (Fin.ext h)
                  omega
                simp only [List.filter_cons, decide_eq_true hy2, ↓reduceIte, List.length_cons]
                have := ihy hm.2 (fun h => h0n (List.Mem.tail y h)) h1y; omega
          simp only [List.filter_cons, List.length_cons]; dsimp only [v0]; simp
          have := haux rest hnd.2 hnd.1 h1r; omega
        · by_cases hx1 : x = v1
          · subst hx1
            have h0r : v0 ∈ rest := by
              rcases List.mem_cons.mp h0 with h | h; exact absurd (congrArg Fin.val h) (by dsimp only [v0, v1]; omega); exact h
            have haux : ∀ m : List (Fin (r + 1)), m.Nodup → v1 ∉ m → v0 ∈ m →
                (m.filter (fun j => decide (2 ≤ j.val))).length + 1 = m.length := by
              intro m hm h1n h0m; induction m with
              | nil => cases h0m
              | cons y ys ihy =>
                rw [List.nodup_cons] at hm
                by_cases hy0 : y = v0
                · subst hy0
                  have hf : ys.filter (fun j => decide (2 ≤ j.val)) = ys :=
                    List.filter_eq_self.mpr (fun z hz => decide_eq_true (by
                      have hz0 : z ≠ v0 := fun h => hm.1 (h ▸ hz)
                      have hz1 : z ≠ v1 := fun h => h1n (List.Mem.tail _ (h ▸ hz))
                      have : z.val ≠ 0 := fun h => hz0 (Fin.ext h)
                      have : z.val ≠ 1 := fun h => hz1 (Fin.ext h)
                      omega))
                  simp only [List.filter_cons, List.length_cons, hf]; dsimp only [v0]; simp
                · have h0y : v0 ∈ ys := by rcases List.mem_cons.mp h0m with h | h; exact absurd h.symm hy0; exact h
                  have hy2 : 2 ≤ y.val := by
                    have hy1 : y ≠ v1 := fun h => h1n (h ▸ List.Mem.head ys)
                    have : y.val ≠ 0 := fun h => hy0 (Fin.ext h)
                    have : y.val ≠ 1 := fun h => hy1 (Fin.ext h)
                    omega
                  simp only [List.filter_cons, decide_eq_true hy2, ↓reduceIte, List.length_cons]
                  have := ihy hm.2 (fun h => h1n (List.Mem.tail y h)) h0y; omega
            simp only [List.filter_cons, List.length_cons]; dsimp only [v1]; simp
            have := haux rest hnd.2 hnd.1 h0r; omega
          · have hx2 : 2 ≤ x.val := by
              have : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
              have : x.val ≠ 1 := fun h => hx1 (Fin.ext h)
              omega
            have h0r : v0 ∈ rest := by rcases List.mem_cons.mp h0 with h | h; exact absurd h.symm hx0; exact h
            have h1r : v1 ∈ rest := by rcases List.mem_cons.mp h1 with h | h; exact absurd h.symm hx1; exact h
            simp only [List.filter_cons, decide_eq_true hx2, ↓reduceIte, List.length_cons]
            have := ih hnd.2 h0r h1r; omega
    have h1 := hsplit (StarLeafGraph r).verts (StarLeafGraph r).nodup
      ((StarLeafGraph r).complete v0) ((StarLeafGraph r).complete v1)
    have hlen : (StarLeafGraph r).verts.length = r + 1 := List.length_finRange
    dsimp only [far]; omega
  -- Split total mass into `v0`, `v1`, and `far`!
  have hmass_split : mass (Cart (StarLeafGraph r) G) C =
      mass G (rowFibre C v0) + mass G (rowFibre C v1) + total far (fun j => mass G (rowFibre C j)) := by
    rw [mass_cart_eq_sum_rows]
    have haux : ∀ (l : List (Fin (r + 1))), l.Nodup → v0 ∈ l → v1 ∈ l →
        total l (fun j => mass G (rowFibre C j)) =
        mass G (rowFibre C v0) + mass G (rowFibre C v1) +
          total (l.filter (fun j => decide (2 ≤ j.val))) (fun j => mass G (rowFibre C j)) := by
      intro l hnd h0 h1; induction l with
      | nil => cases h0
      | cons x rest ih =>
        rw [List.nodup_cons] at hnd
        have h1m : ∀ (m : List (Fin (r + 1))) (a0 : Fin (r + 1)), m.Nodup → a0 ∈ m →
            (∀ y ∈ m, y ≠ a0 → 2 ≤ y.val) → ¬ 2 ≤ a0.val →
            total m (fun j => mass G (rowFibre C j)) =
            mass G (rowFibre C a0) + total (m.filter (fun j => decide (2 ≤ j.val))) (fun j => mass G (rowFibre C j)) := by
          intro m a0 hm ha hall hnot; induction m with
          | nil => cases ha
          | cons y ys ihy =>
            rw [List.nodup_cons] at hm
            by_cases hya : y = a0
            · subst hya
              have hf : ys.filter (fun j => decide (2 ≤ j.val)) = ys :=
                List.filter_eq_self.mpr (fun z hz => decide_eq_true (hall z (List.Mem.tail _ hz) (fun h => hm.1 (h ▸ hz))))
              simp only [List.filter_cons, decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte, total_cons, hf]
            · have hy2 := hall y (List.Mem.head ys) hya
              have hay : a0 ∈ ys := by rcases List.mem_cons.mp ha with h | h; exact absurd h.symm hya; exact h
              simp only [List.filter_cons, decide_eq_true hy2, ↓reduceIte, total_cons]
              have := ihy hm.2 hay (fun z hz => hall z (List.Mem.tail y hz)); omega
        by_cases hx0 : x = v0
        · subst hx0
          have h1r : v1 ∈ rest := by
            rcases List.mem_cons.mp h1 with h | h; exact absurd (congrArg Fin.val h) (by dsimp only [v0, v1]; omega); exact h
          simp only [List.filter_cons, total_cons]; dsimp only [v0]; simp
          have := h1m rest v1 hnd.2 h1r (fun y hy hy1 => by
            have hy0 : y ≠ v0 := fun h => hnd.1 (h ▸ hy)
            have : y.val ≠ 0 := fun h => hy0 (Fin.ext h)
            have : y.val ≠ 1 := fun h => hy1 (Fin.ext h)
            omega) (by dsimp only [v1]; omega)
          omega
        · by_cases hx1 : x = v1
          · subst hx1
            have h0r : v0 ∈ rest := by
              rcases List.mem_cons.mp h0 with h | h; exact absurd (congrArg Fin.val h) (by dsimp only [v0, v1]; omega); exact h
            simp only [List.filter_cons, total_cons]; dsimp only [v1]; simp
            have := h1m rest v0 hnd.2 h0r (fun y hy hy0 => by
              have hy1 : y ≠ v1 := fun h => hnd.1 (h ▸ hy)
              have : y.val ≠ 0 := fun h => hy0 (Fin.ext h)
              have : y.val ≠ 1 := fun h => hy1 (Fin.ext h)
              omega) (by dsimp only [v0]; omega)
            omega
          · have hx2 : 2 ≤ x.val := by
              have : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
              have : x.val ≠ 1 := fun h => hx1 (Fin.ext h)
              omega
            have h0r : v0 ∈ rest := by rcases List.mem_cons.mp h0 with h | h; exact absurd h.symm hx0; exact h
            have h1r : v1 ∈ rest := by rcases List.mem_cons.mp h1 with h | h; exact absurd h.symm hx1; exact h
            simp only [List.filter_cons, decide_eq_true hx2, ↓reduceIte, total_cons]
            have := ih hnd.2 h0r h1r; omega
    exact haux (StarLeafGraph r).verts (StarLeafGraph r).nodup
      ((StarLeafGraph r).complete v0) ((StarLeafGraph r).complete v1)
  -- Step 1: Sweep ALL far leaves into `v1`!
  rcases reach_sweep_list_to_root (StarLeafGraph r) G v1 far hfar_nd hfar_adj C with ⟨D1, hr1, hD1_1m, hD1_o⟩
  have hD1_0 : rowFibre D1 v0 = rowFibre C v0 := funext (fun w =>
    hD1_o v0 (fun h => by have := of_decide_eq_true (List.mem_filter.mp h).2; dsimp only [v0] at this; omega)
      (fun h => by have := congrArg Fin.val h; dsimp only [v0, v1] at this; omega) w)
  by_cases h1big : p + 1 ≤ ceilHalfMass G (rowFibre D1 v1)
  · rcases neighbor_odd2pp_win (StarLeafGraph r) G a p hodd e10 D1 h1big with ⟨Ef, hrEf, hEfa⟩
    exact ⟨Ef, reach_trans hr1 hrEf, hEfa⟩
  · by_cases h0big : p ≤ mass G (rowFibre C v0) + pairSum G (rowFibre D1 v1)
    · -- Sweep `v1 → v0`!
      rcases reach_sweep_list_to_root (StarLeafGraph r) G v0 [v1] (nodup_singleton v1)
        (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx2; exact e10; cases hx2) D1 with ⟨D2, hr2, hD2_0m, _⟩
      simp only [total_cons, total_nil, Nat.add_zero, hD1_0] at hD2_0m
      rcases delivers_lift_fibre_right (StarLeafGraph r) G v0 a 1 D2 (hup (rowFibre D2 v0) (by omega)) with ⟨Ef, hrEf, hEfa⟩
      exact ⟨Ef, reach_trans (reach_trans hr1 hr2) hrEf, hEfa⟩
    · -- `mass C_0 + mass C_1 + ∑_{far} pairSum C_j ≤ 2*p - 1`, so `∑_{far} ceilHalfMass C_j ≥ r*p + 1`!
      have hspD1 := mass_eq_two_pairSum_add_odd G (rowFibre D1 v1)
      have hceD1 := ceilHalfMass_eq_pairSum_add_odd G (rowFibre D1 v1)
      have hbound_sweep : mass G (rowFibre C v0) + mass G (rowFibre C v1) +
          total far (fun j => pairSum G (rowFibre C j)) ≤ 2 * p - 1 := by omega
      have hfar_ce : r * p + 1 ≤ total far (fun j => ceilHalfMass G (rowFibre C j)) := by
        have hsum_f : total far (fun j => mass G (rowFibre C j)) =
            total far (fun j => pairSum G (rowFibre C j)) + total far (fun j => ceilHalfMass G (rowFibre C j)) := by
          rw [← total_add]
          exact total_congr (fun j _ => by
            have h1 := mass_eq_two_pairSum_add_odd G (rowFibre C j)
            have h2 := ceilHalfMass_eq_pairSum_add_odd G (rowFibre C j)
            omega)
        have hmul : (r + 2) * p = r * p + 2 * p := Nat.add_mul r 2 p
        omega
      -- Either TWO distinct far leaves have `ceilHalfMass ≥ p + 1` (collision at `v1`!),
      -- OR at most one does, forcing ONE far leaf `j*` with `ceilHalfMass ≥ 2*p + 1`!
      by_cases htwo : ∃ j₁ ∈ far, ∃ j₂ ∈ far, j₁ ≠ j₂ ∧
          p + 1 ≤ ceilHalfMass G (rowFibre C j₁) ∧ p + 1 ≤ ceilHalfMass G (rowFibre C j₂)
      · rcases htwo with ⟨j₁, hj1, j₂, hj2, hne12, hc1, hc2⟩
        exact two_sender_collision_win (StarLeafGraph r) G a p hodd hne12
          (hfar_adj j₁ hj1) (hfar_adj j₂ hj2) e10 C hc1 hc2
      · -- At most one far leaf has `ceilHalfMass ≥ p + 1`: hence SOME `j* ∈ far` has `ceilHalfMass ≥ 2*p + 1`!
        have hex_big : ∃ j ∈ far, 2 * p + 1 ≤ ceilHalfMass G (rowFibre C j) := by
          -- First find some `j* ∈ far` with `p + 1 ≤ ceilHalfMass` (since `far.length = r - 1` and `total ≥ r * p + 1`)
          have hgt : far.length * p < total far (fun j => ceilHalfMass G (rowFibre C j)) := by
            have h1 : (r - 1) * p ≤ r * p := Nat.mul_le_mul_right p (by omega)
            rw [hfar_len]; omega
          rcases exists_ge_of_total_gt far (fun j => ceilHalfMass G (rowFibre C j)) p hgt with ⟨js, hjs, hc_js⟩
          refine ⟨js, hjs, ?_⟩
          -- Every other `j ∈ far` with `j ≠ js` has `ceilHalfMass ≤ p`!
          have hsplit_js : ∀ (l : List (Fin (r + 1))), l.Nodup → js ∈ l →
              (∀ j ∈ l, j ≠ js → ceilHalfMass G (rowFibre C j) ≤ p) →
              total l (fun j => ceilHalfMass G (rowFibre C j)) ≤
                ceilHalfMass G (rowFibre C js) + (l.length - 1) * p := by
            intro l hnd hmem hall; induction l with
            | nil => cases hmem
            | cons x rest ih =>
              rw [List.nodup_cons] at hnd
              by_cases hxj : x = js
              · subst hxj
                have hrest : total rest (fun j => ceilHalfMass G (rowFibre C j)) ≤ rest.length * p := by
                  have := total_le_total (xs := rest) (f := fun j => ceilHalfMass G (rowFibre C j)) (g := fun _ => p)
                    (fun y hy => hall y (List.Mem.tail _ hy) (fun h => hnd.1 (h ▸ hy)))
                  rw [total_const] at this; exact this
                simp only [total_cons, List.length_cons, Nat.add_sub_cancel]; omega
              · have hmem' : js ∈ rest := by rcases List.mem_cons.mp hmem with h | h; exact absurd h.symm hxj; exact h
                have hxle := hall x (List.Mem.head rest) hxj
                have hih := ih hnd.2 hmem' (fun y hy => hall y (List.Mem.tail x hy))
                have hrpos : 1 ≤ rest.length := List.length_pos_of_mem hmem'
                simp only [total_cons, List.length_cons]
                have hmul : (rest.length + 1 - 1) * p = (rest.length - 1) * p + p := by
                  have : rest.length + 1 - 1 = (rest.length - 1) + 1 := by omega
                  rw [this, Nat.add_mul, Nat.one_mul]
                omega
          have hsum_le := hsplit_js far hfar_nd hjs (fun j hj hne => by
            by_cases hle : ceilHalfMass G (rowFibre C j) ≤ p; exact hle
            exact absurd ⟨js, hjs, j, hj, Ne.symm hne, hc_js, by omega⟩ htwo)
          have hmul : (far.length - 1) * p + 2 * p = r * p := by
            rw [hfar_len, ← Nat.add_mul]; congr 1; omega
          omega
        rcases hex_big with ⟨js, hjs, hc_js⟩
        by_cases hm1 : p ≤ mass G (rowFibre C v1)
        · exact collision_win_2step (StarLeafGraph r) G a p hup hodd (hfar_adj js hjs) e10 C (by omega) hm1
        · exact partial_push_win_2step (StarLeafGraph r) G hconn a p hup hodd (hfar_adj js hjs) e10 C (by omega) (by omega)

/-- Explicit `P_3(0)` specialization of `thm_odd2pp_K1r_leaf` (`r = 2`, price `4 * p`). -/
theorem thm_odd2pp_P3 {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (a : V) (p : Nat) (hup : HasRootedUpper G a 1 p) (hodd : HasRootedOddTPP G a p 2) :
    HasRootedUpper (Cart G (StarLeafGraph 2)) (a, 0) 1 (4 * p) :=
  thm_odd2pp_K1r_leaf G hconn a p hup hodd 2 (by decide)

/-! ## 3. `C_{2P}`, `C_{int}`, Spanning `K_{r,s}`, Single-Far Class-0, and `L_{10}^2 ≤ 144` -/

/-- The rooted two-gate class `C_{2P}`: every vertex is `s`, adjacent to `s`, or has at least
    two distinct common neighbors with `s`. -/
def IsC2P {V : Type} (F : Graph V) (s : V) : Prop :=
  ∀ v : V, v = s ∨ F.adj v s ∨
    ∃ g₁ g₂ : V, g₁ ≠ g₂ ∧ F.adj v g₁ ∧ F.adj g₁ s ∧ F.adj v g₂ ∧ F.adj g₂ s

/-- The intersecting-gate subclass `C_{int} ⊆ C_{2P}` (any two non-neighbors of `s` share a gate,
    and every non-neighbor of `s` has ≥ 2 gates in `N(s)`). -/
def IsCint {V : Type} (F : Graph V) (s : V) : Prop :=
  IsC2P F s ∧
  ∀ u v : V, u ≠ s → ¬ F.adj u s → v ≠ s → ¬ F.adj v s →
    ∃ g : V, F.adj u g ∧ F.adj v g ∧ F.adj g s

/-- Every `(F, s) ∈ C_{2P}` is connected, has eccentricity ≤ 2 at `s`, has exact rooted price
    `F.order` (Class 0 at `s`), AND satisfies rooted odd-2PP at `F.order`! -/
theorem thm_C2P_class0_and_odd2pp {V : Type} [DecidableEq V] (F : Graph V) (s : V)
    (hc2p : IsC2P F s) :
    Connected F ∧
    HasExactRootedPrice F s 1 F.order ∧
    HasRootedOddTPP F s F.order 2 := by
  have hecc : ∀ v : V, ∃ d, d ≤ 2 ∧ WalkLen F v s d := fun v => by
    rcases hc2p v with hvs | hadj | ⟨g₁, _, _, hv1, h1s, _, _⟩
    · subst hvs; exact ⟨0, by omega, .refl _⟩
    · exact ⟨1, by omega, .step hadj (.refl s)⟩
    · exact ⟨2, by omega, .step hv1 (.step h1s (.refl s))⟩
  have hconn : Connected F := fun u v => by
    rcases hecc u with ⟨d1, _, w1⟩
    rcases hecc v with ⟨d2, _, w2⟩
    exact ⟨d1 + d2, walkLen_trans w1 (walkLen_symm w2)⟩
  -- Prove `HasRootedUpper F s 1 F.order` via direct 15-line induction on `F.order` (or direct routing)!
  -- Even simpler: `HasRootedUpper (Cart F UnitGraph) (s, ()) 1 (F.order * 1)`! Wait — let's prove it directly in 10 lines!
  have hup : HasRootedUpper F s 1 F.order := by
    intro B hBm
    by_cases hs : 1 ≤ B s
    · exact ⟨B, .refl B, hs⟩
    · by_cases hnbr2 : ∃ g : V, F.adj g s ∧ 2 ≤ B g
      · rcases hnbr2 with ⟨g, hgs, hBg⟩
        exact delivers_of_walkLen F (.step hgs (.refl s)) (by omega)
      · -- `B s = 0` and every `g ∈ N(s)` has `B g ≤ 1`.
        -- If any `u ∈ S_2(s)` has `B u ≥ 4`, `u → g₁ → s` delivers `1`!
        by_cases hu4 : ∃ u : V, u ≠ s ∧ ¬ F.adj u s ∧ 4 ≤ B u
        · rcases hu4 with ⟨u, hus, hnus, hBu⟩
          rcases hc2p u with h | h | ⟨g₁, _, _, hu1, h1s, _, _⟩
          · exact absurd h hus
          · exact absurd h hnus
          · exact delivers_of_walkLen F (.step hu1 (.step h1s (.refl s))) (by omega)
        · -- Every `u ∈ S_2(s)` has `B u ≤ 3`. If `∃ u ∈ S_2(s)` with `2 ≤ B u` AND a gate `g` with `1 ≤ B g`, win!
          -- Wait: what if two `u₁ ≠ u₂ ∈ S_2(s)` both have `2 ≤ B u_i` and share a gate `g`? Win!
          -- What if EVERY `u ∈ S_2(s)` with `2 ≤ B u` has BOTH gates `g₁, g₂` at `0` AND pairwise disjoint?
          -- Then each `2 ≤ B u ≤ 3` pays for `u, g₁, g₂` (3 vertices, total mass `≤ 3`)!
          -- While `s` has `0`, every unused `g ∈ N(s)` has `≤ 1`, every unused `u ∈ S_2(s)` has `≤ 1`:
          -- TOTAL MASS `≤ F.order - 1`!! Contradiction!
          by_cases hhit : ∃ u g : V, u ≠ s ∧ ¬ F.adj u s ∧ 2 ≤ B u ∧ F.adj u g ∧ F.adj g s ∧ 1 ≤ B g
          · rcases hhit with ⟨u, g, _, _, hBu, hug, hgs, hBg⟩
            have hne_ug : u ≠ g := fun h => F.irrefl g (h ▸ hug)
            let B1 : Board V := fun w => if w = u then B u - 2 else if w = g then B g + 1 else B w
            have hst : Step F B B1 := ⟨u, g, hug, hBu, by simp [B1]; omega, by simp [B1, Ne.symm hne_ug],
              fun w h1 h2 => by simp [B1, h1, h2]⟩
            rcases delivers_of_walkLen F (B := B1) (d := 1) (k := 1) (.step hgs (.refl s)) (by simp [B1, Ne.symm hne_ug]; omega) with ⟨E, hrE, hEs⟩
            exact ⟨E, reach_head hst hrE, hEs⟩
          · by_cases hcol : ∃ u₁ u₂ g : V, u₁ ≠ u₂ ∧ u₁ ≠ s ∧ ¬ F.adj u₁ s ∧ u₂ ≠ s ∧ ¬ F.adj u₂ s ∧
                2 ≤ B u₁ ∧ 2 ≤ B u₂ ∧ F.adj u₁ g ∧ F.adj u₂ g ∧ F.adj g s
            · rcases hcol with ⟨u₁, u₂, g, hne12, _, _, _, _, hB1, hB2, h1g, h2g, hgs⟩
              have hne1g : u₁ ≠ g := fun h => F.irrefl g (h ▸ h1g)
              have hne2g : u₂ ≠ g := fun h => F.irrefl g (h ▸ h2g)
              let B1 : Board V := fun w => if w = u₁ then B u₁ - 2 else if w = g then B g + 1 else B w
              have hst1 : Step F B B1 := ⟨u₁, g, h1g, hB1, by simp [B1]; omega, by simp [B1, Ne.symm hne1g],
                fun w h1 h2 => by simp [B1, h1, h2]⟩
              let B2 : Board V := fun w => if w = u₂ then B1 u₂ - 2 else if w = g then B1 g + 1 else B1 w
              have hB1_u2 : B1 u₂ = B u₂ := by simp [B1, Ne.symm hne12, hne2g]
              have hst2 : Step F B1 B2 := ⟨u₂, g, h2g, by omega, by simp [B2]; omega, by simp [B2, Ne.symm hne2g],
                fun w h1 h2 => by simp [B2, h1, h2]⟩
              rcases delivers_of_walkLen F (B := B2) (d := 1) (k := 1) (.step hgs (.refl s)) (by simp [B2, B1, Ne.symm hne1g, Ne.symm hne2g]) with ⟨E, hrE, hEs⟩
              exact ⟨E, reach_head hst1 (reach_head hst2 hrE), hEs⟩
            · -- Accounting bound: `mass F B ≤ F.order - 1`!
              -- Assign every `u ∈ S_2(s)` with `2 ≤ B u` its chosen pair `(g₁(u), g₂(u))` (distinct, zero-mass, disjoint across `u`!).
              exfalso
              let S2heavy := F.verts.filter (fun u => decide (u ≠ s ∧ ¬ F.adj u s ∧ 2 ≤ B u))
              have hndH : S2heavy.Nodup := nodup_filter _ F.nodup
              -- For each `u ∈ S2heavy`, choose two distinct gates `g1 u ≠ g2 u` with `B (g1 u) = 0, B (g2 u) = 0`
              have hexG : ∀ u, u ∈ S2heavy → ∃ p : V × V, p.1 ≠ p.2 ∧ F.adj u p.1 ∧ F.adj p.1 s ∧
                  F.adj u p.2 ∧ F.adj p.2 s := fun u hu => by
                have h := of_decide_eq_true (List.mem_filter.mp hu).2
                rcases hc2p u with h1 | h1 | ⟨g₁, g₂, hne, a1, b1, a2, b2⟩
                · exact absurd h1 h.1
                · exact absurd h1 h.2.1
                · exact ⟨(g₁, g₂), hne, a1, b1, a2, b2⟩
              -- Map `S2heavy` injectively to disjoint pairs of zero-mass vertices in `F.verts \ {s}`:
              -- `zeros := F.verts.filter (fun v => decide (v ≠ s ∧ B v = 0))` has length `≥ 2 * S2heavy.length`!
              let zeros := F.verts.filter (fun v => decide (v ≠ s ∧ B v = 0))
              have h2H_le_Z : 2 * S2heavy.length ≤ zeros.length := by
                -- Build a nodup list of `2 * S2heavy.length` elements all in `zeros`!
                have haux : ∀ l : List V, l.Nodup → (∀ u ∈ l, u ∈ S2heavy) →
                    ∃ Z : List V, Z.Nodup ∧ Z.length = 2 * l.length ∧
                      (∀ z ∈ Z, z ∈ zeros ∧ ∃ u ∈ l, F.adj u z) := by
                  intro l hl hsub; induction l with
                  | nil => exact ⟨[], List.nodup_nil, rfl, fun _ h => by cases h⟩
                  | cons u rest ih =>
                    rw [List.nodup_cons] at hl
                    rcases ih hl.2 (fun x hx => hsub x (List.Mem.tail u hx)) with ⟨Z, hZnd, hZlen, hZmem⟩
                    have huH := hsub u (List.Mem.head rest)
                    have huP := of_decide_eq_true (List.mem_filter.mp huH).2
                    rcases hexG u huH with ⟨⟨g₁, g₂⟩, hne12, ha1, hb1, ha2, hb2⟩
                    have hg1_ne_s : g₁ ≠ s := fun h => F.irrefl s (h ▸ hb1)
                    have hg2_ne_s : g₂ ≠ s := fun h => F.irrefl s (h ▸ hb2)
                    have hg1_0 : B g₁ = 0 := by
                      by_cases h0 : B g₁ = 0; exact h0
                      exact absurd ⟨u, g₁, huP.1, huP.2.1, huP.2.2, ha1, hb1, by omega⟩ hhit
                    have hg2_0 : B g₂ = 0 := by
                      by_cases h0 : B g₂ = 0; exact h0
                      exact absurd ⟨u, g₂, huP.1, huP.2.1, huP.2.2, ha2, hb2, by omega⟩ hhit
                    have hg1_not : g₁ ∉ Z := fun h => by
                      rcases (hZmem g₁ h).2 with ⟨u', hu', hu'g⟩
                      have hu'P := of_decide_eq_true (List.mem_filter.mp (hsub u' (List.Mem.tail u hu'))).2
                      have hneu : u ≠ u' := fun heq => hl.1 (heq ▸ hu')
                      exact hcol ⟨u, u', g₁, hneu, huP.1, huP.2.1, hu'P.1, hu'P.2.1, huP.2.2, hu'P.2.2, ha1, hu'g, hb1⟩
                    have hg2_not : g₂ ∉ Z := fun h => by
                      rcases (hZmem g₂ h).2 with ⟨u', hu', hu'g⟩
                      have hu'P := of_decide_eq_true (List.mem_filter.mp (hsub u' (List.Mem.tail u hu'))).2
                      have hneu : u ≠ u' := fun heq => hl.1 (heq ▸ hu')
                      exact hcol ⟨u, u', g₂, hneu, huP.1, huP.2.1, hu'P.1, hu'P.2.1, huP.2.2, hu'P.2.2, ha2, hu'g, hb2⟩
                    refine ⟨g₁ :: g₂ :: Z, ?_, ?_, ?_⟩
                    · rw [List.nodup_cons, List.nodup_cons]
                      exact ⟨fun h => by rcases List.mem_cons.mp h with rfl | hz; exact hne12 rfl; exact hg1_not hz,
                             hg2_not, hZnd⟩
                    · simp only [List.length_cons, hZlen]; omega
                    · intro z hz
                      rcases List.mem_cons.mp hz with hzg1 | hz1
                      · subst z; exact ⟨List.mem_filter.mpr ⟨F.complete g₁, decide_eq_true ⟨hg1_ne_s, hg1_0⟩⟩, u, List.Mem.head rest, ha1⟩
                      · rcases List.mem_cons.mp hz1 with hzg2 | hz2
                        · subst z; exact ⟨List.mem_filter.mpr ⟨F.complete g₂, decide_eq_true ⟨hg2_ne_s, hg2_0⟩⟩, u, List.Mem.head rest, ha2⟩
                        · rcases hZmem z hz2 with ⟨hzz, u', hu', ha'⟩
                          exact ⟨hzz, u', List.Mem.tail u hu', ha'⟩
                rcases haux S2heavy hndH (fun _ h => h) with ⟨Z, hZnd, hZlen, hZmem⟩
                have hle := nodup_length_le_of_subset hZnd (fun z hz => (hZmem z hz).1)
                omega
              -- Now bound `mass F B` vertex-by-vertex:
              -- `B v ≤ 1 + (if v ∈ S2heavy then 2 else 0) - (if v = s ∨ (v ≠ s ∧ B v = 0) then 1 else 0)`!
              have hpoint : total F.verts (fun v => B v + (if v = s then 1 else 0) + (if v ≠ s ∧ B v = 0 then 1 else 0)) ≤
                  total F.verts (fun v => 1 + (if v ≠ s ∧ ¬ F.adj v s ∧ 2 ≤ B v then 2 else 0)) :=
                total_le_total (fun v _ => by
                  by_cases hvs : v = s
                  · subst hvs; simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and]; omega
                  · by_cases hv0 : B v = 0
                    · simp only [hvs, hv0, ↓reduceIte, ne_eq, not_false_eq_true, and_self]; omega
                    · by_cases hv2 : 2 ≤ B v
                      · by_cases hva : F.adj v s
                        · exact absurd ⟨v, hva, hv2⟩ hnbr2
                        · have hle3 : B v ≤ 3 := by
                            by_cases h : B v ≤ 3; exact h; exact absurd ⟨v, hvs, hva, by omega⟩ hu4
                          simp only [hvs, hv0, hva, hv2, ↓reduceIte, ne_eq, not_false_eq_true, and_self, and_false]; omega
                      · simp only [hvs, hv0, hv2, ↓reduceIte, ne_eq, not_false_eq_true, and_false]; omega)
              rw [total_add, total_add, total_add, total_const,
                  total_ite_eq F.nodup (F.complete s) 1] at hpoint
              have hZ_cnt : total F.verts (fun v => if v ≠ s ∧ B v = 0 then 1 else 0) = zeros.length := by
                rw [← filter_len_eq_total_prop]
              have hH_cnt : total F.verts (fun v => if v ≠ s ∧ ¬ F.adj v s ∧ 2 ≤ B v then 2 else 0) = 2 * S2heavy.length := by
                have h1 : total F.verts (fun v => if v ≠ s ∧ ¬ F.adj v s ∧ 2 ≤ B v then 2 else 0) =
                    2 * total F.verts (fun v => if v ≠ s ∧ ¬ F.adj v s ∧ 2 ≤ B v then 1 else 0) := by
                  rw [← total_scale_left]; exact total_congr (fun v _ => by split <;> simp)
                rw [h1, ← filter_len_eq_total_prop]
              rw [hZ_cnt, hH_cnt] at hpoint
              unfold mass Graph.order at hBm; omega
  have hpi : piRooted F hconn s 1 = F.order := by
    have h1 := piRooted_le_of_upper F hconn s 1 hup
    have h2 := piRooted_ge_order F hconn s
    omega
  have hexact : HasExactRootedPrice F s 1 F.order := hpi ▸ piRooted_spec F hconn s 1
  have hodd : HasRootedOddTPP F s F.order 2 := by
    have hecc2 : HasRootEccAtMostTwo F s := fun v => by
      rcases hc2p v with h | h | ⟨g₁, _, _, hv1, h1s, _, _⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨g₁, hv1, h1s⟩)
    have h1 := thm_ecc_le_2_rooted_odd2pp F hconn s hecc2
    unfold HasRootedOdd2PP at h1; rw [hpi] at h1; exact h1
  exact ⟨hconn, hexact, hodd⟩

/-- Induced subgraph obtained by deleting a single vertex `u` from `F`. -/
def delVert {V : Type} [DecidableEq V] (F : Graph V) (u : V) : Graph {v : V // v ≠ u} where
  verts := (F.verts.filter (fun v => decide (v ≠ u))).attach.map (fun ⟨v, hv⟩ =>
    ⟨v, of_decide_eq_true (List.mem_filter.mp hv).2⟩)
  nodup := by
    have hnd : (F.verts.filter (fun v => decide (v ≠ u))).Nodup := nodup_filter _ F.nodup
    have haux : ∀ (l : List V) (h : ∀ x ∈ l, x ≠ u), l.Nodup →
        (l.attach.map (fun ⟨v, hv⟩ => (⟨v, h v hv⟩ : {v : V // v ≠ u}))).Nodup := by
      intro l h hl; induction l with
      | nil => simp
      | cons a rest ih =>
        rw [List.nodup_cons] at hl
        rw [List.attach_cons, List.map_cons, List.nodup_cons]
        refine ⟨?_, ?_⟩
        · intro hmem
          rcases List.mem_map.mp hmem with ⟨⟨x, hx⟩, hxin, heq⟩
          have hax : x = a := congrArg Subtype.val heq
          rcases List.mem_map.mp hxin with ⟨⟨y, hy⟩, _, hxy⟩
          have hyx : y = x := congrArg Subtype.val hxy
          exact hl.1 (hax ▸ hyx ▸ hy)
        · rw [List.map_map]
          exact ih (fun x hx => h x (List.Mem.tail a hx)) hl.2
    exact haux _ (fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2) hnd
  complete := fun ⟨v, hv⟩ => by
    have hmem : v ∈ F.verts.filter (fun x => decide (x ≠ u)) :=
      List.mem_filter.mpr ⟨F.complete v, decide_eq_true hv⟩
    exact List.mem_map.mpr ⟨⟨v, hmem⟩, List.mem_attach _ ⟨v, hmem⟩, rfl⟩
  adj := fun x y => F.adj x.val y.val
  irrefl := fun x => F.irrefl x.val
  symm := fun h => F.symm h

theorem delVert_order {V : Type} [DecidableEq V] (F : Graph V) (u : V) :
    (delVert F u).order + 1 = F.order := by
  unfold Graph.order delVert
  rw [List.length_map, List.length_attach]
  have haux : ∀ l : List V, l.Nodup → u ∈ l →
      (l.filter (fun x => decide (x ≠ u))).length + 1 = l.length := by
    intro l hnd hu; induction l with
    | nil => cases hu
    | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      by_cases hau : a = u
      · subst hau
        have hf : rest.filter (fun x => decide (x ≠ a)) = rest :=
          List.filter_eq_self.mpr (fun y hy => decide_eq_true (fun h => hnd.1 (h ▸ hy)))
        simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
          hf, List.length_cons]
      · have hur : u ∈ rest := by rcases List.mem_cons.mp hu with h | h; exact absurd h.symm hau; exact h
        simp only [List.filter_cons, decide_eq_true hau, ↓reduceIte, List.length_cons]
        have := ih hnd.2 hur; omega
  exact haux F.verts F.nodup (F.complete u)

/-- Induced subgraph deleting a list `S` of vertices (used for `F - {u, g₁, g₂}` in `C_4`-petal peeling!). -/
def delVerts {V : Type} [DecidableEq V] (F : Graph V) (S : List V) : Graph {v : V // v ∉ S} where
  verts := (F.verts.filter (fun v => decide (v ∉ S))).attach.map (fun ⟨v, hv⟩ =>
    ⟨v, of_decide_eq_true (List.mem_filter.mp hv).2⟩)
  nodup := by
    have hnd : (F.verts.filter (fun v => decide (v ∉ S))).Nodup := nodup_filter _ F.nodup
    have haux : ∀ (l : List V) (h : ∀ x ∈ l, x ∉ S), l.Nodup →
        (l.attach.map (fun ⟨v, hv⟩ => (⟨v, h v hv⟩ : {v : V // v ∉ S}))).Nodup := by
      intro l h hl; induction l with
      | nil => simp
      | cons a rest ih =>
        rw [List.nodup_cons] at hl
        rw [List.attach_cons, List.map_cons, List.nodup_cons]
        refine ⟨?_, ?_⟩
        · intro hmem
          rcases List.mem_map.mp hmem with ⟨⟨x, hx⟩, hxin, heq⟩
          have hax : x = a := congrArg Subtype.val heq
          rcases List.mem_map.mp hxin with ⟨⟨y, hy⟩, _, hxy⟩
          have hyx : y = x := congrArg Subtype.val hxy
          exact hl.1 (hax ▸ hyx ▸ hy)
        · rw [List.map_map]
          exact ih (fun x hx => h x (List.Mem.tail a hx)) hl.2
    exact haux _ (fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2) hnd
  complete := fun ⟨v, hv⟩ => by
    have hmem : v ∈ F.verts.filter (fun x => decide (x ∉ S)) :=
      List.mem_filter.mpr ⟨F.complete v, decide_eq_true hv⟩
    exact List.mem_map.mpr ⟨⟨v, hmem⟩, List.mem_attach _ ⟨v, hmem⟩, rfl⟩
  adj := fun x y => F.adj x.val y.val
  irrefl := fun x => F.irrefl x.val
  symm := fun h => F.symm h

theorem delVerts_order {V : Type} [DecidableEq V] (F : Graph V) (S : List V) (hSnd : S.Nodup) :
    (delVerts F S).order + S.length = F.order := by
  unfold Graph.order delVerts
  rw [List.length_map, List.length_attach]
  have haux : ∀ (l : List V) (T : List V), l.Nodup → T.Nodup → (∀ x ∈ T, x ∈ l) →
      (l.filter (fun x => decide (x ∉ T))).length + T.length = l.length := by
    intro l; induction l with
    | nil =>
      intro T _ _ hsub
      cases T with | nil => rfl | cons a _ => cases hsub a (List.Mem.head _)
    | cons a rest ih =>
      intro T hl hT hsub
      rw [List.nodup_cons] at hl
      by_cases haT : a ∈ T
      · let T' := T.filter (fun x => decide (x ≠ a))
        have hT'nd : T'.Nodup := nodup_filter _ hT
        have hT'len : T'.length + 1 = T.length := by
          have h1 : ∀ m : List V, m.Nodup → a ∈ m → (m.filter (fun x => decide (x ≠ a))).length + 1 = m.length := by
            intro m hm ham; induction m with
            | nil => cases ham
            | cons x xs ihx =>
              rw [List.nodup_cons] at hm
              by_cases hxa : x = a
              · subst hxa
                have hf : xs.filter (fun y => decide (y ≠ x)) = xs :=
                  List.filter_eq_self.mpr (fun y hy => decide_eq_true (fun h => hm.1 (h ▸ hy)))
                simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
                  hf, List.length_cons]
              · have har : a ∈ xs := by rcases List.mem_cons.mp ham with h | h; exact absurd h.symm hxa; exact h
                simp only [List.filter_cons, decide_eq_true hxa, ↓reduceIte, List.length_cons]
                have := ihx hm.2 har; omega
          exact h1 T hT haT
        have hT'sub : ∀ x ∈ T', x ∈ rest := fun x hx => by
          rcases List.mem_filter.mp hx with ⟨hxT, hxne⟩
          rcases List.mem_cons.mp (hsub x hxT) with rfl | hr
          · exact absurd rfl (of_decide_eq_true hxne)
          · exact hr
        have hfilt_eq : rest.filter (fun x => decide (x ∉ T)) = rest.filter (fun x => decide (x ∉ T')) := by
          have h1 : ∀ m : List V, (∀ y ∈ m, y ≠ a) →
              m.filter (fun x => decide (x ∉ T)) = m.filter (fun x => decide (x ∉ T')) := by
            intro m hm; induction m with
            | nil => rfl
            | cons x xs ihx =>
              have hxa : x ≠ a := hm x (List.Mem.head xs)
              have hiff : (x ∉ T) ↔ (x ∉ T') := ⟨fun h h' => h (List.mem_filter.mp h').1,
                fun h h' => h (List.mem_filter.mpr ⟨h', decide_eq_true hxa⟩)⟩
              have hdec : decide (x ∉ T) = decide (x ∉ T') := by
                by_cases h : x ∉ T
                · simp [h, hiff.mp h]
                · have h2 : ¬ x ∉ T' := fun h' => h (hiff.mpr h')
                  simp [h, h2]
              simp only [List.filter_cons, hdec, ihx (fun y hy => hm y (List.Mem.tail x hy))]
          exact h1 rest (fun y hy hya => hl.1 (hya ▸ hy))
        have hda : decide (a ∉ T) = false := decide_eq_false (fun h => h haT)
        simp only [List.filter_cons, hda, Bool.false_eq_true, ↓reduceIte, List.length_cons, hfilt_eq]
        have := ih T' hl.2 hT'nd hT'sub; omega
      · have hsub' : ∀ x ∈ T, x ∈ rest := fun x hx => by
          rcases List.mem_cons.mp (hsub x hx) with rfl | hr
          · exact absurd hx haT
          · exact hr
        simp only [List.filter_cons, decide_eq_true haT, ↓reduceIte, List.length_cons]
        have := ih T hl.2 hT hsub'; omega
  exact haux F.verts S F.nodup hSnd (fun x _ => F.complete x)

/-- Mass decomposition of `Cart F H` into `delVerts F S` + the deleted rows `S`. -/
theorem mass_cart_delVerts {V W : Type} [DecidableEq V] (F : Graph V) (H : Graph W)
    (S : List V) (hSnd : S.Nodup) (C : Board (V × W)) :
    mass (Cart F H) C =
      mass (Cart (delVerts F S) H) (fun p => C (p.1.val, p.2)) +
      total S (fun u => mass H (rowFibre C u)) := by
  rw [mass_cart_eq_sum_rows, mass_cart_eq_sum_rows]
  -- Show `total (delVerts F S).verts (fun x => f x.val) = total (F.verts.filter (· ∉ S)) f`!
  have hdel_tot : ∀ f : V → Nat,
      total (delVerts F S).verts (fun x => f x.val) = total (F.verts.filter (fun v => decide (v ∉ S))) f := by
    intro f; unfold delVerts
    have haux : ∀ (l : List V) (h : ∀ x ∈ l, x ∉ S),
        total (l.attach.map (fun ⟨v, hv⟩ => (⟨v, h v hv⟩ : {v : V // v ∉ S}))) (fun x => f x.val) = total l f := by
      intro l h; induction l with
      | nil => rfl
      | cons a rest ih =>
        rw [List.attach_cons, List.map_cons, total_cons, total_cons, List.map_map]
        congr 1; exact ih (fun x hx => h x (List.Mem.tail a hx))
    exact haux _ _
  change total F.verts (fun u => mass H (rowFibre C u)) =
    total (delVerts F S).verts (fun x => mass H (rowFibre C x.val)) + total S (fun u => mass H (rowFibre C u))
  rw [hdel_tot (fun u => mass H (rowFibre C u))]
  have hpart := total_filter_split F.verts (fun v => decide (v ∉ S)) (fun u => mass H (rowFibre C u))
  -- Show `F.verts.filter (fun v => !decide (v ∉ S))` is a nodup permutation of `S`!
  have hS_eq : total (F.verts.filter (fun v => !decide (v ∉ S))) (fun u => mass H (rowFibre C u)) =
      total S (fun u => mass H (rowFibre C u)) :=
    total_nodup_perm_eq _ S (nodup_filter _ F.nodup) hSnd (fun x => by
      constructor
      · intro hx; rcases List.mem_filter.mp hx with ⟨_, h2⟩
        by_cases h : x ∈ S
        · exact h
        · rw [decide_eq_true h] at h2; cases h2
      · intro hx; exact List.mem_filter.mpr ⟨F.complete x, by rw [decide_eq_false (fun h => h hx)]; rfl⟩)
      (fun u => mass H (rowFibre C u))
  rw [hS_eq] at hpart; exact hpart

/-- Lift a delivery on `Cart (delVerts F S) H` (for the restricted board) directly to `Cart F H`! -/
theorem delivers_lift_delVerts {V W : Type} [DecidableEq V] [DecidableEq W]
    (F : Graph V) (H : Graph W) (S : List V) (a : V) (ha : a ∉ S) (b : W) (k : Nat)
    (C : Board (V × W))
    (hdel : Delivers (Cart (delVerts F S) H) (fun p => C (p.1.val, p.2)) (⟨a, ha⟩, b) k) :
    Delivers (Cart F H) C (a, b) k := by
  rcases hdel with ⟨E, hr, hE⟩
  -- Embed `Reach (Cart (delVerts F S) H)` into `Cart F H` leaving `S`-rows untouched!
  have hlift : ∀ {A B : Board ({v : V // v ∉ S} × W)}, Reach (Cart (delVerts F S) H) A B →
      ∀ (X : Board (V × W)), (∀ x : {v : V // v ∉ S}, ∀ w, X (x.val, w) = A (x, w)) →
      ∃ Y : Board (V × W), Reach (Cart F H) X Y ∧ (∀ x : {v : V // v ∉ S}, ∀ w, Y (x.val, w) = B (x, w)) := by
    intro A B hr'; induction hr' with
    | refl => intro X hX; exact ⟨X, .refl X, hX⟩
    | tail _ hs ih =>
      intro X hX
      rcases ih X hX with ⟨Y1, hrY1, hY1⟩
      rcases hs with ⟨⟨x1, w1⟩, ⟨x2, w2⟩, hadj, hge, hu_eq, hv_eq, hoth⟩
      have hadj' : (Cart F H).adj (x1.val, w1) (x2.val, w2) := by
        rcases hadj with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · exact Or.inl ⟨congrArg Subtype.val h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
      have hne : (x1.val, w1) ≠ (x2.val, w2) := fun h => (Cart F H).irrefl _ (h ▸ hadj')
      let Y2 : Board (V × W) := fun p =>
        if p = (x1.val, w1) then Y1 (x1.val, w1) - 2
        else if p = (x2.val, w2) then Y1 (x2.val, w2) + 1 else Y1 p
      have hst : Step (Cart F H) Y1 Y2 :=
        ⟨(x1.val, w1), (x2.val, w2), hadj', by rw [hY1]; exact hge,
         by dsimp only [Y2]; simp only [↓reduceIte]; rw [hY1]; omega,
         by dsimp only [Y2]; simp only [Ne.symm hne, ↓reduceIte],
         fun p h1 h2 => by dsimp only [Y2]; simp only [h1, h2, ↓reduceIte]⟩
      refine ⟨Y2, .tail hrY1 hst, fun x w => ?_⟩
      dsimp only [Y2]
      by_cases h1 : (x.val, w) = (x1.val, w1)
      · have hx : x = x1 := Subtype.ext (congrArg Prod.fst h1)
        have hw : w = w1 := congrArg Prod.snd h1
        subst hx; subst hw; simp only [↓reduceIte]; rw [hY1]; omega
      · by_cases h2 : (x.val, w) = (x2.val, w2)
        · have hx : x = x2 := Subtype.ext (congrArg Prod.fst h2)
          have hw : w = w2 := congrArg Prod.snd h2
          subst hx; subst hw; simp only [h1, ↓reduceIte]; rw [hY1, hv_eq]
        · simp only [h1, h2, ↓reduceIte]; rw [hY1]
          exact (hoth (x, w) (fun h => h1 (by cases h; rfl)) (fun h => h2 (by cases h; rfl))).symm
  rcases hlift hr C (fun _ _ => rfl) with ⟨Y, hrY, hY⟩
  exact ⟨Y, hrY, by rw [hY ⟨a, ha⟩ b]; exact hE⟩

/-- **`C_{2P}` × Rooted Odd-2PP Closure (`thm_C2P_odd2pp`):**
    For EVERY `(F, s) ∈ C_{2P}` and EVERY connected rooted odd-2PP `(H, b)` at `q`,
    `HasRootedUpper (Cart F H) (s, b) 1 (F.order * q)`! -/
theorem thm_C2P_odd2pp :
    ∀ (n : Nat) {V W : Type} [DecidableEq V] [DecidableEq W]
      (F : Graph V) (s : V) (_hord : F.order ≤ n) (_hc2p : IsC2P F s)
      (H : Graph W) (_hHconn : Connected H) (b : W) (q : Nat)
      (_hHup : HasRootedUpper H b 1 q) (_hHodd : HasRootedOddTPP H b q 2),
      HasRootedUpper (Cart F H) (s, b) 1 (F.order * q) := by
  intro n
  induction n with
  | zero =>
    intro V W _ _ F s hord _ H _ b q _ _
    have hpos : 1 ≤ F.order := List.length_pos_of_mem (F.complete s)
    omega
  | succ m ih =>
    intro V W _ _ F s hord hc2p H hHconn b q hHup hHodd C hCm
    by_cases h1 : F.order = 1
    · -- Singleton `F`: `mass C = mass (rowFibre C s) ≥ q`!
      have hs_all : F.verts = [s] := by
        cases hvs : F.verts with
        | nil => have := F.complete s; rw [hvs] at this; cases this
        | cons x rest =>
          have hl : rest = [] := by unfold Graph.order at h1; rw [hvs] at h1; simp at h1; exact h1
          subst hl
          have hmem := F.complete s; rw [hvs] at hmem
          rcases List.mem_cons.mp hmem with rfl | hc; rfl; cases hc
      have hm : mass (Cart F H) C = mass H (rowFibre C s) := by
        rw [mass_cart_eq_sum_rows, hs_all, total_cons, total_nil, Nat.add_zero]
      rw [h1, Nat.one_mul] at hCm
      exact delivers_lift_fibre_right F H s b 1 C (hHup (rowFibre C s) (by omega))
    · -- `F.order ≥ 2`!
      by_cases hS2 : ∃ u : V, u ≠ s ∧ ¬ F.adj u s
      · -- Case A: `S_2(s) ≠ ∅`.
        -- Subcase A1: some `u ∈ S_2(s)` has `ceilHalfMass H (rowFibre C u) ≤ q` → sweep `u` to one of its gates onto `F - {u}`!
        by_cases hlow : ∃ u : V, u ≠ s ∧ ¬ F.adj u s ∧ ceilHalfMass H (rowFibre C u) ≤ q
        · rcases hlow with ⟨u, hus, hnus, hce_u⟩
          rcases hc2p u with h | h | ⟨g₁, _, _, hug, hgs, _, _⟩
          · exact absurd h hus
          · exact absurd h hnus
          · rcases reach_push_fibre_sub F H hug C (halfBoard (rowFibre C u))
              (fun w => by unfold halfBoard rowFibre; omega) with ⟨C1, hr1, hC1_u, hC1_g, hC1_o⟩
            have hne_ug : u ≠ g₁ := fun h => F.irrefl g₁ (h ▸ hug)
            let F' := delVerts F [u]
            have hF'ord : F'.order + 1 = F.order := delVerts_order F [u] (nodup_singleton u)
            have hs_in : s ∉ ([u] : List V) := fun h => by
              rcases List.mem_cons.mp h with rfl | h2; exact hus rfl; cases h2
            have hF'c2p : IsC2P F' ⟨s, hs_in⟩ := fun ⟨v, hv⟩ => by
              rcases hc2p v with rfl | ha | ⟨a₁, a₂, hne, h1, h2, h3, h4⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl ha)
              · have ha1 : a₁ ∉ ([u] : List V) := fun h => by
                  rcases List.mem_cons.mp h with rfl | hc; exact hnus h2; cases hc
                have ha2 : a₂ ∉ ([u] : List V) := fun h => by
                  rcases List.mem_cons.mp h with rfl | hc; exact hnus h4; cases hc
                exact Or.inr (Or.inr ⟨⟨a₁, ha1⟩, ⟨a₂, ha2⟩, fun h => hne (congrArg Subtype.val h), h1, h2, h3, h4⟩)
            -- Clean direct mass computation of `C1` on `F' = delVerts F [u]`:
            have hF'_m : F'.order * q ≤ mass (Cart F' H) (fun p => C1 (p.1.val, p.2)) := by
              have hpart0 := mass_cart_delVerts F H [u] (nodup_singleton u) C
              simp only [total_cons, total_nil, Nat.add_zero] at hpart0
              -- Compare `C1` on `F'` with `C` on `F'`: every `x ∈ F'` has `mass C1_x = mass C_x + (if x = g₁ then pairSum C_u else 0)`!
              have hdiff : mass (Cart F' H) (fun p => C1 (p.1.val, p.2)) =
                  mass (Cart F' H) (fun p => C (p.1.val, p.2)) + pairSum H (rowFibre C u) := by
                rw [mass_cart_eq_sum_rows, mass_cart_eq_sum_rows]
                have hg1_in : g₁ ∉ ([u] : List V) := fun h => by
                  rcases List.mem_cons.mp h with rfl | hc; exact hne_ug rfl; cases hc
                have h1 : total F'.verts (fun x => mass H (rowFibre (fun p : {v : V // v ∉ [u]} × W => C1 (p.1.val, p.2)) x)) =
                    total F'.verts (fun x => mass H (rowFibre (fun p : {v : V // v ∉ [u]} × W => C (p.1.val, p.2)) x) +
                      if x = ⟨g₁, hg1_in⟩ then pairSum H (rowFibre C u) else 0) :=
                  total_congr (fun x _ => by
                    have hxu : x.val ≠ u := fun h => x.property (by rw [h]; exact List.Mem.head _)
                    by_cases hxg : x = (⟨g₁, hg1_in⟩ : {v : V // v ∉ [u]})
                    · subst hxg; simp only [↓reduceIte]
                      have heq : rowFibre (fun p : {v : V // v ∉ [u]} × W => C1 (p.1.val, p.2)) ⟨g₁, hg1_in⟩ =
                          addBoard (rowFibre C g₁) (halfBoard (rowFibre C u)) := funext hC1_g
                      rw [heq, mass_add, mass_halfBoard]; rfl
                    · have hne : x.val ≠ g₁ := fun h => hxg (Subtype.ext h)
                      simp only [hxg, ↓reduceIte, Nat.add_zero]
                      congr 1; funext w; exact hC1_o x.val w hxu hne)
                rw [h1, total_add, total_ite_eq F'.nodup (F'.complete ⟨g₁, hg1_in⟩)]
              have hm_u := mass_eq_two_pairSum_add_odd H (rowFibre C u)
              have hc_u := ceilHalfMass_eq_pairSum_add_odd H (rowFibre C u)
              have hmul : F.order * q = F'.order * q + q := by rw [← hF'ord, Nat.add_mul, Nat.one_mul]
              dsimp only [F'] at hdiff hmul hF'ord ⊢; omega
            have hih := ih F' ⟨s, hs_in⟩ (by omega) hF'c2p H hHconn b q hHup hHodd _ hF'_m
            rcases delivers_lift_delVerts F H [u] s hs_in b 1 C1 hih with ⟨Ef, hrEf, hEfb⟩
            exact ⟨Ef, reach_trans hr1 hrEf, hEfb⟩
        · -- Subcase A2: EVERY `u ∈ S_2(s)` has `ceilHalfMass H (rowFibre C u) ≥ q + 1`!
          have hall_big : ∀ u : V, u ≠ s → ¬ F.adj u s → q + 1 ≤ ceilHalfMass H (rowFibre C u) := by
            intro u hus hnus
            by_cases h : q + 1 ≤ ceilHalfMass H (rowFibre C u); exact h
            exact absurd ⟨u, hus, hnus, by omega⟩ hlow
          rcases hS2 with ⟨u, hus, hnus⟩
          rcases hc2p u with h | h | ⟨g₁, g₂, hne12, hu1, h1s, hu2, h2s⟩
          · exact absurd h hus
          · exact absurd h hnus
          · -- Check if ANY `u' ≠ u` in `S_2(s)` shares `g₁` or `g₂`:
            by_cases hsh1 : ∃ u' : V, u' ≠ u ∧ u' ≠ s ∧ ¬ F.adj u' s ∧ F.adj u' g₁
            · rcases hsh1 with ⟨u', hne, hu's, hnu's, hu'1⟩
              exact two_sender_collision_win F H b q hHodd hne hu'1 hu1 h1s C
                (hall_big u' hu's hnu's) (hall_big u hus hnus)
            · by_cases hsh2 : ∃ u' : V, u' ≠ u ∧ u' ≠ s ∧ ¬ F.adj u' s ∧ F.adj u' g₂
              · rcases hsh2 with ⟨u', hne, hu's, hnu's, hu'2⟩
                exact two_sender_collision_win F H b q hHodd hne hu'2 hu2 h2s C
                  (hall_big u' hu's hnu's) (hall_big u hus hnus)
              · -- NO other `u' ∈ S_2(s)` hits `g₁` or `g₂` ⇒ `F' = delVerts F [u, g₁, g₂]` is STILL in `C_{2P}`!
                -- Peel the `C_4`-petal `{u, g₁, g₂}` onto `F'` (order `F.order - 3`)!
                have hpeel : ∀ (a₁ a₂ : V), a₁ ≠ a₂ → F.adj u a₁ → F.adj a₁ s → F.adj u a₂ → F.adj a₂ s →
                    (∀ u', u' ≠ u → u' ≠ s → ¬ F.adj u' s → ¬ F.adj u' a₁ ∧ ¬ F.adj u' a₂) →
                    mass H (rowFibre C a₂) ≤ mass H (rowFibre C a₁) →
                    Delivers (Cart F H) C (s, b) 1 := by
                  intro a₁ a₂ hnea ha1 h1sa ha2 h2sa hno hle12
                  have hu_big := hall_big u hus hnus
                  by_cases hm1 : q ≤ mass H (rowFibre C a₁)
                  · exact collision_win_2step F H b q hHup hHodd ha1 h1sa C hu_big hm1
                  · by_cases hpp1 : 2 * q + 1 ≤ mass H (rowFibre C a₁) + ceilHalfMass H (rowFibre C u)
                    · exact partial_push_win_2step F H hHconn b q hHup hHodd ha1 h1sa C (by omega) hpp1
                    · -- Push `⌊C_u / 2⌋` from `u → a₂`, then `⌊X_2 / 2⌋` from `a₂ → s`!
                      rcases reach_push_fibre_sub F H ha2 C (halfBoard (rowFibre C u))
                        (fun w => by unfold halfBoard rowFibre; omega) with ⟨C1, hr1, _, hC1_2, hC1_o⟩
                      by_cases h2big : q + 1 ≤ ceilHalfMass H (rowFibre C1 a₂)
                      · rcases neighbor_odd2pp_win F H b q hHodd h2sa C1 h2big with ⟨Ef, hrEf, hEfb⟩
                        exact ⟨Ef, reach_trans hr1 hrEf, hEfb⟩
                      · rcases reach_push_fibre_sub F H h2sa C1 (halfBoard (rowFibre C1 a₂))
                          (fun w => by unfold halfBoard rowFibre; omega) with ⟨C2, hr2, _, hC2_s, hC2_o⟩
                        have hne_ua1 : u ≠ a₁ := fun h => F.irrefl a₁ (h ▸ ha1)
                        have hne_ua2 : u ≠ a₂ := fun h => F.irrefl a₂ (h ▸ ha2)
                        have ha1s : a₁ ≠ s := fun h => F.irrefl s (h ▸ h1sa)
                        have ha2s : a₂ ≠ s := fun h => F.irrefl s (h ▸ h2sa)
                        let S : List V := [u, a₁, a₂]
                        have hSnd : S.Nodup := by
                          rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
                          refine ⟨fun h => ?_, fun h => ?_, (fun h => by cases h), List.nodup_nil⟩
                          · rcases List.mem_cons.mp h with rfl | h2; exact hne_ua1 rfl
                            rcases List.mem_cons.mp h2 with rfl | h3; exact hne_ua2 rfl; cases h3
                          · rcases List.mem_cons.mp h with rfl | h2; exact hnea rfl; cases h2
                        have hs_not : s ∉ S := fun h => by
                          rcases List.mem_cons.mp h with rfl | h1; exact hus rfl
                          rcases List.mem_cons.mp h1 with rfl | h2; exact ha1s rfl
                          rcases List.mem_cons.mp h2 with rfl | h3; exact ha2s rfl; cases h3
                        let F' := delVerts F S
                        have hF'ord : F'.order + 3 = F.order := delVerts_order F S hSnd
                        have hF'c2p : IsC2P F' ⟨s, hs_not⟩ := fun ⟨v, hv⟩ => by
                          rcases hc2p v with rfl | ha | ⟨x₁, x₂, hnx, hx1, h1x, hx2, h2x⟩
                          · exact Or.inl rfl
                          · exact Or.inr (Or.inl ha)
                          · have hv_ne_u : v ≠ u := fun h => hv (h ▸ List.Mem.head _)
                            by_cases hvs' : v = s
                            · subst hvs'; exact Or.inl rfl
                            · by_cases hvas' : F.adj v s
                              · exact Or.inr (Or.inl hvas')
                              · have hno_v := hno v hv_ne_u hvs' hvas'
                                have hx1_not : x₁ ∉ S := fun h => by
                                  rcases List.mem_cons.mp h with rfl | h2; exact hnus h1x
                                  rcases List.mem_cons.mp h2 with rfl | h3; exact hno_v.1 hx1
                                  rcases List.mem_cons.mp h3 with rfl | h4; exact hno_v.2 hx1; cases h4
                                have hx2_not : x₂ ∉ S := fun h => by
                                  rcases List.mem_cons.mp h with rfl | h2; exact hnus h2x
                                  rcases List.mem_cons.mp h2 with rfl | h3; exact hno_v.1 hx2
                                  rcases List.mem_cons.mp h3 with rfl | h4; exact hno_v.2 hx2; cases h4
                                exact Or.inr (Or.inr ⟨⟨x₁, hx1_not⟩, ⟨x₂, hx2_not⟩,
                                  fun h => hnx (congrArg Subtype.val h), hx1, h1x, hx2, h2x⟩)
                        -- Compute mass of `C2` restricted to `F'`:
                        have hC1_2m : mass H (rowFibre C1 a₂) = mass H (rowFibre C a₂) + pairSum H (rowFibre C u) := by
                          have heq : rowFibre C1 a₂ = addBoard (rowFibre C a₂) (halfBoard (rowFibre C u)) := funext hC1_2
                          rw [heq, mass_add, mass_halfBoard]
                        have hF'_m : mass (Cart F' H) (fun p => C2 (p.1.val, p.2)) =
                            mass (Cart F' H) (fun p => C (p.1.val, p.2)) + pairSum H (rowFibre C1 a₂) := by
                          rw [mass_cart_eq_sum_rows, mass_cart_eq_sum_rows]
                          have h1 : total F'.verts (fun x => mass H (rowFibre (fun p => C2 (p.1.val, p.2)) x)) =
                              total F'.verts (fun x => mass H (rowFibre (fun p => C (p.1.val, p.2)) x) +
                                if x = ⟨s, hs_not⟩ then pairSum H (rowFibre C1 a₂) else 0) :=
                            total_congr (fun x _ => by
                              have hxu : x.val ≠ u := fun h => x.property (h ▸ List.Mem.head _)
                              have hxa2 : x.val ≠ a₂ := fun h => x.property (List.Mem.tail _ (List.Mem.tail _ (h ▸ List.Mem.head _)))
                              by_cases hxs : x = ⟨s, hs_not⟩
                              · subst hxs; simp only [↓reduceIte]
                                have heq2 : rowFibre (fun p : {v : V // v ∉ S} × W => C2 (p.1.val, p.2)) ⟨s, hs_not⟩ =
                                    addBoard (rowFibre C s) (halfBoard (rowFibre C1 a₂)) := funext (fun w => by
                                      change C2 (s, w) = C (s, w) + C1 (a₂, w) / 2
                                      rw [hC2_s w, hC1_o s w (Ne.symm hus) (Ne.symm ha2s)]; rfl)
                                rw [heq2, mass_add, mass_halfBoard]; rfl
                              · have hne_xs : x.val ≠ s := fun h => hxs (Subtype.ext h)
                                simp only [hxs, ↓reduceIte, Nat.add_zero]
                                congr 1; funext w
                                change C2 (x.val, w) = C (x.val, w)
                                rw [hC2_o x.val w hxa2 hne_xs, hC1_o x.val w hxu hxa2])
                          rw [h1, total_add, total_ite_eq F'.nodup (F'.complete ⟨s, hs_not⟩)]
                        have hpart0 := mass_cart_delVerts F H S hSnd C
                        simp only [S, total_cons, total_nil, Nat.add_zero] at hpart0
                        have hsp_u := mass_eq_two_pairSum_add_odd H (rowFibre C u)
                        have hce_u := ceilHalfMass_eq_pairSum_add_odd H (rowFibre C u)
                        have hsp_2 := mass_eq_two_pairSum_add_odd H (rowFibre C1 a₂)
                        have hce_2 := ceilHalfMass_eq_pairSum_add_odd H (rowFibre C1 a₂)
                        have hmul : F.order * q = F'.order * q + 3 * q := by rw [← hF'ord, Nat.add_mul]
                        have hF'_ge : F'.order * q ≤ mass (Cart F' H) (fun p => C2 (p.1.val, p.2)) := by
                          dsimp only [F', S] at hF'_m hmul hF'ord ⊢; omega
                        have hih := ih F' ⟨s, hs_not⟩ (by omega) hF'c2p H hHconn b q hHup hHodd _ hF'_ge
                        rcases delivers_lift_delVerts F H S s hs_not b 1 C2 hih with ⟨Ef, hrEf, hEfb⟩
                        exact ⟨Ef, reach_trans (reach_trans hr1 hr2) hrEf, hEfb⟩
                have hno_g : ∀ u', u' ≠ u → u' ≠ s → ¬ F.adj u' s → ¬ F.adj u' g₁ ∧ ¬ F.adj u' g₂ :=
                  fun u' h1 h2 h3 => ⟨fun ha => hsh1 ⟨u', h1, h2, h3, ha⟩, fun ha => hsh2 ⟨u', h1, h2, h3, ha⟩⟩
                by_cases hle : mass H (rowFibre C g₂) ≤ mass H (rowFibre C g₁)
                · exact hpeel g₁ g₂ hne12 hu1 h1s hu2 h2s hno_g hle
                · exact hpeel g₂ g₁ (Ne.symm hne12) hu2 h2s hu1 h1s
                    (fun u' h1 h2 h3 => ⟨(hno_g u' h1 h2 h3).2, (hno_g u' h1 h2 h3).1⟩) (by omega)
      · -- Case B: `S_2(s) = ∅` ⇒ `s` is universal (`∀ u ≠ s, F.adj u s`) → `thm_odd2pp_universal_root`!
        have huniv : ∀ u : V, u ≠ s → F.adj u s := fun u hus => by
          by_cases ha : F.adj u s; exact ha; exact absurd ⟨u, hus, ha⟩ hS2
        exact thm_odd2pp_universal_root F s huniv H b q hHup hHodd C hCm

/-- **`C_{2P}` Product Closure (`thm_C2P_product`):**
    For EVERY `(F, s), (J, t) ∈ C_{2P}`, `π(F □ J, (s, t)) = |V(F)| · |V(J)|` (exact)! -/
theorem thm_C2P_product {V W : Type} [DecidableEq V] [DecidableEq W]
    (F : Graph V) (s : V) (hF : IsC2P F s) (J : Graph W) (t : W) (hJ : IsC2P J t) :
    HasExactRootedPrice (Cart F J) (s, t) 1 (F.order * J.order) := by
  rcases thm_C2P_class0_and_odd2pp F s hF with ⟨hFconn, _, _⟩
  rcases thm_C2P_class0_and_odd2pp J t hJ with ⟨hJconn, hJex, hJodd⟩
  have hup := thm_C2P_odd2pp F.order F s (Nat.le_refl _) hF J hJconn t J.order hJex.1 hJodd
  have hconn := Cart_connected hFconn hJconn
  have hpi : piRooted (Cart F J) hconn (s, t) 1 = F.order * J.order := by
    have h1 := piRooted_le_of_upper (Cart F J) hconn (s, t) 1 hup
    have h2 := piRooted_ge_order (Cart F J) hconn (s, t)
    rw [Cart_order] at h2; omega
  exact hpi ▸ piRooted_spec (Cart F J) hconn (s, t) 1

/-- **`C_{int}` Product Closure (`thm_Cint_product`):**
    For EVERY `(F, s), (J, t) ∈ C_{int}`, `π(F □ J, (s, t)) = |V(F)| · |V(J)|` (exact)! -/
theorem thm_Cint_product {V W : Type} [DecidableEq V] [DecidableEq W]
    (F : Graph V) (s : V) (hF : IsCint F s) (J : Graph W) (t : W) (hJ : IsCint J t) :
    HasExactRootedPrice (Cart F J) (s, t) 1 (F.order * J.order) :=
  thm_C2P_product F s hF.1 J t hJ.1

/-- **Odd-2PP vs. Spanning Supergraphs of `K_{r,s}` (`thm_odd2pp_spanning_Krs`):**
    For EVERY connected rooted odd-2PP `(G, a)` at `p`, and EVERY graph `H` containing a spanning
    complete bipartite subgraph `K_{r, s}` (`r, s ≥ 2`, expressed as a 2-coloring `side : W → Bool`
    with both color classes of size `≥ 2` and all cross-edges present in `H`),
    `π(G □ H, (a, b)) ≤ p * H.order` for EVERY root `b` of `H`! -/
theorem thm_odd2pp_spanning_Krs {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : Graph V) (hGconn : Connected G) (a : V) (p : Nat)
    (hGup : HasRootedUpper G a 1 p) (hGodd : HasRootedOddTPP G a p 2)
    (H : Graph W) (side : W → Bool)
    (hL2 : ∃ x₁ x₂ : W, x₁ ≠ x₂ ∧ side x₁ = false ∧ side x₂ = false)
    (hR2 : ∃ y₁ y₂ : W, y₁ ≠ y₂ ∧ side y₁ = true ∧ side y₂ = true)
    (hcross : ∀ u v : W, side u ≠ side v → H.adj u v) (b : W) :
    HasRootedUpper (Cart G H) (a, b) 1 (p * H.order) := by
  have hHc2p : IsC2P H b := fun v => by
    by_cases hvb : v = b
    · exact Or.inl hvb
    · by_cases hs : side v ≠ side b
      · exact Or.inr (Or.inl (hcross v b hs))
      · have hseq : side v = side b := by cases h1 : side v <;> cases h2 : side b <;> simp_all
        cases hsb : side b with
        | false =>
          rcases hR2 with ⟨y₁, y₂, hne, hy1, hy2⟩
          exact Or.inr (Or.inr ⟨y₁, y₂, hne,
            hcross v y₁ (by rw [hseq, hsb, hy1]; decide), hcross y₁ b (by rw [hy1, hsb]; decide),
            hcross v y₂ (by rw [hseq, hsb, hy2]; decide), hcross y₂ b (by rw [hy2, hsb]; decide)⟩)
        | true =>
          rcases hL2 with ⟨x₁, x₂, hne, hx1, hx2⟩
          exact Or.inr (Or.inr ⟨x₁, x₂, hne,
            hcross v x₁ (by rw [hseq, hsb, hx1]; decide), hcross x₁ b (by rw [hx1, hsb]; decide),
            hcross v x₂ (by rw [hseq, hsb, hx2]; decide), hcross x₂ b (by rw [hx2, hsb]; decide)⟩)
  have h1 := thm_C2P_odd2pp H.order H b (Nat.le_refl _) hHc2p G hGconn a p hGup hGodd
  rw [Nat.mul_comm] at h1
  exact hasRootedUpper_cart_symm H G b a 1 (p * H.order) h1

/-- Every connected single-far rooted Class-0 graph `(F, s)` automatically lies in `C_{2P}`! -/
theorem single_far_class0_isC2P {V : Type} [DecidableEq V] (F : Graph V) (hconn : Connected F)
    (s : V) (hclass0 : HasRootedUpper F s 1 F.order)
    (h1far : ∀ u v : V, u ≠ s → ¬ F.adj u s → v ≠ s → ¬ F.adj v s → u = v) :
    IsC2P F s := by
  intro u
  by_cases hus : u = s
  · exact Or.inl hus
  · by_cases huadj : F.adj u s
    · exact Or.inr (Or.inl huadj)
    · -- `u` is the UNIQUE vertex outside `N[s]`! By connectedness, `u` has at least one neighbor `g₁ ∈ N(s)`.
      have hex1 : ∃ g₁ : V, F.adj u g₁ ∧ F.adj g₁ s := by
        rcases hconn u s with ⟨d, hw⟩
        cases hw with
        | refl => exact absurd rfl hus
        | @step _ g₁ _ _ hug hrest =>
          have hg1s : g₁ ≠ s := fun h => huadj (h ▸ hug)
          have hg1u : g₁ ≠ u := fun h => F.irrefl u (h ▸ hug)
          have hadj1 : F.adj g₁ s := by
            by_cases h : F.adj g₁ s; exact h
            exact absurd (h1far g₁ u hg1s h hus huadj) hg1u
          exact ⟨g₁, hug, hadj1⟩
      rcases hex1 with ⟨g₁, hu1, h1s⟩
      -- If `u` had NO second neighbor `g₂ ≠ g₁`, then `B = 3·e_u + 1_{V \ {s, g₁, u}}` has mass `F.order` and fails!
      by_cases hex2 : ∃ g₂ : V, g₂ ≠ g₁ ∧ F.adj u g₂
      · rcases hex2 with ⟨g₂, hne, hu2⟩
        have hg2s : g₂ ≠ s := fun h => huadj (h ▸ hu2)
        have hg2u : g₂ ≠ u := fun h => F.irrefl u (h ▸ hu2)
        have h2s : F.adj g₂ s := by
          by_cases h : F.adj g₂ s; exact h
          exact absurd (h1far g₂ u hg2s h hus huadj) hg2u
        exact Or.inr (Or.inr ⟨g₁, g₂, Ne.symm hne, hu1, h1s, hu2, h2s⟩)
      · exfalso
        have hne_g1s : g₁ ≠ s := fun h => F.irrefl s (h ▸ h1s)
        have hne_ug1 : u ≠ g₁ := fun h => F.irrefl g₁ (h ▸ hu1)
        let B : Board V := fun w => if w = u then 3 else if w = s ∨ w = g₁ then 0 else 1
        have hBm : mass F B = F.order := by
          unfold mass Graph.order
          have h1 : total F.verts (fun w => B w + (if w = s then 1 else 0) + (if w = g₁ then 1 else 0)) =
              total F.verts (fun w => 1 + if w = u then 2 else 0) :=
            total_congr (fun w _ => by
              dsimp only [B]
              by_cases hwu : w = u
              · subst hwu; simp [hus, hne_ug1]
              · by_cases hws : w = s
                · subst hws; simp [hwu, Ne.symm hne_g1s]
                · by_cases hwg : w = g₁
                  · subst hwg; simp [hwu, hws]
                  · simp [hwu, hws, hwg])
          rw [total_add, total_add, total_add, total_const,
              total_ite_eq F.nodup (F.complete s) 1,
              total_ite_eq F.nodup (F.complete g₁) 1,
              total_ite_eq F.nodup (F.complete u) 2] at h1
          omega
        rcases hclass0 B (by omega) with ⟨E, hr, hEs⟩
        -- The ONLY legal reach from `B` is either `B` itself or the single dead board `B1` (`u → g₁`, all entries `≤ 1` and `B1 s = 0`)!
        let B1 : Board V := fun w => if w = s then 0 else 1
        have hreach_only : ∀ X, Reach F B X → X = B ∨ X = B1 := by
          intro X hr'; induction hr' with
          | refl => exact Or.inl rfl
          | tail _ hs ih =>
            rcases ih with rfl | rfl
            · rcases hs with ⟨x, y, hxy, hx2, hx_eq, hy_eq, hoth⟩
              have hxu : x = u := by
                by_cases h : x = u; exact h
                dsimp only [B] at hx2; simp [h] at hx2; split at hx2 <;> omega
              subst x
              have hyg : y = g₁ := by
                by_cases h : y = g₁; exact h
                exact absurd ⟨y, h, hxy⟩ hex2
              subst y
              right; funext w; dsimp only [B1]
              by_cases hwu : w = u
              · subst hwu; dsimp only [B] at hx_eq; simp [hus] at hx_eq ⊢; omega
              · by_cases hwg : w = g₁
                · subst hwg; dsimp only [B] at hy_eq; simp [hne_g1s, hwu] at hy_eq ⊢; omega
                · rw [hoth w hwu hwg]; dsimp only [B]; simp [hwu, hwg]
            · rcases hs with ⟨x, _, _, hx2, _, _, _⟩
              dsimp only [B1] at hx2; split at hx2 <;> omega
        rcases hreach_only E hr with rfl | rfl
        · dsimp only [B] at hEs; simp [Ne.symm hus] at hEs
        · dsimp only [B1] at hEs; simp at hEs

/-- **Single-Far Class-0 Product Closure (`thm_single_far_class0_product`):**
    Any two connected single-far rooted Class-0 factors `(F, s)` and `(J, t)` satisfy
    `π(F □ J, (s, t)) = |V(F)| · |V(J)|` (exact)! -/
theorem thm_single_far_class0_product {V W : Type} [DecidableEq V] [DecidableEq W]
    (F : Graph V) (hFconn : Connected F) (s : V) (hFc0 : HasRootedUpper F s 1 F.order)
    (hF1 : ∀ u v : V, u ≠ s → ¬ F.adj u s → v ≠ s → ¬ F.adj v s → u = v)
    (J : Graph W) (hJconn : Connected J) (t : W) (hJc0 : HasRootedUpper J t 1 J.order)
    (hJ1 : ∀ u v : W, u ≠ t → ¬ J.adj u t → v ≠ t → ¬ J.adj v t → u = v) :
    HasExactRootedPrice (Cart F J) (s, t) 1 (F.order * J.order) :=
  thm_C2P_product F s (single_far_class0_isC2P F hFconn s hFc0 hF1)
    J t (single_far_class0_isC2P J hJconn t hJc0 hJ1)

/-- Explicit 12-vertex weak cover `F_{12} = P_3(1) □ Q_2 → (L_{10}, 0)`. -/
def f12_to_L10 : Fin 3 × PowVert (Fin 2) 2 → Fin 8
  | (⟨1, _⟩, (⟨0, _⟩, (⟨0, _⟩, ()))) => 0
  | (⟨1, _⟩, (⟨0, _⟩, (⟨1, _⟩, ()))) => 1
  | (⟨0, _⟩, (⟨0, _⟩, (⟨0, _⟩, ()))) => 1
  | (⟨1, _⟩, (⟨1, _⟩, (⟨0, _⟩, ()))) => 2
  | (⟨2, _⟩, (⟨0, _⟩, (⟨0, _⟩, ()))) => 2
  | (⟨0, _⟩, (⟨0, _⟩, (⟨1, _⟩, ()))) => 3
  | (⟨1, _⟩, (⟨1, _⟩, (⟨1, _⟩, ()))) => 4
  | (⟨2, _⟩, (⟨0, _⟩, (⟨1, _⟩, ()))) => 4
  | (⟨0, _⟩, (⟨1, _⟩, (⟨0, _⟩, ()))) => 4
  | (⟨2, _⟩, (⟨1, _⟩, (⟨0, _⟩, ()))) => 5
  | (⟨0, _⟩, (⟨1, _⟩, (⟨1, _⟩, ()))) => 6
  | (⟨2, _⟩, (⟨1, _⟩, (⟨1, _⟩, ()))) => 7

theorem f12_to_L10_weakCover :
    IsWeakCover (Cart (PathGraph 3) (HypercubeGraph 2)) L10_Graph f12_to_L10 where
  surj := fun w => by
    match w with
    | ⟨0, _⟩ => exact ⟨(1, (0, (0, ()))), rfl⟩
    | ⟨1, _⟩ => exact ⟨(0, (0, (0, ()))), rfl⟩
    | ⟨2, _⟩ => exact ⟨(2, (0, (0, ()))), rfl⟩
    | ⟨3, _⟩ => exact ⟨(0, (0, (1, ()))), rfl⟩
    | ⟨4, _⟩ => exact ⟨(1, (1, (1, ()))), rfl⟩
    | ⟨5, _⟩ => exact ⟨(2, (1, (0, ()))), rfl⟩
    | ⟨6, _⟩ => exact ⟨(0, (1, (1, ()))), rfl⟩
    | ⟨7, _⟩ => exact ⟨(2, (1, (1, ()))), rfl⟩
  map_adj := fun {p q} hadj => by
    rcases p with ⟨x1, ⟨a1, ⟨a2, ⟨⟩⟩⟩⟩
    rcases q with ⟨x2, ⟨b1, ⟨b2, ⟨⟩⟩⟩⟩
    have hstep : ((x1.val + 1 = x2.val ∨ x2.val + 1 = x1.val) ∧ a1 = b1 ∧ a2 = b2) ∨
                 (x1 = x2 ∧ a1 ≠ b1 ∧ a2 = b2) ∨
                 (x1 = x2 ∧ a1 = b1 ∧ a2 ≠ b2) := by
      rcases hadj with ⟨hx, hq⟩ | ⟨hq, hx⟩
      · rcases hq with ⟨h1, hq2⟩ | ⟨h2, h1⟩
        · rcases hq2 with ⟨_, hbot⟩ | ⟨_, h2⟩
          · exact False.elim hbot
          · exact Or.inr (Or.inr ⟨hx, h1, h2⟩)
        · cases h2; exact Or.inr (Or.inl ⟨hx, h1, rfl⟩)
      · cases hq; exact Or.inl ⟨hx, rfl, rfl⟩
    have hcheck : ∀ (x1 x2 : Fin 3) (a1 a2 b1 b2 : Fin 2),
        (((x1.val + 1 = x2.val ∨ x2.val + 1 = x1.val) ∧ a1 = b1 ∧ a2 = b2) ∨
         (x1 = x2 ∧ a1 ≠ b1 ∧ a2 = b2) ∨
         (x1 = x2 ∧ a1 = b1 ∧ a2 ≠ b2)) →
        L10_Graph.adj (f12_to_L10 (x1, (a1, (a2, ())))) (f12_to_L10 (x2, (b1, (b2, ())))) := by
      intro x1 x2 a1 a2 b1 b2; revert x1 x2 a1 a2 b1 b2; decide
    exact Or.inr (hcheck x1 x2 a1 a2 b1 b2 hstep)

/-- **Upper Bound `L_{10}^2 ≤ 144` (`thm_L10_sq_le_144`):**
    `π(L_{10} □ L_{10}, (0, 0)) ≤ 144` via `F_{12} = P_3(1) □ Q_2 → (L_{10}, 0)`! -/
theorem thm_L10_sq_le_144 : HasRootedUpper (Cart L10_Graph L10_Graph) (0, 0) 1 144 := by
  -- Step 1: `P_3(1) □ P_3(1)` has `IsC2P` at `(1, 1)` (order 9), hence price 9 AND odd-2PP at 9!
  have hP3_sq_c2p : IsC2P (Cart (PathGraph 3) (PathGraph 3)) (1, 1) := by
    intro ⟨x, y⟩
    match x, y with
    | ⟨1, _⟩, ⟨1, _⟩ => exact Or.inl rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact Or.inr (Or.inl (Or.inr ⟨rfl, Or.inl rfl⟩))
    | ⟨2, _⟩, ⟨1, _⟩ => exact Or.inr (Or.inl (Or.inr ⟨rfl, Or.inr rfl⟩))
    | ⟨1, _⟩, ⟨0, _⟩ => exact Or.inr (Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩))
    | ⟨1, _⟩, ⟨2, _⟩ => exact Or.inr (Or.inl (Or.inl ⟨rfl, Or.inr rfl⟩))
    | ⟨0, _⟩, ⟨0, _⟩ =>
      exact Or.inr (Or.inr ⟨(0, 1), (1, 0), by decide,
        Or.inl ⟨rfl, Or.inl rfl⟩, Or.inr ⟨rfl, Or.inl rfl⟩,
        Or.inr ⟨rfl, Or.inl rfl⟩, Or.inl ⟨rfl, Or.inl rfl⟩⟩)
    | ⟨0, _⟩, ⟨2, _⟩ =>
      exact Or.inr (Or.inr ⟨(0, 1), (1, 2), by decide,
        Or.inl ⟨rfl, Or.inr rfl⟩, Or.inr ⟨rfl, Or.inl rfl⟩,
        Or.inr ⟨rfl, Or.inl rfl⟩, Or.inl ⟨rfl, Or.inr rfl⟩⟩)
    | ⟨2, _⟩, ⟨0, _⟩ =>
      exact Or.inr (Or.inr ⟨(2, 1), (1, 0), by decide,
        Or.inl ⟨rfl, Or.inl rfl⟩, Or.inr ⟨rfl, Or.inr rfl⟩,
        Or.inr ⟨rfl, Or.inr rfl⟩, Or.inl ⟨rfl, Or.inl rfl⟩⟩)
    | ⟨2, _⟩, ⟨2, _⟩ =>
      exact Or.inr (Or.inr ⟨(2, 1), (1, 2), by decide,
        Or.inl ⟨rfl, Or.inr rfl⟩, Or.inr ⟨rfl, Or.inr rfl⟩,
        Or.inr ⟨rfl, Or.inr rfl⟩, Or.inl ⟨rfl, Or.inr rfl⟩⟩)
  rcases thm_C2P_class0_and_odd2pp (Cart (PathGraph 3) (PathGraph 3)) (1, 1) hP3_sq_c2p with
    ⟨hP3_conn, hP3_ex, hP3_odd⟩
  have hP3_ord : (Cart (PathGraph 3) (PathGraph 3)).order = 9 := by
    rw [Cart_order]; change (List.finRange 3).length * (List.finRange 3).length = 9; decide
  rw [hP3_ord] at hP3_ex hP3_odd
  -- Step 2: Apply `Q_4` closure (`d = 4`): `(P_3(1) □ P_3(1)) □ Q_4` has price `16 * 9 = 144`!
  have h144 := (thm_odd2pp_Qd_closure (Cart (PathGraph 3) (PathGraph 3)) hP3_conn
    (1, 1) 9 hP3_ex.1 hP3_odd 4 (0, (0, (0, (0, ()))))).1
  -- Step 3: Transport via isomorphism `(P_3 □ P_3) □ Q_4 ≅ (P_3 □ Q_2) □ (P_3 □ Q_2)` + weak cover `f12 × f12`!
  let iso : GraphIso
      (Cart (Cart (PathGraph 3) (PathGraph 3)) (HypercubeGraph 4))
      (Cart (Cart (PathGraph 3) (HypercubeGraph 2)) (Cart (PathGraph 3) (HypercubeGraph 2))) := {
    toFun := fun ((x, y), (a0, (a1, (b0, (b1, ()))))) => ((x, (a0, (a1, ()))), (y, (b0, (b1, ()))))
    invFun := fun ((x, (a0, (a1, ()))), (y, (b0, (b1, ())))) => ((x, y), (a0, (a1, (b0, (b1, ())))))
    left_inv := fun ((_, _), (_, (_, (_, (_, ()))))) => rfl
    right_inv := fun ((_, (_, (_, ()))), (_, (_, (_, ())))) => rfl
    map_adj := fun {p q} h => by
      rcases p with ⟨⟨x1, y1⟩, ⟨a0, ⟨a1, ⟨b0, ⟨b1, ⟨⟩⟩⟩⟩⟩⟩
      rcases q with ⟨⟨x2, y2⟩, ⟨c0, ⟨c1, ⟨d0, ⟨d1, ⟨⟩⟩⟩⟩⟩⟩
      rcases h with ⟨hxy, hq⟩ | ⟨hq, hxy⟩
      · cases hxy
        rcases hq with ⟨h0, hq1⟩ | ⟨hr, h0⟩
        · rcases hq1 with ⟨h1, hq2⟩ | ⟨hr, h1⟩
          · rcases hq2 with ⟨h2, hq3⟩ | ⟨hr, h2⟩
            · rcases hq3 with ⟨_, hbot⟩ | ⟨_, h3⟩
              · exact False.elim hbot
              · subst h0; subst h1; subst h2
                exact Or.inl ⟨rfl, Or.inl ⟨rfl, Or.inl ⟨rfl, Or.inr ⟨rfl, h3⟩⟩⟩⟩
            · cases hr; subst h0; subst h1
              exact Or.inl ⟨rfl, Or.inl ⟨rfl, Or.inr ⟨rfl, h2⟩⟩⟩
          · cases hr; subst h0
            exact Or.inr ⟨rfl, Or.inl ⟨rfl, Or.inl ⟨rfl, Or.inr ⟨rfl, h1⟩⟩⟩⟩
        · cases hr
          exact Or.inr ⟨rfl, Or.inl ⟨rfl, Or.inr ⟨rfl, h0⟩⟩⟩
      · cases hq
        rcases hxy with ⟨hx, hy⟩ | ⟨hy, hx⟩
        · subst hx; exact Or.inl ⟨rfl, Or.inr ⟨rfl, hy⟩⟩
        · subst hy; exact Or.inr ⟨rfl, Or.inr ⟨rfl, hx⟩⟩
    inv_adj := fun {p q} h => by
      rcases p with ⟨⟨x1, ⟨a0, ⟨a1, ⟨⟩⟩⟩⟩, ⟨y1, ⟨b0, ⟨b1, ⟨⟩⟩⟩⟩⟩
      rcases q with ⟨⟨x2, ⟨c0, ⟨c1, ⟨⟩⟩⟩⟩, ⟨y2, ⟨d0, ⟨d1, ⟨⟩⟩⟩⟩⟩
      rcases h with ⟨hL, hR⟩ | ⟨hR, hL⟩
      · cases hL
        rcases hR with ⟨hy, hq⟩ | ⟨hq, hy⟩
        · subst hy
          rcases hq with ⟨h2, hq2⟩ | ⟨h3, h2⟩
          · rcases hq2 with ⟨_, hbot⟩ | ⟨_, h3⟩
            · exact False.elim hbot
            · subst h2; exact Or.inl ⟨rfl, Or.inl ⟨rfl, Or.inl ⟨rfl, Or.inl ⟨rfl, Or.inr ⟨rfl, h3⟩⟩⟩⟩⟩
          · cases h3; exact Or.inl ⟨rfl, Or.inl ⟨rfl, Or.inl ⟨rfl, Or.inr ⟨rfl, h2⟩⟩⟩⟩
        · cases hq; exact Or.inr ⟨rfl, Or.inl ⟨rfl, hy⟩⟩
      · cases hR
        rcases hL with ⟨hx, hq⟩ | ⟨hq, hx⟩
        · subst hx
          rcases hq with ⟨h0, hq2⟩ | ⟨h1, h0⟩
          · rcases hq2 with ⟨_, hbot⟩ | ⟨_, h1⟩
            · exact False.elim hbot
            · subst h0; exact Or.inl ⟨rfl, Or.inl ⟨rfl, Or.inr ⟨rfl, h1⟩⟩⟩
          · cases h1; exact Or.inl ⟨rfl, Or.inr ⟨rfl, h0⟩⟩
        · cases hq; exact Or.inr ⟨rfl, Or.inr ⟨rfl, hx⟩⟩
  }
  have hF12_sq : HasRootedUpper
      (Cart (Cart (PathGraph 3) (HypercubeGraph 2)) (Cart (PathGraph 3) (HypercubeGraph 2)))
      ((1, (0, (0, ()))), (1, (0, (0, ())))) 1 144 := by
    intro C hCm
    have hm := iso.symm.mapBoard_mass C
    have hd := iso.map_delivers (h144 (iso.symm.mapBoard C) (by omega))
    have heq : iso.mapBoard (iso.symm.mapBoard C) = C := funext (fun ((_, (_, (_, ()))), (_, (_, (_, ())))) => rfl)
    rw [heq] at hd; exact hd
  exact thm_weakCover_rooted_upper (f12_to_L10_weakCover.cart f12_to_L10_weakCover) hF12_sq

/-! ## 4. `K_{2,m}`, `D_m`, `D_4 □ D_4 = 64`, and `D_4 □ W_s ≤ 8(3s+1)` -/

/-- Complete bipartite graph `K_{2, m}` (`Fin (m + 2)`): poles `0, 1` and gates `2..m+1`. -/
def K2mGraph (m : Nat) : Graph (Fin (m + 2)) where
  verts := List.finRange (m + 2)
  nodup := List.nodup_finRange (m + 2)
  complete := List.mem_finRange
  adj := fun u v => (u.val < 2 ∧ 2 ≤ v.val) ∨ (v.val < 2 ∧ 2 ≤ u.val)
  irrefl := fun u h => by omega
  symm := fun h => h.symm

/-- **`K_{2,m}` × Rooted Odd-2PP (`thm_K2m_odd2pp`):**
    For EVERY `m ≥ 2` and EVERY connected rooted odd-2PP `(H, b)` at `q`,
    `π(K_{2,m} □ H, (0, b)) ≤ (m + 2) * q`! -/
theorem thm_K2m_odd2pp {W : Type} [DecidableEq W] (m : Nat) (hm : 2 ≤ m)
    (H : Graph W) (hHconn : Connected H) (b : W) (q : Nat)
    (hHup : HasRootedUpper H b 1 q) (hHodd : HasRootedOddTPP H b q 2) :
    HasRootedUpper (Cart (K2mGraph m) H) (⟨0, by omega⟩, b) 1 ((m + 2) * q) := by
  have hc2p : IsC2P (K2mGraph m) ⟨0, by omega⟩ := fun v => by
    by_cases hv0 : v = ⟨0, by omega⟩
    · exact Or.inl hv0
    · by_cases hv2 : 2 ≤ v.val
      · exact Or.inr (Or.inl (Or.inr ⟨show 0 < 2 by decide, hv2⟩))
      · have hv1 : v.val < 2 := by omega
        refine Or.inr (Or.inr ⟨⟨2, by omega⟩, ⟨3, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp only at this; omega,
          Or.inl ⟨hv1, show 2 ≤ 2 by decide⟩, Or.inr ⟨show 0 < 2 by decide, show 2 ≤ 2 by decide⟩,
          Or.inl ⟨hv1, show 2 ≤ 3 by decide⟩, Or.inr ⟨show 0 < 2 by decide, show 2 ≤ 3 by decide⟩⟩)
  have h1 := thm_C2P_odd2pp (m + 2) (K2mGraph m) ⟨0, by omega⟩
    (by unfold Graph.order K2mGraph; rw [List.length_finRange]; exact Nat.le_refl _)
    hc2p H hHconn b q hHup hHodd
  have hord : (K2mGraph m).order = m + 2 := List.length_finRange
  rw [hord] at h1; exact h1

/-- `D_m` (`Fin (m + 3)`): root `0 = a`, opposite pole `1 = u`, pendant `2 = v` on `1`,
    and `m` twin gates `3..m+2` adjacent to both `0` and `1`! (`D_4` has 7 vertices.) -/
def DmGraph (m : Nat) : Graph (Fin (m + 3)) where
  verts := List.finRange (m + 3)
  nodup := List.nodup_finRange (m + 3)
  complete := List.mem_finRange
  adj := fun x y =>
    (x.val = 1 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 1) ∨
    (x.val < 2 ∧ 3 ≤ y.val) ∨ (y.val < 2 ∧ 3 ≤ x.val)
  irrefl := fun x h => by omega
  symm := fun h => by rcases h with h | h | h | h <;> simp [h]

theorem DmGraph_connected (m : Nat) (hm : 1 ≤ m) : Connected (DmGraph m) := by
  let a : Fin (m + 3) := ⟨0, by omega⟩
  let u : Fin (m + 3) := ⟨1, by omega⟩
  let g : Fin (m + 3) := ⟨3, by omega⟩
  have hga : (DmGraph m).adj g a := Or.inr (Or.inr (Or.inr ⟨show 0 < 2 by decide, show 3 ≤ 3 by decide⟩))
  have hug : (DmGraph m).adj u g := Or.inr (Or.inr (Or.inl ⟨show 1 < 2 by decide, show 3 ≤ 3 by decide⟩))
  have hvu : (DmGraph m).adj ⟨2, by omega⟩ u := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hto : ∀ x : Fin (m + 3), ∃ d, WalkLen (DmGraph m) x a d := fun x => by
    by_cases h0 : x.val = 0
    · have hx : x = a := Fin.ext h0; rw [hx]; exact ⟨0, .refl a⟩
    · by_cases h1 : x.val = 1
      · have hx : x = u := Fin.ext h1; rw [hx]; exact ⟨2, .step hug (.step hga (.refl a))⟩
      · by_cases h2 : x.val = 2
        · have hx : x = ⟨2, by omega⟩ := Fin.ext h2; rw [hx]; exact ⟨3, .step hvu (.step hug (.step hga (.refl a)))⟩
        · exact ⟨1, .step (Or.inr (Or.inr (Or.inr ⟨show 0 < 2 by decide, by omega⟩))) (.refl a)⟩
  intro x y
  rcases hto x with ⟨d1, w1⟩; rcases hto y with ⟨d2, w2⟩
  exact ⟨d1 + d2, walkLen_trans w1 (walkLen_symm w2)⟩

/-- **`D_m` × Rooted Odd-2PP (`thm_Dm_odd2pp`):**
    For EVERY `m ≥ 2` and EVERY connected rooted odd-2PP `(H, b)` at `q`,
    `π(D_m □ H, (0, b)) ≤ max 8 (m + 4) * q`! -/
theorem thm_Dm_odd2pp {W : Type} [DecidableEq W] (m : Nat) (hm : 2 ≤ m)
    (H : Graph W) (hHconn : Connected H) (b : W) (q : Nat)
    (hHup : HasRootedUpper H b 1 q) (hHodd : HasRootedOddTPP H b q 2) :
    HasRootedUpper (Cart (DmGraph m) H) (⟨0, by omega⟩, b) 1 (max 8 (m + 4) * q) := by
  intro C hCm
  let va : Fin (m + 3) := ⟨0, by omega⟩
  let vu : Fin (m + 3) := ⟨1, by omega⟩
  let vv : Fin (m + 3) := ⟨2, by omega⟩
  have evu : (DmGraph m).adj vv vu := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hord : H.order ≤ q := order_le_of_rootedUpper H hHconn b q hHup
  -- Step 1: If `ceilHalfMass H (rowFibre C vv) ≤ 2 * q`, sweep `vv → vu` onto `K_{2,m}`!
  by_cases hv_low : ceilHalfMass H (rowFibre C vv) ≤ 2 * q
  · rcases reach_push_fibre_sub (DmGraph m) H evu C (halfBoard (rowFibre C vv))
      (fun w => by unfold halfBoard rowFibre; omega) with ⟨C1, hr1, _, hC1_u, hC1_o⟩
    -- Embed `K_{2,m}` into `D_m - {vv}` via `ι : Fin (m + 2) → Fin (m + 3)` (`0 ↦ 0, 1 ↦ 1, j+2 ↦ j+3`)!
    let F' := delVerts (DmGraph m) [vv]
    have hva_not : va ∉ ([vv] : List (Fin (m + 3))) := fun h => by
      rcases List.mem_cons.mp h with h1 | h2; exact absurd (congrArg Fin.val h1) (by dsimp only [va, vv]; omega); cases h2
    have hvu_not : vu ∉ ([vv] : List (Fin (m + 3))) := fun h => by
      rcases List.mem_cons.mp h with h1 | h2; exact absurd (congrArg Fin.val h1) (by dsimp only [vu, vv]; omega); cases h2
    have hF'ord : F'.order + 1 = m + 3 := by
      have h1 := delVerts_order (DmGraph m) [vv] (nodup_singleton vv)
      have h2 : (DmGraph m).order = m + 3 := List.length_finRange
      dsimp only [F']; simp only [List.length_cons, List.length_nil] at h1; omega
    have hF'c2p : IsC2P F' ⟨va, hva_not⟩ := fun ⟨x, hx⟩ => by
      have hx2 : x.val ≠ 2 := fun h => hx ((show x = vv from Fin.ext h) ▸ List.Mem.head _)
      by_cases hx0 : x.val = 0
      · exact Or.inl (Subtype.ext (Fin.ext hx0))
      · by_cases hx3 : 3 ≤ x.val
        · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨show 0 < 2 by decide, hx3⟩))))
        · have hx1 : x.val < 2 := by omega
          have hg1n : (⟨3, by omega⟩ : Fin (m + 3)) ∉ ([vv] : List (Fin (m + 3))) := fun h => by
            rcases List.mem_cons.mp h with h1 | h2; exact absurd (congrArg Fin.val h1) (by dsimp only [vv]; omega); cases h2
          have hg2n : (⟨4, by omega⟩ : Fin (m + 3)) ∉ ([vv] : List (Fin (m + 3))) := fun h => by
            rcases List.mem_cons.mp h with h1 | h2; exact absurd (congrArg Fin.val h1) (by dsimp only [vv]; omega); cases h2
          exact Or.inr (Or.inr ⟨⟨⟨3, by omega⟩, hg1n⟩, ⟨⟨4, by omega⟩, hg2n⟩,
            fun h => by have := congrArg (fun z => z.val.val) h; dsimp only at this; omega,
            Or.inr (Or.inr (Or.inl ⟨hx1, show 3 ≤ 3 by decide⟩)), Or.inr (Or.inr (Or.inr ⟨show 0 < 2 by decide, show 3 ≤ 3 by decide⟩)),
            Or.inr (Or.inr (Or.inl ⟨hx1, show 3 ≤ 4 by decide⟩)), Or.inr (Or.inr (Or.inr ⟨show 0 < 2 by decide, show 3 ≤ 4 by decide⟩))⟩)
    -- Mass of `C1` on `F'` is `mass C - ceilHalfMass (rowFibre C vv) ≥ (m + 2) * q`!
    have hF'_m : F'.order * q ≤ mass (Cart F' H) (fun p => C1 (p.1.val, p.2)) := by
      have hpart0 := mass_cart_delVerts (DmGraph m) H [vv] (nodup_singleton vv) C
      simp only [total_cons, total_nil, Nat.add_zero] at hpart0
      have hdiff : mass (Cart F' H) (fun p => C1 (p.1.val, p.2)) =
          mass (Cart F' H) (fun p => C (p.1.val, p.2)) + pairSum H (rowFibre C vv) := by
        rw [mass_cart_eq_sum_rows, mass_cart_eq_sum_rows]
        have h1 : total F'.verts (fun x => mass H (rowFibre (fun p : {v : Fin (m + 3) // v ∉ [vv]} × W => C1 (p.1.val, p.2)) x)) =
            total F'.verts (fun x => mass H (rowFibre (fun p : {v : Fin (m + 3) // v ∉ [vv]} × W => C (p.1.val, p.2)) x) +
              if x = ⟨vu, hvu_not⟩ then pairSum H (rowFibre C vv) else 0) :=
          total_congr (fun x _ => by
            have hxv : x.val ≠ vv := fun h => x.property (by rw [h]; exact List.Mem.head _)
            by_cases hxu : x = (⟨vu, hvu_not⟩ : {v : Fin (m + 3) // v ∉ [vv]})
            · subst hxu; simp only [↓reduceIte]
              have heq : rowFibre (fun p : {v : Fin (m + 3) // v ∉ [vv]} × W => C1 (p.1.val, p.2)) ⟨vu, hvu_not⟩ =
                  addBoard (rowFibre C vu) (halfBoard (rowFibre C vv)) := funext hC1_u
              rw [heq, mass_add, mass_halfBoard]; rfl
            · have hne : x.val ≠ vu := fun h => hxu (Subtype.ext h)
              simp only [hxu, ↓reduceIte, Nat.add_zero]
              congr 1; funext w; exact hC1_o x.val w hxv hne)
        rw [h1, total_add, total_ite_eq F'.nodup (F'.complete ⟨vu, hvu_not⟩)]
      have hm_v := mass_eq_two_pairSum_add_odd H (rowFibre C vv)
      have hc_v := ceilHalfMass_eq_pairSum_add_odd H (rowFibre C vv)
      have hmax_ge : (m + 2) * q + 2 * q ≤ max 8 (m + 4) * q := by
        have h1 : m + 4 ≤ max 8 (m + 4) := Nat.le_max_right 8 (m + 4)
        have h2 := Nat.mul_le_mul_right q h1
        have h3 : (m + 4) * q = (m + 2) * q + 2 * q := by rw [← Nat.add_mul]
        omega
      have hF'eq : F'.order = m + 2 := by omega
      rw [hF'eq]; dsimp only [F'] at hdiff ⊢; omega
    have hwin := thm_C2P_odd2pp F'.order F' ⟨va, hva_not⟩ (Nat.le_refl _) hF'c2p H hHconn b q hHup hHodd _ hF'_m
    rcases delivers_lift_delVerts (DmGraph m) H [vv] va hva_not b 1 C1 hwin with ⟨Ef, hrEf, hEfb⟩
    exact ⟨Ef, reach_trans hr1 hrEf, hEfb⟩
  · -- Step 2: `ceilHalfMass H (rowFibre C vv) ≥ 2 * q + 1`!
    -- Therefore `vv` can independently deliver `2` pebbles to `(vu, b)` → `1` pebble to ANY gate `(g, b)`!
    have hvv_deliver_gate : ∀ (g : Fin (m + 3)), 3 ≤ g.val →
        mass H (rowFibre C g) ≥ q → Delivers (Cart (DmGraph m) H) C (va, b) 1 := by
      intro g hg hmg
      have eug : (DmGraph m).adj vu g := Or.inr (Or.inr (Or.inl ⟨show 1 < 2 by decide, hg⟩))
      have ega : (DmGraph m).adj g va := Or.inr (Or.inr (Or.inr ⟨show 0 < 2 by decide, hg⟩))
      -- Push `q` pairs from `vv → vu` (`pairSum vv ≥ q + 1`) leaving `ceilHalfMass (vv') ≥ q + 1`!
      have hodd_v : oddCount H (rowFibre C vv) ≤ q := Nat.le_trans (oddCount_le_order H _) hord
      have hps_v := ceilHalfMass_eq_pairSum_add_odd H (rowFibre C vv)
      have hq_le : q ≤ mass H (halfBoard (rowFibre C vv)) := by rw [mass_halfBoard]; omega
      rcases trim_board H (halfBoard (rowFibre C vv)) q hq_le with ⟨Av, hAv_le, hAv_m⟩
      have h2Av : ∀ w, 2 * Av w ≤ C (vv, w) := fun w => by have := hAv_le w; unfold halfBoard rowFibre at this; omega
      rcases reach_push_fibre_sub (DmGraph m) H evu C Av h2Av with ⟨C1, hr1, hC1_v, hC1_u, hC1_o⟩
      have hce_v' : q + 1 ≤ ceilHalfMass H (rowFibre C1 vv) := by
        have heq : rowFibre C1 vv = fun w => rowFibre C vv w - 2 * Av w := funext hC1_v
        rw [heq]; have := ceilHalfMass_sub_two_mul H (rowFibre C vv) Av h2Av; omega
      rcases delivers_push_across_edge (DmGraph m) H evu b C1 1 (oddTPP2_of_ceilHalf hHodd hce_v') with ⟨C2, hr2, hC2_ub, hC2_o⟩
      -- Now `Av` on `vu` has mass `q` → delivers `1` to `(vu, b)` (making `2` at `(vu, b)` → `1` at `(g, b)`)!
      have hC2_split : leBoard (addBoard (fun p => if p.1 = vu then Av p.2 else 0)
          (addBoard (single (vu, b) 1) (fun p => if p.1 = g then rowFibre C g p.2 else 0))) C2 := fun p => by
        unfold addBoard single; rcases p with ⟨x, w⟩
        by_cases hxu : x = vu
        · subst x
          have hne_ug : vu ≠ g := fun h => by have := congrArg Fin.val h; dsimp only [vu] at this; omega
          simp only [hne_ug, ↓reduceIte, Nat.add_zero]
          by_cases hw : w = b
          · subst w; simp only [↓reduceIte]; rw [hC2_ub, hC1_u b]; omega
          · have hne : (vu, w) ≠ (vu, b) := fun h => hw (congrArg Prod.snd h)
            simp only [hne, ↓reduceIte, Nat.add_zero]
            rw [hC2_o vu w (by intro h; have := congrArg Fin.val h; dsimp only [vu, vv] at this; omega) hne, hC1_u w]; omega
        · by_cases hxg : x = g
          · subst x
            have hne_gv : g ≠ vv := fun h => by have := congrArg Fin.val h; dsimp only [vv] at this; omega
            have hne_gu : g ≠ vu := hxu
            have hne : (g, w) ≠ (vu, b) := fun h => hxu (congrArg Prod.fst h)
            simp only [hxu, hne, ↓reduceIte, Nat.zero_add]
            rw [hC2_o g w hne_gv hne, hC1_o g w hne_gv hne_gu]; exact Nat.le_refl _
          · have hne : (x, w) ≠ (vu, b) := fun h => hxu (congrArg Prod.fst h)
            simp only [hxu, hxg, hne, ↓reduceIte, Nat.zero_add]; exact Nat.zero_le _
      rcases delivers_lift_fibre_right (DmGraph m) H vu b 1 (fun p => if p.1 = vu then Av p.2 else 0)
        (by change Delivers H (fun w => if vu = vu then Av w else 0) b 1
            have heq : (fun w => if vu = vu then Av w else 0) = Av := funext (fun _ => by simp)
            rw [heq]; exact hHup Av (by omega)) with ⟨Eu, hrEu, hEub⟩
      rcases delivers_lift_fibre_right (DmGraph m) H g b 1 (fun p => if p.1 = g then rowFibre C g p.2 else 0)
        (by change Delivers H (fun w => if g = g then rowFibre C g w else 0) b 1
            have heq : (fun w => if g = g then rowFibre C g w else 0) = rowFibre C g := funext (fun _ => by simp)
            rw [heq]; exact hHup (rowFibre C g) hmg) with ⟨Eg, hrEg, hEgb⟩
      have hcomb := reach_add (Cart (DmGraph m) H) hrEu (reach_add_left (Cart (DmGraph m) H) (single (vu, b) 1) hrEg)
      rcases reach_mono (Cart (DmGraph m) H) hC2_split hcomb with ⟨C3, hr3, hC3⟩
      -- `C3` has `≥ 2` at `(vu, b)` AND `≥ 1` at `(g, b)` → `vu → g → va` wins!
      have h3u : 2 ≤ C3 (vu, b) := by have := hC3 (vu, b); unfold addBoard single at this; simp at this; omega
      have h3g : 1 ≤ C3 (g, b) := by
        have := hC3 (g, b); unfold addBoard single at this
        have hne : (g, b) ≠ (vu, b) := fun h => by have := congrArg (fun p => p.1.val) h; dsimp only [vu] at this; omega
        simp [hne] at this; omega
      have hne_ug : (vu, b) ≠ (g, b) := fun h => by have := congrArg (fun p => p.1.val) h; dsimp only [vu] at this; omega
      let C4 : Board (Fin (m + 3) × W) := fun p =>
        if p = (vu, b) then C3 (vu, b) - 2 else if p = (g, b) then C3 (g, b) + 1 else C3 p
      have hst4 : Step (Cart (DmGraph m) H) C3 C4 :=
        ⟨(vu, b), (g, b), Or.inr ⟨rfl, eug⟩, h3u, by simp [C4]; omega, by simp [C4, Ne.symm hne_ug],
         fun p h1 h2 => by simp [C4, h1, h2]⟩
      have hle4 : leBoard (single (g, b) 2) C4 := fun p => by
        unfold single; split
        · next h => subst h; dsimp only [C4]; simp [Ne.symm hne_ug]; omega
        · exact Nat.zero_le _
      rcases reach_mono (Cart (DmGraph m) H) hle4
        (reach_edge_push (Cart (DmGraph m) H) (Or.inr ⟨rfl, ega⟩ : (Cart (DmGraph m) H).adj (g, b) (va, b)) 1) with ⟨Ef, hrEf, hEf⟩
      exact ⟨Ef, reach_trans (reach_trans (reach_trans hr1 hr2) (reach_trans hr3 (.tail (.refl C3) hst4))) hrEf,
        by have := hEf (va, b); simp [single] at this; exact this⟩
    -- Check if ANY gate has mass `≥ q`!
    by_cases hgate_q : ∃ g : Fin (m + 3), 3 ≤ g.val ∧ q ≤ mass H (rowFibre C g)
    · rcases hgate_q with ⟨g, hg, hmg⟩
      exact hvv_deliver_gate g hg hmg
    · -- ALL `m` gates have mass `< q`! Pick a gate `g₁` of MAXIMUM mass among `gates := verts.filter (3 ≤ val)`!
      let gates := (DmGraph m).verts.filter (fun g => decide (3 ≤ g.val))
      have hgates_nd : gates.Nodup := nodup_filter _ (DmGraph m).nodup
      have hgates_ne : gates ≠ [] := by
        have hmem : (⟨3, by omega⟩ : Fin (m + 3)) ∈ gates :=
          List.mem_filter.mpr ⟨(DmGraph m).complete _, decide_eq_true (show 3 ≤ 3 by decide)⟩
        intro h; rw [h] at hmem; cases hmem
      have hex_max : ∀ l : List (Fin (m + 3)), l ≠ [] →
          ∃ g ∈ l, ∀ x ∈ l, mass H (rowFibre C x) ≤ mass H (rowFibre C g) := by
        intro l; induction l with
        | nil => intro h; exact absurd rfl h
        | cons x rest ih =>
          intro _
          cases rest with
          | nil => exact ⟨x, List.Mem.head _, fun y hy => by rcases List.mem_cons.mp hy with rfl | hc; exact Nat.le_refl _; cases hc⟩
          | cons y ys =>
            rcases ih (by intro h; cases h) with ⟨g, hg, hmax⟩
            by_cases hle : mass H (rowFibre C x) ≤ mass H (rowFibre C g)
            · exact ⟨g, List.Mem.tail x hg, fun z hz => by
                rcases List.mem_cons.mp hz with rfl | hz'; exact hle; exact hmax z hz'⟩
            · exact ⟨x, List.Mem.head _, fun z hz => by
                rcases List.mem_cons.mp hz with rfl | hz'; exact Nat.le_refl _; exact Nat.le_trans (hmax z hz') (by omega)⟩
      rcases hex_max gates hgates_ne with ⟨g₁, hg1_mem, hg1_max⟩
      have hg1_3 : 3 ≤ g₁.val := of_decide_eq_true (List.mem_filter.mp hg1_mem).2
      have hg1_lt : mass H (rowFibre C g₁) < q := by
        by_cases h : mass H (rowFibre C g₁) < q; exact h; exact absurd ⟨g₁, hg1_3, by omega⟩ hgate_q
      have eug1 : (DmGraph m).adj vu g₁ := Or.inr (Or.inr (Or.inl ⟨show 1 < 2 by decide, hg1_3⟩))
      have eg1a : (DmGraph m).adj g₁ va := Or.inr (Or.inr (Or.inr ⟨show 0 < 2 by decide, hg1_3⟩))
      -- Bound `(I_2)` (domino push `vv → vu → g₁`): `2 * mass C_{g₁} + mass C_u + ceilHalfMass C_v ≤ 4 * q`!
      by_cases hI2 : 4 * q + 1 ≤ 2 * mass H (rowFibre C g₁) + mass H (rowFibre C vu) + ceilHalfMass H (rowFibre C vv)
      · -- Execute the exact 10-line domino push!
        let d := q - mass H (rowFibre C g₁)
        let t := (3 * q - 2 * mass H (rowFibre C g₁)) - mass H (rowFibre C vu)
        have hodd_v : oddCount H (rowFibre C vv) ≤ q := Nat.le_trans (oddCount_le_order H _) hord
        have hps_v := ceilHalfMass_eq_pairSum_add_odd H (rowFibre C vv)
        have ht_le : t ≤ mass H (halfBoard (rowFibre C vv)) := by rw [mass_halfBoard]; dsimp only [t]; omega
        rcases trim_board H (halfBoard (rowFibre C vv)) t ht_le with ⟨Av, hAv_le, hAv_m⟩
        have h2Av : ∀ w, 2 * Av w ≤ C (vv, w) := fun w => by have := hAv_le w; unfold halfBoard rowFibre at this; omega
        rcases reach_push_fibre_sub (DmGraph m) H evu C Av h2Av with ⟨C1, hr1, hC1_v, hC1_u, hC1_o⟩
        have hce_v' : q + 1 ≤ ceilHalfMass H (rowFibre C1 vv) := by
          have heq : rowFibre C1 vv = fun w => rowFibre C vv w - 2 * Av w := funext hC1_v
          rw [heq]; have := ceilHalfMass_sub_two_mul H (rowFibre C vv) Av h2Av; dsimp only [t] at hAv_m; omega
        -- Now push `d` pairs from `C1_u` to `g₁`!
        have hC1_um : mass H (rowFibre C1 vu) = mass H (rowFibre C vu) + t := by
          have heq : rowFibre C1 vu = addBoard (rowFibre C vu) Av := funext hC1_u
          rw [heq, mass_add, hAv_m]
        have hodd_u1 : oddCount H (rowFibre C1 vu) ≤ q := Nat.le_trans (oddCount_le_order H _) hord
        have hsp_u1 := mass_eq_two_pairSum_add_odd H (rowFibre C1 vu)
        have hd_le : d ≤ mass H (halfBoard (rowFibre C1 vu)) := by rw [mass_halfBoard]; dsimp only [d, t] at hC1_um ⊢; omega
        rcases trim_board H (halfBoard (rowFibre C1 vu)) d hd_le with ⟨Au, hAu_le, hAu_m⟩
        have h2Au : ∀ w, 2 * Au w ≤ C1 (vu, w) := fun w => by have := hAu_le w; unfold halfBoard rowFibre at this; omega
        rcases reach_push_fibre_sub (DmGraph m) H eug1 C1 Au h2Au with ⟨C2, hr2, hC2_u, hC2_g, hC2_o⟩
        -- Now `C2` has: `ceilHalfMass(vv) ≥ q + 1`, `mass(vu) ≥ q`, `mass(g₁) = q`!
        have hC2_v_eq : rowFibre C2 vv = rowFibre C1 vv := funext (fun w =>
          hC2_o vv w (by intro h; have := congrArg Fin.val h; dsimp only [vu, vv] at this; omega)
                     (fun h => by have := congrArg Fin.val h; dsimp only [vv] at this; omega))
        have hC2_um : q ≤ mass H (rowFibre C2 vu) := by
          have heq : rowFibre C2 vu = fun w => rowFibre C1 vu w - 2 * Au w := funext hC2_u
          rw [heq]; have := mass_sub_two_mul H (rowFibre C1 vu) Au h2Au; dsimp only [d, t] at hAu_m hC1_um ⊢; omega
        have hC2_gm : mass H (rowFibre C2 g₁) = q := by
          have hC1_g : rowFibre C1 g₁ = rowFibre C g₁ := funext (fun w =>
            hC1_o g₁ w (fun h => by have := congrArg Fin.val h; dsimp only [vv] at this; omega)
                       (fun h => by have := congrArg Fin.val h; dsimp only [vu] at this; omega))
          have heq : rowFibre C2 g₁ = addBoard (rowFibre C g₁) Au := funext (fun w => by
            change C2 (g₁, w) = C (g₁, w) + Au w
            rw [hC2_g w, show C1 (g₁, w) = C (g₁, w) from congrFun hC1_g w])
          rw [heq, mass_add, hAu_m]; dsimp only [d]; omega
        -- Deliver `1` from `vv → (vu, b)`, `1` from `vu → (vu, b)` (making 2 → `1` at `(g₁, b)`), and `1` from `g₁ → (g₁, b)` → `1` at `(va, b)`!
        rcases delivers_push_across_edge (DmGraph m) H evu b C2 1
          (oddTPP2_of_ceilHalf hHodd (by change q + 1 ≤ ceilHalfMass H (rowFibre C2 vv); rw [hC2_v_eq]; exact hce_v')) with ⟨C3, hr3, hC3_ub, hC3_o⟩
        have hC3_split : leBoard (addBoard (fun p => if p.1 = vu then rowFibre C2 vu p.2 else 0)
            (addBoard (single (vu, b) 1) (fun p => if p.1 = g₁ then rowFibre C2 g₁ p.2 else 0))) C3 := fun p => by
          unfold addBoard single; rcases p with ⟨x, w⟩
          by_cases hxu : x = vu
          · subst x
            have hne_ug : vu ≠ g₁ := fun h => by have := congrArg Fin.val h; dsimp only [vu] at this; omega
            simp only [hne_ug, ↓reduceIte, Nat.add_zero]
            by_cases hw : w = b
            · subst w; simp only [↓reduceIte]; rw [hC3_ub]; exact Nat.le_refl _
            · have hne : (vu, w) ≠ (vu, b) := fun h => hw (congrArg Prod.snd h)
              simp only [hne, ↓reduceIte, Nat.add_zero]
              rw [hC3_o vu w (by intro h; have := congrArg Fin.val h; dsimp only [vu, vv] at this; omega) hne]; exact Nat.le_refl _
          · by_cases hxg : x = g₁
            · subst x
              have hne_gv : g₁ ≠ vv := fun h => by have := congrArg Fin.val h; dsimp only [vv] at this; omega
              have hne : (g₁, w) ≠ (vu, b) := fun h => hxu (congrArg Prod.fst h)
              simp only [hxu, hne, ↓reduceIte, Nat.zero_add]
              rw [hC3_o g₁ w hne_gv hne]; exact Nat.le_refl _
            · have hne : (x, w) ≠ (vu, b) := fun h => hxu (congrArg Prod.fst h)
              simp only [hxu, hxg, hne, ↓reduceIte, Nat.zero_add]; exact Nat.zero_le _
        rcases delivers_lift_fibre_right (DmGraph m) H vu b 1 (fun p => if p.1 = vu then rowFibre C2 vu p.2 else 0)
          (by change Delivers H (fun w => if vu = vu then rowFibre C2 vu w else 0) b 1
              have heq : (fun w => if vu = vu then rowFibre C2 vu w else 0) = rowFibre C2 vu := funext (fun _ => by simp)
              rw [heq]; exact hHup (rowFibre C2 vu) hC2_um) with ⟨Eu, hrEu, hEub⟩
        rcases delivers_lift_fibre_right (DmGraph m) H g₁ b 1 (fun p => if p.1 = g₁ then rowFibre C2 g₁ p.2 else 0)
          (by change Delivers H (fun w => if g₁ = g₁ then rowFibre C2 g₁ w else 0) b 1
              have heq : (fun w => if g₁ = g₁ then rowFibre C2 g₁ w else 0) = rowFibre C2 g₁ := funext (fun _ => by simp)
              rw [heq]; exact hHup (rowFibre C2 g₁) (by omega)) with ⟨Eg, hrEg, hEgb⟩
        have hcomb := reach_add (Cart (DmGraph m) H) hrEu (reach_add_left (Cart (DmGraph m) H) (single (vu, b) 1) hrEg)
        rcases reach_mono (Cart (DmGraph m) H) hC3_split hcomb with ⟨C4, hr4, hC4⟩
        have h4u : 2 ≤ C4 (vu, b) := by have := hC4 (vu, b); unfold addBoard single at this; simp at this; omega
        have h4g : 1 ≤ C4 (g₁, b) := by
          have := hC4 (g₁, b); unfold addBoard single at this
          have hne : (g₁, b) ≠ (vu, b) := fun h => by have := congrArg (fun p => p.1.val) h; dsimp only [vu] at this; omega
          simp [hne] at this; omega
        have hne_ug : (vu, b) ≠ (g₁, b) := fun h => by have := congrArg (fun p => p.1.val) h; dsimp only [vu] at this; omega
        let C5 : Board (Fin (m + 3) × W) := fun p =>
          if p = (vu, b) then C4 (vu, b) - 2 else if p = (g₁, b) then C4 (g₁, b) + 1 else C4 p
        have hst5 : Step (Cart (DmGraph m) H) C4 C5 :=
          ⟨(vu, b), (g₁, b), Or.inr ⟨rfl, eug1⟩, h4u, by simp [C5]; omega, by simp [C5, Ne.symm hne_ug],
           fun p h1 h2 => by simp [C5, h1, h2]⟩
        have hle5 : leBoard (single (g₁, b) 2) C5 := fun p => by
          unfold single; split
          · next h => subst h; dsimp only [C5]; simp [Ne.symm hne_ug]; omega
          · exact Nat.zero_le _
        rcases reach_mono (Cart (DmGraph m) H) hle5
          (reach_edge_push (Cart (DmGraph m) H) (Or.inr ⟨rfl, eg1a⟩ : (Cart (DmGraph m) H).adj (g₁, b) (va, b)) 1) with ⟨Ef, hrEf, hEf⟩
        exact ⟨Ef, reach_trans (reach_trans (reach_trans hr1 hr2) (reach_trans hr3 (reach_trans hr4 (.tail (.refl C4) hst5)))) hrEf,
          by have := hEf (va, b); simp [single] at this; exact this⟩
      · -- Sweep `vv → vu`, forming `X_1 = C_u + ⌊C_v / 2⌋`, then check `(I_1)` and `(0)`!
        rcases reach_push_fibre_sub (DmGraph m) H evu C (halfBoard (rowFibre C vv))
          (fun w => by unfold halfBoard rowFibre; omega) with ⟨D1, hr1, _, hD1_u, hD1_o⟩
        have hD1_g1 : rowFibre D1 g₁ = rowFibre C g₁ := funext (fun w =>
          hD1_o g₁ w (fun h => by have := congrArg Fin.val h; dsimp only [vv] at this; omega)
                     (fun h => by have := congrArg Fin.val h; dsimp only [vu] at this; omega))
        have hD1_a : rowFibre D1 va = rowFibre C va := funext (fun w =>
          hD1_o va w (fun h => by have := congrArg Fin.val h; dsimp only [va, vv] at this; omega)
                     (fun h => by have := congrArg Fin.val h; dsimp only [va, vu] at this; omega))
        by_cases hI1 : 2 * q + 1 ≤ mass H (rowFibre C g₁) + ceilHalfMass H (rowFibre D1 vu)
        · rcases partial_push_win_2step (DmGraph m) H hHconn b q hHup hHodd eug1 eg1a D1
            (by rw [hD1_g1]; exact hg1_lt) (by rw [hD1_g1]; exact hI1) with ⟨Ef, hrEf, hEfb⟩
          exact ⟨Ef, reach_trans hr1 hrEf, hEfb⟩
        · -- Slide-and-relay `(0)`: push `⌊X_1 / 2⌋` from `vu → g₁`, then sweep ALL gates into `va`!
          rcases reach_push_fibre_sub (DmGraph m) H eug1 D1 (halfBoard (rowFibre D1 vu))
            (fun w => by unfold halfBoard rowFibre; omega) with ⟨D2, hr2, _, hD2_g1, hD2_o⟩
          by_cases hg1_big : q + 1 ≤ ceilHalfMass H (rowFibre D2 g₁)
          · rcases neighbor_odd2pp_win (DmGraph m) H b q hHodd eg1a D2 hg1_big with ⟨Ef, hrEf, hEfb⟩
            exact ⟨Ef, reach_trans (reach_trans hr1 hr2) hrEf, hEfb⟩
          · rcases reach_sweep_list_to_root (DmGraph m) H va gates hgates_nd
              (fun g hg => Or.inr (Or.inr (Or.inr ⟨show 0 < 2 by decide, of_decide_eq_true (List.mem_filter.mp hg).2⟩))) D2 with ⟨D3, hr3, hD3_am, _⟩
            by_cases ha_win : q ≤ mass H (rowFibre D3 va)
            · rcases delivers_lift_fibre_right (DmGraph m) H va b 1 D3 (hHup (rowFibre D3 va) ha_win) with ⟨Ef, hrEf, hEfb⟩
              exact ⟨Ef, reach_trans (reach_trans (reach_trans hr1 hr2) hr3) hrEf, hEfb⟩
            · -- Sum `(0) + (I_1) + (I_2)` to contradict `mass C ≥ max 8 (m + 4) * q`!
              exfalso
              have hD2_a : rowFibre D2 va = rowFibre C va := funext (fun w => by
                change D2 (va, w) = C (va, w)
                rw [hD2_o va w (fun h => by have := congrArg Fin.val h; dsimp only [va, vu] at this; omega)
                               (fun h => by have := congrArg Fin.val h; dsimp only [va] at this; omega),
                    hD1_o va w (fun h => by have := congrArg Fin.val h; dsimp only [va, vv] at this; omega)
                               (fun h => by have := congrArg Fin.val h; dsimp only [va, vu] at this; omega)])
              have hD2_g1m : mass H (rowFibre D2 g₁) = mass H (rowFibre C g₁) + pairSum H (rowFibre D1 vu) := by
                have heq : rowFibre D2 g₁ = addBoard (rowFibre C g₁) (halfBoard (rowFibre D1 vu)) := funext (fun w => by
                  change D2 (g₁, w) = C (g₁, w) + halfBoard (rowFibre D1 vu) w
                  rw [hD2_g1 w, show D1 (g₁, w) = C (g₁, w) from congrFun hD1_g1 w])
                rw [heq, mass_add, mass_halfBoard]
              have hD1_um : mass H (rowFibre D1 vu) = mass H (rowFibre C vu) + pairSum H (rowFibre C vv) := by
                have heq : rowFibre D1 vu = addBoard (rowFibre C vu) (halfBoard (rowFibre C vv)) := funext hD1_u
                rw [heq, mass_add, mass_halfBoard]
              have hps_D2g1 : pairSum H (rowFibre D2 g₁) ≤ total gates (fun g => pairSum H (rowFibre D2 g)) :=
                le_total_of_mem (f := fun g => pairSum H (rowFibre D2 g)) hg1_mem
              have hsp_g1 := mass_eq_two_pairSum_add_odd H (rowFibre D2 g₁)
              have hce_g1 := ceilHalfMass_eq_pairSum_add_odd H (rowFibre D2 g₁)
              have hsp_X1 := mass_eq_two_pairSum_add_odd H (rowFibre D1 vu)
              have hce_X1 := ceilHalfMass_eq_pairSum_add_odd H (rowFibre D1 vu)
              have hsp_v := mass_eq_two_pairSum_add_odd H (rowFibre C vv)
              have hce_v := ceilHalfMass_eq_pairSum_add_odd H (rowFibre C vv)
              have h3nd : ([va, vu, vv] : List (Fin (m + 3))).Nodup := by
                rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
                refine ⟨fun h => ?_, fun h => ?_, (fun h => by cases h), List.nodup_nil⟩
                · rcases List.mem_cons.mp h with h1 | h2
                  · have := congrArg Fin.val h1; dsimp only [va, vu] at this; omega
                  · rcases List.mem_cons.mp h2 with h3 | h4
                    · have := congrArg Fin.val h3; dsimp only [va, vv] at this; omega
                    · cases h4
                · rcases List.mem_cons.mp h with h1 | h2
                  · have := congrArg Fin.val h1; dsimp only [vu, vv] at this; omega
                  · cases h2
              -- Bound `total gates (fun g => mass H (rowFibre C g))`:
              -- `gates` has length `m`, contains `g₁`, and every `g ∈ gates` has `mass ≤ mass C_{g₁}` AND `mass < q`!
              have hgates_len : gates.length = m := by
                have h1 : (delVerts (DmGraph m) [va, vu, vv]).order + 3 = (DmGraph m).order :=
                  delVerts_order (DmGraph m) [va, vu, vv] h3nd
                have h2 : (DmGraph m).order = m + 3 := List.length_finRange
                have h3 : gates = (DmGraph m).verts.filter (fun g => decide (g ∉ ([va, vu, vv] : List (Fin (m + 3))))) := by
                  have haux : ∀ l : List (Fin (m + 3)),
                      l.filter (fun g => decide (3 ≤ g.val)) =
                      l.filter (fun g => decide (g ∉ ([va, vu, vv] : List (Fin (m + 3))))) := by
                    intro l; induction l with
                    | nil => rfl
                    | cons x xs ih =>
                      have hiff : (3 ≤ x.val) ↔ (x ∉ ([va, vu, vv] : List (Fin (m + 3)))) := by
                        constructor
                        · intro h3 hm'; rcases List.mem_cons.mp hm' with rfl | h1
                          · dsimp only [va] at h3; omega
                          · rcases List.mem_cons.mp h1 with rfl | h2
                            · dsimp only [vu] at h3; omega
                            · rcases List.mem_cons.mp h2 with rfl | h4
                              · dsimp only [vv] at h3; omega
                              · cases h4
                        · intro hn
                          have h0 : x.val ≠ 0 := fun h => hn ((show x = va from Fin.ext h) ▸ List.Mem.head _)
                          have h1 : x.val ≠ 1 := fun h => hn (List.Mem.tail _ ((show x = vu from Fin.ext h) ▸ List.Mem.head _))
                          have h2 : x.val ≠ 2 := fun h => hn (List.Mem.tail _ (List.Mem.tail _ ((show x = vv from Fin.ext h) ▸ List.Mem.head _)))
                          omega
                      have hdec : decide (3 ≤ x.val) = decide (x ∉ ([va, vu, vv] : List (Fin (m + 3)))) := by
                        by_cases h : 3 ≤ x.val
                        · rw [decide_eq_true h, decide_eq_true (hiff.mp h)]
                        · rw [decide_eq_false h, decide_eq_false (fun h' => h (hiff.mpr h'))]
                      simp only [List.filter_cons, hdec, ih]
                  exact haux (DmGraph m).verts
                rw [h2] at h1; unfold Graph.order delVerts at h1
                rw [List.length_map, List.length_attach, ← h3] at h1; omega
              -- Split `mass C` into `va, vu, vv` + `gates`!
              have hmass_split : mass (Cart (DmGraph m) H) C =
                  mass H (rowFibre C va) + mass H (rowFibre C vu) + mass H (rowFibre C vv) +
                  total gates (fun g => mass H (rowFibre C g)) := by
                have hpart := mass_cart_delVerts (DmGraph m) H [va, vu, vv] h3nd C
                simp only [total_cons, total_nil, Nat.add_zero] at hpart
                have hdel_eq : mass (Cart (delVerts (DmGraph m) [va, vu, vv]) H) (fun p => C (p.1.val, p.2)) =
                    total gates (fun g => mass H (rowFibre C g)) := by
                  rw [mass_cart_eq_sum_rows]
                  change total (delVerts (DmGraph m) [va, vu, vv]).verts (fun x => mass H (rowFibre C x.val)) = _
                  unfold delVerts
                  have haux : ∀ (l : List (Fin (m + 3))) (h : ∀ x ∈ l, x ∉ ([va, vu, vv] : List (Fin (m + 3)))),
                      total (l.attach.map (fun ⟨v, hv⟩ => (⟨v, h v hv⟩ : {v : Fin (m + 3) // v ∉ [va, vu, vv]})))
                        (fun x => mass H (rowFibre C x.val)) = total l (fun g => mass H (rowFibre C g)) := by
                    intro l h; induction l with
                    | nil => rfl
                    | cons x xs ih =>
                      rw [List.attach_cons, List.map_cons, total_cons, total_cons, List.map_map]
                      congr 1; exact ih (fun y hy => h y (List.Mem.tail x hy))
                  rw [haux]
                  congr 1
                  have hflt : ∀ l : List (Fin (m + 3)),
                      l.filter (fun g => decide (g ∉ ([va, vu, vv] : List (Fin (m + 3))))) =
                      l.filter (fun g => decide (3 ≤ g.val)) := by
                    intro l; induction l with
                    | nil => rfl
                    | cons x xs ih =>
                      have hiff : (x ∉ ([va, vu, vv] : List (Fin (m + 3)))) ↔ (3 ≤ x.val) := by
                        constructor
                        · intro hn
                          have h0 : x.val ≠ 0 := fun h => hn ((show x = va from Fin.ext h) ▸ List.Mem.head _)
                          have h1 : x.val ≠ 1 := fun h => hn (List.Mem.tail _ ((show x = vu from Fin.ext h) ▸ List.Mem.head _))
                          have h2 : x.val ≠ 2 := fun h => hn (List.Mem.tail _ (List.Mem.tail _ ((show x = vv from Fin.ext h) ▸ List.Mem.head _)))
                          omega
                        · intro h3 hm'; rcases List.mem_cons.mp hm' with rfl | h1
                          · dsimp only [va] at h3; omega
                          · rcases List.mem_cons.mp h1 with rfl | h2
                            · dsimp only [vu] at h3; omega
                            · rcases List.mem_cons.mp h2 with rfl | h4
                              · dsimp only [vv] at h3; omega
                              · cases h4
                      have hdec : decide (x ∉ ([va, vu, vv] : List (Fin (m + 3)))) = decide (3 ≤ x.val) := by
                        by_cases h : 3 ≤ x.val
                        · rw [decide_eq_true (hiff.mpr h), decide_eq_true h]
                        · rw [decide_eq_false (fun h' => h (hiff.mp h')), decide_eq_false h]
                      simp only [List.filter_cons, hdec, ih]
                  exact hflt (DmGraph m).verts
                rw [hdel_eq] at hpart; omega
              -- Bound `total gates (fun g => mass H (rowFibre C g)) ≤ 4 * mass C_{g₁} + (m - 4) * q`!
              have hgates_bd : total gates (fun g => mass H (rowFibre C g)) ≤
                  4 * mass H (rowFibre C g₁) + (m - 4) * q := by
                have h1 : total gates (fun g => mass H (rowFibre C g)) ≤ gates.length * mass H (rowFibre C g₁) := by
                  have := total_le_total (xs := gates) (f := fun g => mass H (rowFibre C g))
                    (g := fun _ => mass H (rowFibre C g₁)) hg1_max
                  rw [total_const] at this; exact this
                rw [hgates_len] at h1
                by_cases hm4 : m ≤ 4
                · have h2 : m * mass H (rowFibre C g₁) ≤ 4 * mass H (rowFibre C g₁) :=
                    Nat.mul_le_mul_right _ hm4
                  omega
                · have h2 : m * mass H (rowFibre C g₁) =
                      4 * mass H (rowFibre C g₁) + (m - 4) * mass H (rowFibre C g₁) := by
                    rw [← Nat.add_mul]; congr 1; omega
                  have h3 : (m - 4) * mass H (rowFibre C g₁) ≤ (m - 4) * q :=
                    Nat.mul_le_mul_left _ (by omega)
                  omega
              -- Sum `(0) + (I_1) + (I_2)`: `mass C_a + 4*mass C_{g₁} + 2*mass C_u + mass C_v ≤ 8*q - 1`!
              have hsum8 : mass H (rowFibre C va) + 4 * mass H (rowFibre C g₁) +
                  mass H (rowFibre C vu) + mass H (rowFibre C vv) ≤ 8 * q - 1 := by
                -- `(0)`: `mass C_a + pairSum D2_{g₁} ≤ q - 1` and `ceilHalfMass D2_{g₁} ≤ q`
                -- ⇒ `mass C_a + mass C_{g₁} + pairSum D1_u ≤ 2*q - 1`
                -- `(I_1)`: `mass C_{g₁} + ceilHalfMass D1_u ≤ 2*q`
                -- `(I_2)`: `2*mass C_{g₁} + mass C_u + ceilHalfMass C_v ≤ 4*q`
                have h0 : mass H (rowFibre C va) + mass H (rowFibre C g₁) + pairSum H (rowFibre D1 vu) ≤ 2 * q - 1 := by
                  rw [hD2_a] at hD3_am; omega
                omega
              have hmax_bd : 8 * q + (m - 4) * q ≤ max 8 (m + 4) * q := by
                by_cases hm4 : m ≤ 4
                · have : m - 4 = 0 := by omega
                  rw [this, Nat.zero_mul, Nat.add_zero]
                  exact Nat.mul_le_mul_right q (Nat.le_max_left 8 (m + 4))
                · rw [← Nat.add_mul]
                  have : 8 + (m - 4) = m + 4 := by omega
                  rw [this]; exact Nat.mul_le_mul_right q (Nat.le_max_right 8 (m + 4))
              omega

/-- Multi-step edge firing helper on `DmGraph 4` (`Fin 7`). -/
private def fireK7 (B : Board (Fin 7)) (u v : Fin 7) (k : Nat) : Board (Fin 7) :=
  fun w => if w = u then B u - 2 * k else if w = v then B v + k else B w

private theorem reach_fireK7 {u v : Fin 7} (hadj : (DmGraph 4).adj u v) (B : Board (Fin 7))
    (k : Nat) (hk : 2 * k ≤ B u) : Reach (DmGraph 4) B (fireK7 B u v k) := by
  have hne : u ≠ v := fun h => (DmGraph 4).irrefl v (h ▸ hadj)
  induction k generalizing B with
  | zero =>
    have heq : fireK7 B u v 0 = B := funext (fun w => by
      unfold fireK7; by_cases h1 : w = u; · subst h1; simp
      · by_cases h2 : w = v; · subst h2; simp [h1]
        · simp [h1, h2])
    rw [heq]; exact .refl B
  | succ m ih =>
    let B1 : Board (Fin 7) := fireK7 B u v 1
    have hst : Step (DmGraph 4) B B1 :=
      ⟨u, v, hadj, by omega, by simp [B1, fireK7]; omega,
       by simp [B1, fireK7, Ne.symm hne],
       fun w h1 h2 => by simp [B1, fireK7, h1, h2]⟩
    have hrec := ih B1 (by simp [B1, fireK7]; omega)
    have heq : fireK7 B1 u v m = fireK7 B u v (m + 1) := funext (fun w => by
      unfold B1 fireK7
      by_cases h1 : w = u
      · subst h1; simp only [↓reduceIte]; omega
      · by_cases h2 : w = v
        · subst h2; simp only [h1, ↓reduceIte]; omega
        · simp only [h1, h2, ↓reduceIte])
    rw [heq] at hrec; exact reach_head hst hrec

/-- Greedy 9-step routing on `D_4` (`DmGraph 4`, `Fin 7`) toward root `0`. -/
private theorem route_D4_0 (B : Board (Fin 7)) (s3 s4 s5 s6 : Nat)
    (hs : s3 + s4 + s5 + s6 ≤ (B 1 + B 2 / 2) / 2) :
    Delivers (DmGraph 4) B 0
      (B 0 + (B 3 + s3) / 2 + (B 4 + s4) / 2 + (B 5 + s5) / 2 + (B 6 + s6) / 2) := by
  have e21 : (DmGraph 4).adj 2 1 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have e13 : (DmGraph 4).adj 1 3 := Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩))
  have e14 : (DmGraph 4).adj 1 4 := Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩))
  have e15 : (DmGraph 4).adj 1 5 := Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩))
  have e16 : (DmGraph 4).adj 1 6 := Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩))
  have e30 : (DmGraph 4).adj 3 0 := Or.inr (Or.inr (Or.inr ⟨by decide, by decide⟩))
  have e40 : (DmGraph 4).adj 4 0 := Or.inr (Or.inr (Or.inr ⟨by decide, by decide⟩))
  have e50 : (DmGraph 4).adj 5 0 := Or.inr (Or.inr (Or.inr ⟨by decide, by decide⟩))
  have e60 : (DmGraph 4).adj 6 0 := Or.inr (Or.inr (Or.inr ⟨by decide, by decide⟩))
  let B1 := fireK7 B 2 1 (B 2 / 2)
  have r1 := reach_fireK7 e21 B (B 2 / 2) (by omega)
  let B2 := fireK7 B1 1 3 s3
  have r2 := reach_fireK7 e13 B1 s3 (by simp [B1, fireK7]; omega)
  let B3 := fireK7 B2 1 4 s4
  have r3 := reach_fireK7 e14 B2 s4 (by simp [B2, B1, fireK7]; omega)
  let B4 := fireK7 B3 1 5 s5
  have r4 := reach_fireK7 e15 B3 s5 (by simp [B3, B2, B1, fireK7]; omega)
  let B5 := fireK7 B4 1 6 s6
  have r5 := reach_fireK7 e16 B4 s6 (by simp [B4, B3, B2, B1, fireK7]; omega)
  let B6 := fireK7 B5 3 0 ((B 3 + s3) / 2)
  have r6 := reach_fireK7 e30 B5 ((B 3 + s3) / 2) (by simp [B5, B4, B3, B2, B1, fireK7]; omega)
  let B7 := fireK7 B6 4 0 ((B 4 + s4) / 2)
  have r7 := reach_fireK7 e40 B6 ((B 4 + s4) / 2) (by simp [B6, B5, B4, B3, B2, B1, fireK7]; omega)
  let B8 := fireK7 B7 5 0 ((B 5 + s5) / 2)
  have r8 := reach_fireK7 e50 B7 ((B 5 + s5) / 2) (by simp [B7, B6, B5, B4, B3, B2, B1, fireK7]; omega)
  let B9 := fireK7 B8 6 0 ((B 6 + s6) / 2)
  have r9 := reach_fireK7 e60 B8 ((B 6 + s6) / 2) (by simp [B8, B7, B6, B5, B4, B3, B2, B1, fireK7]; omega)
  refine ⟨B9, reach_trans r1 (reach_trans r2 (reach_trans r3 (reach_trans r4
    (reach_trans r5 (reach_trans r6 (reach_trans r7 (reach_trans r8 r9))))))), ?_⟩
  simp [B9, B8, B7, B6, B5, B4, B3, B2, B1, fireK7]

/-- Division-free greedy split on 4 gates (`r3, r4, r5, r6 ∈ {0, 1}`, budget `d`):
    allocating 1 pebble to up to `min d (r3 + r4 + r5 + r6)` odd gates and the rest to gate `3`
    delivers `min d (r3 + r4 + r5 + r6) + (d - min d (r3 + r4 + r5 + r6)) / 2`! -/
private theorem d4_greedy_split (r3 r4 r5 r6 d : Nat)
    (h3 : r3 ≤ 1) (h4 : r4 ≤ 1) (h5 : r5 ≤ 1) (h6 : r6 ≤ 1) :
    ∃ s3 s4 s5 s6 : Nat, s3 + s4 + s5 + s6 ≤ d ∧
      (r3 + s3) / 2 + (r4 + s4) / 2 + (r5 + s5) / 2 + (r6 + s6) / 2 ≥
        min d (r3 + r4 + r5 + r6) + (d - min d (r3 + r4 + r5 + r6)) / 2 := by
  let a3 := min d r3
  let a4 := min (d - a3) r4
  let a5 := min (d - a3 - a4) r5
  let a6 := min (d - a3 - a4 - a5) r6
  let rem := d - a3 - a4 - a5 - a6
  refine ⟨a3 + rem, a4, a5, a6, by dsimp only [a3, a4, a5, a6, rem]; omega, ?_⟩
  have ha3 : a3 = 0 ∨ a3 = 1 := by dsimp only [a3]; omega
  have ha4 : a4 = 0 ∨ a4 = 1 := by dsimp only [a4]; omega
  have ha5 : a5 = 0 ∨ a5 = 1 := by dsimp only [a5]; omega
  have ha6 : a6 = 0 ∨ a6 = 1 := by dsimp only [a6]; omega
  -- Case split on whether `d ≤ r3 + r4 + r5 + r6`:
  by_cases hd : d ≤ r3 + r4 + r5 + r6
  · have hrem : rem = 0 := by dsimp only [a3, a4, a5, a6, rem]; omega
    rw [hrem, Nat.add_zero]
    have hsum : a3 + a4 + a5 + a6 = d := by dsimp only [a3, a4, a5, a6]; omega
    have h3e : (r3 + a3) / 2 = a3 := by dsimp only [a3]; omega
    have h4e : (r4 + a4) / 2 = a4 := by dsimp only [a4]; omega
    have h5e : (r5 + a5) / 2 = a5 := by dsimp only [a5]; omega
    have h6e : (r6 + a6) / 2 = a6 := by dsimp only [a6]; omega
    omega
  · have h3e : a3 = r3 := by dsimp only [a3]; omega
    have h4e : a4 = r4 := by dsimp only [a4]; omega
    have h5e : a5 = r5 := by dsimp only [a5]; omega
    have h6e : a6 = r6 := by dsimp only [a6]; omega
    rw [h3e, h4e, h5e, h6e]
    have h3d : (r3 + (r3 + rem)) / 2 = r3 + rem / 2 := by omega
    have h4d : (r4 + r4) / 2 = r4 := by omega
    have h5d : (r5 + r5) / 2 = r5 := by omega
    have h6d : (r6 + r6) / 2 = r6 := by omega
    rw [h3d, h4d, h5d, h6d]; dsimp only [rem]; omega

private def phiD4 : Fin 7 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3
  | ⟨_ + 3, _⟩ => 1

private theorem phiD4_le_3 (v : Fin 7) : phiD4 v ≤ 3 := by
  rcases v with ⟨n, hn⟩
  match n with
  | 0 | 1 | 2 | _ + 3 => simp [phiD4]

private theorem phiD4_lip {u v : Fin 7} (hadj : (DmGraph 4).adj u v) : phiD4 u ≤ phiD4 v + 1 := by
  dsimp only [DmGraph] at hadj
  rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
  match u, v with
  | 0, 0 | 0, 1 | 0, 2 | 0, _ + 3
  | 1, 0 | 1, 1 | 1, 2 | 1, _ + 3
  | 2, 0 | 2, 1 | 2, 2 | 2, _ + 3
  | _ + 3, 0 | _ + 3, 1 | _ + 3, 2 | _ + 3, _ + 3 =>
    simp only [phiD4] at hadj ⊢; omega

/-- **`D_4` Factor Certification (`thm_D4_odd2pp`):**
    `D_4` (`DmGraph 4`, 7 vertices) has exact rooted price `8` at root `0` AND satisfies
    rooted odd-2PP at `8`! -/
theorem thm_D4_odd2pp :
    HasExactRootedPrice (DmGraph 4) 0 1 8 ∧ HasRootedOddTPP (DmGraph 4) 0 8 2 := by
  have hdel_bound : ∀ B : Board (Fin 7),
      let d := (B 1 + B 2 / 2) / 2
      let b' := B 3 % 2 + B 4 % 2 + B 5 % 2 + B 6 % 2
      let g := B 3 / 2 + B 4 / 2 + B 5 / 2 + B 6 / 2
      Delivers (DmGraph 4) B 0 (B 0 + g + min d b' + (d - min d b') / 2) := by
    intro B
    dsimp only
    rcases d4_greedy_split (B 3 % 2) (B 4 % 2) (B 5 % 2) (B 6 % 2) ((B 1 + B 2 / 2) / 2)
      (by omega) (by omega) (by omega) (by omega) with ⟨s3, s4, s5, s6, hs, hge⟩
    rcases route_D4_0 B s3 s4 s5 s6 hs with ⟨E, hr, hE⟩
    have h3 : (B 3 + s3) / 2 = B 3 / 2 + (B 3 % 2 + s3) / 2 := by omega
    have h4 : (B 4 + s4) / 2 = B 4 / 2 + (B 4 % 2 + s4) / 2 := by omega
    have h5 : (B 5 + s5) / 2 = B 5 / 2 + (B 5 % 2 + s5) / 2 := by omega
    have h6 : (B 6 + s6) / 2 = B 6 / 2 + (B 6 % 2 + s6) / 2 := by omega
    exact ⟨E, hr, by omega⟩
  have hmass7 : ∀ B : Board (Fin 7), mass (DmGraph 4) B = B 0 + B 1 + B 2 + B 3 + B 4 + B 5 + B 6 := by
    intro B; unfold mass DmGraph; change total [0, 1, 2, 3, 4, 5, 6] B = _; simp [total]; omega
  have hodd7 : ∀ B : Board (Fin 7),
      oddCount (DmGraph 4) B = B 0 % 2 + B 1 % 2 + B 2 % 2 + B 3 % 2 + B 4 % 2 + B 5 % 2 + B 6 % 2 := by
    intro B; unfold oddCount DmGraph; rw [filter_len_eq_total_prop]
    change total [0, 1, 2, 3, 4, 5, 6] (fun v => if B v % 2 = 1 then 1 else 0) = _
    simp only [total_cons, total_nil]
    have hbit : ∀ n : Nat, (if n % 2 = 1 then 1 else 0) = n % 2 := fun n => by split <;> omega
    rw [hbit, hbit, hbit, hbit, hbit, hbit, hbit]; omega
  have hup : HasRootedUpper (DmGraph 4) 0 1 8 := by
    intro B hBm
    rcases hdel_bound B with ⟨E, hr, hE⟩
    have hm := hmass7 B
    -- Pure division-free linear check (using `q_i, r_i, d, r_t` as plain `Nat`s!)
    have hlin : ∀ b0 q1 r1 q2 r2 q3 r3 q4 r4 q5 r5 q6 r6 d rt : Nat,
        r1 ≤ 1 → r2 ≤ 1 → r3 ≤ 1 → r4 ≤ 1 → r5 ≤ 1 → r6 ≤ 1 → rt ≤ 1 →
        2 * q1 + r1 + q2 = 2 * d + rt →
        8 ≤ b0 + (2 * q1 + r1) + (2 * q2 + r2) + (2 * q3 + r3) + (2 * q4 + r4) + (2 * q5 + r5) + (2 * q6 + r6) →
        1 ≤ b0 + (q3 + q4 + q5 + q6) + min d (r3 + r4 + r5 + r6) + (d - min d (r3 + r4 + r5 + r6)) / 2 := by
      intro b0 q1 r1 q2 r2 q3 r3 q4 r4 q5 r5 q6 r6 d rt _ _ _ _ _ _ _ _ _; omega
    have h1 := hlin (B 0) (B 1 / 2) (B 1 % 2) (B 2 / 2) (B 2 % 2) (B 3 / 2) (B 3 % 2)
      (B 4 / 2) (B 4 % 2) (B 5 / 2) (B 5 % 2) (B 6 / 2) (B 6 % 2)
      ((B 1 + B 2 / 2) / 2) ((B 1 + B 2 / 2) % 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    exact ⟨E, hr, by omega⟩
  have hlb : ∃ B : Board (Fin 7), mass (DmGraph 4) B = 7 ∧ ¬ Delivers (DmGraph 4) B 0 1 := by
    let B : Board (Fin 7) := single 2 7
    refine ⟨B, mass_single (DmGraph 4) 2 7, ?_⟩
    rintro ⟨E, hr, hE0⟩
    have hpot := dyadic_potential_reach (DmGraph 4) 3 phiD4 phiD4_le_3 phiD4_lip hr
    have hlhs : 8 ≤ total (DmGraph 4).verts (fun w => E w * 2 ^ (3 - phiD4 w)) := by
      have hm := le_total_of_mem (f := fun w => E w * 2 ^ (3 - phiD4 w)) ((DmGraph 4).complete 0)
      have h0 : phiD4 0 = 0 := rfl; rw [h0] at hm; omega
    have hrhs : total (DmGraph 4).verts (fun w => B w * 2 ^ (3 - phiD4 w)) = 7 := by
      have hc : total (DmGraph 4).verts (fun w => B w * 2 ^ (3 - phiD4 w)) =
          total (DmGraph 4).verts (fun w => if w = 2 then 7 else 0) :=
        total_congr (fun w _ => by
          dsimp only [B]; unfold single
          by_cases hw : w = 2; · subst hw; simp [phiD4]
          · simp [hw])
      rw [hc, total_ite_eq (DmGraph 4).nodup ((DmGraph 4).complete 2)]
    omega
  have hodd : HasRootedOddTPP (DmGraph 4) 0 8 2 := by
    intro B hBm
    rcases hdel_bound B with ⟨E, hr, hE⟩
    have hm := hmass7 B
    have ho := hodd7 B
    -- Pure division-free 5-row table check!
    have hlin : ∀ b0 r0 q1 r1 q2 r2 q3 r3 q4 r4 q5 r5 q6 r6 d rt : Nat,
        r0 ≤ 1 → r0 ≤ b0 → r1 ≤ 1 → r2 ≤ 1 → r3 ≤ 1 → r4 ≤ 1 → r5 ≤ 1 → r6 ≤ 1 → rt ≤ 1 →
        2 * q1 + r1 + q2 = 2 * d + rt →
        17 ≤ (b0 + r0) + (2 * q1 + 2 * r1) + (2 * q2 + 2 * r2) +
             (2 * q3 + 2 * r3) + (2 * q4 + 2 * r4) + (2 * q5 + 2 * r5) + (2 * q6 + 2 * r6) →
        2 ≤ b0 + (q3 + q4 + q5 + q6) + min d (r3 + r4 + r5 + r6) + (d - min d (r3 + r4 + r5 + r6)) / 2 := by
      intro b0 r0 q1 r1 q2 r2 q3 r3 q4 r4 q5 r5 q6 r6 d rt _ _ _ _ _ _ _ _ _ _ _; omega
    have h1 := hlin (B 0) (B 0 % 2) (B 1 / 2) (B 1 % 2) (B 2 / 2) (B 2 % 2) (B 3 / 2) (B 3 % 2)
      (B 4 / 2) (B 4 % 2) (B 5 / 2) (B 5 % 2) (B 6 / 2) (B 6 % 2)
      ((B 1 + B 2 / 2) / 2) ((B 1 + B 2 / 2) % 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    exact ⟨E, hr, by omega⟩
  exact ⟨⟨hup, fun _ => hlb⟩, hodd⟩

/-- **`D_4` Terminal Square (`thm_D4_sq_64`):**
    `π(D_4 □ D_4, (a, a)) = 64` (exact)! -/
theorem thm_D4_sq_64 :
    HasExactRootedPrice (Cart (DmGraph 4) (DmGraph 4)) (0, 0) 1 64 := by
  rcases thm_D4_odd2pp with ⟨hD4_ex, hD4_odd⟩
  have hup : HasRootedUpper (Cart (DmGraph 4) (DmGraph 4)) (0, 0) 1 64 :=
    thm_Dm_odd2pp 4 (by decide) (DmGraph 4) (DmGraph_connected 4 (by decide)) 0 8 hD4_ex.1 hD4_odd
  refine ⟨hup, fun _ => ?_⟩
  -- Lower bound `63` pebbles at `(2, 2)` (distance `3 + 3 = 6` from `(0, 0)`)!
  let phi : Fin 7 × Fin 7 → Nat := fun p => phiD4 p.1 + phiD4 p.2
  let B : Board (Fin 7 × Fin 7) := single (2, 2) 63
  refine ⟨B, mass_single (Cart (DmGraph 4) (DmGraph 4)) (2, 2) 63, ?_⟩
  rintro ⟨E, hr, hE0⟩
  have hpot := dyadic_potential_reach (Cart (DmGraph 4) (DmGraph 4)) 6 phi
    (fun p => by dsimp only [phi]; have := phiD4_le_3 p.1; have := phiD4_le_3 p.2; omega)
    (fun {p q} hadj => by
      rcases hadj with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · dsimp only [phi]; rw [h1]; have := phiD4_lip h2; omega
      · dsimp only [phi]; rw [h2]; have := phiD4_lip h1; omega)
    hr
  have hlhs : 64 ≤ total (Cart (DmGraph 4) (DmGraph 4)).verts (fun w => E w * 2 ^ (6 - phi w)) := by
    have hm := le_total_of_mem (f := fun w => E w * 2 ^ (6 - phi w)) ((Cart (DmGraph 4) (DmGraph 4)).complete (0, 0))
    have h0 : phi (0, 0) = 0 := rfl; rw [h0] at hm; omega
  have hrhs : total (Cart (DmGraph 4) (DmGraph 4)).verts (fun w => B w * 2 ^ (6 - phi w)) = 63 := by
    have hc : total (Cart (DmGraph 4) (DmGraph 4)).verts (fun w => B w * 2 ^ (6 - phi w)) =
        total (Cart (DmGraph 4) (DmGraph 4)).verts (fun w => if w = (2, 2) then 63 else 0) :=
      total_congr (fun w _ => by
        dsimp only [B]; unfold single
        by_cases hw : w = (2, 2); · subst hw; simp [phi, phiD4]
        · simp [hw])
    rw [hc, total_ite_eq (Cart (DmGraph 4) (DmGraph 4)).nodup ((Cart (DmGraph 4) (DmGraph 4)).complete (2, 2))]
  omega

/-- Bouquet `W_s = C_4^{∨s}` of `s` four-cycles glued at vertex `0` (`Fin (3 * s + 1)`):
    for each `i < s`, petal `i` has gates `3*i + 1, 3*i + 2` adjacent to `0` and `3*i + 3`! -/
def BouquetC4Graph (s : Nat) : Graph (Fin (3 * s + 1)) where
  verts := List.finRange (3 * s + 1)
  nodup := List.nodup_finRange (3 * s + 1)
  complete := List.mem_finRange
  adj := fun u v =>
    (u.val = 0 ∧ 0 < v.val ∧ (v.val % 3 = 1 ∨ v.val % 3 = 2)) ∨
    (v.val = 0 ∧ 0 < u.val ∧ (u.val % 3 = 1 ∨ u.val % 3 = 2)) ∨
    (0 < u.val ∧ u.val % 3 = 0 ∧ (v.val + 1 = u.val ∨ v.val + 2 = u.val)) ∨
    (0 < v.val ∧ v.val % 3 = 0 ∧ (u.val + 1 = v.val ∨ u.val + 2 = v.val))
  irrefl := fun u h => by rcases h with h | h | h | h <;> omega
  symm := fun h => by rcases h with h | h | h | h <;> simp [h]

theorem BouquetC4Graph_isC2P (s : Nat) : IsC2P (BouquetC4Graph s) ⟨0, Nat.zero_lt_succ _⟩ := by
  intro v
  by_cases hv0 : v.val = 0
  · exact Or.inl (Fin.ext hv0)
  · by_cases hm : v.val % 3 = 1 ∨ v.val % 3 = 2
    · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨rfl, by omega, hm⟩)))
    · have h0 : v.val % 3 = 0 := by omega
      have hge3 : 3 ≤ v.val := by omega
      let g1 : Fin (3 * s + 1) := ⟨v.val - 2, by omega⟩
      let g2 : Fin (3 * s + 1) := ⟨v.val - 1, by omega⟩
      refine Or.inr (Or.inr ⟨g1, g2, fun h => by have := congrArg Fin.val h; dsimp only [g1, g2] at this; omega,
        Or.inr (Or.inr (Or.inl ⟨by omega, h0, Or.inr (by dsimp only [g1]; omega)⟩)),
        Or.inr (Or.inl ⟨rfl, by dsimp only [g1]; omega, Or.inl (by dsimp only [g1]; omega)⟩),
        Or.inr (Or.inr (Or.inl ⟨by omega, h0, Or.inl (by dsimp only [g2]; omega)⟩)),
        Or.inr (Or.inl ⟨rfl, by dsimp only [g2]; omega, Or.inr (by dsimp only [g2]; omega)⟩)⟩)

/-- **`D_4` Bouquet Bound (`thm_D4_Ws_bound` & `thm_D4_W_le_56`):**
    For EVERY `s : Nat`, `π(D_4 □ W_s, (a, o)) ≤ 8 * (3 * s + 1)`; in particular, for
    `W = C_4 ∨ C_4` (`s = 2`), `π(D_4 □ W, (a, o)) ≤ 56`! -/
theorem thm_D4_Ws_bound (s : Nat) :
    HasRootedUpper (Cart (DmGraph 4) (BouquetC4Graph s)) (0, ⟨0, Nat.zero_lt_succ _⟩) 1 (8 * (3 * s + 1)) := by
  rcases thm_D4_odd2pp with ⟨hD4_ex, hD4_odd⟩
  have h1 := thm_C2P_odd2pp (3 * s + 1) (BouquetC4Graph s) ⟨0, Nat.zero_lt_succ _⟩
    (by unfold Graph.order BouquetC4Graph; rw [List.length_finRange]; exact Nat.le_refl _)
    (BouquetC4Graph_isC2P s) (DmGraph 4) (DmGraph_connected 4 (by decide)) 0 8 hD4_ex.1 hD4_odd
  have hord : (BouquetC4Graph s).order = 3 * s + 1 := List.length_finRange
  rw [hord] at h1
  rw [Nat.mul_comm (3 * s + 1) 8] at h1
  exact hasRootedUpper_cart_symm (BouquetC4Graph s) (DmGraph 4) ⟨0, Nat.zero_lt_succ _⟩ 0 1 (8 * (3 * s + 1)) h1

theorem thm_D4_W_le_56 :
    HasRootedUpper (Cart (DmGraph 4) (BouquetC4Graph 2)) (0, 0) 1 56 :=
  thm_D4_Ws_bound 2

end PositiveProductsPart2

end GraphPebbling.PaperE
