/-
  Paper F: Complete Diameter-2 Two-Target Pebbling Theorem

  Self-contained core Lean 4.34.1 formalization (zero Mathlib, zero `sorry`, zero custom axioms) of:
  1. `HasDiamAtMostTwo`, `connected_of_diam_le_two`, elementary `k = 2` vertex Menger's theorem
     (`menger_two_paths`), path-conveyor reachability (`conveyor_reach`, `conveyor_two_disjoint`),
     and restricted-departure double delivery (`delivers_two_restricted`).
  2. Complete proof of the diameter-2 two-target theorem (`main.tex`):
     - §1: Residual bound (`diam2_residual_bound`), exclusion of `c ≤ 3` deliveries (`diam2_no_le3_delivery`).
     - §2: Exclusion of `c = 4` deliveries (`diam2_no_four_delivery`), including the `C w = 6` component invariant.
     - §3: Triple counting `k ≥ m + 4`, disjoint raises, and isolation of `(h, k) ∈ {(1, 4), (0, 5)}`
           (`diam2_triple_raise_or_exceptional`).
     - §4: Exclusion of doubles, `P/Q` partition, separator potential `Φ = 7 < 8`, Menger two-path rerouting,
           and final mixed delivery (`thm_diam2_two_target`: `π(G, e_a + e_b) ≤ π_2(G)` for every connected
           graph `G` of diameter ≤ 2 and all vertices `a, b`, including `a = b` and singletons).
  3. Auxiliary diameter-2 bounds:
     - `thm_diam2_plus4`: `π(G, e_{r₁} + e_{r₂}) ≤ π(G) + 4` for every diameter-2 graph `G` (`n ≥ 3`).
     - `thm_diam2_class1_piK`: `π_t(G) ≥ n + 4t - 3 = π(G) + 4(t - 1)` for every Class-1 diameter-2 graph `G`.
     - `cor_diam2_prelim_closures`: TPC at `t = 2` for Class-1, `δ ≤ 2`, and `π_2 ≥ π + 4` diameter-2 graphs.
-/

import PebblingCore
import Splitting
import PaperF_Universal

namespace GraphPebbling.PaperF

open GraphPebbling.Core

/-! ## 1. Diameter at Most Two & Path-Conveyor Machinery -/

/-- Unpack `HasDiamAtMostTwo` for distinct vertices `u ≠ v`. -/
private theorem diam2_step {V : Type} {G : Graph V} (hd : HasDiamAtMostTwo G)
    {u v : V} (huv : u ≠ v) : G.adj u v ∨ ∃ w : V, G.adj u w ∧ G.adj w v :=
  (hd u v).resolve_left huv

theorem connected_of_diam_le_two {V : Type} {G : Graph V} (hd : HasDiamAtMostTwo G) :
    Connected G := by
  intro u v
  by_cases huv : u = v
  · subst huv; exact ⟨0, .refl u⟩
  · rcases diam2_step hd huv with hadj | ⟨w, huw, hwv⟩
    · exact ⟨1, .step hadj (.refl v)⟩
    · exact ⟨2, .step huw (.step hwv (.refl v))⟩

/-- A simple path from `u` to `v` whose internal vertices are listed in `xs` and all satisfy `S`. -/
inductive InternalPath {V : Type} (G : Graph V) (S : V → Prop) : V → V → List V → Prop where
  | edge {u v : V} : G.adj u v → InternalPath G S u v []
  | step {u x v : V} {xs : List V} :
      G.adj u x → S x → x ∉ xs → x ≠ u → x ≠ v →
      InternalPath G S x v xs → InternalPath G S u v (x :: xs)

theorem internalPath_nodup {V : Type} {G : Graph V} {S : V → Prop} {u v : V} {xs : List V}
    (hp : InternalPath G S u v xs) : xs.Nodup := by
  induction hp with
  | edge _ => exact List.nodup_nil
  | step _ _ hnot _ _ _ ih => exact List.nodup_cons.mpr ⟨hnot, ih⟩

theorem internalPath_mem_S {V : Type} {G : Graph V} {S : V → Prop} {u v : V} {xs : List V}
    (hp : InternalPath G S u v xs) : ∀ x ∈ xs, S x := by
  induction hp with
  | edge _ => intro x hx; cases hx
  | step _ hS _ _ _ _ ih =>
    intro y hy; rcases List.mem_cons.mp hy with rfl | hyr
    · exact hS
    · exact ih y hyr

theorem internalPath_end_not_mem {V : Type} {G : Graph V} {S : V → Prop} {u v : V} {xs : List V}
    (hp : InternalPath G S u v xs) : v ∉ xs := by
  induction hp with
  | edge _ => intro h; cases h
  | step _ _ _ _ hxv _ ih =>
    intro h; rcases List.mem_cons.mp h with heq | hr
    · exact hxv heq.symm
    · exact ih hr

theorem internalPath_mono {V : Type} {G : Graph V} {S T : V → Prop} (hsub : ∀ x, S x → T x)
    {u v : V} {xs : List V} (hp : InternalPath G S u v xs) : InternalPath G T u v xs := by
  induction hp with
  | edge hadj => exact .edge hadj
  | step hadj hS hnot hxu hxv _ ih => exact .step hadj (hsub _ hS) hnot hxu hxv ih

/-- Convert any walk `ReachV` inside `S ∪ {u, v}` (modeled as a list of vertices) into a simple `InternalPath`
    with `u ∉ xs` and `v ∉ xs` (by cutting loops). -/
inductive WalkIn {V : Type} (G : Graph V) (S : V → Prop) : V → V → Prop where
  | edge {u v : V} : G.adj u v → WalkIn G S u v
  | step {u x v : V} : G.adj u x → S x → WalkIn G S x v → WalkIn G S u v

theorem walkIn_trans {V : Type} {G : Graph V} {S : V → Prop} {u x v : V}
    (h1 : WalkIn G S u x) (hx : S x) (h2 : WalkIn G S x v) : WalkIn G S u v := by
  induction h1 with
  | edge hadj => exact .step hadj hx h2
  | step hadj hS _ ih => exact .step hadj hS (ih hx h2)

theorem walkIn_symm {V : Type} {G : Graph V} {S : V → Prop} {u v : V}
    (h : WalkIn G S u v) : WalkIn G S v u := by
  induction h with
  | edge hadj => exact .edge (G.symm hadj)
  | step hadj hS _ ih => exact walkIn_trans ih hS (.edge (G.symm hadj))

private def AdjChain {V : Type} (G : Graph V) (v : V) : V → List V → Prop
  | cur, [] => G.adj cur v
  | cur, y :: ys => G.adj cur y ∧ AdjChain G v y ys

private theorem internalPath_cut_from {V : Type} {G : Graph V} {S : V → Prop} {a w v : V} {zs : List V}
    (hpz : InternalPath G S w v zs) (ha : a ∈ zs) :
    ∃ ts : List V, InternalPath G S a v ts ∧ a ∉ ts := by
  induction hpz with
  | edge _ => cases ha
  | @step _ y _ zs' _ _ hy_not _ _ hp_tail ihc =>
    rcases List.mem_cons.mp ha with rfl | har
    · exact ⟨zs', hp_tail, hy_not⟩
    · exact ihc har

private theorem internalPath_first_in {V : Type} [DecidableEq V] {G : Graph V} {S P : V → Prop}
    {u v : V} {ls : List V} (hpl : InternalPath G S u v ls) (hu_not : u ∉ ls) (hu_ne : u ≠ v) (hPv : P v) :
    ∃ (t : V) (ys : List V), P t ∧ u ≠ t ∧
      InternalPath G (fun x => S x ∧ ¬ P x) u t ys ∧ u ∉ ys ∧
      (∀ y ∈ ys, y ∈ ls) ∧ (t ∈ ls ∨ t = v) := by
  induction hpl with
  | @edge u' v' hadj =>
    exact ⟨v', [], hPv, hu_ne, .edge hadj, by simp, fun _ h => False.elim (List.not_mem_nil h), Or.inr rfl⟩
  | @step u' x _ rest hux hSx hx_not hxu hxv hp_tail ih =>
    by_cases hPx : P x
    · exact ⟨x, [], hPx, Ne.symm hxu, .edge hux, by simp, fun _ h => False.elim (List.not_mem_nil h), Or.inl (List.Mem.head _)⟩
    · rcases ih hx_not hxv hPv with ⟨t, ys, hPt, hxt, hpy, hx_not_y, hys_sub, ht_in⟩
      have hut : u' ≠ t := by
        intro heq; subst heq
        rcases ht_in with htr | htv
        · exact hu_not (List.Mem.tail x htr)
        · exact hu_ne htv
      refine ⟨t, x :: ys, hPt, hut, .step hux ⟨hSx, hPx⟩ hx_not_y hxu hxt hpy, ?_, ?_, ?_⟩
      · intro h; rcases List.mem_cons.mp h with heq | hr
        · exact hxu heq.symm
        · exact hu_not (List.Mem.tail x (hys_sub u' hr))
      · intro y hy; rcases List.mem_cons.mp hy with rfl | hyr
        · exact List.Mem.head _
        · exact List.Mem.tail x (hys_sub y hyr)
      · rcases ht_in with htr | htv
        · exact Or.inl (List.Mem.tail x htr)
        · exact Or.inr htv

/-- Every `WalkIn G S u v` with `u ≠ v` yields a simple `InternalPath G S u v xs` with `u ∉ xs`. -/
theorem exists_internalPath_of_walkIn {V : Type} [DecidableEq V] {G : Graph V} {S : V → Prop}
    {u v : V} (huv : u ≠ v) (hw : WalkIn G S u v) :
    ∃ xs : List V, InternalPath G S u v xs ∧ u ∉ xs := by
  have haux : ∀ (n : Nat) (a : V) (xs : List V), xs.length ≤ n → a ≠ v →
      (∀ x ∈ xs, S x) →
      AdjChain G v a xs →
      ∃ ys : List V, InternalPath G S a v ys ∧ a ∉ ys := by
    intro n; induction n with
    | zero =>
      intro a xs hlen _ _ hch
      cases xs with
      | nil => exact ⟨[], .edge hch, by simp⟩
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro a xs hlen hav hS hch
      cases xs with
      | nil => exact ⟨[], .edge hch, by simp⟩
      | cons x rest =>
        rcases hch with ⟨hax, hrest⟩
        by_cases hxv : x = v
        · subst hxv; exact ⟨[], .edge hax, by simp⟩
        · have hS_rest : ∀ y ∈ rest, S y := fun y hy => hS y (List.Mem.tail x hy)
          rcases ih x rest (by simp at hlen; omega) hxv hS_rest hrest with ⟨ys, hp, hx_not⟩
          by_cases ha_in : a ∈ ys
          · exact internalPath_cut_from hp ha_in
          · have hxa : x ≠ a := fun h => G.irrefl a (h ▸ hax)
            exact ⟨x :: ys, .step hax (hS x (List.Mem.head rest)) hx_not hxa hxv hp,
              fun h => by rcases List.mem_cons.mp h with heq | hr; exact hxa heq.symm; exact ha_in hr⟩
  have hraw : ∀ {a b : V}, WalkIn G S a b → ∃ xs : List V, (∀ x ∈ xs, S x) ∧ AdjChain G b a xs := by
    intro a b h; induction h with
    | edge hadj => exact ⟨[], fun _ hm => False.elim (List.not_mem_nil hm), hadj⟩
    | @step a' x' b' hadj hSx _ ih =>
      rcases ih with ⟨rs, hSrs, hch⟩
      exact ⟨x' :: rs, ⟨fun y hy => by rcases List.mem_cons.mp hy with rfl | hr; exact hSx; exact hSrs y hr, hadj, hch⟩⟩
  rcases hraw hw with ⟨xs, hSxs, hch⟩
  exact haux xs.length u xs (Nat.le_refl _) huv hSxs hch

/-- Conveyor-belt pebbling along an `InternalPath`:
    `2` pebbles at `u` and `1` at each internal vertex `x ∈ xs` deliver `1` pebble to `v`,
    consuming `2` at `u` and `1` at each `x ∈ xs`, leaving all other vertices untouched. -/
theorem conveyor_reach {V : Type} [DecidableEq V] {G : Graph V} {S : V → Prop}
    {u v : V} {xs : List V} (hp : InternalPath G S u v xs) (hu_not : u ∉ xs) (huv : u ≠ v)
    (B : Board V) (hBu : 2 ≤ B u) (hBxs : ∀ x ∈ xs, 1 ≤ B x) :
    ∃ E, Reach G B E ∧ E u = B u - 2 ∧ E v = B v + 1 ∧
      (∀ x ∈ xs, E x = B x - 1) ∧ (∀ w, w ≠ u → w ≠ v → w ∉ xs → E w = B w) := by
  induction hp generalizing B with
  | @edge a b hadj =>
    refine ⟨afterStep B a b, reach_step (step_afterStep hadj hBu),
      by simp [afterStep], by simp [afterStep, Ne.symm huv], (fun _ h => by cases h),
      fun w hwa hwb _ => by simp [afterStep, hwa, hwb]⟩
  | @step a x b rest hax hSx hx_not hxa hxb hp_tail ih =>
    have ha_rest : a ∉ rest := fun h => hu_not (List.Mem.tail x h)
    let B1 := afterStep B a x
    have hB1x : 2 ≤ B1 x := by
      have := hBxs x (List.Mem.head rest); simp [B1, afterStep, hxa]; omega
    have hB1r : ∀ y ∈ rest, 1 ≤ B1 y := fun y hy => by
      have hya : y ≠ a := fun h => ha_rest (h ▸ hy)
      have hyx : y ≠ x := fun h => hx_not (h ▸ hy)
      have := hBxs y (List.Mem.tail x hy)
      simp [B1, afterStep, hya, hyx]; omega
    rcases ih hx_not hxb B1 hB1x hB1r with ⟨E, hrE, hEx, hEb, hEr, hEoth⟩
    refine ⟨E, reach_head (step_afterStep hax hBu) hrE, ?_, ?_, ?_, ?_⟩
    · rw [hEoth a (Ne.symm hxa) huv ha_rest]; simp [B1, afterStep]
    · rw [hEb]; simp [B1, afterStep, Ne.symm huv, Ne.symm hxb]
    · intro y hy; rcases List.mem_cons.mp hy with rfl | hyr
      · rw [hEx]; simp [B1, afterStep, hxa]
      · rw [hEr y hyr]
        have hya : y ≠ a := fun h => ha_rest (h ▸ hyr)
        have hyx : y ≠ x := fun h => hx_not (h ▸ hyr)
        simp [B1, afterStep, hya, hyx]
    · intro w hwa hwb hwn
      have hwx : w ≠ x := fun h => hwn (h ▸ List.Mem.head rest)
      have hwr : w ∉ rest := fun h => hwn (List.Mem.tail x h)
      rw [hEoth w hwx hwb hwr]; simp [B1, afterStep, hwa, hwx]

/-- Two internally vertex-disjoint paths from `z` to `a` and `b` (`a ≠ b`), with `4` pebbles at `z`
    and `1` at every internal vertex, simultaneously cover `e_a + e_b`! -/
theorem conveyor_two_disjoint {V : Type} [DecidableEq V] {G : Graph V} {S : V → Prop}
    {z a b : V} {xs1 xs2 : List V} (hab : a ≠ b) (hza : z ≠ a) (hzb : z ≠ b)
    (hp1 : InternalPath G S z a xs1) (hz1 : z ∉ xs1) (hb1 : b ∉ xs1)
    (hp2 : InternalPath G S z b xs2) (hz2 : z ∉ xs2) (ha2 : a ∉ xs2)
    (hdisj : ∀ x ∈ xs1, x ∉ xs2)
    (B : Board V) (hBz : 4 ≤ B z) (hB1 : ∀ x ∈ xs1, 1 ≤ B x) (hB2 : ∀ x ∈ xs2, 1 ≤ B x) :
    CoversDist G B (addBoard (single a 1) (single b 1)) := by
  rcases conveyor_reach hp1 hz1 hza B (by omega) hB1 with ⟨E1, hr1, hE1z, hE1a, _, hE1oth⟩
  have hE1_xs2 : ∀ x ∈ xs2, 1 ≤ E1 x := fun x hx => by
    have hxz : x ≠ z := fun h => hz2 (h ▸ hx)
    have hxa : x ≠ a := fun h => ha2 (h ▸ hx)
    have hx1 : x ∉ xs1 := fun h => hdisj x h hx
    rw [hE1oth x hxz hxa hx1]; exact hB2 x hx
  rcases conveyor_reach hp2 hz2 hzb E1 (by omega) hE1_xs2 with ⟨E2, hr2, _, hE2b, _, hE2oth⟩
  refine ⟨E2, reach_trans hr1 hr2, fun w => ?_⟩
  by_cases hwa : w = a
  · subst hwa
    rw [hE2oth w (Ne.symm hza) hab ha2, hE1a]
    simp [addBoard, single, hab]
  · by_cases hwb : w = b
    · subst hwb
      rw [hE2b]; simp [addBoard, single, hwa]
    · simp [addBoard, single, hwa, hwb]

/-! ## 2. Elementary `k = 2` Vertex Menger's Theorem (Direct Path-Switching Proof) -/

/-- Consecutive adjacency along a vertex list. -/
private def AdjList {V : Type} (G : Graph V) : List V → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => G.adj x y ∧ AdjList G (y :: rest)

/-- A simple `u`–`v` path stored as a full vertex list `[u, ..., v]`, with all interior vertices in `Q`. -/
private def IsSimpleQPath {V : Type} (G : Graph V) (Q : V → Prop) (u v : V) (p : List V) : Prop :=
  p.Nodup ∧ p.head? = some u ∧ p.getLast? = some v ∧
  (∀ x ∈ p, x = u ∨ x = v ∨ Q x) ∧ AdjList G p

private theorem simpleQPath_of_internalPath {V : Type} {G : Graph V} {Q : V → Prop}
    {u v : V} {xs : List V} (huv : u ≠ v) (hu_not : u ∉ xs) (hp : InternalPath G Q u v xs) :
    IsSimpleQPath G Q u v (u :: (xs ++ [v])) := by
  induction hp with
  | @edge a b hadj =>
    refine ⟨by simp [huv], rfl, rfl, fun x hx => by simp at hx; rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl),
      ⟨hadj, trivial⟩⟩
  | @step a x b rest hax hQx hx_not hxa hxb hp_tail ih =>
    have ha_rest : a ∉ rest := fun h => hu_not (List.Mem.tail x h)
    rcases ih hxb hx_not with ⟨hnd, _, hlast, hmem, hadj⟩
    refine ⟨?_, rfl, ?_, ?_, ?_⟩
    · rw [List.nodup_cons]; refine ⟨?_, hnd⟩
      intro h; rcases List.mem_cons.mp h with heq | hr
      · exact hxa heq.symm
      · rcases List.mem_append.mp hr with hr1 | hr2
        · exact ha_rest hr1
        · simp at hr2; exact huv hr2
    · rw [List.cons_append, List.getLast?_cons_cons]; exact hlast
    · intro y hy; rcases List.mem_cons.mp hy with rfl | hyr
      · exact Or.inl rfl
      · rcases hmem y hyr with rfl | rfl | hQy
        · exact Or.inr (Or.inr hQx)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hQy)
    · exact ⟨hax, hadj⟩

private theorem internalPath_of_simpleQPath {V : Type} [DecidableEq V] {G : Graph V} {Q : V → Prop}
    {u v : V} (huv : u ≠ v) (hnu : ¬ Q u) (hnv : ¬ Q v) {p : List V}
    (hp : IsSimpleQPath G Q u v p) :
    ∃ xs : List V, InternalPath G Q u v xs ∧ u ∉ xs ∧ p = u :: (xs ++ [v]) := by
  rcases hp with ⟨hnd, hhd, hlast, hmem, hadj⟩
  cases p with
  | nil => simp at hhd
  | cons a rest =>
    simp at hhd; subst hhd
    rw [List.nodup_cons] at hnd
    have hsplit : ∀ (cur : V) (l : List V), l ≠ [] → l.Nodup → cur ∉ l →
        l.getLast? = some v → (∀ x ∈ l, x = v ∨ Q x) →
        AdjList G (cur :: l) →
        cur ≠ v →
        ∃ xs : List V, InternalPath G Q cur v xs ∧ cur ∉ xs ∧ l = xs ++ [v] := by
      intro cur l; induction l generalizing cur with
      | nil => intro hne; exact absurd rfl hne
      | cons y rs ih =>
        intro _ hndl hcur_not hlast' hmem' hadj' hcurv
        cases rs with
        | nil =>
          simp at hlast'; subst hlast'
          exact ⟨[], .edge hadj'.1, by simp, rfl⟩
        | cons z zs =>
          rw [List.nodup_cons] at hndl
          have hyv : y ≠ v := by
            intro heq; subst heq
            have hv_in : y ∈ z :: zs := by
              have hgl : (z :: zs).getLast? = some y := by simpa using hlast'
              exact List.mem_of_getLast? hgl
            exact hndl.1 hv_in
          have hQy : Q y := by
            rcases hmem' y (List.Mem.head _) with rfl | hq
            · exact absurd rfl hyv
            · exact hq
          have hcur_y : y ≠ cur := fun h => hcur_not (h ▸ List.Mem.head _)
          have hcur_rs : cur ∉ z :: zs := fun h => hcur_not (List.Mem.tail y h)
          rcases ih y (by simp) hndl.2 hndl.1 (by simpa using hlast')
              (fun w hw => hmem' w (List.Mem.tail y hw)) hadj'.2 hyv with ⟨xs, hp_tail, hy_not, heq_rs⟩
          refine ⟨y :: xs, .step hadj'.1 hQy hy_not hcur_y hyv hp_tail, ?_, by rw [heq_rs]; rfl⟩
          intro hm; rcases List.mem_cons.mp hm with heq | hr
          · exact hcur_y heq.symm
          · exact hcur_rs (by rw [heq_rs]; exact List.mem_append_left _ hr)
    have hrest_ne : rest ≠ [] := by
      intro heq; subst heq; simp at hlast; exact huv hlast
    have hrest_mem : ∀ x ∈ rest, x = v ∨ Q x := fun x hx => by
      rcases hmem x (List.Mem.tail a hx) with rfl | rfl | hq
      · exact absurd hx hnd.1
      · exact Or.inl rfl
      · exact Or.inr hq
    have hlast_r : rest.getLast? = some v := by
      cases rest with
      | nil => exact absurd rfl hrest_ne
      | cons _ _ => simpa using hlast
    rcases hsplit a rest hrest_ne hnd.2 hnd.1 hlast_r hrest_mem hadj huv with ⟨xs, hp', ha_not, heq⟩
    exact ⟨xs, hp', ha_not, by rw [heq]⟩

/-- List prefix up to and including first occurrence of `w`, and suffix starting from `w`. -/
private def prefixTo {V : Type} [DecidableEq V] (w : V) : List V → List V
  | [] => []
  | x :: xs => if x = w then [x] else x :: prefixTo w xs

private def suffixFrom {V : Type} [DecidableEq V] (w : V) : List V → List V
  | [] => []
  | x :: xs => if x = w then x :: xs else suffixFrom w xs

private theorem prefixTo_subset {V : Type} [DecidableEq V] {w : V} {p : List V} {x : V}
    (hx : x ∈ prefixTo w p) : x ∈ p := by
  induction p with
  | nil => cases hx
  | cons a rs ih =>
    unfold prefixTo at hx
    split at hx
    · simp only [List.mem_singleton] at hx; subst hx; exact List.Mem.head _
    · rcases List.mem_cons.mp hx with rfl | hr; exact List.Mem.head _; exact List.Mem.tail a (ih hr)

private theorem suffixFrom_subset {V : Type} [DecidableEq V] {w : V} {p : List V} {x : V}
    (hx : x ∈ suffixFrom w p) : x ∈ p := by
  induction p with
  | nil => cases hx
  | cons a rs ih =>
    unfold suffixFrom at hx
    split at hx
    · exact hx
    · exact List.Mem.tail a (ih hx)

private theorem prefixTo_spec {V : Type} [DecidableEq V] {G : Graph V} {Q : V → Prop}
    {u v w : V} {p : List V} (hp : IsSimpleQPath G Q u v p) (hw : w ∈ p) :
    IsSimpleQPath G Q u w (prefixTo w p) ∧
    (∀ x ∈ prefixTo w p, x ∈ p) ∧
    (w ≠ v → v ∉ prefixTo w p) := by
  rcases hp with ⟨hnd, hhd, hlast, hmem, hadj⟩
  have hsub : ∀ x ∈ prefixTo w p, x ∈ p := fun _ => prefixTo_subset
  have haux : ∀ (l : List V) (a : V), l.Nodup → l.head? = some a → w ∈ l →
      AdjList G l →
      (prefixTo w l).Nodup ∧ (prefixTo w l).head? = some a ∧ (prefixTo w l).getLast? = some w ∧
      AdjList G (prefixTo w l) ∧
      (∀ z, l.getLast? = some z → z ≠ w → z ∉ prefixTo w l) := by
    intro l; induction l with
    | nil => intro a _ hhd'; simp at hhd'
    | cons x rs ih =>
      intro a hndl hhd' hw' hadj'
      simp at hhd'; subst hhd'
      unfold prefixTo
      by_cases hxw : x = w
      · subst hxw; simp only [↓reduceIte]
        refine ⟨by simp, rfl, rfl, trivial, fun z hgl hzx hz => ?_⟩
        simp at hz; exact hzx hz
      · simp only [hxw, ↓reduceIte]
        rw [List.nodup_cons] at hndl
        have hwr : w ∈ rs := by rcases List.mem_cons.mp hw' with h | h; exact absurd h.symm hxw; exact h
        cases rs with
        | nil => cases hwr
        | cons y ys =>
          rcases ih y hndl.2 rfl hwr hadj'.2 with ⟨hndp, hhdp, hlastp, hadjp, hglp⟩
          refine ⟨List.nodup_cons.mpr ⟨fun h => hndl.1 (prefixTo_subset h), hndp⟩, rfl, ?_, ?_, ?_⟩
          · cases hp_eq : prefixTo w (y :: ys) with
            | nil => rw [hp_eq] at hhdp; simp at hhdp
            | cons _ _ => rw [List.getLast?_cons_cons, ← hp_eq]; exact hlastp
          · cases hp_eq : prefixTo w (y :: ys) with
            | nil => rw [hp_eq] at hhdp; simp at hhdp
            | cons b bs =>
              rw [hp_eq] at hhdp hadjp; simp at hhdp; subst hhdp
              exact ⟨hadj'.1, hadjp⟩
          · intro z hgl hzw hz
            rcases List.mem_cons.mp hz with rfl | hzr
            · have hz_in : z ∈ y :: ys := List.mem_of_getLast? (by simpa using hgl)
              exact hndl.1 hz_in
            · exact hglp z (by simpa using hgl) hzw hzr
  rcases haux p u hnd hhd hw hadj with ⟨hndp, hhdp, hlastp, hadjp, hglp⟩
  refine ⟨⟨hndp, hhdp, hlastp, fun x hx => ?_, hadjp⟩, hsub, fun hwv => hglp v hlast (Ne.symm hwv)⟩
  rcases hmem x (hsub x hx) with rfl | rfl | hq
  · exact Or.inl rfl
  · by_cases hxv : x = w
    · exact Or.inr (Or.inl hxv)
    · exact absurd hx (hglp x hlast hxv)
  · exact Or.inr (Or.inr hq)

private theorem suffixFrom_spec {V : Type} [DecidableEq V] {G : Graph V} {Q : V → Prop}
    {u v w : V} {p : List V} (hp : IsSimpleQPath G Q u v p) (hw : w ∈ p) :
    IsSimpleQPath G Q w v (suffixFrom w p) ∧
    (∀ x ∈ suffixFrom w p, x ∈ p) := by
  rcases hp with ⟨hnd, hhd, hlast, hmem, hadj⟩
  have haux2 : ∀ (l : List V), l.Nodup → l.getLast? = some v → w ∈ l →
      (∀ x ∈ l, x = w ∨ x = v ∨ Q x) →
      AdjList G l →
      IsSimpleQPath G Q w v (suffixFrom w l) := by
    intro l; induction l with
    | nil => intro _ _ hw'; cases hw'
    | cons x rs ih =>
      intro hndl hlast' hw' hmem' hadj'
      unfold suffixFrom
      by_cases hxw : x = w
      · subst hxw; simp only [↓reduceIte]
        exact ⟨hndl, rfl, hlast', hmem', hadj'⟩
      · simp only [hxw, ↓reduceIte]
        rw [List.nodup_cons] at hndl
        have hwr : w ∈ rs := by rcases List.mem_cons.mp hw' with h | h; exact absurd h.symm hxw; exact h
        cases rs with
        | nil => cases hwr
        | cons y ys =>
          exact ih hndl.2 (by simpa using hlast') hwr (fun z hz => hmem' z (List.Mem.tail x hz)) hadj'.2
  by_cases hwu : w = u
  · subst hwu
    cases p with
    | nil => cases hw
    | cons x rs =>
      simp at hhd; subst hhd
      exact ⟨by unfold suffixFrom; simp only [↓reduceIte]; exact ⟨hnd, rfl, hlast, hmem, hadj⟩, fun _ => suffixFrom_subset⟩
  · cases p with
    | nil => cases hw
    | cons x rs =>
      simp at hhd; subst hhd
      rw [List.nodup_cons] at hnd
      have hwr : w ∈ rs := by rcases List.mem_cons.mp hw with h | h; exact absurd h hwu; exact h
      have hsub_rs : suffixFrom w (x :: rs) = suffixFrom w rs := by
        show (if x = w then x :: rs else suffixFrom w rs) = suffixFrom w rs
        simp only [Ne.symm hwu, ↓reduceIte]
      cases rs with
      | nil => cases hwr
      | cons y ys =>
        refine ⟨?_, fun _ => suffixFrom_subset⟩
        rw [hsub_rs]
        exact haux2 (y :: ys) hnd.2 (by simpa using hlast) hwr
          (fun z hz => by rcases hmem z (List.Mem.tail x hz) with rfl | rfl | hq; exact absurd hz hnd.1; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr hq))
          hadj.2

/-- Concatenate two simple `Q`-paths meeting ONLY at their shared junction `w` (`p1` ends at `w`, `p2` starts at `w`). -/
private theorem concat_simpleQPath {V : Type} [DecidableEq V] {G : Graph V} {Q : V → Prop}
    {u w v : V} {p1 p2 : List V} (hQw : w = u ∨ Q w)
    (h1 : IsSimpleQPath G Q u w p1) (h2 : IsSimpleQPath G Q w v p2)
    (hmeet : ∀ x ∈ p1, x ∈ p2 → x = w) :
    IsSimpleQPath G Q u v (p1 ++ p2.tail) ∧
    ∀ x, x ∈ p1 ++ p2.tail ↔ x ∈ p1 ∨ x ∈ p2 := by
  rcases h1 with ⟨hnd1, hhd1, hlast1, hmem1, hadj1⟩
  rcases h2 with ⟨hnd2, hhd2, hlast2, hmem2, hadj2⟩
  cases p2 with
  | nil => simp at hhd2
  | cons w' rest2 =>
    simp at hhd2; subst w'
    rw [List.nodup_cons] at hnd2
    simp only [List.tail_cons]
    have hmem_iff : ∀ x, x ∈ p1 ++ rest2 ↔ x ∈ p1 ∨ x ∈ w :: rest2 := by
      intro x; constructor
      · intro h; rcases List.mem_append.mp h with h | h; exact Or.inl h; exact Or.inr (List.Mem.tail w h)
      · intro h; rcases h with h | h
        · exact List.mem_append_left _ h
        · rcases List.mem_cons.mp h with rfl | hr
          · exact List.mem_append_left _ (List.mem_of_getLast? hlast1)
          · exact List.mem_append_right _ hr
    have hdisj : ∀ x ∈ p1, x ∉ rest2 := fun x hx1 hx2 => by
      have heq := hmeet x hx1 (List.Mem.tail w hx2)
      subst heq; exact hnd2.1 hx2
    have hnd : (p1 ++ rest2).Nodup := List.nodup_append.mpr ⟨hnd1, hnd2.2, fun x hx1 y hy2 heq => hdisj x hx1 (heq ▸ hy2)⟩
    have hhd : (p1 ++ rest2).head? = some u := by
      cases p1 with
      | nil => simp at hhd1
      | cons _ _ => simpa using hhd1
    have hlast : (p1 ++ rest2).getLast? = some v := by
      cases rest2 with
      | nil =>
        simp at hlast2; subst hlast2; simpa using hlast1
      | cons y ys =>
        have hgl_app : ∀ xs : List V, (xs ++ (y :: ys)).getLast? = (y :: ys).getLast? := by
          intro xs; induction xs with
          | nil => rfl
          | cons a as iha =>
            cases as with
            | nil => exact List.getLast?_cons_cons
            | cons b bs => rw [List.cons_append, List.cons_append, List.getLast?_cons_cons]; exact iha
        rw [hgl_app p1]; simpa using hlast2
    have hmem : ∀ x ∈ p1 ++ rest2, x = u ∨ x = v ∨ Q x := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · rcases hmem1 x h with rfl | rfl | hq
        · exact Or.inl rfl
        · rcases hQw with hwu | hq; exact Or.inl hwu; exact Or.inr (Or.inr hq)
        · exact Or.inr (Or.inr hq)
      · rcases hmem2 x (List.Mem.tail w h) with rfl | rfl | hq
        · exact absurd h hnd2.1
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hq)
    have hadj : AdjList G (p1 ++ rest2) := by
      have haux : ∀ (l : List V), l.getLast? = some w → AdjList G l → AdjList G (l ++ rest2) := by
        intro l; induction l with
        | nil => intro h; simp at h
        | cons a rs ih =>
          intro hgl ha
          cases rs with
          | nil =>
            simp at hgl; subst hgl
            simpa using hadj2
          | cons b bs =>
            exact ⟨ha.1, ih (by simpa using hgl) ha.2⟩
      exact haux p1 hlast1 hadj1
    exact ⟨⟨hnd, hhd, hlast, hmem, hadj⟩, hmem_iff⟩

/-- Find the FIRST element of `l` satisfying `P` (returns `w` with no earlier element satisfying `P`). -/
private theorem exists_first_in_list {V : Type} [DecidableEq V] (P : V → Prop) (l : List V)
    (hex : ∃ x ∈ l, P x) :
    ∃ w ∈ l, P w ∧ ∀ x ∈ prefixTo w l, x ≠ w → ¬ P x := by
  classical
  induction l with
  | nil => rcases hex with ⟨_, h, _⟩; cases h
  | cons a rs ih =>
    by_cases hPa : P a
    · refine ⟨a, List.Mem.head _, hPa, fun x hx hxa => ?_⟩
      unfold prefixTo at hx; simp at hx; exact absurd hx hxa
    · have hex' : ∃ x ∈ rs, P x := by
        rcases hex with ⟨x, hx, hPx⟩
        rcases List.mem_cons.mp hx with rfl | hr
        · exact absurd hPx hPa
        · exact ⟨x, hr, hPx⟩
      rcases ih hex' with ⟨w, hw, hPw, hfirst⟩
      have haw : a ≠ w := fun h => hPa (h ▸ hPw)
      refine ⟨w, List.Mem.tail a hw, hPw, fun x hx hxw => ?_⟩
      unfold prefixTo at hx; simp only [haw, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hxr
      · exact hPa
      · exact hfirst x hxr hxw

/-- Find the LAST element of `l` satisfying `P` (returns `w` with no later element in `suffixFrom w l` satisfying `P`). -/
private theorem exists_last_in_list {V : Type} [DecidableEq V] (P : V → Prop) (l : List V) (hnd : l.Nodup)
    (hex : ∃ x ∈ l, P x) :
    ∃ w ∈ l, P w ∧ ∀ x ∈ suffixFrom w l, x ≠ w → ¬ P x := by
  classical
  induction l with
  | nil => rcases hex with ⟨_, h, _⟩; cases h
  | cons a rs ih =>
    rw [List.nodup_cons] at hnd
    by_cases hexr : ∃ x ∈ rs, P x
    · rcases ih hnd.2 hexr with ⟨w, hw, hPw, hlast⟩
      have haw : a ≠ w := fun h => hnd.1 (h ▸ hw)
      refine ⟨w, List.Mem.tail a hw, hPw, fun x hx hxw => ?_⟩
      unfold suffixFrom at hx; simp only [haw, ↓reduceIte] at hx
      exact hlast x hx hxw
    · rcases hex with ⟨x, hx, hPx⟩
      rcases List.mem_cons.mp hx with rfl | hr
      · refine ⟨x, List.Mem.head _, hPx, fun y hy hyx => ?_⟩
        unfold suffixFrom at hy; simp only [↓reduceIte, List.mem_cons] at hy
        rcases hy with rfl | hyr
        · exact absurd rfl hyx
        · exact fun hPy => hexr ⟨y, hyr, hPy⟩
      · exact absurd ⟨x, hr, hPx⟩ hexr

/-- **Elementary `k = 2` Vertex Menger's Theorem:**
    If `z ≠ r`, `¬ G.adj z r`, `z, r ∉ Q`, there is a `z`–`r` path in `Q`, and for every `v ∈ Q`
    there is a `z`–`r` path in `Q \ {v}`, then there exist TWO internally vertex-disjoint `z`–`r` paths in `Q`. -/
theorem menger_two_paths {V : Type} [DecidableEq V] {G : Graph V} {Q : V → Prop}
    {z r : V} (hzr : z ≠ r) (hnadj : ¬ G.adj z r) (hnz : ¬ Q z) (hnr : ¬ Q r)
    (hpath : WalkIn G Q z r)
    (hno_cut : ∀ v : V, Q v → WalkIn G (fun x => Q x ∧ x ≠ v) z r) :
    ∃ xs1 xs2 : List V,
      InternalPath G Q z r xs1 ∧ z ∉ xs1 ∧
      InternalPath G Q z r xs2 ∧ z ∉ xs2 ∧
      ∀ x ∈ xs1, x ∉ xs2 := by
  classical
  -- Fix one base simple `z`–`r` path `P = [v_0 = z, v_1, ..., v_m = r]` (`m ≥ 2` since `¬ G.adj z r`)!
  rcases exists_internalPath_of_walkIn hzr hpath with ⟨xs0, hp0, hz0⟩
  let P := z :: (xs0 ++ [r])
  have hP_spec : IsSimpleQPath G Q z r P := simpleQPath_of_internalPath hzr hz0 hp0
  have hP_len : 3 ≤ P.length := by
    cases xs0 with
    | nil => cases hp0 with | edge hadj => exact absurd hadj hnadj
    | cons _ _ => simp [P]
  let m := P.length - 1
  have hm_ge2 : 2 ≤ m := by omega
  have hP_get0 : P[0]'(by omega) = z := rfl
  have hP_getm : P[m]'(by omega) = r := by
    have hgl := hP_spec.2.2.1
    rw [List.getLast?_eq_getElem?] at hgl
    have hlt : m < P.length := by omega
    rw [List.getElem?_eq_getElem hlt] at hgl; injection hgl
  have hP_nodup : P.Nodup := hP_spec.1
  have hP_inj : ∀ i j (hi : i < P.length) (hj : j < P.length), P[i] = P[j] → i = j := by
    have haux : ∀ (l : List V), l.Nodup → ∀ i j (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j := by
      intro l; induction l with
      | nil => intro _ i _ hi; simp at hi
      | cons a rs ih =>
        intro hnd i j hi hj heq
        rw [List.nodup_cons] at hnd
        cases i with
        | zero =>
          cases j with
          | zero => rfl
          | succ j' =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
            exact absurd (heq ▸ List.getElem_mem _) hnd.1
        | succ i' =>
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
            exact absurd (heq.symm ▸ List.getElem_mem _) hnd.1
          | succ j' =>
            simp only [List.getElem_cons_succ] at heq
            exact congrArg Nat.succ (ih hnd.2 i' j' (by simpa using hi) (by simpa using hj) heq)
    exact haux P hP_nodup
  have hP_adj : ∀ i (hi : i + 1 < P.length), G.adj (P[i]'(by omega)) (P[i + 1]'hi) := by
    have haux : ∀ (l : List V), AdjList G l →
        ∀ i (hi : i + 1 < l.length), G.adj (l[i]'(by omega)) (l[i + 1]'hi) := by
      intro l; induction l with
      | nil => intro _ i hi; simp at hi
      | cons a rs ih =>
        intro ha i hi
        cases rs with
        | nil => simp at hi
        | cons b bs =>
          cases i with
          | zero => exact ha.1
          | succ k => exact ih ha.2 k (by simpa using hi)
    exact haux P hP_spec.2.2.2.2
  have hP_in_Q : ∀ i (hi : 1 ≤ i) (hil : i < m), Q (P[i]'(by omega)) := by
    intro i hi hil
    have hmem := hP_spec.2.2.2.1 (P[i]'(by omega)) (List.getElem_mem _)
    rcases hmem with hz' | hr' | hq
    · have : i = 0 := hP_inj i 0 (by omega) (by omega) (by rw [hz', hP_get0]); omega
    · have : i = m := hP_inj i m (by omega) (by omega) (by rw [hr', hP_getm]); omega
    · exact hq
  -- Invariant `Inv(i)` for `1 ≤ i ≤ m`:
  -- There exist `j` with `i ≤ j ≤ m` (`j = i → i = m`) and two simple `Q`-paths `A` (`z → P[i]`) and `B` (`z → P[j]`),
  -- meeting ONLY at `z` (and at `r` if `i = j = m`), and disjoint from `{P[t] : i < t ≤ m, t ≠ j}`!
  let Inv (i : Nat) : Prop :=
    ∃ (hi : i < P.length) (j : Nat) (hj : j < P.length) (A B : List V),
      i ≤ j ∧ (j = i → i = m) ∧
      IsSimpleQPath G Q z (P[i]'hi) A ∧
      IsSimpleQPath G Q z (P[j]'hj) B ∧
      (∀ x ∈ A, x ∈ B → x = z ∨ (i = m ∧ x = r)) ∧
      (∀ t (ht : t < P.length), i < t → P[t]'ht ∉ A) ∧
      (∀ t (ht : t < P.length), i < t → t ≠ j → P[t]'ht ∉ B)
  -- Base case `Inv 1`:
  have hInv1 : Inv 1 := by
    have h1lt : 1 < P.length := by omega
    have hQ1 : Q (P[1]'h1lt) := hP_in_Q 1 (by omega) (by omega)
    rcases exists_internalPath_of_walkIn hzr (hno_cut (P[1]'h1lt) hQ1) with ⟨xsR, hpR, hzR⟩
    let R := z :: (xsR ++ [r])
    have hR_spec : IsSimpleQPath G (fun x => Q x ∧ x ≠ P[1]'h1lt) z r R :=
      simpleQPath_of_internalPath hzr hzR hpR
    have hR_Q : IsSimpleQPath G Q z r R :=
      ⟨hR_spec.1, hR_spec.2.1, hR_spec.2.2.1,
       fun x hx => by rcases hR_spec.2.2.2.1 x hx with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h.1),
       hR_spec.2.2.2.2⟩
    have hP1_not_R : P[1]'h1lt ∉ R := by
      intro hm
      rcases hR_spec.2.2.2.1 _ hm with h1 | h2 | h3
      · have : 1 = 0 := hP_inj 1 0 h1lt (by omega) (by rw [h1, hP_get0]); omega
      · have : 1 = m := hP_inj 1 m h1lt (by omega) (by rw [h2, hP_getm]); omega
      · exact h3.2 rfl
    let Tail1 (x : V) : Prop := ∃ t, ∃ ht : t < P.length, 1 < t ∧ P[t]'ht = x
    have hr_in_R : r ∈ R := List.mem_of_getLast? hR_Q.2.2.1
    have hr_Tail1 : Tail1 r := ⟨m, by omega, by omega, hP_getm⟩
    rcases exists_first_in_list Tail1 R ⟨r, hr_in_R, hr_Tail1⟩ with ⟨w, hwR, ⟨j, hj, hj1, rfl⟩, hfirst⟩
    rcases prefixTo_spec hR_Q hwR with ⟨hB_spec, hB_sub, _⟩
    let A : List V := [z, P[1]'h1lt]
    have h01 : z ≠ P[1]'h1lt := fun h => by
      have : 0 = 1 := hP_inj 0 1 (by omega) h1lt (by rw [hP_get0, h]); omega
    have hA_spec : IsSimpleQPath G Q z (P[1]'h1lt) A :=
      ⟨by simp [A, h01], rfl, rfl,
       fun x hx => by simp [A] at hx; rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl),
       ⟨by rw [← hP_get0]; exact hP_adj 0 h1lt, trivial⟩⟩
    refine ⟨h1lt, j, hj, A, prefixTo (P[j]'hj) R, by omega, fun h => by omega, hA_spec, hB_spec, ?_, ?_, ?_⟩
    · intro x hxA hxB
      simp [A] at hxA; rcases hxA with rfl | rfl
      · exact Or.inl rfl
      · exact absurd (hB_sub _ hxB) hP1_not_R
    · intro t ht ht1 hmem
      simp [A] at hmem; rcases hmem with h1 | h2
      · have : t = 0 := hP_inj t 0 ht (by omega) (by rw [h1, hP_get0]); omega
      · have : t = 1 := hP_inj t 1 ht h1lt h2; omega
    · intro t ht ht1 htj hmem
      have hne : P[t]'ht ≠ P[j]'hj := fun h => htj (hP_inj t j ht hj h)
      exact hfirst (P[t]'ht) hmem hne ⟨t, ht, ht1, rfl⟩
  -- Inductive step `Inv i → i < m → Inv (i + 1)`:
  have hStep : ∀ i, 1 ≤ i → i < m → Inv i → Inv (i + 1) := by
    intro i hi1 him hInvi
    rcases hInvi with ⟨hi, j, hj, A, B, hij, hjeq, hA, hB, hAB_meet, hA_tail, hB_tail⟩
    have hi_lt_j : i < j := by
      by_cases heq : j = i; · have := hjeq heq; omega
      · omega
    have hi1_lt : i + 1 < P.length := by omega
    by_cases hcase : i + 1 < j
    · -- Case 1: Append `P[i+1]` to `A`, keep `B`!
      have he_adj : G.adj (P[i]'hi) (P[i + 1]'hi1_lt) := hP_adj i hi1_lt
      have he_ne : P[i]'hi ≠ P[i + 1]'hi1_lt := fun h => G.irrefl _ (h ▸ he_adj)
      have hedge : IsSimpleQPath G Q (P[i]'hi) (P[i + 1]'hi1_lt) [P[i]'hi, P[i + 1]'hi1_lt] :=
        ⟨by simp [he_ne], rfl, rfl,
         fun x hx => by simp at hx; rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl),
         ⟨he_adj, trivial⟩⟩
      have hQi : Q (P[i]'hi) := hP_in_Q i hi1 him
      have hmeet_e : ∀ x ∈ A, x ∈ [P[i]'hi, P[i + 1]'hi1_lt] → x = P[i]'hi := fun x hxA hxe => by
        simp at hxe; rcases hxe with rfl | rfl
        · rfl
        · exact absurd hxA (hA_tail (i + 1) hi1_lt (by omega))
      rcases concat_simpleQPath (Or.inr hQi) hA hedge hmeet_e with ⟨hA', hA'_mem⟩
      refine ⟨hi1_lt, j, hj, A ++ [P[i + 1]'hi1_lt], B, by omega, fun h => by omega, hA', hB, ?_, ?_, ?_⟩
      · intro x hxA' hxB
        rcases (hA'_mem x).mp hxA' with hxA | hxe
        · rcases hAB_meet x hxA hxB with rfl | ⟨h1, _⟩; exact Or.inl rfl; omega
        · simp at hxe; rcases hxe with rfl | rfl
          · rcases hAB_meet _ (List.mem_of_getLast? hA.2.2.1) hxB with h1 | ⟨h2, _⟩; exact Or.inl h1; omega
          · exact absurd hxB (hB_tail (i + 1) hi1_lt (by omega) (by omega))
      · intro t ht ht1 hmem
        rcases (hA'_mem _).mp hmem with h1 | h2
        · exact hA_tail t ht (by omega) h1
        · simp at h2; rcases h2 with h2a | h2b
          · have : t = i := hP_inj t i ht hi h2a; omega
          · have : t = i + 1 := hP_inj t (i + 1) ht hi1_lt h2b; omega
      · intro t ht ht1 htj; exact hB_tail t ht (by omega) htj
    · -- Here `j = i + 1`!
      have hj_eq : j = i + 1 := by omega
      subst hj_eq
      by_cases hm_eq : i + 1 = m
      · -- Case 2: `i + 1 = m`! Append `r = P[m]` to `A`, DONE!
        have he_adj : G.adj (P[i]'hi) (P[i + 1]'hi1_lt) := hP_adj i hi1_lt
        have he_ne : P[i]'hi ≠ P[i + 1]'hi1_lt := fun h => G.irrefl _ (h ▸ he_adj)
        have hedge : IsSimpleQPath G Q (P[i]'hi) (P[i + 1]'hi1_lt) [P[i]'hi, P[i + 1]'hi1_lt] :=
          ⟨by simp [he_ne], rfl, rfl,
           fun x hx => by simp at hx; rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl),
           ⟨he_adj, trivial⟩⟩
        have hQi : Q (P[i]'hi) := hP_in_Q i hi1 him
        have hmeet_e : ∀ x ∈ A, x ∈ [P[i]'hi, P[i + 1]'hi1_lt] → x = P[i]'hi := fun x hxA hxe => by
          simp at hxe; rcases hxe with rfl | rfl; rfl; exact absurd hxA (hA_tail (i + 1) hi1_lt (by omega))
        rcases concat_simpleQPath (Or.inr hQi) hA hedge hmeet_e with ⟨hA', hA'_mem⟩
        refine ⟨hi1_lt, i + 1, hi1_lt, A ++ [P[i + 1]'hi1_lt], B, Nat.le_refl _, fun _ => hm_eq, hA', hB, ?_, ?_, ?_⟩
        · intro x hxA' hxB
          rcases (hA'_mem x).mp hxA' with hxA | hxe
          · rcases hAB_meet x hxA hxB with rfl | ⟨h1, _⟩; exact Or.inl rfl; omega
          · simp at hxe; rcases hxe with rfl | rfl
            · rcases hAB_meet _ (List.mem_of_getLast? hA.2.2.1) hxB with h1 | ⟨h2, _⟩; exact Or.inl h1; omega
            · right; refine ⟨hm_eq, ?_⟩; rw [← hP_getm]; congr 1
        · intro t ht ht1; omega
        · intro t ht ht1 _; omega
      · -- Case 3: `i + 1 < m`! Apply `hno_cut` to `v = P[i + 1] ∈ Q`!
        have hQv : Q (P[i + 1]'hi1_lt) := hP_in_Q (i + 1) (by omega) (by omega)
        rcases exists_internalPath_of_walkIn hzr (hno_cut (P[i + 1]'hi1_lt) hQv) with ⟨xsR, hpR, hzR⟩
        let R := z :: (xsR ++ [r])
        have hR_spec : IsSimpleQPath G (fun x => Q x ∧ x ≠ P[i + 1]'hi1_lt) z r R :=
          simpleQPath_of_internalPath hzr hzR hpR
        have hR_Q : IsSimpleQPath G Q z r R :=
          ⟨hR_spec.1, hR_spec.2.1, hR_spec.2.2.1,
           fun x hx => by rcases hR_spec.2.2.2.1 x hx with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h.1),
           hR_spec.2.2.2.2⟩
        have hv_not_R : P[i + 1]'hi1_lt ∉ R := by
          intro hm
          rcases hR_spec.2.2.2.1 _ hm with h1 | h2 | h3
          · have : i + 1 = 0 := hP_inj (i + 1) 0 hi1_lt (by omega) (by rw [h1, hP_get0]); omega
          · have : i + 1 = m := hP_inj (i + 1) m hi1_lt (by omega) (by rw [h2, hP_getm]); omega
          · exact h3.2 rfl
        -- Find LAST vertex `w` of `R` lying in `A ∪ B`!
        have hz_in_R : z ∈ R := List.Mem.head _
        have hz_in_A : z ∈ A := List.mem_of_head? hA.2.1
        rcases exists_last_in_list (fun x => x ∈ A ∨ x ∈ B) R hR_Q.1 ⟨z, hz_in_R, Or.inl hz_in_A⟩
          with ⟨w, hwR, hwAB, hlast_w⟩
        have hwv : w ≠ P[i + 1]'hi1_lt := fun h => hv_not_R (h ▸ hwR)
        rcases suffixFrom_spec hR_Q hwR with ⟨hSuf, hSuf_sub⟩
        -- Now find FIRST vertex `P[q]` of `suffixFrom w R` lying in `{P[t] : i + 1 < t ≤ m}`!
        let TailJ (x : V) : Prop := ∃ t, ∃ ht : t < P.length, i + 1 < t ∧ P[t]'ht = x
        have hr_in_Suf : r ∈ suffixFrom w R := List.mem_of_getLast? hSuf.2.2.1
        rcases exists_first_in_list TailJ (suffixFrom w R) ⟨r, hr_in_Suf, m, by omega, by omega, hP_getm⟩
          with ⟨vq, hvq_Suf, ⟨q, hq, hqj, rfl⟩, hfirst_q⟩
        rcases prefixTo_spec hSuf hvq_Suf with ⟨hR', hR'_sub, _⟩
        let R' := prefixTo (P[q]'hq) (suffixFrom w R)
        have hR'_in_Suf : ∀ x ∈ R', x ∈ suffixFrom w R := hR'_sub
        have hR'_in_R : ∀ x ∈ R', x ∈ R := fun x hx => hSuf_sub x (hR'_in_Suf x hx)
        have hR'_disj_AB : ∀ x ∈ R', x ≠ w → x ∉ A ∧ x ∉ B := fun x hx hxw => by
          have h := hlast_w x (hR'_in_Suf x hx) hxw
          exact ⟨fun ha => h (Or.inl ha), fun hb => h (Or.inr hb)⟩
        have hR'_tail : ∀ t (ht : t < P.length), i + 1 < t → t ≠ q → P[t]'ht ∉ R' := fun t ht ht1 htq hm =>
          hfirst_q _ hm (fun h => htq (hP_inj t q ht hq h)) ⟨t, ht, ht1, rfl⟩
        have hQw : w = z ∨ Q w := by
          rcases hR_Q.2.2.2.1 w hwR with rfl | rfl | hqw
          · exact Or.inl rfl
          · exfalso
            rcases hwAB with hwA | hwB
            · exact hA_tail m (by omega) him (by rw [hP_getm]; exact hwA)
            · exact hB_tail m (by omega) him (by omega) (by rw [hP_getm]; exact hwB)
          · exact Or.inr hqw
        rcases hwAB with hwA | hwB
        · -- Subcase 3a (`w ∈ A`): `A_new = A[z → w] ++ R'.tail` (`z → P[q]`), `B_new = B` (`z → P[i+1]`), swap!
          rcases prefixTo_spec hA hwA with ⟨hA_pre, hA_pre_sub, _⟩
          have hmeet_AR' : ∀ x ∈ prefixTo w A, x ∈ R' → x = w := fun x hx1 hx2 =>
            Classical.byContradiction fun hxw => (hR'_disj_AB x hx2 hxw).1 (hA_pre_sub x hx1)
          rcases concat_simpleQPath hQw hA_pre hR' hmeet_AR' with ⟨hA_new, hA_new_mem⟩
          refine ⟨hi1_lt, q, hq, B, prefixTo w A ++ R'.tail, by omega, fun h => by omega, hB, hA_new, ?_, ?_, ?_⟩
          · intro x hxB hxAn
            rcases (hA_new_mem x).mp hxAn with hxAp | hxR'
            · rcases hAB_meet x (hA_pre_sub x hxAp) hxB with rfl | ⟨h1, _⟩; exact Or.inl rfl; omega
            · by_cases hxw : x = w
              · subst hxw
                rcases hAB_meet x hwA hxB with rfl | ⟨h1, _⟩; exact Or.inl rfl; omega
              · exact absurd hxB (hR'_disj_AB x hxR' hxw).2
          · intro t ht ht1; exact hB_tail t ht (by omega) (by omega)
          · intro t ht ht1 htq hm
            rcases (hA_new_mem _).mp hm with h1 | h2
            · exact hA_tail t ht (by omega) (hA_pre_sub _ h1)
            · exact hR'_tail t ht ht1 htq h2
        · -- Subcase 3b (`w ∈ B`): if `w = z`, handled identically by Subcase 3a; else `w ∈ B \ {z}`!
          by_cases hwz : w = z
          · subst w
            have hzA : z ∈ A := List.mem_of_head? hA.2.1
            rcases prefixTo_spec hA hzA with ⟨hA_pre, hA_pre_sub, _⟩
            have hmeet_AR' : ∀ x ∈ prefixTo z A, x ∈ R' → x = z := fun x hx1 hx2 =>
              Classical.byContradiction fun hxz => (hR'_disj_AB x hx2 hxz).1 (hA_pre_sub x hx1)
            rcases concat_simpleQPath (Or.inl rfl) hA_pre hR' hmeet_AR' with ⟨hA_new, hA_new_mem⟩
            refine ⟨hi1_lt, q, hq, B, prefixTo z A ++ R'.tail, by omega, fun h => by omega, hB, hA_new, ?_, ?_, ?_⟩
            · intro x hxB hxAn
              rcases (hA_new_mem x).mp hxAn with hxAp | hxR'
              · rcases hAB_meet x (hA_pre_sub x hxAp) hxB with rfl | ⟨h1, _⟩; exact Or.inl rfl; omega
              · by_cases hxz : x = z
                · exact Or.inl hxz
                · exact absurd hxB (hR'_disj_AB x hxR' hxz).2
            · intro t ht ht1; exact hB_tail t ht (by omega) (by omega)
            · intro t ht ht1 htq hm
              rcases (hA_new_mem _).mp hm with h1 | h2
              · exact hA_tail t ht (by omega) (hA_pre_sub _ h1)
              · exact hR'_tail t ht ht1 htq h2
          · -- `w ∈ B \ {z}`: `A_new = A ++ [P[i+1]]` (`z → P[i+1]`), `B_new = B[z → w] ++ R'.tail` (`z → P[q]`)!
            have he_adj : G.adj (P[i]'hi) (P[i + 1]'hi1_lt) := hP_adj i hi1_lt
            have he_ne : P[i]'hi ≠ P[i + 1]'hi1_lt := fun h => G.irrefl _ (h ▸ he_adj)
            have hedge : IsSimpleQPath G Q (P[i]'hi) (P[i + 1]'hi1_lt) [P[i]'hi, P[i + 1]'hi1_lt] :=
              ⟨by simp [he_ne], rfl, rfl,
               fun x hx => by simp at hx; rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl),
               ⟨he_adj, trivial⟩⟩
            have hQi : Q (P[i]'hi) := hP_in_Q i hi1 him
            have hmeet_e : ∀ x ∈ A, x ∈ [P[i]'hi, P[i + 1]'hi1_lt] → x = P[i]'hi := fun x hxA hxe => by
              simp at hxe; rcases hxe with rfl | rfl; rfl; exact absurd hxA (hA_tail (i + 1) hi1_lt (by omega))
            rcases concat_simpleQPath (Or.inr hQi) hA hedge hmeet_e with ⟨hA_new, hA_new_mem⟩
            rcases prefixTo_spec hB hwB with ⟨hB_pre, hB_pre_sub, hv_not_Bpre⟩
            have hmeet_BR' : ∀ x ∈ prefixTo w B, x ∈ R' → x = w := fun x hx1 hx2 =>
              Classical.byContradiction fun hxw => (hR'_disj_AB x hx2 hxw).2 (hB_pre_sub x hx1)
            rcases concat_simpleQPath hQw hB_pre hR' hmeet_BR' with ⟨hB_new, hB_new_mem⟩
            refine ⟨hi1_lt, q, hq, A ++ [P[i + 1]'hi1_lt], prefixTo w B ++ R'.tail, by omega, fun h => by omega, hA_new, hB_new, ?_, ?_, ?_⟩
            · intro x hxAn hxBn
              rcases (hA_new_mem x).mp hxAn with hxA | hxe
              · rcases (hB_new_mem x).mp hxBn with hxBp | hxR'
                · rcases hAB_meet x hxA (hB_pre_sub x hxBp) with rfl | ⟨h1, _⟩; exact Or.inl rfl; omega
                · by_cases hxw : x = w
                  · subst hxw
                    rcases hAB_meet x hxA hwB with rfl | ⟨h1, _⟩; exact absurd rfl hwz; omega
                  · exact absurd hxA (hR'_disj_AB x hxR' hxw).1
              · simp at hxe; rcases hxe with rfl | rfl
                · have hPiA : P[i]'hi ∈ A := List.mem_of_getLast? hA.2.2.1
                  rcases (hB_new_mem _).mp hxBn with hxBp | hxR'
                  · rcases hAB_meet _ hPiA (hB_pre_sub _ hxBp) with h1 | ⟨h2, _⟩; exact Or.inl h1; omega
                  · by_cases hxw : P[i]'hi = w
                    · rcases hAB_meet _ hPiA (hxw ▸ hwB) with h1 | ⟨h2, _⟩; exact absurd (hxw.symm.trans h1) hwz; omega
                    · exact absurd hPiA (hR'_disj_AB _ hxR' hxw).1
                · rcases (hB_new_mem _).mp hxBn with hxBp | hxR'
                  · exact absurd hxBp (hv_not_Bpre hwv)
                  · exact absurd (hR'_in_R _ hxR') hv_not_R
            · intro t ht ht1 hm
              rcases (hA_new_mem _).mp hm with h1 | h2
              · exact hA_tail t ht (by omega) h1
              · simp at h2; rcases h2 with h2a | h2b
                · have : t = i := hP_inj t i ht hi h2a; omega
                · have : t = i + 1 := hP_inj t (i + 1) ht hi1_lt h2b; omega
            · intro t ht ht1 htq hm
              rcases (hB_new_mem _).mp hm with h1 | h2
              · exact hB_tail t ht (by omega) (by omega) (hB_pre_sub _ h1)
              · exact hR'_tail t ht ht1 htq h2
  -- Induct from `1` up to `m`:
  have hInv_all : ∀ k, 1 + k ≤ m → Inv (1 + k) := by
    intro k; induction k with
    | zero => intro _; exact hInv1
    | succ d ih => intro hle; exact hStep (1 + d) (by omega) (by omega) (ih (by omega))
  rcases hInv_all (m - 1) (by omega) with ⟨hm_lt, j, hj, A, B, hmj, _, hA, hB, hAB_meet, _, _⟩
  have hm_eq : 1 + (m - 1) = m := by omega
  have hj_eq : j = m := by omega
  have hA' : IsSimpleQPath G Q z r A := by
    have heq : P[1 + (m - 1)]'hm_lt = r := by rw [← hP_getm]; congr 1
    rwa [heq] at hA
  have hB' : IsSimpleQPath G Q z r B := by
    have heq : P[j]'hj = r := by rw [← hP_getm]; congr 1
    rwa [heq] at hB
  rcases internalPath_of_simpleQPath hzr hnz hnr hA' with ⟨xs1, hp1, hz1, rfl⟩
  rcases internalPath_of_simpleQPath hzr hnz hnr hB' with ⟨xs2, hp2, hz2, rfl⟩
  refine ⟨xs1, xs2, hp1, hz1, hp2, hz2, fun x hx1 hx2 => ?_⟩
  have h1 : x ∈ z :: (xs1 ++ [r]) := List.Mem.tail z (List.mem_append_left _ hx1)
  have h2 : x ∈ z :: (xs2 ++ [r]) := List.Mem.tail z (List.mem_append_left _ hx2)
  rcases hAB_meet x h1 h2 with rfl | ⟨_, rfl⟩
  · exact hz1 hx1
  · exact internalPath_end_not_mem hp1 hx1

/-- **Rerouting Lemma:**
    Given two internally disjoint `z`–`a` paths in `Q` and one `z`–`b` path in `Q`,
    there exist internally disjoint `z`–`a` and `z`–`b` paths in `Q`! -/
theorem two_paths_to_ab {V : Type} [DecidableEq V] {G : Graph V} {Q : V → Prop}
    {z a b : V} (hab : a ≠ b) (hza : z ≠ a) (hzb : z ≠ b)
    (hnz : ¬ Q z) (hna : ¬ Q a) (hnb : ¬ Q b)
    {xs1 xs2 xsb : List V}
    (hp1 : InternalPath G Q z a xs1) (hz1 : z ∉ xs1)
    (hp2 : InternalPath G Q z a xs2) (hz2 : z ∉ xs2)
    (hdisj12 : ∀ x ∈ xs1, x ∉ xs2)
    (hpb : InternalPath G Q z b xsb) (hzb_not : z ∉ xsb) :
    ∃ (ysa ysb : List V),
      InternalPath G Q z a ysa ∧ z ∉ ysa ∧ b ∉ ysa ∧
      InternalPath G Q z b ysb ∧ z ∉ ysb ∧ a ∉ ysb ∧
      ∀ x ∈ ysa, x ∉ ysb := by
  classical
  have hnot_ab_Q : ∀ {xs : List V}, (∀ x ∈ xs, Q x) → a ∉ xs ∧ b ∉ xs := fun hQ =>
    ⟨fun h => hna (hQ a h), fun h => hnb (hQ b h)⟩
  let Pa1 := z :: (xs1 ++ [a])
  let Pa2 := z :: (xs2 ++ [a])
  let Pb := z :: (xsb ++ [b])
  have hPa1 : IsSimpleQPath G Q z a Pa1 := simpleQPath_of_internalPath hza hz1 hp1
  have hPa2 : IsSimpleQPath G Q z a Pa2 := simpleQPath_of_internalPath hza hz2 hp2
  have hPb : IsSimpleQPath G Q z b Pb := simpleQPath_of_internalPath hzb hzb_not hpb
  by_cases hhit : ∃ x ∈ xsb, x ∈ xs1 ∨ x ∈ xs2
  · -- Find the LAST vertex `u` of `Pb` lying in `xs1 ∪ xs2`!
    rcases exists_last_in_list (fun x => x ∈ xs1 ∨ x ∈ xs2) Pb hPb.1
        (by rcases hhit with ⟨x, hx, h12⟩; exact ⟨x, List.Mem.tail z (List.mem_append_left _ hx), h12⟩)
      with ⟨u, huPb, hu12, hlast_u⟩
    have hQu : Q u := by
      rcases hu12 with h1 | h2
      · exact internalPath_mem_S hp1 u h1
      · exact internalPath_mem_S hp2 u h2
    rcases suffixFrom_spec hPb huPb with ⟨hSuf, hSuf_sub⟩
    rcases hu12 with hu1 | hu2
    · -- `u ∈ xs1`: splice `Pa1[z → u] ++ Pb[u → b].tail` (disjoint from `Pa2`)!
      have huPa1 : u ∈ Pa1 := List.Mem.tail z (List.mem_append_left _ hu1)
      rcases prefixTo_spec hPa1 huPa1 with ⟨hPre, hPre_sub, ha_not_Pre⟩
      have hua : u ≠ a := fun h => hna (h ▸ hQu)
      have hmeet : ∀ x ∈ prefixTo u Pa1, x ∈ suffixFrom u Pb → x = u := fun x hx1 hx2 => by
        apply Classical.byContradiction; intro hxu
        have hxPa1 := hPre_sub x hx1
        have hxPb := hSuf_sub x hx2
        rcases List.mem_cons.mp hxPa1 with hxz | hx1'
        · subst x
          have huz : u ≠ z := fun h => hnz (h ▸ hQu)
          unfold suffixFrom at hx2; simp only [Ne.symm huz, ↓reduceIte] at hx2
          have hz_in : z ∈ xsb ++ [b] := suffixFrom_subset hx2
          rcases List.mem_append.mp hz_in with h1 | h2
          · exact hzb_not h1
          · simp at h2; exact hzb h2
        · rcases List.mem_append.mp hx1' with hxs1 | hxa
          · exact hlast_u x hx2 hxu (Or.inl hxs1)
          · simp at hxa; subst hxa; exact ha_not_Pre hua hx1
      rcases concat_simpleQPath (Or.inr hQu) hPre hSuf hmeet with ⟨hNewB, hNewB_mem⟩
      rcases internalPath_of_simpleQPath hzb hnz hnb hNewB with ⟨ysb, hpyb, hzy, hEqB⟩
      have hna_ysb := (hnot_ab_Q (internalPath_mem_S hpyb)).1
      have hnb_xs2 := (hnot_ab_Q (internalPath_mem_S hp2)).2
      refine ⟨xs2, ysb, hp2, hz2, hnb_xs2, hpyb, hzy, hna_ysb, fun x hx2 hxy => ?_⟩
      have hxNew : x ∈ prefixTo u Pa1 ++ (suffixFrom u Pb).tail := by
        rw [hEqB]; exact List.Mem.tail z (List.mem_append_left _ hxy)
      rcases (hNewB_mem x).mp hxNew with hxPre | hxSuf
      · rcases List.mem_cons.mp (hPre_sub x hxPre) with rfl | hr
        · exact hz2 hx2
        · rcases List.mem_append.mp hr with hx1 | hxa
          · exact hdisj12 x hx1 hx2
          · simp at hxa; exact hna (hxa ▸ internalPath_mem_S hp2 x hx2)
      · by_cases hxu : x = u
        · exact hdisj12 u hu1 (hxu ▸ hx2)
        · exact hlast_u x hxSuf hxu (Or.inr hx2)
    · -- `u ∈ xs2`: splice `Pa2[z → u] ++ Pb[u → b].tail` (disjoint from `Pa1`)!
      have huPa2 : u ∈ Pa2 := List.Mem.tail z (List.mem_append_left _ hu2)
      rcases prefixTo_spec hPa2 huPa2 with ⟨hPre, hPre_sub, ha_not_Pre⟩
      have hua : u ≠ a := fun h => hna (h ▸ hQu)
      have hmeet : ∀ x ∈ prefixTo u Pa2, x ∈ suffixFrom u Pb → x = u := fun x hx1 hx2 => by
        apply Classical.byContradiction; intro hxu
        have hxPa2 := hPre_sub x hx1
        rcases List.mem_cons.mp hxPa2 with hxz | hx2'
        · subst x
          have huz : u ≠ z := fun h => hnz (h ▸ hQu)
          unfold suffixFrom at hx2; simp only [Ne.symm huz, ↓reduceIte] at hx2
          have hz_in : z ∈ xsb ++ [b] := suffixFrom_subset hx2
          rcases List.mem_append.mp hz_in with h1 | h2
          · exact hzb_not h1
          · simp at h2; exact hzb h2
        · rcases List.mem_append.mp hx2' with hxs2 | hxa
          · exact hlast_u x hx2 hxu (Or.inr hxs2)
          · simp at hxa; subst hxa; exact ha_not_Pre hua hx1
      rcases concat_simpleQPath (Or.inr hQu) hPre hSuf hmeet with ⟨hNewB, hNewB_mem⟩
      rcases internalPath_of_simpleQPath hzb hnz hnb hNewB with ⟨ysb, hpyb, hzy, hEqB⟩
      have hna_ysb := (hnot_ab_Q (internalPath_mem_S hpyb)).1
      have hnb_xs1 := (hnot_ab_Q (internalPath_mem_S hp1)).2
      refine ⟨xs1, ysb, hp1, hz1, hnb_xs1, hpyb, hzy, hna_ysb, fun x hx1 hxy => ?_⟩
      have hxNew : x ∈ prefixTo u Pa2 ++ (suffixFrom u Pb).tail := by
        rw [hEqB]; exact List.Mem.tail z (List.mem_append_left _ hxy)
      rcases (hNewB_mem x).mp hxNew with hxPre | hxSuf
      · rcases List.mem_cons.mp (hPre_sub x hxPre) with rfl | hr
        · exact hz1 hx1
        · rcases List.mem_append.mp hr with hx2 | hxa
          · exact hdisj12 x hx1 hx2
          · simp at hxa; exact hna (hxa ▸ internalPath_mem_S hp1 x hx1)
      · by_cases hxu : x = u
        · exact hdisj12 x hx1 (hxu ▸ hu2)
        · exact hlast_u x hxSuf hxu (Or.inl hx1)
  · -- `xsb` is already disjoint from `xs1 ∪ xs2`!
    exact ⟨xs1, xsb, hp1, hz1, (hnot_ab_Q (internalPath_mem_S hp1)).2,
      hpb, hzb_not, (hnot_ab_Q (internalPath_mem_S hpb)).1,
      fun x hx1 hxb => hhit ⟨x, hxb, Or.inl hx1⟩⟩

/-! ## 3. Restricted-Departure Double Delivery -/

/-- Single legal step whose source vertex `u` does NOT satisfy `Forbid`. -/
def StepAvoid {V : Type} (G : Graph V) (Forbid : V → Prop) (A B : Board V) : Prop :=
  ∃ u v : V, G.adj u v ∧ ¬ Forbid u ∧ 2 ≤ A u ∧ B u + 2 = A u ∧ B v = A v + 1 ∧
    ∀ w : V, w ≠ u → w ≠ v → B w = A w

inductive ReachAvoid {V : Type} (G : Graph V) (Forbid : V → Prop) : Board V → Board V → Prop where
  | refl (A : Board V) : ReachAvoid G Forbid A A
  | tail {A B C : Board V} : ReachAvoid G Forbid A B → StepAvoid G Forbid B C → ReachAvoid G Forbid A C

theorem reachAvoid_trans {V : Type} {G : Graph V} {F : V → Prop} {A B C : Board V}
    (h1 : ReachAvoid G F A B) (h2 : ReachAvoid G F B C) : ReachAvoid G F A C := by
  induction h2 with
  | refl => exact h1
  | tail _ hs ih => exact .tail ih hs

theorem reachAvoid_add {V : Type} {G : Graph V} {F : V → Prop} {A1 B1 A2 B2 : Board V}
    (h1 : ReachAvoid G F A1 B1) (h2 : ReachAvoid G F A2 B2) :
    ReachAvoid G F (addBoard A1 A2) (addBoard B1 B2) := by
  have hleft : ∀ {X Y : Board V} (R : Board V), ReachAvoid G F X Y →
      ReachAvoid G F (addBoard X R) (addBoard Y R) := by
    intro X Y R hr; induction hr with
    | refl => exact .refl _
    | tail _ hs ih =>
      rcases hs with ⟨u, v, hadj, hnf, hge, hu, hv, hoth⟩
      exact .tail ih ⟨u, v, hadj, hnf, by unfold addBoard; omega, by unfold addBoard; omega,
        by unfold addBoard; omega, fun w hwu hwv => by unfold addBoard; rw [hoth w hwu hwv]⟩
  have hcomm : ∀ X Y : Board V, addBoard X Y = addBoard Y X := fun X Y => funext fun w => by unfold addBoard; omega
  have hstep1 := hleft A2 h1
  have hstep2 := hleft B1 h2
  rw [hcomm A2 B1, hcomm B2 B1] at hstep2
  exact reachAvoid_trans hstep1 hstep2

/-- **Additive potential monotonicity under `ReachAvoid`:**
    Any additive vertex potential that never increases under non-forbidden steps never increases along `ReachAvoid`. -/
theorem additive_potential_reachAvoid {V : Type} [DecidableEq V] {G : Graph V} {F : V → Prop}
    (pot : V → Nat → Nat)
    (hstep : ∀ u v : V, G.adj u v → ¬ F u → ∀ x y : Nat, 2 ≤ x →
      pot u (x - 2) + pot v (y + 1) ≤ pot u x + pot v y)
    {A B : Board V} (hr : ReachAvoid G F A B) :
    total G.verts (fun v => pot v (B v)) ≤ total G.verts (fun v => pot v (A v)) := by
  induction hr with
  | refl => exact Nat.le_refl _
  | @tail X Y _ hs ih =>
    refine Nat.le_trans ?_ ih
    rcases hs with ⟨u, v, hadj, hnf, hge, hu, hv, hoth⟩
    have huv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
    have hYu : Y u = X u - 2 := by omega
    have haux : ∀ l : List V, l.Nodup →
        total l (fun w => pot w (Y w)) + (if u ∈ l then pot u (X u) else 0) + (if v ∈ l then pot v (X v) else 0) =
        total l (fun w => pot w (X w)) + (if u ∈ l then pot u (Y u) else 0) + (if v ∈ l then pot v (Y v) else 0) := by
      intro l hnd; induction l with
      | nil => simp
      | cons a rest ih' =>
        rw [List.nodup_cons] at hnd; have ih'' := ih' hnd.2
        simp only [total_cons, List.mem_cons]
        by_cases hau : a = u
        · subst hau; simp only [true_or, ↓reduceIte, hnd.1, Ne.symm huv, false_or] at ih'' ⊢; omega
        · by_cases hav : a = v
          · subst hav; simp only [huv, false_or, true_or, ↓reduceIte, hnd.1] at ih'' ⊢; omega
          · simp only [Ne.symm hau, Ne.symm hav, false_or, hoth a hau hav] at ih'' ⊢; omega
    have hfull := haux G.verts G.nodup
    simp only [G.complete u, G.complete v, ↓reduceIte] at hfull
    have hpot := hstep u v hadj hnf (X u) (X v) hge
    rw [← hYu, ← hv] at hpot; omega

/-- **Forbidden-Departure Lemma:**
    If `C` fails `e_r + e_{r'}` (`r ≠ r'`) and `Delivers G C r 2`, then `C` reaches a board `E` with `2 ≤ E r`
    WITHOUT ever executing a move departing from `r`, `r'`, or any common neighbor of `r` and `r'`. -/
theorem delivers_two_restricted {V : Type} [DecidableEq V] (G : Graph V)
    {C : Board V} {r r' : V} (_hne : r ≠ r')
    (hfail : ¬ CoversDist G C (addBoard (single r 1) (single r' 1)))
    (hdel : Delivers G C r 2) :
    let Forbid : V → Prop := fun u => u = r ∨ u = r' ∨ (G.adj u r ∧ G.adj u r')
    ∃ E, ReachAvoid G Forbid C E ∧ 2 ≤ E r := by
  intro Forbid
  rcases (delivers_split G C r 1 1).mp hdel with ⟨B1, B2, hle, hs1, hs2⟩
  -- For any `B` solving `r` with complement `B_other` (`B + B_other ≤ C`) solving `r`:
  -- a shortest `ReachN` from `B` to `r` NEVER departs from `Forbid`!
  have hclean : ∀ {B B_oth : Board V}, leBoard (addBoard B B_oth) C →
      Solves G B r → Solves G B_oth r →
      ∃ E, ReachAvoid G Forbid B E ∧ 1 ≤ E r := by
    intro B B_oth hleB hB hOth
    have hP : ∃ k, ∃ E, ReachN G k B E ∧ 1 ≤ E r := by
      rcases hB with ⟨E, hrE, hEr⟩
      rcases reach_iff_exists_reachN.mp hrE with ⟨k, hrk⟩
      exact ⟨k, E, hrk, hEr⟩
    -- Take minimal `k` by strong induction on `k`!
    have hmin : ∀ (k : Nat) (X : Board V), Reach G B X →
        (∃ E, ReachN G k X E ∧ 1 ≤ E r) →
        ∃ E, ReachAvoid G Forbid X E ∧ 1 ≤ E r := by
      intro k; induction k with
      | zero =>
        intro X _ ⟨E, hr0, hEr⟩
        cases hr0; exact ⟨X, .refl X, hEr⟩
      | succ d ih =>
        intro X hrBX ⟨E, hrd, hEr⟩
        by_cases hXr : 1 ≤ X r
        · exact ⟨X, .refl X, hXr⟩
        · -- Peel the first step `X → X1` from `ReachN G (d + 1) X E`:
          have hpeel : ∀ {n : Nat} {A Z : Board V}, ReachN G (n + 1) A Z →
              ∃ A1, Step G A A1 ∧ ReachN G n A1 Z := by
            intro n; induction n with
            | zero =>
              intro A Z h1; cases h1 with
              | succ h0 hs => cases h0; exact ⟨Z, hs, .zero Z⟩
            | succ m ihm =>
              intro A Z hm; cases hm with
              | succ hprev hs =>
                rcases ihm hprev with ⟨A1, hs1, hr1⟩
                exact ⟨A1, hs1, .succ hr1 hs⟩
          rcases hpeel hrd with ⟨X1, hs1, hr1⟩
          rcases hs1 with ⟨u, v, hadj, hge, hu, hv, hoth⟩
          have hnf : ¬ Forbid u := by
            intro hfu
            rcases hfu with hur | hur' | ⟨_, hur'⟩
            · subst u; omega
            · subst u
              have hsol_r' : Solves G B r' := ⟨X, hrBX, by omega⟩
              have hcov : CoversDist G C (addBoard (single r 1) (single r' 1)) :=
                (coversDist_split G C (single r 1) (single r' 1)).mpr
                  ⟨B_oth, B, fun w => by have := hleB w; unfold addBoard at this ⊢; omega,
                   delivers_iff_coversDist_single.mp hOth, delivers_iff_coversDist_single.mp hsol_r'⟩
              exact hfail hcov
            · -- `X u ≥ 2` and `G.adj u r'`, so `X → afterStep X u r'` puts `1` on `r'`!
              have hsol_r' : Solves G B r' :=
                ⟨afterStep X u r', .tail hrBX (step_afterStep hur' hge),
                 by have : u ≠ r' := fun h => G.irrefl u (h ▸ hur'); simp [afterStep, Ne.symm this]⟩
              have hcov : CoversDist G C (addBoard (single r 1) (single r' 1)) :=
                (coversDist_split G C (single r 1) (single r' 1)).mpr
                  ⟨B_oth, B, fun w => by have := hleB w; unfold addBoard at this ⊢; omega,
                   delivers_iff_coversDist_single.mp hOth, delivers_iff_coversDist_single.mp hsol_r'⟩
              exact hfail hcov
          rcases ih X1 (.tail hrBX ⟨u, v, hadj, hge, hu, hv, hoth⟩) ⟨E, hr1, hEr⟩ with ⟨E', hrE', hE'r⟩
          exact ⟨E', reachAvoid_trans (.tail (.refl X) ⟨u, v, hadj, hnf, hge, hu, hv, hoth⟩) hrE', hE'r⟩
    rcases hP with ⟨k, E, hrk, hEr⟩
    exact hmin k B (.refl B) ⟨E, hrk, hEr⟩
  rcases hclean hle hs1 hs2 with ⟨E1, hr1, hE1⟩
  rcases hclean (fun w => by have := hle w; unfold addBoard at this ⊢; omega) hs2 hs1 with ⟨E2, hr2, hE2⟩
  let Rem : Board V := fun w => C w - (B1 w + B2 w)
  have hC_eq : C = addBoard (addBoard B1 B2) Rem := funext fun w => by
    have hlew := hle w; dsimp only [addBoard, Rem] at hlew ⊢; omega
  have hr_all : ReachAvoid G Forbid C (addBoard (addBoard E1 E2) Rem) := by
    rw [hC_eq]; exact reachAvoid_add (reachAvoid_add hr1 hr2) (.refl Rem)
  exact ⟨addBoard (addBoard E1 E2) Rem, hr_all, by unfold addBoard; omega⟩

/-! ## 4. §1 & §2: Residual Bound, No `c ≤ 3` Delivery, No `c = 4` Delivery -/

/-- **Residual Inequality:**
    If `C` of mass `M = π_2(G)` fails `e_a + e_b` (`a ≠ b`), and `A ≤ C` of mass `c` solves `a`,
    then `B = subBoard C A` fails `b` and satisfies `∀ w, B w ≤ c - 2`. -/
theorem diam2_residual_bound {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    {a b : V} (_hab : a ≠ b) {C A : Board V}
    (hCm : mass G C = piK G hconn 2)
    (hfail : ¬ CoversDist G C (addBoard (single a 1) (single b 1)))
    (hAle : leBoard A C) (hAsol : Solves G A a) :
    let B : Board V := fun w => C w - A w
    ¬ Solves G B b ∧ ∀ w : V, B w ≤ mass G A - 2 := by
  intro B
  have hCB : addBoard A B = C := funext fun w => by have := hAle w; unfold addBoard B; omega
  have hmass_B : mass G A + mass G B = mass G C := by
    have := mass_add G A B; rw [hCB] at this; omega
  have hBfail : ¬ Solves G B b := fun hBs =>
    hfail ((coversDist_split G C (single a 1) (single b 1)).mpr
      ⟨A, B, fun w => by rw [← hCB]; exact Nat.le_refl _,
       delivers_iff_coversDist_single.mp hAsol, delivers_iff_coversDist_single.mp hBs⟩)
  refine ⟨hBfail, fun w => ?_⟩
  let k := B w
  let B' := addBoard B (single w (k + 1))
  have hfail2 : ¬ Delivers G B' b 2 := by
    intro hdel2
    rcases (delivers_split G B' b 1 1).mp hdel2 with ⟨X1, X2, hle, hX1, hX2⟩
    have hXw : X1 w + X2 w ≤ 2 * k + 1 := by
      have := hle w; unfold B' addBoard single at this; simp at this; omega
    by_cases h1 : X1 w ≤ k
    · have hX1_le : leBoard X1 B := fun u => by
        have := hle u; unfold B' addBoard single at this
        by_cases huw : u = w; · subst huw; omega
        · simp [huw] at this; omega
      exact hBfail (delivers_mono G hX1_le hX1)
    · have h2 : X2 w ≤ k := by omega
      have hX2_le : leBoard X2 B := fun u => by
        have := hle u; unfold B' addBoard single at this
        by_cases huw : u = w; · subst huw; omega
        · simp [huw] at this; omega
      exact hBfail (delivers_mono G hX2_le hX2)
  have hlt : mass G B' < piK G hconn 2 := by
    apply Classical.byContradiction; intro hge
    exact hfail2 ((piK_spec G hconn 2).1 b B' (by omega))
  have hmB' : mass G B' = mass G B + (k + 1) := by
    unfold B'; rw [mass_add, mass_single]
  omega

/-- Helper: if `B w ≤ 1` everywhere and `B a = 0` and `B b = 0` (`a ≠ b`), then `mass G B ≤ G.order - 2`. -/
private theorem mass_le_order_sub_two_of_le_one {V : Type} [DecidableEq V] (G : Graph V)
    {a b : V} (hab : a ≠ b) {B : Board V}
    (hBa : B a = 0) (hBb : B b = 0) (hle1 : ∀ w, B w ≤ 1) :
    mass G B + 2 ≤ G.order := by
  have haux : ∀ (l : List V), l.Nodup → a ∈ l → b ∈ l → total l B + 2 ≤ l.length := by
    intro l hnd ha hb; induction l with
    | nil => cases ha
    | cons x rs ih =>
      rw [List.nodup_cons] at hnd; simp only [total_cons, List.length_cons]
      rcases List.mem_cons.mp ha with rfl | har
      · have hbr : b ∈ rs := by rcases List.mem_cons.mp hb with h | h; exact absurd h.symm hab; exact h
        have h2 : ∀ xs : List V, xs.Nodup → b ∈ xs → total xs B + 1 ≤ xs.length := by
          intro xs hnx hbx; induction xs with
          | nil => cases hbx
          | cons y ys ihy =>
            rw [List.nodup_cons] at hnx; simp only [total_cons, List.length_cons]
            rcases List.mem_cons.mp hbx with rfl | hbr'
            · have hle : total ys B ≤ ys.length := by
                have h1 : total ys B ≤ total ys (fun _ => 1) := total_le_total fun w _ => hle1 w
                rw [total_const, Nat.mul_one] at h1; exact h1
              omega
            · have := ihy hnx.2 hbr'; have := hle1 y; omega
        have := h2 rs hnd.2 hbr; omega
      · rcases List.mem_cons.mp hb with rfl | hbr
        · have h2 : ∀ xs : List V, xs.Nodup → a ∈ xs → total xs B + 1 ≤ xs.length := by
            intro xs hnx hax; induction xs with
            | nil => cases hax
            | cons y ys ihy =>
              rw [List.nodup_cons] at hnx; simp only [total_cons, List.length_cons]
              rcases List.mem_cons.mp hax with rfl | har'
              · have hle : total ys B ≤ ys.length := by
                  have h1 : total ys B ≤ total ys (fun _ => 1) := total_le_total fun w _ => hle1 w
                  rw [total_const, Nat.mul_one] at h1; exact h1
                omega
              · have := ihy hnx.2 har'; have := hle1 y; omega
          have := h2 rs hnd.2 har; omega
        · have := ih hnd.2 har hbr; have := hle1 x; omega
  exact haux G.verts G.nodup (G.complete a) (G.complete b)

/-- **No delivery of mass ≤ 3:**
    For `C` of mass `π_2(G)` failing `e_a + e_b` (`a ≠ b`), no subboard `A ≤ C` of mass `≤ 3` solves `a` or `b`.
    In particular: `C a = C b = 0`, every pile `C w ≥ 2` is nonadjacent to `a` and `b`, and every gate is empty! -/
theorem diam2_no_le3_delivery {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (hord : 2 ≤ G.order) {a b : V} (hab : a ≠ b) {C : Board V}
    (hCm : mass G C = piK G hconn 2)
    (hfail : ¬ CoversDist G C (addBoard (single a 1) (single b 1))) :
    (∀ A : Board V, leBoard A C → mass G A ≤ 3 → ¬ Solves G A a ∧ ¬ Solves G A b) ∧
    C a = 0 ∧ C b = 0 ∧
    (∀ w : V, 2 ≤ C w → ¬ G.adj w a ∧ ¬ G.adj w b) ∧
    (∀ w g : V, 2 ≤ C w → G.adj w g → (G.adj g a ∨ G.adj g b) → C g = 0) := by
  have hM_ge : G.order + 2 ≤ piK G hconn 2 := by
    have := piK_ge_n_add_2t_sub_2 G hconn hord 2 (by omega); omega
  -- First show `C a = 0` and `C b = 0` directly (using `piK 1 + 2 ≤ piK 2`):
  have hgap : piK G hconn 1 + 2 ≤ piK G hconn 2 :=
    piK_add_two_gap G hconn hord 1 (by omega)
  have hCa : C a = 0 := by
    by_cases h : 1 ≤ C a
    · exfalso
      have hsol_b : Solves G (decAt C a) b := (piK_spec G hconn 1).1 b _ (by have := mass_decAt G h; omega)
      exact hfail ((coversDist_split G C (single a 1) (single b 1)).mpr
        ⟨single a 1, decAt C a, fun w => by
          by_cases hwa : w = a; · subst hwa; simp [addBoard, single, decAt]; omega
          · simp [addBoard, single, decAt, hwa],
         ⟨single a 1, .refl _, leBoard_refl _⟩, delivers_iff_coversDist_single.mp hsol_b⟩)
    · omega
  have hCb : C b = 0 := by
    by_cases h : 1 ≤ C b
    · exfalso
      have hsol_a : Solves G (decAt C b) a := (piK_spec G hconn 1).1 a _ (by have := mass_decAt G h; omega)
      exact hfail ((coversDist_split G C (single a 1) (single b 1)).mpr
        ⟨decAt C b, single b 1, fun w => by
          by_cases hwb : w = b; · subst hwb; simp [addBoard, single, decAt]; omega
          · simp [addBoard, single, decAt, hwb],
         delivers_iff_coversDist_single.mp hsol_a, ⟨single b 1, .refl _, leBoard_refl _⟩⟩)
    · omega
  have hno3 : ∀ (r r' : V), r ≠ r' → ¬ CoversDist G C (addBoard (single r 1) (single r' 1)) →
      C r = 0 → C r' = 0 →
      ∀ A : Board V, leBoard A C → mass G A ≤ 3 → ¬ Solves G A r := by
    intro r r' hne hfail' hCr hCr' A hAle hAm hAsol
    rcases diam2_residual_bound G hconn hne hCm hfail' hAle hAsol with ⟨_, hBle⟩
    let B : Board V := fun w => C w - A w
    have hBm : mass G A + mass G B = mass G C := by
      have hCB : addBoard A B = C := funext fun w => by have := hAle w; unfold addBoard B; omega
      have := mass_add G A B; rw [hCB] at this; omega
    have hBa0 : B r = 0 := by unfold B; omega
    have hBb0 : B r' = 0 := by unfold B; omega
    have hle1 : ∀ w, B w ≤ 1 := fun w => by have h1 := hBle w; dsimp only [B] at h1 ⊢; omega
    have hle_n2 := mass_le_order_sub_two_of_le_one G hne hBa0 hBb0 hle1
    omega
  have hfail_sym : ¬ CoversDist G C (addBoard (single b 1) (single a 1)) := by
    have heq : addBoard (single b 1) (single a 1) = addBoard (single a 1) (single b 1) :=
      funext fun w => by unfold addBoard; omega
    rw [heq]; exact hfail
  have hno_all : ∀ A : Board V, leBoard A C → mass G A ≤ 3 → ¬ Solves G A a ∧ ¬ Solves G A b :=
    fun A hAle hAm => ⟨hno3 a b hab hfail hCa hCb A hAle hAm, hno3 b a (Ne.symm hab) hfail_sym hCb hCa A hAle hAm⟩
  refine ⟨hno_all, hCa, hCb, ?_, ?_⟩
  · intro w hCw
    have hle_w : leBoard (single w 2) C := fun u => by
      by_cases h : u = w; · subst h; simp [single]; exact hCw
      · simp [single, h]
    refine ⟨fun hadj => (hno_all (single w 2) hle_w
        (by rw [mass_single]; omega)).1 ⟨afterStep (single w 2) w a, reach_step (step_afterStep hadj (by simp [single])),
          by have : w ≠ a := fun h => G.irrefl w (h ▸ hadj); simp [afterStep, Ne.symm this]⟩,
      fun hadj => (hno_all (single w 2) hle_w
        (by rw [mass_single]; omega)).2 ⟨afterStep (single w 2) w b, reach_step (step_afterStep hadj (by simp [single])),
          by have : w ≠ b := fun h => G.irrefl w (h ▸ hadj); simp [afterStep, Ne.symm this]⟩⟩
  · intro w g hCw hwg hgt
    by_cases hCg : 1 ≤ C g
    · exfalso
      have hwg_ne : w ≠ g := fun h => G.irrefl w (h ▸ hwg)
      let A := addBoard (single w 2) (single g 1)
      have hAle : leBoard A C := fun u => by
        unfold A addBoard single
        by_cases h1 : u = w; · subst h1; simp [hwg_ne]; omega
        · by_cases h2 : u = g; · subst h2; simp [h1]; omega
          · simp [h1, h2]
      have hAm : mass G A ≤ 3 := by unfold A; rw [mass_add, mass_single, mass_single]; omega
      rcases hgt with hga | hgb
      · have hga_ne : g ≠ a := fun h => G.irrefl g (h ▸ hga)
        let A1 := afterStep A w g
        let A2 := afterStep A1 g a
        have hsol : Solves G A a := ⟨A2, .tail (reach_step (step_afterStep hwg (by simp [A, addBoard, single])))
          (step_afterStep hga (by simp [A, afterStep, addBoard, single, Ne.symm hwg_ne])),
          by simp [A2, afterStep, Ne.symm hga_ne]⟩
        exact (hno_all A hAle hAm).1 hsol
      · have hgb_ne : g ≠ b := fun h => G.irrefl g (h ▸ hgb)
        let A1 := afterStep A w g
        let A2 := afterStep A1 g b
        have hsol : Solves G A b := ⟨A2, .tail (reach_step (step_afterStep hwg (by simp [A, addBoard, single])))
          (step_afterStep hgb (by simp [A, afterStep, addBoard, single, Ne.symm hwg_ne])),
          by simp [A2, afterStep, Ne.symm hgb_ne]⟩
        exact (hno_all A hAle hAm).2 hsol
    · omega

/-- Helper: injective map from nodup `xs` into `ys` implies `xs.length ≤ ys.length`, and at equality it is surjective! -/
private theorem inj_list_le_and_surj {V : Type} [DecidableEq V] (xs ys : List V)
    (hndx : xs.Nodup) (hndy : ys.Nodup) (f : V → V)
    (hmem : ∀ x ∈ xs, f x ∈ ys)
    (hinj : ∀ x ∈ xs, ∀ x' ∈ xs, f x = f x' → x = x') :
    xs.length ≤ ys.length ∧ (xs.length = ys.length → ∀ y ∈ ys, ∃ x ∈ xs, f x = y) := by
  have hmap_nd : (xs.map f).Nodup := by
    clear hndy hmem
    induction xs with
    | nil => exact List.nodup_nil
    | cons a rs ih =>
      rw [List.nodup_cons] at hndx
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun h => ?_, ih hndx.2 (fun x hx x' hx' => hinj x (List.Mem.tail a hx) x' (List.Mem.tail a hx'))⟩
      rcases List.mem_map.mp h with ⟨b, hb, hfb⟩
      have heq := hinj b (List.Mem.tail a hb) a (List.Mem.head rs) hfb
      exact hndx.1 (heq ▸ hb)
  have hsub : ∀ z ∈ xs.map f, z ∈ ys := fun z hz => by
    rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩; exact hmem x hx
  have hle : (xs.map f).length ≤ ys.length := by
    have haux : ∀ (l1 l2 : List V), l1.Nodup → (∀ z ∈ l1, z ∈ l2) → l1.length ≤ l2.length := by
      intro l1; induction l1 with
      | nil => intro l2 _ _; exact Nat.zero_le _
      | cons a rs ih =>
        intro l2 hnd1 hsub1
        rw [List.nodup_cons] at hnd1
        have ha2 : a ∈ l2 := hsub1 a (List.Mem.head rs)
        let l2' := l2.filter (fun z => decide (z ≠ a))
        have hlen2 : l2'.length + 1 ≤ l2.length := by
          have haux2 : ∀ l : List V, a ∈ l → (l.filter (fun z => decide (z ≠ a))).length + 1 ≤ l.length := by
            intro l; induction l with
            | nil => intro h; cases h
            | cons b bs ihb =>
              intro ha'
              simp only [List.filter_cons, List.length_cons]
              by_cases hba : b = a
              · subst hba
                have hc : decide (b ≠ b) = false := decide_eq_false (fun h => h rfl)
                simp only [hc, Bool.false_eq_true, ↓reduceIte]
                have := List.length_filter_le (fun z => decide (z ≠ b)) bs; omega
              · have hc : decide (b ≠ a) = true := decide_eq_true hba
                simp only [hc, ↓reduceIte, List.length_cons]
                have har : a ∈ bs := by rcases List.mem_cons.mp ha' with h | h; exact absurd h.symm hba; exact h
                have := ihb har; omega
          exact haux2 l2 ha2
        have hsub' : ∀ z ∈ rs, z ∈ l2' := fun z hz =>
          List.mem_filter.mpr ⟨hsub1 z (List.Mem.tail a hz), decide_eq_true (fun h => hnd1.1 (h ▸ hz))⟩
        have hrec := ih l2' hnd1.2 hsub'
        simp only [List.length_cons]; dsimp only [l2'] at hlen2 hrec; omega
    exact haux (xs.map f) ys hmap_nd hsub
  rw [List.length_map] at hle
  refine ⟨hle, fun heq y hy => ?_⟩
  have haux_surj : ∀ (l1 l2 : List V), l1.Nodup → l2.Nodup → (∀ z ∈ l1, z ∈ l2) →
      l1.length = l2.length → ∀ z ∈ l2, z ∈ l1 := by
    intro l1; induction l1 with
    | nil => intro l2 _ _ _ heq' z hz; cases l2; cases hz; simp at heq'
    | cons a rs ih =>
      intro l2 hnd1 hnd2 hsub1 heq' z hz
      rw [List.nodup_cons] at hnd1
      by_cases hza : z = a
      · subst hza; exact List.Mem.head rs
      · let l2' := l2.filter (fun w => decide (w ≠ a))
        have ha2 : a ∈ l2 := hsub1 a (List.Mem.head rs)
        have hlen2 : l2'.length + 1 = l2.length := by
          have haux2 : ∀ l : List V, l.Nodup → a ∈ l → (l.filter (fun w => decide (w ≠ a))).length + 1 = l.length := by
            intro l hndl hal; induction l with
            | nil => cases hal
            | cons b bs ihb =>
              rw [List.nodup_cons] at hndl; simp only [List.filter_cons, List.length_cons]
              rcases List.mem_cons.mp hal with rfl | har
              · have hc : decide (a ≠ a) = false := decide_eq_false (fun h => h rfl)
                simp only [hc, Bool.false_eq_true, ↓reduceIte]
                have hfeq : bs.filter (fun w => decide (w ≠ a)) = bs :=
                  List.filter_eq_self.mpr fun w hw => decide_eq_true (fun h => hndl.1 (h ▸ hw))
                rw [hfeq]
              · have hba : b ≠ a := fun h => hndl.1 (h ▸ har)
                have hc : decide (b ≠ a) = true := decide_eq_true hba
                simp only [hc, ↓reduceIte, List.length_cons]; have := ihb hndl.2 har; omega
          exact haux2 l2 hnd2 ha2
        have hz' : z ∈ l2' := List.mem_filter.mpr ⟨hz, decide_eq_true hza⟩
        have hsub' : ∀ w ∈ rs, w ∈ l2' := fun w hw =>
          List.mem_filter.mpr ⟨hsub1 w (List.Mem.tail a hw), decide_eq_true (fun h => hnd1.1 (h ▸ hw))⟩
        exact List.Mem.tail a (ih l2' hnd1.2 (hnd2.filter _) hsub' (by simp at heq'; omega) z hz')
  have hmem_map := haux_surj (xs.map f) ys hmap_nd hndy hsub (by rw [List.length_map]; exact heq) y hy
  exact List.mem_map.mp hmem_map

/-- **No delivery of mass 4:**
    For a diameter-≤2 graph `G` and `C` of mass `π_2(G)` failing `e_a + e_b` (`a ≠ b`),
    NO subboard `A ≤ C` of mass `4` solves `a` or `b`!
    In particular: `∀ w, C w ≤ 3`, and distinct piles have disjoint gate sets. -/
theorem diam2_no_four_delivery {V : Type} [DecidableEq V] (G : Graph V)
    (hd : HasDiamAtMostTwo G) (hord : 2 ≤ G.order) {a b : V} (hab : a ≠ b) {C : Board V}
    (hCm : mass G C = piK G (connected_of_diam_le_two hd) 2)
    (hfail : ¬ CoversDist G C (addBoard (single a 1) (single b 1))) :
    (∀ A : Board V, leBoard A C → mass G A = 4 → ¬ Solves G A a ∧ ¬ Solves G A b) ∧
    (∀ w : V, C w ≤ 3) ∧
    (∀ w1 w2 g : V, w1 ≠ w2 → 2 ≤ C w1 → 2 ≤ C w2 →
      G.adj w1 g → G.adj w2 g → ¬ G.adj g a ∧ ¬ G.adj g b) := by
  classical
  let hconn := connected_of_diam_le_two hd
  have hM_ge : G.order + 2 ≤ piK G hconn 2 := by
    have := piK_ge_n_add_2t_sub_2 G hconn hord 2 (by omega); omega
  rcases diam2_no_le3_delivery G hconn hord hab hCm hfail with
    ⟨hno3, hCa, hCb, hpile_nonadj, hgate_empty⟩
  have hfail_sym : ¬ CoversDist G C (addBoard (single b 1) (single a 1)) := by
    have heq : addBoard (single b 1) (single a 1) = addBoard (single a 1) (single b 1) :=
      funext fun w => by unfold addBoard; omega
    rw [heq]; exact hfail
  -- Core saturation lemma for ANY `B = C - A` with `mass A = 4`, `Solves G A r`:
  have hsat : ∀ {r r' : V} (hr_ab : (r = a ∧ r' = b) ∨ (r = b ∧ r' = a)) {A : Board V},
      leBoard A C → mass G A = 4 → Solves G A r →
      (let B : Board V := fun w => C w - A w
       (∀ w : V, B w ≤ 2) ∧ ¬ Solves G B r' ∧
       (∀ h : V, B h = 0 → h ≠ a → h ≠ b → G.adj h r' ∧ ∃ d : V, B d = 2 ∧ G.adj d h) ∧
       (∀ w : V, 2 ≤ C w → 1 ≤ B w)) := by
    intro r r' hr_ab A hAle hAm hAsol
    have hne : r ≠ r' := by rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hab; exact Ne.symm hab
    have hfail_rr' : ¬ CoversDist G C (addBoard (single r 1) (single r' 1)) := by
      rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hfail
      · exact hfail_sym
    rcases diam2_residual_bound G hconn hne hCm hfail_rr' hAle hAsol with ⟨hBfail, hBle_raw⟩
    let B : Board V := fun w => C w - A w
    have hBle2 : ∀ w : V, B w ≤ 2 := fun w => by have h1 := hBle_raw w; dsimp only [B] at h1 ⊢; omega
    have hBa0 : B a = 0 := by unfold B; omega
    have hBb0 : B b = 0 := by unfold B; omega
    have hCB : addBoard A B = C := funext fun w => by have := hAle w; unfold addBoard B; omega
    have hmass_B : mass G A + mass G B = mass G C := by
      have := mass_add G A B; rw [hCB] at this; omega
    let D2 := G.verts.filter (fun w => decide (B w = 2))
    let H := G.verts.filter (fun w => decide (B w = 0 ∧ w ≠ a ∧ w ≠ b))
    -- Mass identity: `mass G B + H.length + 2 = G.order + D2.length`!
    have hmass_id : mass G B + H.length + 2 = G.order + D2.length := by
      have haux : ∀ l : List V, l.Nodup → a ∈ l → b ∈ l →
          total l B + (l.filter (fun w => decide (B w = 0 ∧ w ≠ a ∧ w ≠ b))).length + 2 =
          l.length + (l.filter (fun w => decide (B w = 2))).length := by
        intro l hnd ha hb; induction l with
        | nil => cases ha
        | cons x rs ih =>
          rw [List.nodup_cons] at hnd; simp only [total_cons, List.filter_cons, List.length_cons]
          have hsub_one : ∀ (u : V) (xs : List V), xs.Nodup → u ∈ xs → (u = a ∨ u = b) →
              (u = a → b ∉ xs) → (u = b → a ∉ xs) →
              total xs B + (xs.filter (fun w => decide (B w = 0 ∧ w ≠ a ∧ w ≠ b))).length + 1 =
              xs.length + (xs.filter (fun w => decide (B w = 2))).length := by
            intro u xs hnx hu huab hna hnb; induction xs with
            | nil => cases hu
            | cons y ys ihy =>
              rw [List.nodup_cons] at hnx; simp only [total_cons, List.filter_cons, List.length_cons]
              rcases List.mem_cons.mp hu with rfl | hur
              · have hBu0 : B u = 0 := by rcases huab with rfl | rfl; exact hBa0; exact hBb0
                have hc1 : decide (B u = 0 ∧ u ≠ a ∧ u ≠ b) = false :=
                  decide_eq_false (fun h => by rcases huab with rfl | rfl; exact h.2.1 rfl; exact h.2.2 rfl)
                have hc2 : decide (B u = 2) = false := decide_eq_false (by omega)
                simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte]
                have hrest : ∀ zs : List V, a ∉ zs → b ∉ zs →
                    total zs B + (zs.filter (fun w => decide (B w = 0 ∧ w ≠ a ∧ w ≠ b))).length =
                    zs.length + (zs.filter (fun w => decide (B w = 2))).length := by
                  intro zs hza hzb; induction zs with
                  | nil => simp
                  | cons z zr ihz =>
                    have hza' : z ≠ a := fun h => hza (h ▸ List.Mem.head zr)
                    have hzb' : z ≠ b := fun h => hzb (h ▸ List.Mem.head zr)
                    have ihz' := ihz (fun h => hza (List.Mem.tail z h)) (fun h => hzb (List.Mem.tail z h))
                    have hBz := hBle2 z
                    simp only [total_cons, List.filter_cons, List.length_cons]
                    rcases (by omega : B z = 0 ∨ B z = 1 ∨ B z = 2) with h0 | h1 | h2
                    · have c1 : decide (B z = 0 ∧ z ≠ a ∧ z ≠ b) = true := decide_eq_true ⟨h0, hza', hzb'⟩
                      have c2 : decide (B z = 2) = false := decide_eq_false (by omega)
                      simp only [c1, c2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
                    · have c1 : decide (B z = 0 ∧ z ≠ a ∧ z ≠ b) = false := decide_eq_false (fun h => by omega)
                      have c2 : decide (B z = 2) = false := decide_eq_false (by omega)
                      simp only [c1, c2, Bool.false_eq_true, ↓reduceIte]; omega
                    · have c1 : decide (B z = 0 ∧ z ≠ a ∧ z ≠ b) = false := decide_eq_false (fun h => by omega)
                      have c2 : decide (B z = 2) = true := decide_eq_true h2
                      simp only [c1, c2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
                have hya : a ∉ ys := by rcases huab with rfl | rfl; exact hnx.1; exact fun h => hnb rfl (List.Mem.tail u h)
                have hyb : b ∉ ys := by rcases huab with rfl | rfl; exact fun h => hna rfl (List.Mem.tail u h); exact hnx.1
                have := hrest ys hya hyb; omega
              · have hyu : y ≠ u := fun h => hnx.1 (h ▸ hur)
                have hya : y ≠ a := by rcases huab with rfl | rfl; exact hyu; exact fun h => hnb rfl (h ▸ List.Mem.head ys)
                have hyb : y ≠ b := by rcases huab with rfl | rfl; exact fun h => hna rfl (h ▸ List.Mem.head ys); exact hyu
                have ih' := ihy hnx.2 hur (fun h => fun hm => hna h (List.Mem.tail y hm)) (fun h => fun hm => hnb h (List.Mem.tail y hm))
                have hBy := hBle2 y
                rcases (by omega : B y = 0 ∨ B y = 1 ∨ B y = 2) with h0 | h1 | h2
                · have c1 : decide (B y = 0 ∧ y ≠ a ∧ y ≠ b) = true := decide_eq_true ⟨h0, hya, hyb⟩
                  have c2 : decide (B y = 2) = false := decide_eq_false (by omega)
                  simp only [c1, c2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
                · have c1 : decide (B y = 0 ∧ y ≠ a ∧ y ≠ b) = false := decide_eq_false (fun h => by omega)
                  have c2 : decide (B y = 2) = false := decide_eq_false (by omega)
                  simp only [c1, c2, Bool.false_eq_true, ↓reduceIte]; omega
                · have c1 : decide (B y = 0 ∧ y ≠ a ∧ y ≠ b) = false := decide_eq_false (fun h => by omega)
                  have c2 : decide (B y = 2) = true := decide_eq_true h2
                  simp only [c1, c2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
          rcases List.mem_cons.mp ha with rfl | har
          · have hbr : b ∈ rs := by rcases List.mem_cons.mp hb with h | h; exact absurd h.symm hab; exact h
            have hc1 : decide (B a = 0 ∧ a ≠ a ∧ a ≠ b) = false := decide_eq_false (fun h => h.2.1 rfl)
            have hc2 : decide (B a = 2) = false := decide_eq_false (by omega)
            simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte]
            have := hsub_one b rs hnd.2 hbr (Or.inr rfl) (fun h => absurd h.symm hab) (fun _ => hnd.1); omega
          · rcases List.mem_cons.mp hb with rfl | hbr
            · have hc1 : decide (B b = 0 ∧ b ≠ a ∧ b ≠ b) = false := decide_eq_false (fun h => h.2.2 rfl)
              have hc2 : decide (B b = 2) = false := decide_eq_false (by omega)
              simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte]
              have := hsub_one a rs hnd.2 har (Or.inl rfl) (fun _ => hnd.1) (fun h => absurd h hab); omega
            · have hxa : x ≠ a := fun h => hnd.1 (h ▸ har)
              have hxb : x ≠ b := fun h => hnd.1 (h ▸ hbr)
              have ih' := ih hnd.2 har hbr
              have hBx := hBle2 x
              rcases (by omega : B x = 0 ∨ B x = 1 ∨ B x = 2) with h0 | h1 | h2
              · have c1 : decide (B x = 0 ∧ x ≠ a ∧ x ≠ b) = true := decide_eq_true ⟨h0, hxa, hxb⟩
                have c2 : decide (B x = 2) = false := decide_eq_false (by omega)
                simp only [c1, c2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
              · have c1 : decide (B x = 0 ∧ x ≠ a ∧ x ≠ b) = false := decide_eq_false (fun h => by omega)
                have c2 : decide (B x = 2) = false := decide_eq_false (by omega)
                simp only [c1, c2, Bool.false_eq_true, ↓reduceIte]; omega
              · have c1 : decide (B x = 0 ∧ x ≠ a ∧ x ≠ b) = false := decide_eq_false (fun h => by omega)
                have c2 : decide (B x = 2) = true := decide_eq_true h2
                simp only [c1, c2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      exact haux G.verts G.nodup (G.complete a) (G.complete b)
    -- Every `d ∈ D2` has a private neighbor in `H` adjacent to `r'`!
    have hex_g : ∀ d ∈ D2, ∃ g : V, G.adj d g ∧ G.adj g r' ∧ g ∈ H := by
      intro d hd_mem
      have hBd : B d = 2 := of_decide_eq_true (List.mem_filter.mp hd_mem).2
      have hCd : 2 ≤ C d := by unfold B at hBd; omega
      have hna_d := hpile_nonadj d hCd
      have hdr' : d ≠ r' := fun h => by subst h; rcases hr_ab with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
      have hnr' : ¬ G.adj d r' := by rcases hr_ab with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hna_d.2; exact hna_d.1
      rcases diam2_step hd hdr' with hadj | ⟨g, hdg, hgr'⟩
      · exact absurd hadj hnr'
      · have hBg0 : B g = 0 := by
          by_cases h1 : 1 ≤ B g
          · exfalso
            have hdg_ne : d ≠ g := fun h => G.irrefl d (h ▸ hdg)
            have hgr_ne : g ≠ r' := fun h => G.irrefl g (h ▸ hgr')
            let B1 := afterStep B d g
            let B2 := afterStep B1 g r'
            have hsol : Solves G B r' :=
              ⟨B2, .tail (reach_step (step_afterStep hdg (by omega)))
                (step_afterStep hgr' (by simp [afterStep, Ne.symm hdg_ne]; omega)),
                by simp [B2, afterStep, Ne.symm hgr_ne]⟩
            exact hBfail hsol
          · omega
        have hga : g ≠ a := fun h => hna_d.1 (h ▸ hdg)
        have hgb : g ≠ b := fun h => hna_d.2 (h ▸ hdg)
        exact ⟨g, hdg, hgr', List.mem_filter.mpr ⟨G.complete g, decide_eq_true ⟨hBg0, hga, hgb⟩⟩⟩
    let f (d : V) : V :=
      if h : ∃ g : V, G.adj d g ∧ G.adj g r' ∧ g ∈ H then Classical.choose h else a
    have hf_spec : ∀ d ∈ D2, G.adj d (f d) ∧ G.adj (f d) r' ∧ f d ∈ H := fun d hd_mem => by
      have hex := hex_g d hd_mem
      dsimp only [f]; simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex
    have hf_inj : ∀ d1 ∈ D2, ∀ d2 ∈ D2, f d1 = f d2 → d1 = d2 := by
      intro d1 h1 d2 h2 heq
      apply Classical.byContradiction; intro hne12
      have hs1 := hf_spec d1 h1
      have hs2 := hf_spec d2 h2
      rw [← heq] at hs2
      have hBd1 : B d1 = 2 := of_decide_eq_true (List.mem_filter.mp h1).2
      have hBd2 : B d2 = 2 := of_decide_eq_true (List.mem_filter.mp h2).2
      have hd1g : d1 ≠ f d1 := fun h => by have hadj := hs1.1; rw [← h] at hadj; exact G.irrefl d1 hadj
      have hd2g : d2 ≠ f d1 := fun h => by have hadj := hs2.1; rw [← h] at hadj; exact G.irrefl d2 hadj
      have hgr' : f d1 ≠ r' := fun h => G.irrefl _ (h ▸ hs1.2.1)
      let B1 := afterStep B d1 (f d1)
      let B2 := afterStep B1 d2 (f d1)
      let B3 := afterStep B2 (f d1) r'
      have hB1d2 : 2 ≤ B1 d2 := by simp [B1, afterStep, Ne.symm hne12, hd2g]; omega
      have hB2g : 2 ≤ B2 (f d1) := by simp [B2, B1, afterStep, Ne.symm hd1g, Ne.symm hd2g]
      have hsol : Solves G B r' :=
        ⟨B3, .tail (.tail (reach_step (step_afterStep hs1.1 (by omega))) (step_afterStep hs2.1 hB1d2))
          (step_afterStep hs1.2.1 hB2g), by simp [B3, afterStep, Ne.symm hgr']⟩
      exact hBfail hsol
    rcases inj_list_le_and_surj D2 H (G.nodup.filter _) (G.nodup.filter _) f
        (fun d hd_mem => (hf_spec d hd_mem).2.2) hf_inj with ⟨hD2_le_H, hsurj⟩
    have hD2_eq_H : D2.length = H.length := by omega
    have hH_spec : ∀ h : V, B h = 0 → h ≠ a → h ≠ b → G.adj h r' ∧ ∃ d : V, B d = 2 ∧ G.adj d h := by
      intro h hBh hha hhb
      have hmem : h ∈ H := List.mem_filter.mpr ⟨G.complete h, decide_eq_true ⟨hBh, hha, hhb⟩⟩
      rcases hsurj hD2_eq_H h hmem with ⟨d, hd_mem, hfd⟩
      have hspec := hf_spec d hd_mem
      rw [hfd] at hspec
      exact ⟨hspec.2.1, d, of_decide_eq_true (List.mem_filter.mp hd_mem).2, hspec.1⟩
    refine ⟨hBle2, hBfail, hH_spec, fun w hCw => ?_⟩
    by_cases hBw : 1 ≤ B w
    · exact hBw
    · exfalso
      have hBw0 : B w = 0 := by omega
      have hwa : w ≠ a := fun h => by subst h; omega
      have hwb : w ≠ b := fun h => by subst h; omega
      have hadj_wr' := (hH_spec w hBw0 hwa hwb).1
      have hna := hpile_nonadj w hCw
      rcases hr_ab with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hna.2 hadj_wr'
      · exact hna.1 hadj_wr'
  -- Now prove NO subboard `A ≤ C` of mass `4` solves `r` (for `(r, r') = (a, b)` or `(b, a)`)!
  have hno4_dir : ∀ {r r' : V}, ((r = a ∧ r' = b) ∨ (r = b ∧ r' = a)) →
      ∀ A : Board V, leBoard A C → mass G A = 4 → ¬ Solves G A r := by
    intro r r' hr_ab A hAle hAm hAsol
    have hCr0 : C r = 0 := by rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hCa; exact hCb
    have hCr'0 : C r' = 0 := by rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hCb; exact hCa
    have hno3_r : ∀ X : Board V, leBoard X C → mass G X ≤ 3 → ¬ Solves G X r := fun X hXle hXm => by
      rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hno3 X hXle hXm).1
      · exact (hno3 X hXle hXm).2
    have hsatA := hsat hr_ab hAle hAm hAsol
    let B : Board V := fun w => C w - A w
    -- Unpack `Solves G A r` into `ReachN G k A E ∧ 1 ≤ E r`:
    rcases hAsol with ⟨E, hrE, hEr⟩
    rcases reach_iff_exists_reachN.mp hrE with ⟨k, hrk⟩
    have hmE : mass G E + k = 4 := by
      have haux : ∀ {n : Nat} {X Y : Board V}, ReachN G n X Y → mass G Y + n = mass G X := by
        intro n X Y h; induction h with
        | zero => omega
        | succ _ hs ih => have := step_mass G hs; omega
      have := haux hrk; omega
    have hEr_le : E r ≤ mass G E := le_total_of_mem (G.complete r)
    have hk_le3 : k ≤ 3 := by omega
    have hAr0 : A r = 0 := by have := hAle r; omega
    -- Extract step decomposition for `k = 0, 1, 2, 3`:
    cases k with
    | zero => cases hrk; omega
    | succ k1 =>
      cases hrk with
      | @succ _ _ X_last _ hr_k1 hs_last =>
        rcases hs_last with ⟨u_l, v_l, hadj_l, hge_l, hu_l, hv_l, hoth_l⟩
        cases k1 with
        | zero =>
          cases hr_k1
          have hvr : v_l = r := by
            apply Classical.byContradiction; intro hne
            have h1 : r ≠ u_l := fun h => by subst h; omega
            have := hoth_l r h1 (Ne.symm hne); omega
          subst hvr
          have hCu : 2 ≤ C u_l := by have := hAle u_l; omega
          rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hpile_nonadj u_l hCu).1 hadj_l
          · exact (hpile_nonadj u_l hCu).2 hadj_l
        | succ k2 =>
          cases hr_k1 with
          | @succ _ _ X_mid _ hr_k2 hs_mid =>
            rcases hs_mid with ⟨u_m, v_m, hadj_m, hge_m, hu_m, hv_m, hoth_m⟩
            cases k2 with
            | zero =>
              -- `k = 2`: `A → X1 → E`, `mass E = 2`!
              cases hr_k2
              by_cases hvr : v_l = r
              · subst v_l
                -- `u_l` is adjacent to `r`, so `C u_l ≤ 1` (`A u_l ≤ 1`), forcing `v_m = u_l` and `A u_l = 1`!
                have hCul : C u_l ≤ 1 := by
                  by_cases h2 : 2 ≤ C u_l
                  · exfalso; rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact (hpile_nonadj u_l h2).1 hadj_l
                    · exact (hpile_nonadj u_l h2).2 hadj_l
                  · omega
                have hAul : A u_l ≤ 1 := by have := hAle u_l; omega
                have hvm : v_m = u_l := by
                  apply Classical.byContradiction; intro hne
                  have h1 : u_l ≠ u_m := fun h => by subst h; omega
                  have := hoth_m u_l h1 (Ne.symm hne); omega
                subst v_m
                have hAul1 : A u_l = 1 := by omega
                have hum_ne : u_m ≠ u_l := fun h => G.irrefl _ (h ▸ hadj_m)
                let S3 := addBoard (single u_m 2) (single u_l 1)
                have hS3le : leBoard S3 C := fun w => by
                  have := hAle w; unfold S3 addBoard single
                  by_cases h1 : w = u_m; · subst h1; simp [hum_ne]; omega
                  · by_cases h2 : w = u_l; · subst h2; simp [h1]; omega
                    · simp [h1, h2]
                have hS3m : mass G S3 ≤ 3 := by unfold S3; rw [mass_add, mass_single, mass_single]; omega
                have hS3sol : Solves G S3 r := by
                  let Z1 := afterStep S3 u_m u_l
                  let Z2 := afterStep Z1 u_l r
                  have hne_lr : u_l ≠ r := fun h => G.irrefl _ (h ▸ hadj_l)
                  exact ⟨Z2, .tail (reach_step (step_afterStep hadj_m (by simp [S3, addBoard, single])))
                    (step_afterStep hadj_l (by simp [S3, afterStep, addBoard, single, Ne.symm hum_ne])),
                    by simp [Z2, afterStep, Ne.symm hne_lr]⟩
                exact hno3_r S3 hS3le hS3m hS3sol
              · -- `v_l ≠ r`: then `X1 r ≥ 1` already, so `v_m = r` and `u_m` adjacent to `r` (`C u_m ≤ 1`, impossible)!
                have hX1r : 1 ≤ X_last r := by
                  have h1 : r ≠ v_l := Ne.symm hvr
                  by_cases h2 : r = u_l; · subst h2; omega
                  · have := hoth_l r h2 h1; omega
                have hvm : v_m = r := by
                  apply Classical.byContradiction; intro hne
                  have h1 : r ≠ u_m := fun h => by subst h; omega
                  have := hoth_m r h1 (Ne.symm hne); omega
                subst v_m
                have hCum : 2 ≤ C u_m := by have := hAle u_m; omega
                rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact (hpile_nonadj u_m hCum).1 hadj_m
                · exact (hpile_nonadj u_m hCum).2 hadj_m
            | succ k3 =>
              cases k3 with
              | succ _ => omega
              | zero =>
                -- `k = 3`: `A → X1 → X2 → E`, `mass E = 1`, `E = single r 1`, `X2 = single u_l 2`, `X1 = 2 e_{u_m} + e_{u_l}`!
                cases hr_k2 with
                | succ hr0 hs_fst =>
                  cases hr0
                  rcases hs_fst with ⟨u_f, v_f, hadj_f, hge_f, hu_f, hv_f, hoth_f⟩
                  -- Rename cleanly: `X1`, `X2`, `E` are the intermediate boards!
                  -- Deduce `v_l = r`, `X2 u_l = 2`, `X2 w = 0` for `w ≠ u_l`!
                  have hm_X2 : mass G X_last = 2 := by
                    have h1 := step_mass G ⟨u_l, v_l, hadj_l, hge_l, hu_l, hv_l, hoth_l⟩; omega
                  have hX2_eq : ∀ w, w ≠ u_l → X_last w = 0 := fun w hwu => by
                    have hle : X_last u_l + X_last w ≤ mass G X_last := by
                      have h1 : total G.verts (fun x => (if x = u_l then X_last u_l else 0) + (if x = w then X_last w else 0)) ≤ mass G X_last :=
                        total_le_total fun x _ => by
                          by_cases hx1 : x = u_l; · subst hx1; simp [Ne.symm hwu]
                          · by_cases hx2 : x = w; · subst hx2; simp [hx1]
                            · simp [hx1, hx2]
                      rw [total_add, total_ite_eq G.nodup (G.complete u_l), total_ite_eq G.nodup (G.complete w)] at h1
                      exact h1
                    omega
                  have hX2_ul_le : X_last u_l ≤ mass G X_last := le_total_of_mem (G.complete u_l)
                  have hvr : v_l = r := by
                    apply Classical.byContradiction; intro hne
                    by_cases hru : r = u_l
                    · subst r; omega
                    · have := hoth_l r hru (Ne.symm hne); have := hX2_eq r hru; omega
                  subst v_l
                  have hCul : C u_l ≤ 1 := by
                    by_cases h2 : 2 ≤ C u_l
                    · exfalso; rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · exact (hpile_nonadj u_l h2).1 hadj_l
                      · exact (hpile_nonadj u_l h2).2 hadj_l
                    · omega
                  -- From `X1 → X2` via `(u_m, v_m)` and `X2 = single u_l 2`:
                  have hvm : v_m = u_l := by
                    apply Classical.byContradiction; intro hne
                    have := hX2_eq v_m hne; omega
                  subst v_m
                  have hum_ne : u_m ≠ u_l := fun h => G.irrefl _ (h ▸ hadj_m)
                  have hX1_ul : X_mid u_l = 1 := by omega
                  have hX1_um : X_mid u_m = 2 := by have := hX2_eq u_m hum_ne; omega
                  have hX1_oth : ∀ w, w ≠ u_m → w ≠ u_l → X_mid w = 0 := fun w h1 h2 => by
                    have := hoth_m w h1 h2; have := hX2_eq w h2; omega
                  -- From `A → X1` via `(u_f, v_f)` and `X1 = 2 e_{u_m} + e_{u_l}`:
                  have hvf_cases : v_f = u_m ∨ v_f = u_l := by
                    apply Classical.byContradiction; intro hno
                    have h1 : v_f ≠ u_m := fun h => hno (Or.inl h)
                    have h2 : v_f ≠ u_l := fun h => hno (Or.inr h)
                    have := hX1_oth v_f h1 h2; omega
                  rcases hvf_cases with hvf_m | hvf_l
                  · -- `v_f = u_m`: then `A u_l = 1` (since `u_f ≠ u_l` as `2 ≤ A u_f ≤ C u_f` and `C u_l ≤ 1`)!
                    subst v_f
                    have huf_l : u_f ≠ u_l := fun h => by subst u_f; have := hAle u_l; omega
                    have hAul1 : A u_l = 1 := by have := hoth_f u_l (Ne.symm huf_l) (Ne.symm hum_ne); omega
                    have hCul1 : C u_l = 1 := by have := hAle u_l; omega
                    have hBul0 : B u_l = 0 := by unfold B; omega
                    have hula : u_l ≠ a := fun h => by subst u_l; omega
                    have hulb : u_l ≠ b := fun h => by subst u_l; omega
                    rcases (hsatA.2.2.1 u_l hBul0 hula hulb).2 with ⟨d, hBd2, hdu_l⟩
                    -- `d` has `C d ≥ 2`, `u_l` has `C u_l = 1`, `G.adj d u_l`, `G.adj u_l r` ⇒ 3-token delivery to `r`!
                    have hCd : 2 ≤ C d := by dsimp only at hBd2; omega
                    have hdu_ne : d ≠ u_l := fun h => G.irrefl _ (h ▸ hdu_l)
                    let S3 := addBoard (single d 2) (single u_l 1)
                    have hS3le : leBoard S3 C := fun w => by
                      unfold S3 addBoard single
                      by_cases h1 : w = d; · subst h1; simp [hdu_ne]; omega
                      · by_cases h2 : w = u_l; · subst h2; simp [h1]; omega
                        · simp [h1, h2]
                    have hS3m : mass G S3 ≤ 3 := by unfold S3; rw [mass_add, mass_single, mass_single]; omega
                    have hS3sol : Solves G S3 r := by
                      let Z1 := afterStep S3 d u_l
                      let Z2 := afterStep Z1 u_l r
                      have hne_lr : u_l ≠ r := fun h => G.irrefl _ (h ▸ hadj_l)
                      exact ⟨Z2, .tail (reach_step (step_afterStep hdu_l (by simp [S3, addBoard, single])))
                        (step_afterStep hadj_l (by simp [S3, afterStep, addBoard, single, Ne.symm hdu_ne])),
                        by simp [Z2, afterStep, Ne.symm hne_lr]⟩
                    exact hno3_r S3 hS3le hS3m hS3sol
                  · -- `v_f = u_l`: `A = 2 e_{u_f} + 2 e_{u_m}` (or `4 e_{u_f}` if `u_f = u_m`), with `u_f ~ u_l ~ r` and `u_m ~ u_l ~ r`!
                    subst v_f
                    have huf_l : u_f ≠ u_l := fun h => G.irrefl _ (h ▸ hadj_f)
                    have hCu_l0 : C u_l = 0 := by
                      have hCuf : 2 ≤ C u_f := by have := hAle u_f; omega
                      exact hgate_empty u_f u_l hCuf hadj_f (by rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl hadj_l; exact Or.inr hadj_l)
                    have hBu_l0 : B u_l = 0 := by unfold B; omega
                    have hula : u_l ≠ a := fun h => by
                      have hCuf : 2 ≤ C u_f := by have := hAle u_f; omega
                      exact (hpile_nonadj u_f hCuf).1 (h ▸ hadj_f)
                    have hulb : u_l ≠ b := fun h => by
                      have hCuf : 2 ≤ C u_f := by have := hAle u_f; omega
                      exact (hpile_nonadj u_f hCuf).2 (h ▸ hadj_f)
                    have hA_oth : ∀ w, w ≠ u_f → w ≠ u_m → A w = 0 := fun w h1 h2 => by
                      by_cases hwl : w = u_l
                      · subst w; have := hAle u_l; omega
                      · have := hoth_f w h1 hwl; have := hX1_oth w h2 hwl; omega
                    -- Helper: if `d ≠ u_f`, `C d = 2`, `C u_f ≥ 2`, `G.adj d u_l`, `G.adj u_f u_l`, then `2 e_d + 2 e_{u_f}` empties `d`!
                    have hkill_empty : ∀ d w : V, d ≠ w → C d = 2 → 2 ≤ C w → G.adj d u_l → G.adj w u_l → False := by
                      intro d w hdw hCd2 hCw2 hdl hwl
                      let A' := addBoard (single d 2) (single w 2)
                      have hA'le : leBoard A' C := fun x => by
                        unfold A' addBoard single
                        by_cases h1 : x = d; · subst h1; simp [hdw]; omega
                        · by_cases h2 : x = w; · subst h2; simp [h1]; omega
                          · simp [h1, h2]
                      have hA'm : mass G A' = 4 := by unfold A'; rw [mass_add, mass_single, mass_single]
                      have hA'sol : Solves G A' r := by
                        have hdl_ne : d ≠ u_l := fun h => G.irrefl _ (h ▸ hdl)
                        have hwl_ne : w ≠ u_l := fun h => G.irrefl _ (h ▸ hwl)
                        have hlr_ne : u_l ≠ r := fun h => G.irrefl _ (h ▸ hadj_l)
                        let Z1 := afterStep A' d u_l
                        let Z2 := afterStep Z1 w u_l
                        let Z3 := afterStep Z2 u_l r
                        exact ⟨Z3, .tail (.tail (reach_step (step_afterStep hdl (by simp [A', addBoard, single])))
                          (step_afterStep hwl (by simp [A', afterStep, addBoard, single, Ne.symm hdw, hwl_ne])))
                          (step_afterStep hadj_l (by simp [afterStep, Ne.symm hdl_ne, Ne.symm hwl_ne])),
                          by simp [Z3, afterStep, Ne.symm hlr_ne]⟩
                      have hsat' := hsat hr_ab hA'le hA'm hA'sol
                      have hpos := hsat'.2.2.2 d (by omega)
                      simp only [A', addBoard, single, hdw, ↓reduceIte] at hpos; omega
                    by_cases hsame : u_f = u_m
                    · -- `u_f = u_m`: `A = single u_f 4`, `C u_f ∈ {5, 6}`!
                      subst hsame
                      have hAuf : A u_f = 4 := by omega
                      have hCuf_ge5 : 5 ≤ C u_f := by have h1 := hsatA.2.2.2 u_f (by have := hAle u_f; omega); dsimp only at h1; omega
                      have hCuf_le6 : C u_f ≤ 6 := by have h1 := hsatA.1 u_f; dsimp only at h1; omega
                      by_cases hC5 : C u_f = 5
                      · -- `B u_f = 1`, pick `d` with `B d = 2 ∧ G.adj d u_l`: `d ≠ u_f`, so `C d = B d = 2`, kill!
                        rcases (hsatA.2.2.1 u_l hBu_l0 hula hulb).2 with ⟨d, hBd2, hdl⟩
                        have hdu : d ≠ u_f := fun h => by subst d; dsimp only at hBd2; omega
                        have hAd0 : A d = 0 := hA_oth d hdu hdu
                        have hCd2 : C d = 2 := by dsimp only at hBd2; omega
                        exact hkill_empty d u_f hdu hCd2 (by omega) hdl hadj_f
                      · -- `C u_f = 6`, `B u_f = 2`, `A = single u_f 4`!
                        have hC6 : C u_f = 6 := by omega
                        have hA_eq : A = single u_f 4 := funext fun w => by
                          unfold single; by_cases h : w = u_f; · subst h; simp [hAuf]
                          · simp [h, hA_oth w h h]
                        -- `A = single u_f 4` ALSO solves `r'` (by diameter 2)!
                        have hAsol_r' : Solves G A r' := by
                          have hne_r' : u_f ≠ r' := fun h => by subst h; omega
                          have hna := hpile_nonadj u_f (by omega)
                          have hnr' : ¬ G.adj u_f r' := by rcases hr_ab with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hna.2; exact hna.1
                          rcases diam2_step hd hne_r' with hadj | ⟨g', hug', hgr'⟩
                          · exact absurd hadj hnr'
                          · have hug_ne : u_f ≠ g' := fun h => G.irrefl _ (h ▸ hug')
                            have hgr_ne : g' ≠ r' := fun h => G.irrefl _ (h ▸ hgr')
                            let Z1 := afterBatch A u_f g' 2
                            let Z2 := afterStep Z1 g' r'
                            exact ⟨Z2, .tail (reach_afterBatch hug' 2 (by rw [hA_eq]; simp [single]))
                              (step_afterStep hgr' (by simp [afterBatch, Ne.symm hug_ne])),
                              by simp [Z2, afterStep, Ne.symm hgr_ne]⟩
                        have hr_ab_sym : (r' = a ∧ r = b) ∨ (r' = b ∧ r = a) := by
                          rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
                        have hsat_sym := hsat hr_ab_sym hAle hAm hAsol_r'
                        -- Now `B` fails BOTH `a` and `b`, `B` and `C` have IDENTICAL zero/pile sets, and EVERY `h ∈ H` is adjacent to BOTH `a` and `b`!
                        have hBfail_a : ¬ Solves G B a := by
                          rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hsat_sym.2.1; exact hsatA.2.1
                        have hOcc_eq : ∀ w, 1 ≤ B w ↔ 1 ≤ C w := fun w => by
                          unfold B; rw [hA_eq]; unfold single
                          by_cases h : w = u_f; · subst h; simp [hC6]
                          · simp [h]
                        let Occ : V → Prop := fun w => 1 ≤ B w
                        let CompP : V → Prop := fun w => Occ w ∧ ∃ d : V, B d = 2 ∧ (w = d ∨ WalkIn G Occ d w)
                        let CompQ : V → Prop := fun w => Occ w ∧ ¬ CompP w
                        let Forbid : V → Prop := fun u => u = a ∨ u = b ∨ (G.adj u a ∧ G.adj u b)
                        have hForbid_zero : ∀ u, ¬ Occ u → Forbid u := fun u hno => by
                          have hBu0 : B u = 0 := by unfold Occ at hno; omega
                          by_cases hua : u = a; · exact Or.inl hua
                          · by_cases hub : u = b; · exact Or.inr (Or.inl hub)
                            · have h1 := (hsatA.2.2.1 u hBu0 hua hub).1
                              have h2 := (hsat_sym.2.2.1 u hBu0 hua hub).1
                              rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                              · exact Or.inr (Or.inr ⟨h2, h1⟩)
                              · exact Or.inr (Or.inr ⟨h1, h2⟩)
                        have hCompP_no_a : ∀ u, CompP u → ¬ G.adj u a := by
                          intro u ⟨hOccu, d, hBd2, hd_reach⟩ hadj_ua
                          have hda : d ≠ a := fun h => by subst h; unfold B at hBd2; omega
                          have hw : WalkIn G Occ d a := by
                            rcases hd_reach with rfl | hwalk
                            · exact .edge hadj_ua
                            · exact walkIn_trans hwalk hOccu (.edge hadj_ua)
                          rcases exists_internalPath_of_walkIn hda hw with ⟨xs, hp, hd_not⟩
                          rcases conveyor_reach hp hd_not hda B (by omega) (fun x hx => internalPath_mem_S hp x hx)
                            with ⟨E', hrE', _, hE'a, _, _⟩
                          exact hBfail_a ⟨E', hrE', by omega⟩
                        have hCompP_no_Q : ∀ u v, CompP u → CompQ v → ¬ G.adj u v := by
                          intro u v ⟨hOccu, d, hBd2, hd_reach⟩ ⟨hOccv, hnotP⟩ hadj_uv
                          apply hnotP; refine ⟨hOccv, d, hBd2, Or.inr ?_⟩
                          rcases hd_reach with rfl | hwalk
                          · exact .edge hadj_uv
                          · exact walkIn_trans hwalk hOccu (.edge hadj_uv)
                        have hCompQ_one : ∀ y, CompQ y → C y ≤ 1 := fun y ⟨hOccy, hnotP⟩ => by
                          have hBy2 : B y ≤ 2 := hsatA.1 y
                          have hBy_ne2 : B y ≠ 2 := fun h2 => hnotP ⟨hOccy, y, h2, Or.inl rfl⟩
                          have hy_ne : y ≠ u_f := fun h => by subst h; apply hBy_ne2; unfold B; rw [hA_eq]; simp [single, hC6]
                          have hAy0 : A y = 0 := by rw [hA_eq]; simp [single, hy_ne]
                          unfold B at hBy2 hBy_ne2; omega
                        -- `C` delivers `2` to `a`, avoiding `Forbid`:
                        have hdel_a : Delivers G C a 2 := (piK_spec G hconn 2).1 a C (by omega)
                        rcases delivers_two_restricted G hab hfail hdel_a with ⟨E2, hrE2, hE2a⟩
                        have hInv_Q : ∀ {X : Board V}, ReachAvoid G Forbid C X →
                            (∀ y, CompQ y → X y ≤ 1) ∧ X a = 0 := by
                          intro X hrX; induction hrX with
                          | refl => exact ⟨hCompQ_one, hCa⟩
                          | @tail X Y _ hs ih =>
                            rcases hs with ⟨u, v, hadj, hnf, hge, hu, hv, hoth⟩
                            have hOcc_u : Occ u := Classical.byContradiction fun hno => hnf (hForbid_zero u hno)
                            have hPu : CompP u := Classical.byContradiction fun hno => by
                              have := ih.1 u ⟨hOcc_u, hno⟩; omega
                            refine ⟨fun y hQy => ?_, ?_⟩
                            · have hyu : y ≠ u := fun h => hQy.2 (h ▸ hPu)
                              have hyv : y ≠ v := fun h => hCompP_no_Q u y hPu hQy (h ▸ hadj)
                              rw [hoth y hyu hyv]; exact ih.1 y hQy
                            · have hau : a ≠ u := fun h => hnf (Or.inl h.symm)
                              have hav : a ≠ v := fun h => hCompP_no_a u hPu (h ▸ hadj)
                              rw [hoth a hau hav]; exact ih.2
                        have := (hInv_Q hrE2).2; omega
                    · -- `u_f ≠ u_m`: `A u_f = 2`, `A u_m = 2`, `C u_f = 3` (if `4`, `4 e_{u_f}` empties `u_f`!), `C u_m = 3`!
                      have hAuf : A u_f = 2 := by
                        have := hoth_f u_m (Ne.symm hsame) hum_ne
                        have htotA : A u_f + A u_m = 4 := by
                          have h1 : total G.verts A = total G.verts (fun w => (if w = u_f then A u_f else 0) + (if w = u_m then A u_m else 0)) :=
                            total_congr fun w _ => by
                              by_cases h1 : w = u_f; · subst h1; simp [hsame]
                              · by_cases h2 : w = u_m; · subst h2; simp [h1]
                                · simp [h1, h2, hA_oth w h1 h2]
                          unfold mass at hAm
                          rw [h1, total_add, total_ite_eq G.nodup (G.complete u_f), total_ite_eq G.nodup (G.complete u_m)] at hAm
                          exact hAm
                        omega
                      have hAum : A u_m = 2 := by
                        have := hoth_f u_m (Ne.symm hsame) hum_ne; omega
                      have hCuf3 : C u_f = 3 := by
                        have hge3 : 3 ≤ C u_f := by have h1 := hsatA.2.2.2 u_f (by have := hAle u_f; omega); dsimp only at h1; omega
                        have hle4 : C u_f ≤ 4 := by have h1 := hsatA.1 u_f; dsimp only at h1; omega
                        by_cases h4 : C u_f = 4
                        · exfalso
                          let A4 := single u_f 4
                          have hA4le : leBoard A4 C := fun w =>
                            if h : w = u_f then by subst h; simp [A4, single]; omega else by simp [A4, single, h]
                          have hA4sol : Solves G A4 r := by
                            have hlr_ne : u_l ≠ r := fun h => G.irrefl _ (h ▸ hadj_l)
                            let Z1 := afterBatch A4 u_f u_l 2
                            let Z2 := afterStep Z1 u_l r
                            exact ⟨Z2, .tail (reach_afterBatch hadj_f 2 (by simp [A4, single]))
                              (step_afterStep hadj_l (by simp [afterBatch, Ne.symm huf_l])),
                              by simp [Z2, afterStep, Ne.symm hlr_ne]⟩
                          have hsat4 := hsat hr_ab hA4le (mass_single G u_f 4) hA4sol
                          have hpos := hsat4.2.2.2 u_f (by omega)
                          simp [A4, single, h4] at hpos
                        · omega
                      have hCum3 : C u_m = 3 := by
                        have hge3 : 3 ≤ C u_m := by have h1 := hsatA.2.2.2 u_m (by have := hAle u_m; omega); dsimp only at h1; omega
                        have hle4 : C u_m ≤ 4 := by have h1 := hsatA.1 u_m; dsimp only at h1; omega
                        by_cases h4 : C u_m = 4
                        · exfalso
                          let A4 := single u_m 4
                          have hA4le : leBoard A4 C := fun w =>
                            if h : w = u_m then by subst h; simp [A4, single]; omega else by simp [A4, single, h]
                          have hA4sol : Solves G A4 r := by
                            have hlr_ne : u_l ≠ r := fun h => G.irrefl _ (h ▸ hadj_l)
                            let Z1 := afterBatch A4 u_m u_l 2
                            let Z2 := afterStep Z1 u_l r
                            exact ⟨Z2, .tail (reach_afterBatch hadj_m 2 (by simp [A4, single]))
                              (step_afterStep hadj_l (by simp [afterBatch, Ne.symm hum_ne])),
                              by simp [Z2, afterStep, Ne.symm hlr_ne]⟩
                          have hsat4 := hsat hr_ab hA4le (mass_single G u_m 4) hA4sol
                          have hpos := hsat4.2.2.2 u_m (by omega)
                          simp [A4, single, h4] at hpos
                        · omega
                      -- Now `B u_f = 1`, `B u_m = 1`, `B u_l = 0 ⇒ u_l ∈ H`, pick `d` with `B d = 2 ∧ G.adj d u_l`!
                      rcases (hsatA.2.2.1 u_l hBu_l0 hula hulb).2 with ⟨d, hBd2, hdl⟩
                      have hduf : d ≠ u_f := fun h => by subst d; dsimp only at hBd2; omega
                      have hdum : d ≠ u_m := fun h => by subst d; dsimp only at hBd2; omega
                      have hCd2 : C d = 2 := by have := hA_oth d hduf hdum; dsimp only at hBd2; omega
                      exact hkill_empty d u_f hduf hCd2 (by omega) hdl hadj_f
  have hno4_all : ∀ A : Board V, leBoard A C → mass G A = 4 → ¬ Solves G A a ∧ ¬ Solves G A b :=
    fun A hAle hAm => ⟨hno4_dir (Or.inl ⟨rfl, rfl⟩) A hAle hAm, hno4_dir (Or.inr ⟨rfl, rfl⟩) A hAle hAm⟩
  refine ⟨hno4_all, fun w => ?_, fun w1 w2 g h12 hC1 hC2 hw1g hw2g => ?_⟩
  · by_cases h4 : 4 ≤ C w
    · exfalso
      have hwa : w ≠ a := fun h => by subst h; omega
      rcases diam2_step hd hwa with hadj | ⟨g, hwg, hga⟩
      · exact (hpile_nonadj w (by omega)).1 hadj
      · have hwg_ne : w ≠ g := fun h => G.irrefl _ (h ▸ hwg)
        have hga_ne : g ≠ a := fun h => G.irrefl _ (h ▸ hga)
        let A := single w 4
        have hAle : leBoard A C := fun x => by
          by_cases h : x = w; · subst h; simp [A, single]; exact h4
          · simp [A, single, h]
        let Z1 := afterBatch A w g 2
        let Z2 := afterStep Z1 g a
        exact (hno4_all A hAle (mass_single G w 4)).1
          ⟨Z2, .tail (reach_afterBatch hwg 2 (by simp [A, single]))
            (step_afterStep hga (by simp [afterBatch, Ne.symm hwg_ne])),
            by simp [Z2, afterStep, Ne.symm hga_ne]⟩
    · omega
  · have hkill_g : ∀ r : V, (r = a ∨ r = b) → ¬ G.adj g r := by
      intro r hr hgr
      let A := addBoard (single w1 2) (single w2 2)
      have hAle : leBoard A C := fun x => by
        unfold A addBoard single
        by_cases h1 : x = w1; · subst h1; simp [h12]; omega
        · by_cases h2 : x = w2; · subst h2; simp [h1]; omega
          · simp [h1, h2]
      have hAm : mass G A = 4 := by unfold A; rw [mass_add, mass_single, mass_single]
      have hw1g_ne : w1 ≠ g := fun h => G.irrefl _ (h ▸ hw1g)
      have hw2g_ne : w2 ≠ g := fun h => G.irrefl _ (h ▸ hw2g)
      have hgr_ne : g ≠ r := fun h => G.irrefl _ (h ▸ hgr)
      let Z1 := afterStep A w1 g
      let Z2 := afterStep Z1 w2 g
      let Z3 := afterStep Z2 g r
      have hsol : Solves G A r :=
        ⟨Z3, .tail (.tail (reach_step (step_afterStep hw1g (by simp [A, addBoard, single])))
          (step_afterStep hw2g (by simp [A, afterStep, addBoard, single, Ne.symm h12, hw2g_ne])))
          (step_afterStep hgr (by simp [afterStep, Ne.symm hw1g_ne, Ne.symm hw2g_ne])),
          by simp [Z3, afterStep, Ne.symm hgr_ne]⟩
      rcases hr with rfl | rfl
      · exact (hno4_all A hAle hAm).1 hsol
      · exact (hno4_all A hAle hAm).2 hsol
    exact ⟨hkill_g a (Or.inl rfl), hkill_g b (Or.inr rfl)⟩

/-! ## 5. §3: Ordered-Pair Covering Bound, Triple Counting, & Disjoint Raises -/

/-- Ordered-pair covering bound: if every ordered distinct pair `(x, y)` in nodup `S` is covered
    by some `z ∈ H` (i.e. `adjS z x ∧ adjS z y`), and every `z ∈ H` has `≤ 2` neighbors in `S`,
    then `S.length * (S.length - 1) ≤ 2 * H.length`! -/
private theorem ordered_pairs_cover_bound {V : Type} [DecidableEq V]
    (S H : List V) (hndS : S.Nodup) (adjS : V → V → Bool)
    (hcov : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ z ∈ H, adjS z x = true ∧ adjS z y = true)
    (hdeg : ∀ z ∈ H, (S.filter (fun x => adjS z x)).length ≤ 2) :
    S.length * (S.length - 1) ≤ 2 * H.length := by
  -- For each `z`, define `pairsBy z := total S (fun x => if adjS z x then (S.filter (fun y => decide (y ≠ x) && adjS z y)).length else 0)`.
  let inner (z x : V) : Nat :=
    if adjS z x = true then (S.filter (fun y => decide (y ≠ x) && adjS z y)).length else 0
  -- 1. For every `x ∈ S`, `(S.filter (· ≠ x)).length ≤ total H (fun z => inner z x)`:
  have hrow_le : ∀ x ∈ S, S.length - 1 ≤ total H (fun z => inner z x) := by
    intro x hxS
    have hlen_x : (S.filter (fun y => decide (y ≠ x))).length = S.length - 1 := by
      have haux : ∀ l : List V, l.Nodup → x ∈ l → (l.filter (fun y => decide (y ≠ x))).length + 1 = l.length := by
        intro l hnd hx; induction l with
        | nil => cases hx
        | cons a rs ih =>
          rw [List.nodup_cons] at hnd; simp only [List.filter_cons, List.length_cons]
          rcases List.mem_cons.mp hx with rfl | hxr
          · have hc : decide (x ≠ x) = false := decide_eq_false (fun h => h rfl)
            simp only [hc, Bool.false_eq_true, ↓reduceIte]
            have hfeq : rs.filter (fun y => decide (y ≠ x)) = rs :=
              List.filter_eq_self.mpr fun y hy => decide_eq_true (fun h => hnd.1 (h ▸ hy))
            rw [hfeq]
          · have hax : a ≠ x := fun h => hnd.1 (h ▸ hxr)
            have hc : decide (a ≠ x) = true := decide_eq_true hax
            simp only [hc, ↓reduceIte, List.length_cons]; have := ih hnd.2 hxr; omega
      have := haux S hndS hxS; omega
    rw [← hlen_x]
    -- Count each `y ∈ S.filter (· ≠ x)` by summing indicator `1 ≤ total H (fun z => if adjS z x && adjS z y then 1 else 0)`:
    have hswap : ∀ (ls1 ls2 : List V) (g : V → V → Nat),
        total ls1 (fun y => total ls2 (fun z => g z y)) = total ls2 (fun z => total ls1 (fun y => g z y)) := by
      intro ls1 ls2 g; induction ls1 with
      | nil => simp [total_zero_of_all_zero]
      | cons a rs ih =>
        simp only [total_cons, ih]
        have hadd : ∀ l : List V, total l (fun z => g z a + total rs (fun y => g z y)) =
            total l (fun z => g z a) + total l (fun z => total rs (fun y => g z y)) := fun l =>
          total_add l (fun z => g z a) (fun z => total rs (fun y => g z y))
        rw [hadd]
    let g (z y : V) : Nat := if adjS z x = true ∧ adjS z y = true then 1 else 0
    have hge1 : ∀ y ∈ S.filter (fun y => decide (y ≠ x)), 1 ≤ total H (fun z => g z y) := by
      intro y hy
      have hm := List.mem_filter.mp hy
      have hyx : y ≠ x := of_decide_eq_true hm.2
      rcases hcov x hxS y hm.1 (Ne.symm hyx) with ⟨z, hzH, hzx, hzy⟩
      have h1 : g z y ≤ total H (fun w => g w y) := le_total_of_mem (f := fun w => g w y) hzH
      dsimp only [g] at h1; simp only [hzx, hzy, and_self, ↓reduceIte] at h1; exact h1
    have hsum1 : (S.filter (fun y => decide (y ≠ x))).length ≤
        total (S.filter (fun y => decide (y ≠ x))) (fun y => total H (fun z => g z y)) := by
      have h1 := total_le_total hge1
      rw [total_const, Nat.mul_one] at h1; exact h1
    rw [hswap] at hsum1
    refine Nat.le_trans hsum1 (total_le_total fun z _ => ?_)
    dsimp only [inner, g]
    by_cases hzx : adjS z x = true
    · simp only [hzx, true_and, ↓reduceIte]
      have haux : ∀ l : List V, total (l.filter (fun y => decide (y ≠ x))) (fun y => if adjS z y = true then 1 else 0) =
          (l.filter (fun y => decide (y ≠ x) && adjS z y)).length := by
        intro l; induction l with
        | nil => simp
        | cons a rs ih =>
          simp only [List.filter_cons]
          by_cases hax : a ≠ x
          · have hc : decide (a ≠ x) = true := decide_eq_true hax
            cases hza : adjS z a
            · simp only [hc, hza, Bool.true_and, Bool.false_eq_true, ↓reduceIte, total_cons, ih]; omega
            · simp only [hc, hza, Bool.true_and, ↓reduceIte, total_cons, List.length_cons, ih]; omega
          · have hc : decide (a ≠ x) = false := decide_eq_false hax
            simp only [hc, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih]
      rw [haux S]; exact Nat.le_refl _
    · simp only [hzx]
      have hz0 : total (S.filter (fun y => decide (y ≠ x))) (fun _ => 0) = 0 := total_zero_of_all_zero fun _ _ => rfl
      exact Nat.le_of_eq hz0
  -- 2. For every `z ∈ H`, `total S (fun x => inner z x) ≤ 2`:
  have hcol_le : ∀ z ∈ H, total S (fun x => inner z x) ≤ 2 := by
    intro z hzH
    have hd2 := hdeg z hzH
    have hstep : ∀ x ∈ S, inner z x ≤ if adjS z x = true then 1 else 0 := by
      intro x hxS
      dsimp only [inner]
      by_cases hzx : adjS z x = true
      · simp only [hzx, ↓reduceIte]
        have hlen_sub : (S.filter (fun y => decide (y ≠ x) && adjS z y)).length + 1 =
            (S.filter (fun y => adjS z y)).length := by
          have hfeq : S.filter (fun y => decide (y ≠ x) && adjS z y) =
              (S.filter (fun y => adjS z y)).filter (fun y => decide (y ≠ x)) := by
            rw [List.filter_filter]
          rw [hfeq]
          have hx_in : x ∈ S.filter (fun y => adjS z y) := List.mem_filter.mpr ⟨hxS, hzx⟩
          have haux : ∀ l : List V, l.Nodup → x ∈ l → (l.filter (fun y => decide (y ≠ x))).length + 1 = l.length := by
            intro l hnd hx; induction l with
            | nil => cases hx
            | cons a rs ih =>
              rw [List.nodup_cons] at hnd; simp only [List.filter_cons, List.length_cons]
              rcases List.mem_cons.mp hx with rfl | hxr
              · have hc : decide (x ≠ x) = false := decide_eq_false (fun h => h rfl)
                simp only [hc, Bool.false_eq_true, ↓reduceIte]
                have hfeq2 : rs.filter (fun y => decide (y ≠ x)) = rs :=
                  List.filter_eq_self.mpr fun y hy => decide_eq_true (fun h => hnd.1 (h ▸ hy))
                rw [hfeq2]
              · have hax : a ≠ x := fun h => hnd.1 (h ▸ hxr)
                have hc : decide (a ≠ x) = true := decide_eq_true hax
                simp only [hc, ↓reduceIte, List.length_cons]; have := ih hnd.2 hxr; omega
          exact haux _ (hndS.filter _) hx_in
        omega
      · simp only [hzx]; exact Nat.le_refl _
    have h1 := total_le_total hstep
    have h2 : total S (fun x => if adjS z x = true then 1 else 0) = (S.filter (fun x => adjS z x)).length := by
      have haux : ∀ l : List V, total l (fun x => if adjS z x = true then 1 else 0) = (l.filter (fun x => adjS z x)).length := by
        intro l; induction l with
        | nil => simp
        | cons a rs ih =>
          simp only [total_cons, List.filter_cons]
          cases hza : adjS z a <;> simp [ih] <;> omega
      exact haux S
    exact Nat.le_trans h1 (h2.symm ▸ hd2)
  -- 3. Combine row sum and column sum via double-sum swap!
  have hswap2 : total S (fun x => total H (fun z => inner z x)) = total H (fun z => total S (fun x => inner z x)) := by
    have haux : ∀ (f : V → V → Nat) (xs : List V),
        total xs (fun x => total H (fun z => f z x)) = total H (fun z => total xs (fun x => f z x)) := by
      intro f xs; induction xs with
      | nil => simp [total_zero_of_all_zero]
      | cons a rs ih =>
        simp only [total_cons]
        rw [ih, ← total_add]
    exact haux inner S
  have hL : S.length * (S.length - 1) ≤ total S (fun x => total H (fun z => inner z x)) := by
    have h1 := total_le_total hrow_le
    rw [total_const] at h1; exact h1
  have hR : total H (fun z => total S (fun x => inner z x)) ≤ 2 * H.length := by
    have h1 := total_le_total hcol_le
    rw [total_const] at h1; omega
  omega

/-- Helper: extract 3 distinct elements from a nodup list of length ≥ 3. -/
private theorem exists_three_of_length_ge_three {V : Type} (l : List V) (hnd : l.Nodup) (hlen : 3 ≤ l.length) :
    ∃ x y z : V, x ∈ l ∧ y ∈ l ∧ z ∈ l ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  cases l with
  | nil => simp at hlen
  | cons x l1 =>
    cases l1 with
    | nil => simp at hlen
    | cons y l2 =>
      cases l2 with
      | nil => simp at hlen
      | cons z l3 =>
        rw [List.nodup_cons] at hnd
        have hnd1 := hnd.2; rw [List.nodup_cons] at hnd1
        refine ⟨x, y, z, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)),
          fun h => hnd.1 (h ▸ List.Mem.head _), fun h => hnd.1 (h ▸ List.Mem.tail _ (List.Mem.head _)),
          fun h => hnd1.1 (h ▸ List.Mem.head _)⟩

/-- Helper: extract 2 distinct elements from a nodup list of length ≥ 2. -/
private theorem exists_two_of_length_ge_two {V : Type} (l : List V) (hnd : l.Nodup) (hlen : 2 ≤ l.length) :
    ∃ x y : V, x ∈ l ∧ y ∈ l ∧ x ≠ y := by
  cases l with
  | nil => simp at hlen
  | cons x l1 =>
    cases l1 with
    | nil => simp at hlen
    | cons y l2 =>
      rw [List.nodup_cons] at hnd
      exact ⟨x, y, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), fun h => hnd.1 (h ▸ List.Mem.head _)⟩

/-- Helper: if two distinct triples `w1 ≠ w2` (`C w1, C w2 ≥ 2`) both reach `≥ 4` simultaneously from `C`,
    then `C` covers `e_a + e_b`! -/
private theorem cover_of_two_raised_triples {V : Type} [DecidableEq V] (G : Graph V)
    (hd : HasDiamAtMostTwo G) {a b : V} (hab : a ≠ b) {C X : Board V}
    (hCa : C a = 0) (hCb : C b = 0)
    (hpile_nonadj : ∀ w : V, 2 ≤ C w → ¬ G.adj w a ∧ ¬ G.adj w b)
    (hgate_empty : ∀ w g : V, 2 ≤ C w → G.adj w g → (G.adj g a ∨ G.adj g b) → C g = 0)
    (hr : Reach G C X) {w1 w2 : V} (h12 : w1 ≠ w2) (hC1 : 2 ≤ C w1) (hC2 : 2 ≤ C w2)
    (hX1 : 4 ≤ X w1) (hX2 : 4 ≤ X w2) :
    CoversDist G C (addBoard (single a 1) (single b 1)) := by
  have hw1a : w1 ≠ a := fun h => by subst h; omega
  have hw2b : w2 ≠ b := fun h => by subst h; omega
  have hw2a : w2 ≠ a := fun h => by subst h; omega
  rcases diam2_step hd hw1a with hadj | ⟨g1, hw1g1, hg1a⟩
  · exact absurd hadj (hpile_nonadj w1 hC1).1
  rcases diam2_step hd hw2b with hadj | ⟨g2, hw2g2, hg2b⟩
  · exact absurd hadj (hpile_nonadj w2 hC2).2
  have hg1_ne_w1 : g1 ≠ w1 := fun h => G.irrefl _ (h ▸ hw1g1)
  have hg1_ne_w2 : g1 ≠ w2 := fun h => by have := hgate_empty w1 g1 hC1 hw1g1 (Or.inl hg1a); subst h; omega
  have hg1_ne_a : g1 ≠ a := fun h => G.irrefl _ (h ▸ hg1a)
  have hg2_ne_w2 : g2 ≠ w2 := fun h => G.irrefl _ (h ▸ hw2g2)
  have hg2_ne_a : g2 ≠ a := fun h => (hpile_nonadj w2 hC2).1 (h ▸ hw2g2)
  have hg2_ne_b : g2 ≠ b := fun h => G.irrefl _ (h ▸ hg2b)
  let X1 := afterBatch X w1 g1 2
  let X2 := afterStep X1 g1 a
  let X3 := afterBatch X2 w2 g2 2
  let X4 := afterStep X3 g2 b
  have hr1 : Reach G X X2 :=
    .tail (reach_afterBatch hw1g1 2 (by omega))
      (step_afterStep hg1a (by simp [afterBatch, hg1_ne_w1]))
  have hX2w2 : 4 ≤ X2 w2 := by
    simp [X2, X1, afterStep, afterBatch, Ne.symm h12, Ne.symm hg1_ne_w2, hw2a]; omega
  have hr2 : Reach G X2 X4 :=
    .tail (reach_afterBatch hw2g2 2 (by omega))
      (step_afterStep hg2b (by simp [afterBatch, hg2_ne_w2]))
  refine ⟨X4, reach_trans hr (reach_trans hr1 hr2), fun v => ?_⟩
  by_cases hva : v = a
  · subst hva
    have hX2a : 1 ≤ X2 v := by simp [X2, afterStep, Ne.symm hg1_ne_a]
    have hX4a : X4 v = X2 v := by simp [X4, X3, afterStep, afterBatch, Ne.symm hw2a, Ne.symm hg2_ne_a, hab]
    simp [addBoard, single, hab]; omega
  · by_cases hvb : v = b
    · subst hvb
      have hX4b : 1 ≤ X4 v := by simp [X4, afterStep, Ne.symm hg2_ne_b]
      simp [addBoard, single, hva]; omega
    · simp [addBoard, single, hva, hvb]

/-- **Triple Counting & Disjoint-Raise Isolation:**
    Given ANY diameter-≤2 board `C` failing `e_a + e_b` (`a ≠ b`) with `C a = C b = 0`, `C ≤ 3` everywhere,
    all piles nonadjacent to `a, b`, all gates empty and disjoint across piles, and `G.order + 2 ≤ mass G C`:
    1. `k := |A_3| ≥ m + 4` where `m := |Mset|` (extra holes outside `{a, b} ∪ Gset`), AND
    2. There exists a unique common intermediate vertex `z` (`z ∉ {a, b} ∪ Gset ∪ P`) touching EVERY triple in `A_3`,
       with `(C z = 1 ∧ k = 4 ∧ m = 0)` OR `(C z = 0 ∧ k = 5 ∧ m = 1 ∧ Mset = [z])`,
       AND equality holds in (2): `mass G C = G.order + 2` and `Gset.length = P.length`,
       AND no edge connects `P` to `A_3`! -/
theorem diam2_triple_raise_or_exceptional {V : Type} [DecidableEq V] (G : Graph V)
    (hd : HasDiamAtMostTwo G) {a b : V} (hab : a ≠ b) {C : Board V}
    (hCm_ge : G.order + 2 ≤ mass G C)
    (hfail : ¬ CoversDist G C (addBoard (single a 1) (single b 1)))
    (hCa : C a = 0) (hCb : C b = 0)
    (hCle3 : ∀ w : V, C w ≤ 3)
    (hpile_nonadj : ∀ w : V, 2 ≤ C w → ¬ G.adj w a ∧ ¬ G.adj w b)
    (hgate_empty : ∀ w g : V, 2 ≤ C w → G.adj w g → (G.adj g a ∨ G.adj g b) → C g = 0)
    (hgate_disj : ∀ w1 w2 g : V, w1 ≠ w2 → 2 ≤ C w1 → 2 ≤ C w2 →
      G.adj w1 g → G.adj w2 g → ¬ G.adj g a ∧ ¬ G.adj g b) :
    let A3 := G.verts.filter (fun w => decide (C w = 3))
    let Pset := G.verts.filter (fun w => decide (2 ≤ C w))
    let isGate : V → Prop := fun v => v ≠ a ∧ v ≠ b ∧ C v = 0 ∧ ∃ w : V, 2 ≤ C w ∧ G.adj w v ∧ (G.adj v a ∨ G.adj v b)
    let Gset := G.verts.filter (fun v => @decide (isGate v) (Classical.propDecidable _))
    let Mset := G.verts.filter (fun v => @decide (v ≠ a ∧ v ≠ b ∧ C v = 0 ∧ ¬ isGate v) (Classical.propDecidable _))
    mass G C = G.order + 2 ∧ Gset.length = Pset.length ∧
    (∀ u v : V, 2 ≤ C u → C v = 3 → ¬ G.adj u v) ∧
    ∃ z : V, z ≠ a ∧ z ≠ b ∧ ¬ isGate z ∧ C z ≤ 1 ∧
      (∀ w : V, C w = 3 → G.adj z w) ∧
      ((C z = 1 ∧ A3.length = 4 ∧ Mset.length = 0) ∨
       (C z = 0 ∧ A3.length = 5 ∧ Mset.length = 1 ∧ ∀ x ∈ Mset, x = z)) := by
  classical
  intro A3 Pset isGate Gset Mset
  have hwin := fun {X : Board V} (hr : Reach G C X) {w1 w2 : V} (h12 : w1 ≠ w2) (h1 : 2 ≤ C w1) (h2 : 2 ≤ C w2)
      (hX1 : 4 ≤ X w1) (hX2 : 4 ≤ X w2) =>
    hfail (cover_of_two_raised_triples G hd hab hCa hCb hpile_nonadj hgate_empty hr h12 h1 h2 hX1 hX2)
  -- 1. Count `Pset.length ≤ Gset.length` via private `a`-gate of each pile:
  have hex_g : ∀ w ∈ Pset, ∃ g : V, G.adj w g ∧ G.adj g a ∧ g ∈ Gset := by
    intro w hw
    have hCw : 2 ≤ C w := of_decide_eq_true (List.mem_filter.mp hw).2
    have hwa : w ≠ a := fun h => by subst h; omega
    rcases diam2_step hd hwa with hadj | ⟨g, hwg, hga⟩
    · exact absurd hadj (hpile_nonadj w hCw).1
    · have hCg0 : C g = 0 := hgate_empty w g hCw hwg (Or.inl hga)
      have hga_ne : g ≠ a := fun h => G.irrefl _ (h ▸ hga)
      have hgb_ne : g ≠ b := fun h => (hpile_nonadj w hCw).2 (h ▸ hwg)
      exact ⟨g, hwg, hga, List.mem_filter.mpr ⟨G.complete g,
        @decide_eq_true _ (Classical.propDecidable _) ⟨hga_ne, hgb_ne, hCg0, w, hCw, hwg, Or.inl hga⟩⟩⟩
  let gmap (w : V) : V :=
    if h : ∃ g : V, G.adj w g ∧ G.adj g a ∧ g ∈ Gset then Classical.choose h else a
  have hgmap_spec : ∀ w ∈ Pset, G.adj w (gmap w) ∧ G.adj (gmap w) a ∧ gmap w ∈ Gset := fun w hw => by
    dsimp only [gmap]; simp only [hex_g w hw, ↓reduceDIte]; exact Classical.choose_spec (hex_g w hw)
  have hgmap_inj : ∀ w1 ∈ Pset, ∀ w2 ∈ Pset, gmap w1 = gmap w2 → w1 = w2 := fun w1 h1 w2 h2 heq =>
    Classical.byContradiction fun h12 => by
      have s1 := hgmap_spec w1 h1; have s2 := hgmap_spec w2 h2; rw [← heq] at s2
      exact (hgate_disj w1 w2 (gmap w1) h12 (of_decide_eq_true (List.mem_filter.mp h1).2)
        (of_decide_eq_true (List.mem_filter.mp h2).2) s1.1 s2.1).1 s1.2.1
  have hP_le_G : Pset.length ≤ Gset.length :=
    (inj_list_le_and_surj Pset Gset (G.nodup.filter _) (G.nodup.filter _) gmap
      (fun w hw => (hgmap_spec w hw).2.2) hgmap_inj).1
  -- 2. Exact mass counting identity: `mass G C + Gset.length + Mset.length + 2 = G.order + Pset.length + A3.length`!
  have hmass_eq : mass G C + Gset.length + Mset.length + 2 = G.order + Pset.length + A3.length := by
    have haux : ∀ l : List V, l.Nodup → a ∈ l → b ∈ l →
        total l C +
        (l.filter (fun v => @decide (isGate v) (Classical.propDecidable _))).length +
        (l.filter (fun v => @decide (v ≠ a ∧ v ≠ b ∧ C v = 0 ∧ ¬ isGate v) (Classical.propDecidable _))).length + 2 =
        l.length + (l.filter (fun w => decide (2 ≤ C w))).length + (l.filter (fun w => decide (C w = 3))).length := by
      -- For every vertex `v`, write its pointwise identity:
      -- `C v + (if isGate v then 1 else 0) + (if M v then 1 else 0) + (if v = a ∨ v = b then 1 else 0) = 1 + (if 2 ≤ C v then 1 else 0) + (if C v = 3 then 1 else 0)`!
      intro l hnd ha hb
      have hpt : ∀ v ∈ l,
          C v + (if @decide (isGate v) (Classical.propDecidable _) = true then 1 else 0) +
          (if @decide (v ≠ a ∧ v ≠ b ∧ C v = 0 ∧ ¬ isGate v) (Classical.propDecidable _) = true then 1 else 0) +
          (if v = a then 1 else 0) + (if v = b then 1 else 0) =
          1 + (if decide (2 ≤ C v) = true then 1 else 0) + (if decide (C v = 3) = true then 1 else 0) := by
        intro v _
        have hCv := hCle3 v
        by_cases hva : v = a
        · subst hva
          have c1 := @decide_eq_false _ (Classical.propDecidable _) (fun h : isGate v => h.1 rfl)
          have c2 := @decide_eq_false _ (Classical.propDecidable _) (fun h : v ≠ v ∧ v ≠ b ∧ C v = 0 ∧ ¬ isGate v => h.1 rfl)
          have c3 : decide (2 ≤ C v) = false := decide_eq_false (by omega)
          have c4 : decide (C v = 3) = false := decide_eq_false (by omega)
          rw [c1, c2, c3, c4]; simp only [Bool.false_eq_true, ↓reduceIte, hab, hCa]
        · by_cases hvb : v = b
          · subst hvb
            have c1 := @decide_eq_false _ (Classical.propDecidable _) (fun h : isGate v => h.2.1 rfl)
            have c2 := @decide_eq_false _ (Classical.propDecidable _) (fun h : v ≠ a ∧ v ≠ v ∧ C v = 0 ∧ ¬ isGate v => h.2.1 rfl)
            have c3 : decide (2 ≤ C v) = false := decide_eq_false (by omega)
            have c4 : decide (C v = 3) = false := decide_eq_false (by omega)
            rw [c1, c2, c3, c4]; simp only [Bool.false_eq_true, ↓reduceIte, hva, hCb]
          · simp only [hva, hvb, ↓reduceIte]
            rcases (by omega : C v = 0 ∨ C v = 1 ∨ C v = 2 ∨ C v = 3) with h0 | h1 | h2 | h3
            · have c3 : decide (2 ≤ C v) = false := decide_eq_false (by omega)
              have c4 : decide (C v = 3) = false := decide_eq_false (by omega)
              by_cases hg : isGate v
              · have c1 := @decide_eq_true _ (Classical.propDecidable _) hg
                have c2 := @decide_eq_false _ (Classical.propDecidable _) (fun h : v ≠ a ∧ v ≠ b ∧ C v = 0 ∧ ¬ isGate v => h.2.2.2 hg)
                rw [c1, c2, c3, c4]; simp only [Bool.false_eq_true, ↓reduceIte, h0]
              · have c1 := @decide_eq_false _ (Classical.propDecidable _) hg
                have c2 := @decide_eq_true _ (Classical.propDecidable _) (⟨hva, hvb, h0, hg⟩ : v ≠ a ∧ v ≠ b ∧ C v = 0 ∧ ¬ isGate v)
                rw [c1, c2, c3, c4]; simp only [Bool.false_eq_true, ↓reduceIte, h0]
            · have c1 := @decide_eq_false _ (Classical.propDecidable _) (fun h : isGate v => by omega)
              have c2 := @decide_eq_false _ (Classical.propDecidable _) (fun h : v ≠ a ∧ v ≠ b ∧ C v = 0 ∧ ¬ isGate v => by omega)
              have c3 : decide (2 ≤ C v) = false := decide_eq_false (by omega)
              have c4 : decide (C v = 3) = false := decide_eq_false (by omega)
              rw [c1, c2, c3, c4]; simp only [Bool.false_eq_true, ↓reduceIte, h1]
            · have c1 := @decide_eq_false _ (Classical.propDecidable _) (fun h : isGate v => by omega)
              have c2 := @decide_eq_false _ (Classical.propDecidable _) (fun h : v ≠ a ∧ v ≠ b ∧ C v = 0 ∧ ¬ isGate v => by omega)
              have c3 : decide (2 ≤ C v) = true := decide_eq_true (by omega)
              have c4 : decide (C v = 3) = false := decide_eq_false (by omega)
              rw [c1, c2, c3, c4]; simp only [Bool.false_eq_true, ↓reduceIte, h2]
            · have c1 := @decide_eq_false _ (Classical.propDecidable _) (fun h : isGate v => by omega)
              have c2 := @decide_eq_false _ (Classical.propDecidable _) (fun h : v ≠ a ∧ v ≠ b ∧ C v = 0 ∧ ¬ isGate v => by omega)
              have c3 : decide (2 ≤ C v) = true := decide_eq_true (by omega)
              have c4 : decide (C v = 3) = true := decide_eq_true (by omega)
              rw [c1, c2, c3, c4]; simp only [Bool.false_eq_true, ↓reduceIte, h3]
      have hsum_eq : total l (fun v =>
          C v + (if @decide (isGate v) (Classical.propDecidable _) = true then 1 else 0) +
          (if @decide (v ≠ a ∧ v ≠ b ∧ C v = 0 ∧ ¬ isGate v) (Classical.propDecidable _) = true then 1 else 0) +
          (if v = a then 1 else 0) + (if v = b then 1 else 0)) =
        total l (fun v => 1 + (if decide (2 ≤ C v) = true then 1 else 0) + (if decide (C v = 3) = true then 1 else 0)) :=
        total_congr hpt
      have hfilt_ind : ∀ (p : V → Bool), total l (fun v => if p v = true then 1 else 0) = (l.filter p).length := by
        intro p; clear hpt hsum_eq hnd ha hb
        induction l with
        | nil => simp
        | cons x rs ih =>
          simp only [total_cons, List.filter_cons]
          cases hp : p x <;> simp [ih] <;> omega
      repeat rw [total_add] at hsum_eq
      rw [hfilt_ind, hfilt_ind, hfilt_ind, hfilt_ind, total_const, Nat.mul_one,
          total_ite_eq hnd ha, total_ite_eq hnd hb] at hsum_eq
      omega
    exact haux G.verts G.nodup (G.complete a) (G.complete b)
  -- Immediately: `A3.length ≥ Mset.length + 4`!
  have hk_ge : Mset.length + 4 ≤ A3.length := by omega
  -- Helper: any common neighbor `v` of two distinct triples `x, y ∈ A3` is NOT `a`, NOT `b`, and NOT a gate!
  have hcn_valid : ∀ x y v : V, x ≠ y → C x = 3 → C y = 3 → G.adj x v → G.adj v y →
      v ≠ a ∧ v ≠ b ∧ ¬ isGate v := by
    intro x y v hxy hCx hCy hxv hvy
    refine ⟨fun h => (hpile_nonadj x (by omega)).1 (h ▸ hxv),
      fun h => (hpile_nonadj x (by omega)).2 (h ▸ hxv),
      fun ⟨_, _, _, _, _, _, hgab⟩ => ?_⟩
    have hna := hgate_disj x y v hxy (by omega) (by omega) hxv (G.symm hvy)
    rcases hgab with h1 | h2; exact hna.1 h1; exact hna.2 h2
  -- Helper: given a `1`-step raise `u → v` (`2 ≤ C u, C v = 3, G.adj u v`) and a disjoint `1`-step or `2`-step or `3`-step raise!
  -- 3. Rule out ALL triple–triple edges!
  have hno_A3_edge : ∀ u v : V, C u = 3 → C v = 3 → ¬ G.adj u v := by
    intro u v hCu hCv huv
    have huv_ne : u ≠ v := fun h => G.irrefl _ (h ▸ huv)
    -- Subcheck: no triple `c` has 3 distinct triple neighbors `w1, w2, w3`:
    have hno_deg3 : ∀ c : V, C c = 3 → (A3.filter (fun w => @decide (G.adj c w) (Classical.propDecidable _))).length ≤ 2 := by
      intro c hCc
      by_cases h3 : 3 ≤ (A3.filter (fun w => @decide (G.adj c w) (Classical.propDecidable _))).length
      · exfalso
        rcases exists_three_of_length_ge_three _ ((G.nodup.filter _).filter _) h3 with
          ⟨w1, w2, w3, h1, h2, h3m, h12, h13, h23⟩
        have hcw1 : G.adj c w1 := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp h1).2
        have hcw2 : G.adj c w2 := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp h2).2
        have hcw3 : G.adj c w3 := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp h3m).2
        have hCw1 : C w1 = 3 := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp h1).1).2
        have hCw2 : C w2 = 3 := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp h2).1).2
        have hCw3 : C w3 = 3 := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp h3m).1).2
        have hcw1_ne : c ≠ w1 := fun h => G.irrefl _ (h ▸ hcw1)
        have hcw2_ne : c ≠ w2 := fun h => G.irrefl _ (h ▸ hcw2)
        have hcw3_ne : c ≠ w3 := fun h => G.irrefl _ (h ▸ hcw3)
        -- `c → w1` (`w1: 4, c: 1`), `w2 → c` (`c: 2`), `c → w3` (`w3: 4, w1: 4`)!
        let X1 := afterStep C c w1
        let X2 := afterStep X1 w2 c
        let X3 := afterStep X2 c w3
        have hr : Reach G C X3 :=
          .tail (.tail (reach_step (step_afterStep hcw1 (by omega)))
            (step_afterStep (G.symm hcw2) (by simp [afterStep, Ne.symm hcw2_ne, Ne.symm h12]; omega)))
            (step_afterStep hcw3 (by simp [afterStep, hcw2_ne]; omega))
        exact hwin hr h13 (by omega) (by omega)
          (by simp [X3, X2, X1, afterStep, Ne.symm hcw1_ne, h12, h13]; omega)
          (by simp [X3, X2, X1, afterStep, Ne.symm hcw3_ne, Ne.symm h13, Ne.symm h23]; omega)
      · omega
    -- Let `S := A3.filter (fun w => decide (w ≠ u ∧ w ≠ v))` (`|S| = k - 2 ≥ m + 2`):
    let S := A3.filter (fun w => decide (w ≠ u ∧ w ≠ v))
    have hS_nd : S.Nodup := (G.nodup.filter _).filter _
    have hS_len : S.length + 2 = A3.length := by
      have haux : ∀ l : List V, l.Nodup → u ∈ l → v ∈ l →
          (l.filter (fun w => decide (w ≠ u ∧ w ≠ v))).length + 2 = l.length := by
        intro l hnd hu hv
        have h1 : ∀ ls : List V, ls.Nodup → ∀ x ∈ ls, (ls.filter (fun w => decide (w ≠ x))).length + 1 = ls.length := by
          intro ls hnx x hx; induction ls with
          | nil => cases hx
          | cons a rs ih =>
            rw [List.nodup_cons] at hnx; simp only [List.filter_cons, List.length_cons]
            rcases List.mem_cons.mp hx with rfl | hxr
            · have hc : decide (x ≠ x) = false := decide_eq_false (fun h => h rfl)
              simp only [hc, Bool.false_eq_true, ↓reduceIte]
              have hfeq : rs.filter (fun w => decide (w ≠ x)) = rs :=
                List.filter_eq_self.mpr fun w hw => decide_eq_true (fun h => hnx.1 (h ▸ hw))
              rw [hfeq]
            · have hax : a ≠ x := fun h => hnx.1 (h ▸ hxr)
              have hc : decide (a ≠ x) = true := decide_eq_true hax
              simp only [hc, ↓reduceIte, List.length_cons]; have := ih hnx.2 hxr; omega
        have h1u := h1 l hnd u hu
        have hv' : v ∈ l.filter (fun w => decide (w ≠ u)) := List.mem_filter.mpr ⟨hv, decide_eq_true (Ne.symm huv_ne)⟩
        have h1v := h1 _ (hnd.filter _) v hv'
        have hfeq : (l.filter (fun w => decide (w ≠ u))).filter (fun w => decide (w ≠ v)) =
            l.filter (fun w => decide (w ≠ u ∧ w ≠ v)) := by
          rw [List.filter_filter]; apply List.filter_congr; intro w _
          by_cases hwu : w = u <;> by_cases hwv : w = v <;> simp [hwu, hwv]
        rw [hfeq] at h1v; omega
      exact haux A3 (G.nodup.filter _)
        (List.mem_filter.mpr ⟨G.complete u, decide_eq_true hCu⟩)
        (List.mem_filter.mpr ⟨G.complete v, decide_eq_true hCv⟩)
    -- Every distinct pair `x, y ∈ S` MUST share a neighbor in `Mset` (and each `z ∈ Mset` has `≤ 2` neighbors in `S`)!
    have hcov_M : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ z ∈ Mset, G.adj z x ∧ G.adj z y := by
      intro x hx y hy hxy
      have hxm := List.mem_filter.mp hx; have hym := List.mem_filter.mp hy
      have hCx : C x = 3 := of_decide_eq_true (List.mem_filter.mp hxm.1).2
      have hCy : C y = 3 := of_decide_eq_true (List.mem_filter.mp hym.1).2
      have hxuv := of_decide_eq_true hxm.2; have hyuv := of_decide_eq_true hym.2
      rcases diam2_step hd hxy with hadj_xy | ⟨z, hxz, hzy⟩
      · -- `u → v` (`v: 4`) and `x → y` (`y: 4`), disjoint!
        let X1 := afterStep C u v
        let X2 := afterStep X1 x y
        have hr : Reach G C X2 :=
          .tail (reach_step (step_afterStep huv (by omega)))
            (step_afterStep hadj_xy (by simp [afterStep, hxuv.1, hxuv.2]; omega))
        exact absurd (hwin hr (Ne.symm hyuv.2) (by omega) (by omega)
          (by simp [X2, X1, afterStep, Ne.symm huv_ne, Ne.symm hxuv.2, Ne.symm hyuv.2]; omega)
          (by simp [X2, X1, afterStep, Ne.symm hxy, hyuv.1, hyuv.2]; omega)) id
      · have hval := hcn_valid x y z hxy hCx hCy hxz hzy
        have hzu : z ≠ u := fun h => by
          subst h
          -- `u` has 3 distinct triple neighbors `v, x, y`!
          have hmem_v : v ∈ A3.filter (fun w => @decide (G.adj z w) (Classical.propDecidable _)) :=
            List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨G.complete v, decide_eq_true hCv⟩, @decide_eq_true _ (Classical.propDecidable _) huv⟩
          have hmem_x : x ∈ A3.filter (fun w => @decide (G.adj z w) (Classical.propDecidable _)) :=
            List.mem_filter.mpr ⟨hxm.1, @decide_eq_true _ (Classical.propDecidable _) (G.symm hxz)⟩
          have hmem_y : y ∈ A3.filter (fun w => @decide (G.adj z w) (Classical.propDecidable _)) :=
            List.mem_filter.mpr ⟨hym.1, @decide_eq_true _ (Classical.propDecidable _) hzy⟩
          have hle3 : 3 ≤ (A3.filter (fun w => @decide (G.adj z w) (Classical.propDecidable _))).length := by
            have h1 := (inj_list_le_and_surj [v, x, y] (A3.filter (fun w => @decide (G.adj z w) (Classical.propDecidable _)))
              (by simp [Ne.symm hxuv.2, Ne.symm hyuv.2, hxy]) ((G.nodup.filter _).filter _) id
              (fun w hw => by simp at hw; rcases hw with hw | hw | hw <;> (rw [hw]; first | exact hmem_v | exact hmem_x | exact hmem_y))
              (fun _ _ _ _ h => h)).1
            simpa using h1
          have := hno_deg3 z hCu; omega
        have hzv : z ≠ v := fun h => by
          subst h
          have hmem_u : u ∈ A3.filter (fun w => @decide (G.adj z w) (Classical.propDecidable _)) :=
            List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨G.complete u, decide_eq_true hCu⟩, @decide_eq_true _ (Classical.propDecidable _) (G.symm huv)⟩
          have hmem_x : x ∈ A3.filter (fun w => @decide (G.adj z w) (Classical.propDecidable _)) :=
            List.mem_filter.mpr ⟨hxm.1, @decide_eq_true _ (Classical.propDecidable _) (G.symm hxz)⟩
          have hmem_y : y ∈ A3.filter (fun w => @decide (G.adj z w) (Classical.propDecidable _)) :=
            List.mem_filter.mpr ⟨hym.1, @decide_eq_true _ (Classical.propDecidable _) hzy⟩
          have hle3 : 3 ≤ (A3.filter (fun w => @decide (G.adj z w) (Classical.propDecidable _))).length := by
            have h1 := (inj_list_le_and_surj [u, x, y] (A3.filter (fun w => @decide (G.adj z w) (Classical.propDecidable _)))
              (by simp [Ne.symm hxuv.1, Ne.symm hyuv.1, hxy]) ((G.nodup.filter _).filter _) id
              (fun w hw => by simp at hw; rcases hw with hw | hw | hw <;> (rw [hw]; first | exact hmem_u | exact hmem_x | exact hmem_y))
              (fun _ _ _ _ h => h)).1
            simpa using h1
          have := hno_deg3 z hCv; omega
        by_cases hCz0 : C z = 0
        · exact ⟨z, List.mem_filter.mpr ⟨G.complete z,
            @decide_eq_true _ (Classical.propDecidable _) ⟨hval.1, hval.2.1, hCz0, hval.2.2⟩⟩, G.symm hxz, hzy⟩
        · -- `C z ≥ 1` and `z ∉ {u, v}`: `u → v` (`v: 4`), then `x → z → y` (`y: 4`)!
          have hxz_ne : x ≠ z := fun h => G.irrefl _ (h ▸ hxz)
          have hzy_ne : z ≠ y := fun h => G.irrefl _ (h ▸ hzy)
          let X1 := afterStep C u v
          let X2 := afterStep X1 x z
          let X3 := afterStep X2 z y
          have hr : Reach G C X3 :=
            .tail (.tail (reach_step (step_afterStep huv (by omega)))
              (step_afterStep hxz (by simp [afterStep, hxuv.1, hxuv.2]; omega)))
              (step_afterStep hzy (by simp [afterStep, Ne.symm hxz_ne, hzu, hzv]; omega))
          exact absurd (hwin hr (Ne.symm hyuv.2) (by omega) (by omega)
            (by simp [X3, X2, X1, afterStep, Ne.symm huv_ne, Ne.symm hxuv.2, Ne.symm hyuv.2, Ne.symm hzv]; omega)
            (by simp [X3, X2, X1, afterStep, Ne.symm hzy_ne, Ne.symm hxy, hyuv.1, hyuv.2]; omega)) id
    have hdeg_M : ∀ z ∈ Mset, (S.filter (fun x => @decide (G.adj z x) (Classical.propDecidable _))).length ≤ 2 := by
      intro z hzM
      by_cases h3 : 3 ≤ (S.filter (fun x => @decide (G.adj z x) (Classical.propDecidable _))).length
      · exfalso
        rcases exists_three_of_length_ge_three _ (hS_nd.filter _) h3 with
          ⟨x1, x2, x3, h1, h2, h3m, h12, h13, h23⟩
        have hzx1 : G.adj z x1 := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp h1).2
        have hzx2 : G.adj z x2 := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp h2).2
        have hzx3 : G.adj z x3 := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp h3m).2
        have hx1m := List.mem_filter.mp (List.mem_filter.mp h1).1
        have hx2m := List.mem_filter.mp (List.mem_filter.mp h2).1
        have hx3m := List.mem_filter.mp (List.mem_filter.mp h3m).1
        have hCx1 : C x1 = 3 := of_decide_eq_true (List.mem_filter.mp hx1m.1).2
        have hCx2 : C x2 = 3 := of_decide_eq_true (List.mem_filter.mp hx2m.1).2
        have hCx3 : C x3 = 3 := of_decide_eq_true (List.mem_filter.mp hx3m.1).2
        have hx1uv := of_decide_eq_true hx1m.2; have hx2uv := of_decide_eq_true hx2m.2; have hx3uv := of_decide_eq_true hx3m.2
        have hCz0 : C z = 0 := (@of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hzM).2).2.2.1
        have hzu : z ≠ u := fun h => by subst h; omega
        have hzv : z ≠ v := fun h => by subst h; omega
        have hzx1_ne : z ≠ x1 := fun h => G.irrefl _ (h ▸ hzx1)
        have hzx2_ne : z ≠ x2 := fun h => G.irrefl _ (h ▸ hzx2)
        have hzx3_ne : z ≠ x3 := fun h => G.irrefl _ (h ▸ hzx3)
        -- `u → v` (`v: 4`), then `x1 → z, x2 → z, z → x3` (`x3: 4`)!
        let X1 := afterStep C u v
        let X2 := afterStep X1 x1 z
        let X3 := afterStep X2 x2 z
        let X4 := afterStep X3 z x3
        have hr : Reach G C X4 :=
          .tail (.tail (.tail (reach_step (step_afterStep huv (by omega)))
            (step_afterStep (G.symm hzx1) (by simp [afterStep, hx1uv.1, hx1uv.2]; omega)))
            (step_afterStep (G.symm hzx2) (by simp [afterStep, hx2uv.1, hx2uv.2, Ne.symm h12, Ne.symm hzx2_ne]; omega)))
            (step_afterStep hzx3 (by simp [afterStep, hzx1_ne, hzx2_ne]))
        exact hwin hr (Ne.symm hx3uv.2) (by omega) (by omega)
          (by simp [X4, X3, X2, X1, afterStep, Ne.symm huv_ne, Ne.symm hx1uv.2, Ne.symm hx2uv.2, Ne.symm hx3uv.2, Ne.symm hzv]; omega)
          (by simp [X4, X3, X2, X1, afterStep, Ne.symm hzx3_ne, Ne.symm h13, Ne.symm h23, hx3uv.1, hx3uv.2]; omega)
      · omega
    have hbd := ordered_pairs_cover_bound S Mset hS_nd (fun z x => @decide (G.adj z x) (Classical.propDecidable _))
      (fun x hx y hy hxy => by
        rcases hcov_M x hx y hy hxy with ⟨z, hz, hzx, hzy⟩
        exact ⟨z, hz, @decide_eq_true _ (Classical.propDecidable _) hzx, @decide_eq_true _ (Classical.propDecidable _) hzy⟩)
      hdeg_M
    -- `S.length ≥ Mset.length + 2`, so `S.length * (S.length - 1) ≥ (m + 2)*(m + 1) > 2*m`!
    have hmul : (Mset.length + 2) * (Mset.length + 1) ≤ S.length * (S.length - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hgt : 2 * Mset.length < (Mset.length + 2) * (Mset.length + 1) := by
      have : (Mset.length + 2) * (Mset.length + 1) = Mset.length * Mset.length + 3 * Mset.length + 2 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      omega
    omega
  -- 4. Rule out ALL double–triple edges (`2 ≤ C u ∧ C v = 3 → ¬ G.adj u v`)!
  have hno_P_A3_edge : ∀ u v : V, 2 ≤ C u → C v = 3 → ¬ G.adj u v := by
    intro u v hCu hCv huv
    by_cases hCu3 : C u = 3
    · exact hno_A3_edge u v hCu3 hCv huv
    · have hCu2 : C u = 2 := by have := hCle3 u; omega
      have huv_ne : u ≠ v := fun h => G.irrefl _ (h ▸ huv)
      let S := A3.filter (fun w => decide (w ≠ v))
      have hS_nd : S.Nodup := (G.nodup.filter _).filter _
      have hS_len : S.length + 1 = A3.length := by
        have haux : ∀ l : List V, l.Nodup → v ∈ l → (l.filter (fun w => decide (w ≠ v))).length + 1 = l.length := by
          intro l hnd hv; induction l with
          | nil => cases hv
          | cons a rs ih =>
            rw [List.nodup_cons] at hnd; simp only [List.filter_cons, List.length_cons]
            rcases List.mem_cons.mp hv with rfl | hvr
            · have hc : decide (v ≠ v) = false := decide_eq_false (fun h => h rfl)
              simp only [hc, Bool.false_eq_true, ↓reduceIte]
              have hfeq : rs.filter (fun w => decide (w ≠ v)) = rs :=
                List.filter_eq_self.mpr fun w hw => decide_eq_true (fun h => hnd.1 (h ▸ hw))
              rw [hfeq]
            · have hav : a ≠ v := fun h => hnd.1 (h ▸ hvr)
              have hc : decide (a ≠ v) = true := decide_eq_true hav
              simp only [hc, ↓reduceIte, List.length_cons]; have := ih hnd.2 hvr; omega
        exact haux A3 (G.nodup.filter _) (List.mem_filter.mpr ⟨G.complete v, decide_eq_true hCv⟩)
      let H := u :: Mset
      have hcov_H : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ z ∈ H, G.adj z x ∧ G.adj z y := by
        intro x hx y hy hxy
        have hxm := List.mem_filter.mp hx; have hym := List.mem_filter.mp hy
        have hCx : C x = 3 := of_decide_eq_true (List.mem_filter.mp hxm.1).2
        have hCy : C y = 3 := of_decide_eq_true (List.mem_filter.mp hym.1).2
        have hxv : x ≠ v := of_decide_eq_true hxm.2
        have hyv : y ≠ v := of_decide_eq_true hym.2
        rcases diam2_step hd hxy with hadj_xy | ⟨z, hxz, hzy⟩
        · exact absurd hadj_xy (hno_A3_edge x y hCx hCy)
        · have hval := hcn_valid x y z hxy hCx hCy hxz hzy
          have hzv : z ≠ v := fun h => hno_A3_edge x v hCx hCv (h ▸ hxz)
          by_cases hzu : z = u
          · subst hzu; exact ⟨z, List.Mem.head _, G.symm hxz, hzy⟩
          · by_cases hCz0 : C z = 0
            · exact ⟨z, List.Mem.tail u (List.mem_filter.mpr ⟨G.complete z,
                @decide_eq_true _ (Classical.propDecidable _) ⟨hval.1, hval.2.1, hCz0, hval.2.2⟩⟩), G.symm hxz, hzy⟩
            · -- `u → v` (`v: 4`), then `x → z → y` (`y: 4`)!
              have hxz_ne : x ≠ z := fun h => G.irrefl _ (h ▸ hxz)
              have hzy_ne : z ≠ y := fun h => G.irrefl _ (h ▸ hzy)
              have hxu : x ≠ u := fun h => by subst h; omega
              have hyu : y ≠ u := fun h => by subst h; omega
              let X1 := afterStep C u v
              let X2 := afterStep X1 x z
              let X3 := afterStep X2 z y
              have hr : Reach G C X3 :=
                .tail (.tail (reach_step (step_afterStep huv (by omega)))
                  (step_afterStep hxz (by simp [afterStep, hxu, hxv]; omega)))
                  (step_afterStep hzy (by simp [afterStep, Ne.symm hxz_ne, hzu, hzv]; omega))
              exact absurd (hwin hr (Ne.symm hyv) (by omega) (by omega)
                (by simp [X3, X2, X1, afterStep, Ne.symm huv_ne, Ne.symm hxv, Ne.symm hyv, Ne.symm hzv]; omega)
                (by simp [X3, X2, X1, afterStep, Ne.symm hzy_ne, Ne.symm hxy, hyu, hyv]; omega)) id
      have hdeg_H : ∀ z ∈ H, (S.filter (fun x => @decide (G.adj z x) (Classical.propDecidable _))).length ≤ 2 := by
        intro z hzH
        by_cases h3 : 3 ≤ (S.filter (fun x => @decide (G.adj z x) (Classical.propDecidable _))).length
        · exfalso
          rcases exists_three_of_length_ge_three _ (hS_nd.filter _) h3 with
            ⟨x1, x2, x3, h1, h2, h3m, h12, h13, h23⟩
          have hzx1 : G.adj z x1 := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp h1).2
          have hzx2 : G.adj z x2 := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp h2).2
          have hzx3 : G.adj z x3 := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp h3m).2
          have hx1m := List.mem_filter.mp (List.mem_filter.mp h1).1
          have hx2m := List.mem_filter.mp (List.mem_filter.mp h2).1
          have hx3m := List.mem_filter.mp (List.mem_filter.mp h3m).1
          have hCx1 : C x1 = 3 := of_decide_eq_true (List.mem_filter.mp hx1m.1).2
          have hCx2 : C x2 = 3 := of_decide_eq_true (List.mem_filter.mp hx2m.1).2
          have hCx3 : C x3 = 3 := of_decide_eq_true (List.mem_filter.mp hx3m.1).2
          have hx1v : x1 ≠ v := of_decide_eq_true hx1m.2
          have hx2v : x2 ≠ v := of_decide_eq_true hx2m.2
          have hx3v : x3 ≠ v := of_decide_eq_true hx3m.2
          have hzx1_ne : z ≠ x1 := fun h => G.irrefl _ (h ▸ hzx1)
          have hzx2_ne : z ≠ x2 := fun h => G.irrefl _ (h ▸ hzx2)
          have hzx3_ne : z ≠ x3 := fun h => G.irrefl _ (h ▸ hzx3)
          have hx1u : x1 ≠ u := fun h => by subst h; omega
          have hx2u : x2 ≠ u := fun h => by subst h; omega
          have hx3u : x3 ≠ u := fun h => by subst h; omega
          have hzv : z ≠ v := by
            rcases List.mem_cons.mp hzH with rfl | hzM
            · exact huv_ne
            · have := (@of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hzM).2).2.2.1; intro h; subst h; omega
          -- `u → v` (`v: 4`, leaving `u` at `0`!), then `x1 → z, x2 → z, z → x3` (`x3: 4`)!
          let X1 := afterStep C u v
          let X2 := afterStep X1 x1 z
          let X3 := afterStep X2 x2 z
          let X4 := afterStep X3 z x3
          have hr : Reach G C X4 :=
            .tail (.tail (.tail (reach_step (step_afterStep huv (by omega)))
              (step_afterStep (G.symm hzx1) (by simp [afterStep, hx1u, hx1v]; omega)))
              (step_afterStep (G.symm hzx2) (by simp [afterStep, hx2u, hx2v, Ne.symm h12, Ne.symm hzx2_ne]; omega)))
              (step_afterStep hzx3 (by simp [afterStep, hzx1_ne, hzx2_ne]))
          exact hwin hr (Ne.symm hx3v) (by omega) (by omega)
            (by simp [X4, X3, X2, X1, afterStep, Ne.symm huv_ne, Ne.symm hx1v, Ne.symm hx2v, Ne.symm hx3v, Ne.symm hzv]; omega)
            (by simp [X4, X3, X2, X1, afterStep, Ne.symm hzx3_ne, Ne.symm h13, Ne.symm h23, hx3u, hx3v]; omega)
        · omega
      have hbd := ordered_pairs_cover_bound S H hS_nd (fun z x => @decide (G.adj z x) (Classical.propDecidable _))
        (fun x hx y hy hxy => by
          rcases hcov_H x hx y hy hxy with ⟨z, hz, hzx, hzy⟩
          exact ⟨z, hz, @decide_eq_true _ (Classical.propDecidable _) hzx, @decide_eq_true _ (Classical.propDecidable _) hzy⟩)
        hdeg_H
      have hHlen : H.length = Mset.length + 1 := rfl
      have hmul : (Mset.length + 3) * (Mset.length + 2) ≤ S.length * (S.length - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hgt : 2 * (Mset.length + 1) < (Mset.length + 3) * (Mset.length + 2) := by
        have : (Mset.length + 3) * (Mset.length + 2) = Mset.length * Mset.length + 5 * Mset.length + 6 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        omega
      omega
  -- 5. Now no pile touches a triple! Split on whether some singleton `z` (`C z = 1`) touches ≥ 2 triples!
  by_cases hex_sing : ∃ z : V, C z = 1 ∧ 2 ≤ (A3.filter (fun w => @decide (G.adj z w) (Classical.propDecidable _))).length
  · rcases hex_sing with ⟨z, hCz1, hdeg_z⟩
    rcases exists_two_of_length_ge_two _ ((G.nodup.filter _).filter _) hdeg_z with ⟨w1, w2, h1, h2, h12⟩
    have hzw1 : G.adj z w1 := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp h1).2
    have hzw2 : G.adj z w2 := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp h2).2
    have hCw1 : C w1 = 3 := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp h1).1).2
    have hCw2 : C w2 = 3 := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp h2).1).2
    have hval_z := hcn_valid w1 w2 z h12 hCw1 hCw2 (G.symm hzw1) hzw2
    have hzw1_ne : z ≠ w1 := fun h => G.irrefl _ (h ▸ hzw1)
    have hzw2_ne : z ≠ w2 := fun h => G.irrefl _ (h ▸ hzw2)
    let S := A3.filter (fun w => decide (w ≠ w1 ∧ w ≠ w2))
    have hS_nd : S.Nodup := (G.nodup.filter _).filter _
    have hS_len : S.length + 2 = A3.length := by
      have h1_fn : ∀ ls : List V, ls.Nodup → ∀ x ∈ ls, (ls.filter (fun w => decide (w ≠ x))).length + 1 = ls.length := by
        intro ls hnx x hx; induction ls with
        | nil => cases hx
        | cons a rs ih =>
          rw [List.nodup_cons] at hnx; simp only [List.filter_cons, List.length_cons]
          rcases List.mem_cons.mp hx with rfl | hxr
          · have hc : decide (x ≠ x) = false := decide_eq_false (fun h => h rfl)
            simp only [hc, Bool.false_eq_true, ↓reduceIte]
            have hfeq : rs.filter (fun w => decide (w ≠ x)) = rs :=
              List.filter_eq_self.mpr fun w hw => decide_eq_true (fun h => hnx.1 (h ▸ hw))
            rw [hfeq]
          · have hax : a ≠ x := fun h => hnx.1 (h ▸ hxr)
            have hc : decide (a ≠ x) = true := decide_eq_true hax
            simp only [hc, ↓reduceIte, List.length_cons]; have := ih hnx.2 hxr; omega
      have h1a := h1_fn A3 (G.nodup.filter _) w1 (List.mem_filter.mp h1).1
      have hw2' : w2 ∈ A3.filter (fun w => decide (w ≠ w1)) :=
        List.mem_filter.mpr ⟨(List.mem_filter.mp h2).1, decide_eq_true (Ne.symm h12)⟩
      have h1b := h1_fn (A3.filter (fun w => decide (w ≠ w1))) ((G.nodup.filter _).filter _) w2 hw2'
      have hfeq : (A3.filter (fun w => decide (w ≠ w1))).filter (fun w => decide (w ≠ w2)) = S := by
        rw [List.filter_filter]; apply List.filter_congr; intro w _
        by_cases hw1 : w = w1 <;> by_cases hw2 : w = w2 <;> simp [hw1, hw2]
      rw [hfeq] at h1b; omega
    let H := z :: Mset
    have hcov_H : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ v ∈ H, G.adj v x ∧ G.adj v y := by
      intro x hx y hy hxy
      have hxm := List.mem_filter.mp hx; have hym := List.mem_filter.mp hy
      have hCx : C x = 3 := of_decide_eq_true (List.mem_filter.mp hxm.1).2
      have hCy : C y = 3 := of_decide_eq_true (List.mem_filter.mp hym.1).2
      have hx12 := of_decide_eq_true hxm.2; have hy12 := of_decide_eq_true hym.2
      rcases diam2_step hd hxy with hadj_xy | ⟨v, hxv, hvy⟩
      · exact absurd hadj_xy (hno_A3_edge x y hCx hCy)
      · have hval := hcn_valid x y v hxy hCx hCy hxv hvy
        by_cases hvz : v = z
        · subst hvz; exact ⟨v, List.Mem.head _, G.symm hxv, hvy⟩
        · by_cases hCv0 : C v = 0
          · exact ⟨v, List.Mem.tail z (List.mem_filter.mpr ⟨G.complete v,
              @decide_eq_true _ (Classical.propDecidable _) ⟨hval.1, hval.2.1, hCv0, hval.2.2⟩⟩), G.symm hxv, hvy⟩
          · -- `C v ≥ 1` and `v ≠ z`: `C v = 1` (since no pile touches `x`!), run `w1 → z → w2` AND `x → v → y`!
            have hv1 : v ≠ w1 := fun h => hno_A3_edge x w1 hCx hCw1 (h ▸ hxv)
            have hv2 : v ≠ w2 := fun h => hno_A3_edge x w2 hCx hCw2 (h ▸ hxv)
            have hxv_ne : x ≠ v := fun h => G.irrefl _ (h ▸ hxv)
            have hvy_ne : v ≠ y := fun h => G.irrefl _ (h ▸ hvy)
            have hxz_ne : x ≠ z := fun h => by subst h; omega
            have hyz_ne : y ≠ z := fun h => by subst h; omega
            let X1 := afterStep C w1 z
            let X2 := afterStep X1 z w2
            let X3 := afterStep X2 x v
            let X4 := afterStep X3 v y
            have hr : Reach G C X4 :=
              .tail (.tail (.tail (reach_step (step_afterStep (G.symm hzw1) (by omega)))
                (step_afterStep hzw2 (by simp [afterStep, hzw1_ne]; omega)))
                (step_afterStep hxv (by simp [afterStep, hx12.1, hx12.2, hxz_ne]; omega)))
                (step_afterStep hvy (by simp [afterStep, Ne.symm hxv_ne, hv1, hv2, hvz]; omega))
            exact absurd (hwin hr (Ne.symm hy12.2) (by omega) (by omega)
              (by simp [X4, X3, X2, X1, afterStep, Ne.symm hzw2_ne, Ne.symm h12, Ne.symm hx12.2, Ne.symm hy12.2, Ne.symm hv2]; omega)
              (by simp [X4, X3, X2, X1, afterStep, Ne.symm hvy_ne, Ne.symm hxy, hy12.1, hy12.2, hyz_ne]; omega)) id
    have hdeg_H : ∀ v ∈ H, (S.filter (fun x => @decide (G.adj v x) (Classical.propDecidable _))).length ≤ 2 := by
      intro v hvH
      by_cases h3 : 3 ≤ (S.filter (fun x => @decide (G.adj v x) (Classical.propDecidable _))).length
      · exfalso
        rcases exists_three_of_length_ge_three _ (hS_nd.filter _) h3 with
          ⟨x1, x2, x3, hm1, hm2, hm3, hx12, hx13, hx23⟩
        have hvx1 : G.adj v x1 := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hm1).2
        have hvx2 : G.adj v x2 := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hm2).2
        have hvx3 : G.adj v x3 := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hm3).2
        have h1m := List.mem_filter.mp (List.mem_filter.mp hm1).1
        have h2m := List.mem_filter.mp (List.mem_filter.mp hm2).1
        have h3m := List.mem_filter.mp (List.mem_filter.mp hm3).1
        have hCx1 : C x1 = 3 := of_decide_eq_true (List.mem_filter.mp h1m.1).2
        have hCx2 : C x2 = 3 := of_decide_eq_true (List.mem_filter.mp h2m.1).2
        have hCx3 : C x3 = 3 := of_decide_eq_true (List.mem_filter.mp h3m.1).2
        have hx1w := of_decide_eq_true h1m.2; have hx2w := of_decide_eq_true h2m.2; have hx3w := of_decide_eq_true h3m.2
        have hvx1_ne : v ≠ x1 := fun h => G.irrefl _ (h ▸ hvx1)
        have hvx2_ne : v ≠ x2 := fun h => G.irrefl _ (h ▸ hvx2)
        have hvx3_ne : v ≠ x3 := fun h => G.irrefl _ (h ▸ hvx3)
        have hx1z : x1 ≠ z := fun h => by subst h; omega
        have hx2z : x2 ≠ z := fun h => by subst h; omega
        have hx3z : x3 ≠ z := fun h => by subst h; omega
        have hv2 : v ≠ w2 := fun h => hno_A3_edge w2 x1 hCw2 hCx1 (h ▸ hvx1)
        -- `w1 → z → w2` (`w2: 4`, leaving `z` at `0`), then `x1 → v, x2 → v, v → x3` (`x3: 4`)!
        let X1 := afterStep C w1 z
        let X2 := afterStep X1 z w2
        let X3 := afterStep X2 x1 v
        let X4 := afterStep X3 x2 v
        let X5 := afterStep X4 v x3
        have hr : Reach G C X5 :=
          .tail (.tail (.tail (.tail (reach_step (step_afterStep (G.symm hzw1) (by omega)))
            (step_afterStep hzw2 (by simp [afterStep, hzw1_ne]; omega)))
            (step_afterStep (G.symm hvx1) (by simp [afterStep, hx1w.1, hx1w.2, hx1z]; omega)))
            (step_afterStep (G.symm hvx2) (by simp [afterStep, hx2w.1, hx2w.2, hx2z, Ne.symm hx12, Ne.symm hvx2_ne]; omega)))
            (step_afterStep hvx3 (by simp [afterStep, hvx1_ne, hvx2_ne]))
        exact hwin hr (Ne.symm hx3w.2) (by omega) (by omega)
          (by simp [X5, X4, X3, X2, X1, afterStep, Ne.symm hzw2_ne, Ne.symm h12, Ne.symm hx1w.2, Ne.symm hx2w.2, Ne.symm hx3w.2, Ne.symm hv2]; omega)
          (by simp [X5, X4, X3, X2, X1, afterStep, Ne.symm hvx3_ne, Ne.symm hx13, Ne.symm hx23, hx3w.1, hx3w.2, hx3z]; omega)
      · omega
    have hbd := ordered_pairs_cover_bound S H hS_nd (fun v x => @decide (G.adj v x) (Classical.propDecidable _))
      (fun x hx y hy hxy => by
        rcases hcov_H x hx y hy hxy with ⟨v, hv, hvx, hvy⟩
        exact ⟨v, hv, @decide_eq_true _ (Classical.propDecidable _) hvx, @decide_eq_true _ (Classical.propDecidable _) hvy⟩)
      hdeg_H
    -- `S.length * (S.length - 1) ≤ 2 * (Mset.length + 1)` with `S.length = k - 2 ≥ m + 2`:
    -- Forces `Mset.length = 0`, `A3.length = 4`, `S.length = 2`, `mass G C = G.order + 2`, `Gset.length = Pset.length`!
    have hM0 : Mset.length = 0 := by
      by_cases hm1 : 1 ≤ Mset.length
      · have hmul : (Mset.length + 2) * (Mset.length + 1) ≤ S.length * (S.length - 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hgt : 2 * (Mset.length + 1) < (Mset.length + 2) * (Mset.length + 1) := by
          have : (Mset.length + 2) * (Mset.length + 1) = Mset.length * Mset.length + 3 * Mset.length + 2 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          have hsq : 1 ≤ Mset.length * Mset.length := Nat.mul_le_mul hm1 hm1
          omega
        have : H.length = Mset.length + 1 := rfl; omega
      · omega
    have hA3_4 : A3.length = 4 := by
      by_cases h5 : 5 ≤ A3.length
      · have hmul : 3 * 2 ≤ S.length * (S.length - 1) := Nat.mul_le_mul (by omega) (by omega)
        have : H.length = 1 := by simp [H, hM0]
        omega
      · omega
    have hS2 : S.length = 2 := by omega
    have hH_eq : H = [z] := by
      unfold H
      cases hM : Mset with | nil => rfl | cons _ _ => rw [hM] at hM0; simp at hM0
    -- Every `w ∈ A3` touches `z`: either `w ∈ {w1, w2}` or `w ∈ S` (where `S = [x1, x2]` is covered by `H = [z]`!)!
    have hall_z : ∀ w : V, C w = 3 → G.adj z w := by
      intro w hCw
      by_cases hw1 : w = w1; · subst hw1; exact hzw1
      · by_cases hw2 : w = w2; · subst hw2; exact hzw2
        · have hwS : w ∈ S := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨G.complete w, decide_eq_true hCw⟩, decide_eq_true ⟨hw1, hw2⟩⟩
          rcases exists_two_of_length_ge_two S hS_nd (by omega) with ⟨x1, x2, hx1, hx2, hx12⟩
          by_cases hwx1 : w = x1
          · rcases hcov_H w hwS x2 hx2 (hwx1 ▸ hx12) with ⟨v, hv, hvw, _⟩
            rw [hH_eq, List.mem_singleton] at hv; subst hv; exact hvw
          · rcases hcov_H w hwS x1 hx1 hwx1 with ⟨v, hv, hvw, _⟩
            rw [hH_eq, List.mem_singleton] at hv; subst hv; exact hvw
    exact ⟨by omega, by omega, hno_P_A3_edge, z, hval_z.1, hval_z.2.1, hval_z.2.2, by omega, hall_z, Or.inl ⟨hCz1, hA3_4, hM0⟩⟩
  · -- NO singleton touches ≥ 2 triples! Thus EVERY pair of triples is covered by `Mset`!
    have hcov_M_all : ∀ x ∈ A3, ∀ y ∈ A3, x ≠ y → ∃ z ∈ Mset, G.adj z x ∧ G.adj z y := by
      intro x hx y hy hxy
      have hCx : C x = 3 := of_decide_eq_true (List.mem_filter.mp hx).2
      have hCy : C y = 3 := of_decide_eq_true (List.mem_filter.mp hy).2
      rcases diam2_step hd hxy with hadj | ⟨z, hxz, hzy⟩
      · exact absurd hadj (hno_A3_edge x y hCx hCy)
      · have hval := hcn_valid x y z hxy hCx hCy hxz hzy
        have hCz_le1 : C z ≤ 1 := by
          by_cases h2 : 2 ≤ C z; · exact absurd (G.symm hxz) (hno_P_A3_edge z x h2 hCx)
          · omega
        by_cases hCz0 : C z = 0
        · exact ⟨z, List.mem_filter.mpr ⟨G.complete z,
            @decide_eq_true _ (Classical.propDecidable _) ⟨hval.1, hval.2.1, hCz0, hval.2.2⟩⟩, G.symm hxz, hzy⟩
        · exfalso
          have hCz1 : C z = 1 := by omega
          have hmx : x ∈ A3.filter (fun w => @decide (G.adj z w) (Classical.propDecidable _)) :=
            List.mem_filter.mpr ⟨hx, @decide_eq_true _ (Classical.propDecidable _) (G.symm hxz)⟩
          have hmy : y ∈ A3.filter (fun w => @decide (G.adj z w) (Classical.propDecidable _)) :=
            List.mem_filter.mpr ⟨hy, @decide_eq_true _ (Classical.propDecidable _) hzy⟩
          have hge2 : 2 ≤ (A3.filter (fun w => @decide (G.adj z w) (Classical.propDecidable _))).length := by
            have h1 := (inj_list_le_and_surj [x, y] (A3.filter (fun w => @decide (G.adj z w) (Classical.propDecidable _)))
              (by simp [hxy]) ((G.nodup.filter _).filter _) id
              (fun w hw => by simp at hw; rcases hw with hw | hw <;> (rw [hw]; first | exact hmx | exact hmy)) (fun _ _ _ _ h => h)).1
            simpa using h1
          exact hex_sing ⟨z, hCz1, hge2⟩
    -- Since `A3.length * (A3.length - 1) ≥ (m + 4)*(m + 3) > 2*m`, some `z ∈ Mset` has ≥ 3 neighbors in `A3`!
    have hex_z3 : ∃ z ∈ Mset, 3 ≤ (A3.filter (fun w => @decide (G.adj z w) (Classical.propDecidable _))).length := by
      apply Classical.byContradiction; intro hno
      have hdeg2 : ∀ z ∈ Mset, (A3.filter (fun w => @decide (G.adj z w) (Classical.propDecidable _))).length ≤ 2 := fun z hz => by
        by_cases h3 : 3 ≤ (A3.filter (fun w => @decide (G.adj z w) (Classical.propDecidable _))).length
        · exact absurd ⟨z, hz, h3⟩ hno
        · omega
      have hbd := ordered_pairs_cover_bound A3 Mset (G.nodup.filter _) (fun z x => @decide (G.adj z x) (Classical.propDecidable _))
        (fun x hx y hy hxy => by
          rcases hcov_M_all x hx y hy hxy with ⟨z, hz, hzx, hzy⟩
          exact ⟨z, hz, @decide_eq_true _ (Classical.propDecidable _) hzx, @decide_eq_true _ (Classical.propDecidable _) hzy⟩)
        hdeg2
      have hmul : (Mset.length + 4) * (Mset.length + 3) ≤ A3.length * (A3.length - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hgt : 2 * Mset.length < (Mset.length + 4) * (Mset.length + 3) := by
        have : (Mset.length + 4) * (Mset.length + 3) = Mset.length * Mset.length + 7 * Mset.length + 12 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        omega
      omega
    rcases hex_z3 with ⟨z, hzM, hdeg_z⟩
    have hz_spec := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hzM).2
    have hM_ge1 : 1 ≤ Mset.length := by cases hM : Mset; rw [hM] at hzM; cases hzM; simp
    rcases exists_three_of_length_ge_three _ ((G.nodup.filter _).filter _) hdeg_z with
      ⟨w1, w2, w3, h1, h2, h3m, h12, h13, h23⟩
    have hzw1 : G.adj z w1 := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp h1).2
    have hzw2 : G.adj z w2 := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp h2).2
    have hzw3 : G.adj z w3 := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp h3m).2
    have hCw1 : C w1 = 3 := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp h1).1).2
    have hCw2 : C w2 = 3 := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp h2).1).2
    have hCw3 : C w3 = 3 := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp h3m).1).2
    have hzw1_ne : z ≠ w1 := fun h => G.irrefl _ (h ▸ hzw1)
    have hzw2_ne : z ≠ w2 := fun h => G.irrefl _ (h ▸ hzw2)
    have hzw3_ne : z ≠ w3 := fun h => G.irrefl _ (h ▸ hzw3)
    let S := A3.filter (fun w => decide (w ≠ w1 ∧ w ≠ w2 ∧ w ≠ w3))
    have hS_nd : S.Nodup := (G.nodup.filter _).filter _
    have hS_len : S.length + 3 = A3.length := by
      have h1_fn : ∀ ls : List V, ls.Nodup → ∀ x ∈ ls, (ls.filter (fun w => decide (w ≠ x))).length + 1 = ls.length := by
        intro ls hnx x hx; induction ls with
        | nil => cases hx
        | cons a rs ih =>
          rw [List.nodup_cons] at hnx; simp only [List.filter_cons, List.length_cons]
          rcases List.mem_cons.mp hx with rfl | hxr
          · have hc : decide (x ≠ x) = false := decide_eq_false (fun h => h rfl)
            simp only [hc, Bool.false_eq_true, ↓reduceIte]
            have hfeq : rs.filter (fun w => decide (w ≠ x)) = rs :=
              List.filter_eq_self.mpr fun w hw => decide_eq_true (fun h => hnx.1 (h ▸ hw))
            rw [hfeq]
          · have hax : a ≠ x := fun h => hnx.1 (h ▸ hxr)
            have hc : decide (a ≠ x) = true := decide_eq_true hax
            simp only [hc, ↓reduceIte, List.length_cons]; have := ih hnx.2 hxr; omega
      have h1a := h1_fn A3 (G.nodup.filter _) w1 (List.mem_filter.mp h1).1
      have hw2' : w2 ∈ A3.filter (fun w => decide (w ≠ w1)) :=
        List.mem_filter.mpr ⟨(List.mem_filter.mp h2).1, decide_eq_true (Ne.symm h12)⟩
      have h1b := h1_fn (A3.filter (fun w => decide (w ≠ w1))) ((G.nodup.filter _).filter _) w2 hw2'
      have hw3' : w3 ∈ (A3.filter (fun w => decide (w ≠ w1))).filter (fun w => decide (w ≠ w2)) :=
        List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨(List.mem_filter.mp h3m).1, decide_eq_true (Ne.symm h13)⟩, decide_eq_true (Ne.symm h23)⟩
      have h1c := h1_fn ((A3.filter (fun w => decide (w ≠ w1))).filter (fun w => decide (w ≠ w2))) (((G.nodup.filter _).filter _).filter _) w3 hw3'
      have hfeq : ((A3.filter (fun w => decide (w ≠ w1))).filter (fun w => decide (w ≠ w2))).filter (fun w => decide (w ≠ w3)) = S := by
        rw [List.filter_filter, List.filter_filter]; apply List.filter_congr; intro w _
        by_cases hw1 : w = w1 <;> by_cases hw2 : w = w2 <;> by_cases hw3 : w = w3 <;> simp [hw1, hw2, hw3]
      rw [hfeq] at h1c; omega
    -- No `v ∈ Mset` (including `z` itself, which returns to 0!) can have ≥ 3 neighbors in `S`!
    have hdeg_M : ∀ v ∈ Mset, (S.filter (fun x => @decide (G.adj v x) (Classical.propDecidable _))).length ≤ 2 := by
      intro v hvM
      by_cases h3 : 3 ≤ (S.filter (fun x => @decide (G.adj v x) (Classical.propDecidable _))).length
      · exfalso
        rcases exists_three_of_length_ge_three _ (hS_nd.filter _) h3 with
          ⟨x1, x2, x3, hm1, hm2, hm3, hx12, hx13, hx23⟩
        have hvx1 : G.adj v x1 := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hm1).2
        have hvx2 : G.adj v x2 := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hm2).2
        have hvx3 : G.adj v x3 := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hm3).2
        have h1m := List.mem_filter.mp (List.mem_filter.mp hm1).1
        have h2m := List.mem_filter.mp (List.mem_filter.mp hm2).1
        have h3m' := List.mem_filter.mp (List.mem_filter.mp hm3).1
        have hCx1 : C x1 = 3 := of_decide_eq_true (List.mem_filter.mp h1m.1).2
        have hCx2 : C x2 = 3 := of_decide_eq_true (List.mem_filter.mp h2m.1).2
        have hCx3 : C x3 = 3 := of_decide_eq_true (List.mem_filter.mp h3m'.1).2
        have hx1w := of_decide_eq_true h1m.2; have hx2w := of_decide_eq_true h2m.2; have hx3w := of_decide_eq_true h3m'.2
        have hvx1_ne : v ≠ x1 := fun h => G.irrefl _ (h ▸ hvx1)
        have hvx2_ne : v ≠ x2 := fun h => G.irrefl _ (h ▸ hvx2)
        have hvx3_ne : v ≠ x3 := fun h => G.irrefl _ (h ▸ hvx3)
        have hv_spec := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hvM).2
        have hv3 : v ≠ w3 := fun h => by subst h; omega
        have hx1z : x1 ≠ z := fun h => by subst h; omega
        have hx2z : x2 ≠ z := fun h => by subst h; omega
        have hx3z : x3 ≠ z := fun h => by subst h; omega
        -- `w1 → z, w2 → z, z → w3` (`w3: 4`, `z` back to `0`), then `x1 → v, x2 → v, v → x3` (`x3: 4`)!
        let X1 := afterStep C w1 z
        let X2 := afterStep X1 w2 z
        let X3 := afterStep X2 z w3
        let X4 := afterStep X3 x1 v
        let X5 := afterStep X4 x2 v
        let X6 := afterStep X5 v x3
        have hr : Reach G C X6 :=
          .tail (.tail (.tail (.tail (.tail (reach_step (step_afterStep (G.symm hzw1) (by omega)))
            (step_afterStep (G.symm hzw2) (by simp [afterStep, Ne.symm h12, Ne.symm hzw2_ne]; omega)))
            (step_afterStep hzw3 (by simp [afterStep, hzw1_ne, hzw2_ne])))
            (step_afterStep (G.symm hvx1) (by simp [afterStep, hx1w.1, hx1w.2.1, hx1w.2.2, hx1z]; omega)))
            (step_afterStep (G.symm hvx2) (by simp [afterStep, hx2w.1, hx2w.2.1, hx2w.2.2, hx2z, Ne.symm hx12, Ne.symm hvx2_ne]; omega)))
            (step_afterStep hvx3 (by simp [afterStep, hvx1_ne, hvx2_ne]))
        exact hwin hr (Ne.symm hx3w.2.2) (by omega) (by omega)
          (by simp [X6, X5, X4, X3, X2, X1, afterStep, Ne.symm hzw3_ne, Ne.symm h13, Ne.symm h23,
              Ne.symm hx1w.2.2, Ne.symm hx2w.2.2, Ne.symm hx3w.2.2, Ne.symm hv3]; omega)
          (by simp [X6, X5, X4, X3, X2, X1, afterStep, Ne.symm hvx3_ne, Ne.symm hx13, Ne.symm hx23,
              hx3w.1, hx3w.2.1, hx3w.2.2, hx3z]; omega)
      · omega
    have hbd := ordered_pairs_cover_bound S Mset hS_nd (fun v x => @decide (G.adj v x) (Classical.propDecidable _))
      (fun x hx y hy hxy => by
        rcases hcov_M_all x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1 hxy with ⟨v, hv, hvx, hvy⟩
        exact ⟨v, hv, @decide_eq_true _ (Classical.propDecidable _) hvx, @decide_eq_true _ (Classical.propDecidable _) hvy⟩)
      hdeg_M
    -- `S.length = k - 3 ≥ m + 1`, `S.length * (S.length - 1) ≤ 2 * m`, `m ≥ 1` ⇒ `m = 1, k = 5, S.length = 2`!
    have hM1 : Mset.length = 1 := by
      by_cases hm2 : 2 ≤ Mset.length
      · have hmul : (Mset.length + 1) * Mset.length ≤ S.length * (S.length - 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hgt : 2 * Mset.length < (Mset.length + 1) * Mset.length := by
          have : (Mset.length + 1) * Mset.length = Mset.length * Mset.length + Mset.length := by
            rw [Nat.add_mul, Nat.one_mul]
          have hsq : 2 * Mset.length ≤ Mset.length * Mset.length := Nat.mul_le_mul_right Mset.length hm2
          omega
        omega
      · omega
    have hA3_5 : A3.length = 5 := by
      by_cases h6 : 6 ≤ A3.length
      · have hmul : 3 * 2 ≤ S.length * (S.length - 1) := Nat.mul_le_mul (by omega) (by omega)
        omega
      · omega
    have hM_only : ∀ x ∈ Mset, x = z := by
      cases hM : Mset with
      | nil => rw [hM] at hM1; simp at hM1
      | cons m0 ms =>
        cases ms with
        | cons _ _ => rw [hM] at hM1; simp at hM1
        | nil =>
          intro x hx
          have hx' : x ∈ [m0] := hM ▸ hx
          have hzM' : z ∈ [m0] := hM ▸ hzM
          rw [List.mem_singleton] at hx' hzM'; rw [hx', hzM']
    have hall_z : ∀ w : V, C w = 3 → G.adj z w := by
      intro w hCw
      by_cases hw1 : w = w1; · subst hw1; exact hzw1
      · by_cases hw2 : w = w2; · subst hw2; exact hzw2
        · by_cases hw3 : w = w3; · subst hw3; exact hzw3
          · have hwS : w ∈ S := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨G.complete w, decide_eq_true hCw⟩, decide_eq_true ⟨hw1, hw2, hw3⟩⟩
            rcases exists_two_of_length_ge_two S hS_nd (by omega) with ⟨x1, x2, hx1, hx2, hx12⟩
            by_cases hwx1 : w = x1
            · rcases hcov_M_all w (List.mem_filter.mp hwS).1 x2 (List.mem_filter.mp hx2).1 (hwx1 ▸ hx12) with ⟨v, hv, hvw, _⟩
              rw [hM_only v hv] at hvw; exact hvw
            · rcases hcov_M_all w (List.mem_filter.mp hwS).1 x1 (List.mem_filter.mp hx1).1 hwx1 with ⟨v, hv, hvw, _⟩
              rw [hM_only v hv] at hvw; exact hvw
    exact ⟨by omega, by omega, hno_P_A3_edge, z, hz_spec.1, hz_spec.2.1, hz_spec.2.2.2, by omega, hall_z,
      Or.inr ⟨hz_spec.2.2.1, hA3_5, hM1, hM_only⟩⟩

/-! ## 6. Complete Diameter-2 Two-Target Theorem -/

/-- **Complete Diameter-2 Two-Target Theorem (`main.tex`):**
    For EVERY finite connected simple graph `G` of diameter at most `2` and EVERY two vertices `a, b : V`
    (including `a = b` and singletons `n = 1`),
      `π(G, e_a + e_b) ≤ π_2(G)`. -/
theorem thm_diam2_two_target {V : Type} [DecidableEq V] (G : Graph V)
    (hd : HasDiamAtMostTwo G) (a b : V) :
    piDist G (connected_of_diam_le_two hd) (addBoard (single a 1) (single b 1)) ≤
      piK G (connected_of_diam_le_two hd) 2 := by
  classical
  let hconn := connected_of_diam_le_two hd
  by_cases hab : a = b
  · -- `a = b`: `e_a + e_a = 2 e_a`, immediately `piRooted G hconn a 2 ≤ piK G hconn 2`!
    subst hab
    have heq : addBoard (single a 1) (single a 1) = single a 2 := funext fun w => by
      unfold addBoard single; split <;> omega
    rw [heq, piDist_single_eq_piRooted]
    exact piRooted_le_piK G hconn a 2
  · -- `a ≠ b`, so `2 ≤ G.order`!
    have hord : 2 ≤ G.order := by
      have h1 := (inj_list_le_and_surj [a, b] G.verts (by simp [hab]) G.nodup id
        (fun w _ => G.complete w) (fun _ _ _ _ h => h)).1
      simpa [Graph.order] using h1
    apply piDist_le_of_upper
    intro C hCm_ge
    -- Trim `C` to exact mass `M = piK G hconn 2` (by monotonicity it suffices to prove for exact mass `M`):
    have htrim : ∀ (d : Nat) (B : Board V), mass G B = piK G hconn 2 + d →
        ∃ B0, leBoard B0 B ∧ mass G B0 = piK G hconn 2 := by
      intro d; induction d with
      | zero => intro B hBm; exact ⟨B, leBoard_refl B, by omega⟩
      | succ d' ih =>
        intro B hBm
        have hex : ∃ v : V, 1 ≤ B v := by
          apply Classical.byContradiction; intro hno
          have hz : mass G B = 0 := total_zero_of_all_zero fun v _ => by
            by_cases h : 1 ≤ B v; · exact absurd ⟨v, h⟩ hno
            · omega
          have hM2 := piK_ge_n_add_2t_sub_2 G hconn hord 2 (by omega)
          omega
        rcases hex with ⟨v, hBv⟩
        rcases ih (decAt B v) (by have := mass_decAt G hBv; omega) with ⟨B0, hB0le, hB0m⟩
        exact ⟨B0, fun w => Nat.le_trans (hB0le w) (by unfold decAt; by_cases h : w = v <;> simp [h] <;> omega), hB0m⟩
    rcases htrim (mass G C - piK G hconn 2) C (by omega) with ⟨C0, hC0le, hC0m⟩
    suffices hcov0 : CoversDist G C0 (addBoard (single a 1) (single b 1)) by
      exact coversDist_mono G hC0le hcov0
    -- Proof by contradiction on `C0` of exact mass `M = piK G hconn 2`!
    apply Classical.byContradiction; intro hfail
    have hM_ge : G.order + 2 ≤ piK G hconn 2 := by
      have := piK_ge_n_add_2t_sub_2 G hconn hord 2 (by omega); omega
    rcases diam2_no_le3_delivery G hconn hord hab hC0m hfail with
      ⟨_, hCa, hCb, hpile_nonadj, hgate_empty⟩
    rcases diam2_no_four_delivery G hd hord hab hC0m hfail with
      ⟨_, hCle3, hgate_disj⟩
    rcases diam2_triple_raise_or_exceptional G hd hab (by omega) hfail hCa hCb hCle3 hpile_nonadj hgate_empty hgate_disj with
      ⟨hC0_eq_n2, hG_eq_P, hno_PA3, z, hza, hzb, hz_ngate, hCz_le1, hz_all_A3, hz_cases⟩
    let A3 := G.verts.filter (fun w => decide (C0 w = 3))
    let Pset := G.verts.filter (fun w => decide (2 ≤ C0 w))
    let isGate : V → Prop := fun v => v ≠ a ∧ v ≠ b ∧ C0 v = 0 ∧ ∃ w : V, 2 ≤ C0 w ∧ G.adj w v ∧ (G.adj v a ∨ G.adj v b)
    let Gset := G.verts.filter (fun v => @decide (isGate v) (Classical.propDecidable _))
    let Mset := G.verts.filter (fun v => @decide (v ≠ a ∧ v ≠ b ∧ C0 v = 0 ∧ ¬ isGate v) (Classical.propDecidable _))
    have hwin := fun {X : Board V} (hr : Reach G C0 X) {w1 w2 : V} (h12 : w1 ≠ w2) (h1 : 2 ≤ C0 w1) (h2 : 2 ≤ C0 w2)
        (hX1 : 4 ≤ X w1) (hX2 : 4 ≤ X w2) =>
      hfail (cover_of_two_raised_triples G hd hab hCa hCb hpile_nonadj hgate_empty hr h12 h1 h2 hX1 hX2)
    -- 4.1 Every gate in `Gset` is adjacent to BOTH `a` and `b`! (since `Gset.length = Pset.length`)!
    have hgate_both : ∀ g : V, isGate g → G.adj g a ∧ G.adj g b := by
      intro g hg
      have hex_g : ∀ w ∈ Pset, ∃ u : V, G.adj w u ∧ G.adj u a ∧ u ∈ Gset := by
        intro w hw
        have hCw : 2 ≤ C0 w := of_decide_eq_true (List.mem_filter.mp hw).2
        have hwa : w ≠ a := fun h => by subst h; omega
        rcases diam2_step hd hwa with hadj | ⟨u, hwu, hua⟩
        · exact absurd hadj (hpile_nonadj w hCw).1
        · exact ⟨u, hwu, hua, List.mem_filter.mpr ⟨G.complete u, @decide_eq_true _ (Classical.propDecidable _)
            ⟨fun h => G.irrefl _ (h ▸ hua), fun h => (hpile_nonadj w hCw).2 (h ▸ hwu),
             hgate_empty w u hCw hwu (Or.inl hua), w, hCw, hwu, Or.inl hua⟩⟩⟩
      let fa (w : V) : V := if h : ∃ u : V, G.adj w u ∧ G.adj u a ∧ u ∈ Gset then Classical.choose h else a
      have hfa : ∀ w ∈ Pset, G.adj w (fa w) ∧ G.adj (fa w) a ∧ fa w ∈ Gset := fun w hw => by
        dsimp only [fa]; simp only [hex_g w hw, ↓reduceDIte]; exact Classical.choose_spec (hex_g w hw)
      have hfa_inj : ∀ w1 ∈ Pset, ∀ w2 ∈ Pset, fa w1 = fa w2 → w1 = w2 := fun w1 h1 w2 h2 heq =>
        Classical.byContradiction fun h12 => by
          have s1 := hfa w1 h1; have s2 := hfa w2 h2; rw [← heq] at s2
          exact (hgate_disj w1 w2 (fa w1) h12 (of_decide_eq_true (List.mem_filter.mp h1).2)
            (of_decide_eq_true (List.mem_filter.mp h2).2) s1.1 s2.1).1 s1.2.1
      have hsurj_a := (inj_list_le_and_surj Pset Gset (G.nodup.filter _) (G.nodup.filter _) fa
        (fun w hw => (hfa w hw).2.2) hfa_inj).2 hG_eq_P.symm
      have hex_gb : ∀ w ∈ Pset, ∃ u : V, G.adj w u ∧ G.adj u b ∧ u ∈ Gset := by
        intro w hw
        have hCw : 2 ≤ C0 w := of_decide_eq_true (List.mem_filter.mp hw).2
        have hwb : w ≠ b := fun h => by subst h; omega
        rcases diam2_step hd hwb with hadj | ⟨u, hwu, hub⟩
        · exact absurd hadj (hpile_nonadj w hCw).2
        · exact ⟨u, hwu, hub, List.mem_filter.mpr ⟨G.complete u, @decide_eq_true _ (Classical.propDecidable _)
            ⟨fun h => (hpile_nonadj w hCw).1 (h ▸ hwu), fun h => G.irrefl _ (h ▸ hub),
             hgate_empty w u hCw hwu (Or.inr hub), w, hCw, hwu, Or.inr hub⟩⟩⟩
      let fb (w : V) : V := if h : ∃ u : V, G.adj w u ∧ G.adj u b ∧ u ∈ Gset then Classical.choose h else b
      have hfb : ∀ w ∈ Pset, G.adj w (fb w) ∧ G.adj (fb w) b ∧ fb w ∈ Gset := fun w hw => by
        dsimp only [fb]; simp only [hex_gb w hw, ↓reduceDIte]; exact Classical.choose_spec (hex_gb w hw)
      have hfb_inj : ∀ w1 ∈ Pset, ∀ w2 ∈ Pset, fb w1 = fb w2 → w1 = w2 := fun w1 h1 w2 h2 heq =>
        Classical.byContradiction fun h12 => by
          have s1 := hfb w1 h1; have s2 := hfb w2 h2; rw [← heq] at s2
          exact (hgate_disj w1 w2 (fb w1) h12 (of_decide_eq_true (List.mem_filter.mp h1).2)
            (of_decide_eq_true (List.mem_filter.mp h2).2) s1.1 s2.1).2 s1.2.1
      have hsurj_b := (inj_list_le_and_surj Pset Gset (G.nodup.filter _) (G.nodup.filter _) fb
        (fun w hw => (hfb w hw).2.2) hfb_inj).2 hG_eq_P.symm
      have hg_in : g ∈ Gset := List.mem_filter.mpr ⟨G.complete g, @decide_eq_true _ (Classical.propDecidable _) hg⟩
      rcases hsurj_a g hg_in with ⟨w1, hw1, h1⟩
      rcases hsurj_b g hg_in with ⟨w2, hw2, h2⟩
      exact ⟨h1 ▸ (hfa w1 hw1).2.1, h2 ▸ (hfb w2 hw2).2.1⟩
    -- Note `z` is nonadjacent to `a` and `b` (since `z` touches a triple and is not a gate)!
    have hex_w0 : ∃ w0 : V, C0 w0 = 3 := by
      cases hA : A3 with
      | nil =>
        rcases hz_cases with ⟨_, h4, _⟩ | ⟨_, h5, _, _⟩
        · change A3.length = 4 at h4; rw [hA] at h4; simp at h4
        · change A3.length = 5 at h5; rw [hA] at h5; simp at h5
      | cons w0 _ =>
        have hw0 : w0 ∈ A3 := by rw [hA]; exact List.Mem.head _
        exact ⟨w0, of_decide_eq_true (List.mem_filter.mp hw0).2⟩
    have hz_nonadj : ¬ G.adj z a ∧ ¬ G.adj z b := by
      rcases hex_w0 with ⟨w0, hCw0⟩
      have hzw0 := hz_all_A3 w0 hCw0
      refine ⟨fun hza_adj => ?_, fun hzb_adj => ?_⟩
      · have hCz0 : C0 z = 0 := hgate_empty w0 z (by omega) (G.symm hzw0) (Or.inl hza_adj)
        exact hz_ngate ⟨hza, hzb, hCz0, w0, by omega, G.symm hzw0, Or.inl hza_adj⟩
      · have hCz0 : C0 z = 0 := hgate_empty w0 z (by omega) (G.symm hzw0) (Or.inr hzb_adj)
        exact hz_ngate ⟨hza, hzb, hCz0, w0, by omega, G.symm hzw0, Or.inr hzb_adj⟩
    -- Helper: every vertex `v ∉ {a, b, z}` with `¬ isGate v` has `1 ≤ C0 v`!
    have hocc_outside : ∀ v : V, v ≠ a → v ≠ b → ¬ isGate v → v ≠ z → 1 ≤ C0 v := by
      intro v hva hvb hng hvz
      by_cases h0 : C0 v = 0
      · exfalso
        have hvM : v ∈ Mset := List.mem_filter.mpr ⟨G.complete v,
          @decide_eq_true _ (Classical.propDecidable _) ⟨hva, hvb, h0, hng⟩⟩
        rcases hz_cases with ⟨_, _, hM0⟩ | ⟨_, _, _, hMonly⟩
        · cases hM : Mset with
          | nil => rw [hM] at hvM; cases hvM
          | cons _ _ => change Mset.length = 0 at hM0; rw [hM] at hM0; simp at hM0
        · exact hvz (hMonly v hvM)
      · omega
    -- Helper: given a board `Y` reachable from `C0` that leaves `z` and `3 - C0 z` triples untouched,
    -- we can raise one of those triples to `4` via `z` without disturbing any OTHER vertex!
    have hraise_via_z : ∀ {Y : Board V} (bad : List V),
        bad.Nodup → bad.length ≤ 2 → (∀ w ∈ bad, C0 w = 3) →
        Y z = C0 z → (∀ w : V, C0 w = 3 → w ∉ bad → Y w = 3) →
        ∃ (w_r : V) (Z : Board V), C0 w_r = 3 ∧ w_r ∉ bad ∧
          Reach G Y Z ∧ 4 ≤ Z w_r ∧ ∀ v : V, v ≠ z → C0 v ≠ 3 → Z v = Y v ∧
            (∀ u ∈ bad, Z u = Y u) := by
      intro Y bad hnd_b hlen_b hbad3 hYz hY_A3
      let rem := A3.filter (fun w => decide (w ∉ bad))
      have hrem_nd : rem.Nodup := (G.nodup.filter _).filter _
      have hrem_len : A3.length - bad.length ≤ rem.length := by
        have hsp := filter_len_add_complement A3 (fun w => decide (w ∉ bad))
        have hle_b : (A3.filter (fun w => !decide (w ∉ bad))).length ≤ bad.length :=
          (inj_list_le_and_surj _ bad ((G.nodup.filter _).filter _) hnd_b id
            (fun w hw => by
              have h := (List.mem_filter.mp hw).2
              simp only [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at h; exact h)
            (fun _ _ _ _ h => h)).1
        dsimp only [rem, A3] at hsp hle_b ⊢; omega
      rcases hz_cases with ⟨hCz1, hA3_4, _⟩ | ⟨hCz0, hA3_5, _, _⟩
      · -- `C0 z = 1, |A3| = 4`, so `|rem| ≥ 2`: pick `t1 ≠ t2 ∈ rem`, execute `t1 → z → t2`!
        change A3.length = 4 at hA3_4
        rcases exists_two_of_length_ge_two rem hrem_nd (by omega) with ⟨t1, t2, h1, h2, h12⟩
        have ht1_3 : C0 t1 = 3 := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp h1).1).2
        have ht2_3 : C0 t2 = 3 := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp h2).1).2
        have ht1_nb : t1 ∉ bad := of_decide_eq_true (List.mem_filter.mp h1).2
        have ht2_nb : t2 ∉ bad := of_decide_eq_true (List.mem_filter.mp h2).2
        have hzt1 : G.adj z t1 := hz_all_A3 t1 ht1_3
        have hzt2 : G.adj z t2 := hz_all_A3 t2 ht2_3
        have hzt1_ne : z ≠ t1 := fun h => G.irrefl _ (h ▸ hzt1)
        have hzt2_ne : z ≠ t2 := fun h => G.irrefl _ (h ▸ hzt2)
        let Z1 := afterStep Y t1 z
        let Z2 := afterStep Z1 z t2
        have hYt1 := hY_A3 t1 ht1_3 ht1_nb
        have hYt2 := hY_A3 t2 ht2_3 ht2_nb
        refine ⟨t2, Z2, ht2_3, ht2_nb,
          .tail (reach_step (step_afterStep (G.symm hzt1) (by omega)))
            (step_afterStep hzt2 (by simp [afterStep, hzt1_ne]; omega)),
          by simp [Z2, Z1, afterStep, Ne.symm hzt2_ne, Ne.symm h12]; omega,
          fun v hvz hv3 => ⟨by
            have hvt1 : v ≠ t1 := fun h => hv3 (h ▸ ht1_3)
            have hvt2 : v ≠ t2 := fun h => hv3 (h ▸ ht2_3)
            simp [Z2, Z1, afterStep, hvz, hvt1, hvt2],
          fun u hu => by
            have huz : u ≠ z := fun h => by have := hbad3 u hu; subst h; omega
            have hut1 : u ≠ t1 := fun h => ht1_nb (h ▸ hu)
            have hut2 : u ≠ t2 := fun h => ht2_nb (h ▸ hu)
            simp [Z2, Z1, afterStep, huz, hut1, hut2]⟩⟩
      · -- `C0 z = 0, |A3| = 5`, so `|rem| ≥ 3`: pick `t1, t2, t3 ∈ rem`, execute `t1 → z, t2 → z, z → t3`!
        change A3.length = 5 at hA3_5
        rcases exists_three_of_length_ge_three rem hrem_nd (by omega) with ⟨t1, t2, t3, h1, h2, h3m, h12, h13, h23⟩
        have ht1_3 : C0 t1 = 3 := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp h1).1).2
        have ht2_3 : C0 t2 = 3 := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp h2).1).2
        have ht3_3 : C0 t3 = 3 := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp h3m).1).2
        have ht1_nb : t1 ∉ bad := of_decide_eq_true (List.mem_filter.mp h1).2
        have ht2_nb : t2 ∉ bad := of_decide_eq_true (List.mem_filter.mp h2).2
        have ht3_nb : t3 ∉ bad := of_decide_eq_true (List.mem_filter.mp h3m).2
        have hzt1 : G.adj z t1 := hz_all_A3 t1 ht1_3
        have hzt2 : G.adj z t2 := hz_all_A3 t2 ht2_3
        have hzt3 : G.adj z t3 := hz_all_A3 t3 ht3_3
        have hzt1_ne : z ≠ t1 := fun h => G.irrefl _ (h ▸ hzt1)
        have hzt2_ne : z ≠ t2 := fun h => G.irrefl _ (h ▸ hzt2)
        have hzt3_ne : z ≠ t3 := fun h => G.irrefl _ (h ▸ hzt3)
        let Z1 := afterStep Y t1 z
        let Z2 := afterStep Z1 t2 z
        let Z3 := afterStep Z2 z t3
        have hYt1 := hY_A3 t1 ht1_3 ht1_nb
        have hYt2 := hY_A3 t2 ht2_3 ht2_nb
        have hYt3 := hY_A3 t3 ht3_3 ht3_nb
        refine ⟨t3, Z3, ht3_3, ht3_nb,
          .tail (.tail (reach_step (step_afterStep (G.symm hzt1) (by omega)))
            (step_afterStep (G.symm hzt2) (by simp [afterStep, Ne.symm h12, Ne.symm hzt2_ne]; omega)))
            (step_afterStep hzt3 (by simp [afterStep, hzt1_ne, hzt2_ne])),
          by simp [Z3, Z2, Z1, afterStep, Ne.symm hzt3_ne, Ne.symm h13, Ne.symm h23]; omega,
          fun v hvz hv3 => ⟨by
            have hvt1 : v ≠ t1 := fun h => hv3 (h ▸ ht1_3)
            have hvt2 : v ≠ t2 := fun h => hv3 (h ▸ ht2_3)
            have hvt3 : v ≠ t3 := fun h => hv3 (h ▸ ht3_3)
            simp [Z3, Z2, Z1, afterStep, hvz, hvt1, hvt2, hvt3],
          fun u hu => by
            have huz : u ≠ z := fun h => by have := hbad3 u hu; subst h; omega
            have hut1 : u ≠ t1 := fun h => ht1_nb (h ▸ hu)
            have hut2 : u ≠ t2 := fun h => ht2_nb (h ▸ hu)
            have hut3 : u ≠ t3 := fun h => ht3_nb (h ▸ hu)
            simp [Z3, Z2, Z1, afterStep, huz, hut1, hut2, hut3]⟩⟩
    -- 4.2 NO DOUBLE EXISTS (`∀ d, C0 d ≠ 2`)!
    have hno_double : ∀ d : V, C0 d ≠ 2 := by
      intro d hCd2
      rcases hex_w0 with ⟨w0, hCw0⟩
      have hdw0 : d ≠ w0 := fun h => by subst h; omega
      rcases diam2_step hd hdw0 with hadj | ⟨v, hdv, hvw0⟩
      · exact hno_PA3 d w0 (by omega) hCw0 hadj
      · have hva : v ≠ a := fun h => (hpile_nonadj d (by omega)).1 (h ▸ hdv)
        have hvb : v ≠ b := fun h => (hpile_nonadj d (by omega)).2 (h ▸ hdv)
        have hng : ¬ isGate v := fun ⟨_, _, _, _, _, _, hgab⟩ => by
          have hna := hgate_disj d w0 v hdw0 (by omega) (by omega) hdv (G.symm hvw0)
          rcases hgab with h1 | h2; exact hna.1 h1; exact hna.2 h2
        by_cases hvz : v = z
        · -- `G.adj d z`: send `d → z` AND `k - 2` triples to `z`, putting `4` on `z`, then raise TWO triples `r1, r2`!
          subst v
          have hdz_ne : d ≠ z := fun h => G.irrefl _ (h ▸ hdv)
          rcases hz_cases with ⟨hCz1, hA3_4, _⟩ | ⟨hCz0, hA3_5, _, _⟩
          · -- `h = 1, k = 4`: pick 4 distinct triples `t1, t2, r1, r2`: `d → z, t1 → z, t2 → z` gives `z = 4`, then `z → r1, z → r2`!
            change A3.length = 4 at hA3_4
            have hex4 : ∃ t1 t2 r1 r2 : V, t1 ∈ A3 ∧ t2 ∈ A3 ∧ r1 ∈ A3 ∧ r2 ∈ A3 ∧
                t1 ≠ t2 ∧ t1 ≠ r1 ∧ t1 ≠ r2 ∧ t2 ≠ r1 ∧ t2 ≠ r2 ∧ r1 ≠ r2 := by
              cases hA : A3 with
              | nil => rw [hA] at hA3_4; simp at hA3_4
              | cons t1 l1 => cases l1 with
                | nil => rw [hA] at hA3_4; simp at hA3_4
                | cons t2 l2 => cases l2 with
                  | nil => rw [hA] at hA3_4; simp at hA3_4
                  | cons r1 l3 => cases l3 with
                    | nil => rw [hA] at hA3_4; simp at hA3_4
                    | cons r2 l4 =>
                      have hnd := G.nodup.filter (fun w => decide (C0 w = 3))
                      change A3.Nodup at hnd; rw [hA] at hnd
                      rw [List.nodup_cons] at hnd; have hnd1 := hnd.2; rw [List.nodup_cons] at hnd1
                      have hnd2 := hnd1.2; rw [List.nodup_cons] at hnd2
                      refine ⟨t1, t2, r1, r2,
                        hA.symm ▸ (List.Mem.head _ : t1 ∈ t1 :: t2 :: r1 :: r2 :: l4),
                        hA.symm ▸ (List.Mem.tail t1 (List.Mem.head _) : t2 ∈ t1 :: t2 :: r1 :: r2 :: l4),
                        hA.symm ▸ (List.Mem.tail t1 (List.Mem.tail t2 (List.Mem.head _)) : r1 ∈ t1 :: t2 :: r1 :: r2 :: l4),
                        hA.symm ▸ (List.Mem.tail t1 (List.Mem.tail t2 (List.Mem.tail r1 (List.Mem.head _))) : r2 ∈ t1 :: t2 :: r1 :: r2 :: l4),
                        fun h => hnd.1 (h ▸ List.Mem.head _),
                        fun h => hnd.1 (h ▸ List.Mem.tail _ (List.Mem.head _)),
                        fun h => hnd.1 (h ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))),
                        fun h => hnd1.1 (h ▸ List.Mem.head _),
                        fun h => hnd1.1 (h ▸ List.Mem.tail _ (List.Mem.head _)),
                        fun h => hnd2.1 (h ▸ List.Mem.head _)⟩
            rcases hex4 with ⟨t1, t2, r1, r2, hm1, hm2, hm3, hm4, h12, h13, h14, h23, h24, h34⟩
            have hCt1 : C0 t1 = 3 := of_decide_eq_true (List.mem_filter.mp hm1).2
            have hCt2 : C0 t2 = 3 := of_decide_eq_true (List.mem_filter.mp hm2).2
            have hCr1 : C0 r1 = 3 := of_decide_eq_true (List.mem_filter.mp hm3).2
            have hCr2 : C0 r2 = 3 := of_decide_eq_true (List.mem_filter.mp hm4).2
            have hzt1 := hz_all_A3 t1 hCt1; have hzt2 := hz_all_A3 t2 hCt2
            have hzr1 := hz_all_A3 r1 hCr1; have hzr2 := hz_all_A3 r2 hCr2
            have hdt1 : d ≠ t1 := fun h => by subst h; omega
            have hdt2 : d ≠ t2 := fun h => by subst h; omega
            have hdr1 : d ≠ r1 := fun h => by subst h; omega
            have hdr2 : d ≠ r2 := fun h => by subst h; omega
            have hzt1_ne : z ≠ t1 := fun h => G.irrefl _ (h ▸ hzt1)
            have hzt2_ne : z ≠ t2 := fun h => G.irrefl _ (h ▸ hzt2)
            have hzr1_ne : z ≠ r1 := fun h => G.irrefl _ (h ▸ hzr1)
            have hzr2_ne : z ≠ r2 := fun h => G.irrefl _ (h ▸ hzr2)
            let X1 := afterStep C0 d z
            let X2 := afterStep X1 t1 z
            let X3 := afterStep X2 t2 z
            let X4 := afterStep X3 z r1
            let X5 := afterStep X4 z r2
            have hr : Reach G C0 X5 :=
              .tail (.tail (.tail (.tail (reach_step (step_afterStep hdv (by omega)))
                (step_afterStep (G.symm hzt1) (by simp [afterStep, Ne.symm hdt1, Ne.symm hzt1_ne]; omega)))
                (step_afterStep (G.symm hzt2) (by simp [afterStep, Ne.symm hdt2, Ne.symm hzt2_ne, Ne.symm h12]; omega)))
                (step_afterStep hzr1 (by simp [afterStep, Ne.symm hdz_ne, hzt1_ne, hzt2_ne])))
                (step_afterStep hzr2 (by simp [afterStep, Ne.symm hdz_ne, hzt1_ne, hzt2_ne]; omega))
            exact hwin hr h34 (by omega) (by omega)
              (by simp [X5, X4, X3, X2, X1, afterStep, Ne.symm hzr1_ne, h34, Ne.symm hdr1, Ne.symm h13, Ne.symm h23]; omega)
              (by simp [X5, X4, X3, X2, X1, afterStep, Ne.symm hzr2_ne, Ne.symm h34, Ne.symm hdr2, Ne.symm h14, Ne.symm h24]; omega)
          · -- `h = 0, k = 5`: pick 5 distinct triples `t1, t2, t3, r1, r2`: `d, t1, t2, t3 → z` (`z = 4`), `z → r1, r2`!
            change A3.length = 5 at hA3_5
            have hex5 : ∃ t1 t2 t3 r1 r2 : V, t1 ∈ A3 ∧ t2 ∈ A3 ∧ t3 ∈ A3 ∧ r1 ∈ A3 ∧ r2 ∈ A3 ∧
                t1 ≠ t2 ∧ t1 ≠ t3 ∧ t1 ≠ r1 ∧ t1 ≠ r2 ∧ t2 ≠ t3 ∧ t2 ≠ r1 ∧ t2 ≠ r2 ∧ t3 ≠ r1 ∧ t3 ≠ r2 ∧ r1 ≠ r2 := by
              cases hA : A3 with
              | nil => rw [hA] at hA3_5; simp at hA3_5
              | cons t1 l1 => cases l1 with
                | nil => rw [hA] at hA3_5; simp at hA3_5
                | cons t2 l2 => cases l2 with
                  | nil => rw [hA] at hA3_5; simp at hA3_5
                  | cons t3 l3 => cases l3 with
                    | nil => rw [hA] at hA3_5; simp at hA3_5
                    | cons r1 l4 => cases l4 with
                      | nil => rw [hA] at hA3_5; simp at hA3_5
                      | cons r2 l5 =>
                        have hnd := G.nodup.filter (fun w => decide (C0 w = 3))
                        change A3.Nodup at hnd; rw [hA] at hnd
                        rw [List.nodup_cons] at hnd; have hnd1 := hnd.2; rw [List.nodup_cons] at hnd1
                        have hnd2 := hnd1.2; rw [List.nodup_cons] at hnd2
                        have hnd3 := hnd2.2; rw [List.nodup_cons] at hnd3
                        refine ⟨t1, t2, t3, r1, r2,
                          hA.symm ▸ (List.Mem.head _ : t1 ∈ t1 :: t2 :: t3 :: r1 :: r2 :: l5),
                          hA.symm ▸ (List.Mem.tail t1 (List.Mem.head _) : t2 ∈ t1 :: t2 :: t3 :: r1 :: r2 :: l5),
                          hA.symm ▸ (List.Mem.tail t1 (List.Mem.tail t2 (List.Mem.head _)) : t3 ∈ t1 :: t2 :: t3 :: r1 :: r2 :: l5),
                          hA.symm ▸ (List.Mem.tail t1 (List.Mem.tail t2 (List.Mem.tail t3 (List.Mem.head _))) : r1 ∈ t1 :: t2 :: t3 :: r1 :: r2 :: l5),
                          hA.symm ▸ (List.Mem.tail t1 (List.Mem.tail t2 (List.Mem.tail t3 (List.Mem.tail r1 (List.Mem.head _)))) : r2 ∈ t1 :: t2 :: t3 :: r1 :: r2 :: l5),
                          fun h => hnd.1 (h ▸ List.Mem.head _),
                          fun h => hnd.1 (h ▸ List.Mem.tail _ (List.Mem.head _)),
                          fun h => hnd.1 (h ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))),
                          fun h => hnd.1 (h ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))),
                          fun h => hnd1.1 (h ▸ List.Mem.head _),
                          fun h => hnd1.1 (h ▸ List.Mem.tail _ (List.Mem.head _)),
                          fun h => hnd1.1 (h ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))),
                          fun h => hnd2.1 (h ▸ List.Mem.head _),
                          fun h => hnd2.1 (h ▸ List.Mem.tail _ (List.Mem.head _)),
                          fun h => hnd3.1 (h ▸ List.Mem.head _)⟩
            rcases hex5 with ⟨t1, t2, t3, r1, r2, hm1, hm2, hm3, hm4, hm5,
              h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩
            have hCt1 : C0 t1 = 3 := of_decide_eq_true (List.mem_filter.mp hm1).2
            have hCt2 : C0 t2 = 3 := of_decide_eq_true (List.mem_filter.mp hm2).2
            have hCt3 : C0 t3 = 3 := of_decide_eq_true (List.mem_filter.mp hm3).2
            have hCr1 : C0 r1 = 3 := of_decide_eq_true (List.mem_filter.mp hm4).2
            have hCr2 : C0 r2 = 3 := of_decide_eq_true (List.mem_filter.mp hm5).2
            have hzt1 := hz_all_A3 t1 hCt1; have hzt2 := hz_all_A3 t2 hCt2; have hzt3 := hz_all_A3 t3 hCt3
            have hzr1 := hz_all_A3 r1 hCr1; have hzr2 := hz_all_A3 r2 hCr2
            have hdt1 : d ≠ t1 := fun h => by subst h; omega
            have hdt2 : d ≠ t2 := fun h => by subst h; omega
            have hdt3 : d ≠ t3 := fun h => by subst h; omega
            have hdr1 : d ≠ r1 := fun h => by subst h; omega
            have hdr2 : d ≠ r2 := fun h => by subst h; omega
            have hzt1_ne : z ≠ t1 := fun h => G.irrefl _ (h ▸ hzt1)
            have hzt2_ne : z ≠ t2 := fun h => G.irrefl _ (h ▸ hzt2)
            have hzt3_ne : z ≠ t3 := fun h => G.irrefl _ (h ▸ hzt3)
            have hzr1_ne : z ≠ r1 := fun h => G.irrefl _ (h ▸ hzr1)
            have hzr2_ne : z ≠ r2 := fun h => G.irrefl _ (h ▸ hzr2)
            let X1 := afterStep C0 d z
            let X2 := afterStep X1 t1 z
            let X3 := afterStep X2 t2 z
            let X4 := afterStep X3 t3 z
            let X5 := afterStep X4 z r1
            let X6 := afterStep X5 z r2
            have hr : Reach G C0 X6 :=
              .tail (.tail (.tail (.tail (.tail (reach_step (step_afterStep hdv (by omega)))
                (step_afterStep (G.symm hzt1) (by simp [afterStep, Ne.symm hdt1, Ne.symm hzt1_ne]; omega)))
                (step_afterStep (G.symm hzt2) (by simp [afterStep, Ne.symm hdt2, Ne.symm hzt2_ne, Ne.symm h12]; omega)))
                (step_afterStep (G.symm hzt3) (by simp [afterStep, Ne.symm hdt3, Ne.symm hzt3_ne, Ne.symm h13, Ne.symm h23]; omega)))
                (step_afterStep hzr1 (by simp [afterStep, Ne.symm hdz_ne, hzt1_ne, hzt2_ne, hzt3_ne])))
                (step_afterStep hzr2 (by simp [afterStep, Ne.symm hdz_ne, hzt1_ne, hzt2_ne, hzt3_ne]))
            exact hwin hr h45 (by omega) (by omega)
              (by simp [X6, X5, X4, X3, X2, X1, afterStep, Ne.symm hzr1_ne, h45, Ne.symm hdr1, Ne.symm h14, Ne.symm h24, Ne.symm h34]; omega)
              (by simp [X6, X5, X4, X3, X2, X1, afterStep, Ne.symm hzr2_ne, Ne.symm h45, Ne.symm hdr2, Ne.symm h15, Ne.symm h25, Ne.symm h35]; omega)
        · -- `v ≠ z`: `C0 v ≥ 1` (`C0 v = 1`), send `d → v → w0` (`w0: 4`), then raise another triple via `z`!
          have hCv1 : 1 ≤ C0 v := hocc_outside v hva hvb hng hvz
          have hdv_ne : d ≠ v := fun h => G.irrefl _ (h ▸ hdv)
          have hvw0_ne : v ≠ w0 := fun h => G.irrefl _ (h ▸ hvw0)
          have hCv_ne3 : C0 v ≠ 3 := fun h3 => hno_PA3 d v (by omega) h3 hdv
          let Y1 := afterStep C0 d v
          let Y2 := afterStep Y1 v w0
          have hrY : Reach G C0 Y2 :=
            .tail (reach_step (step_afterStep hdv (by omega)))
              (step_afterStep hvw0 (by simp [afterStep, Ne.symm hdv_ne]; omega))
          have hY2z : Y2 z = C0 z := by
            have hdz : z ≠ d := fun h => by subst h; omega
            have hzw0 : z ≠ w0 := fun h => G.irrefl _ (h ▸ hz_all_A3 w0 hCw0)
            simp [Y2, Y1, afterStep, hdz, Ne.symm hvz, hzw0]
          have hY2_A3 : ∀ w, C0 w = 3 → w ∉ [w0] → Y2 w = 3 := fun w hCw hnb => by
            have hww0 : w ≠ w0 := fun h => hnb (by simp [h])
            have hwd : w ≠ d := fun h => by subst h; omega
            have hwv : w ≠ v := fun h => hCv_ne3 (h ▸ hCw)
            simp [Y2, Y1, afterStep, hwd, hwv, hww0]; omega
          rcases hraise_via_z [w0] (by simp) (by simp) (fun u hu => by simp at hu; subst hu; exact hCw0) hY2z hY2_A3
            with ⟨wr, Z, hCwr, hwr_nb, hrZ, hZwr, hZoth⟩
          have hwr_ne : wr ≠ w0 := fun h => hwr_nb (by simp [h])
          have hZw0 : Z w0 = Y2 w0 := (hZoth a (Ne.symm hza) (by omega)).2 w0 (by simp)
          have hY2w0 : 4 ≤ Y2 w0 := by simp [Y2, Y1, afterStep, Ne.symm hvw0_ne, Ne.symm hdw0]; omega
          exact hwin (reach_trans hrY hrZ) hwr_ne (by omega) (by omega) hZwr (by omega)
    -- 4.3 `P/Q` partition on `U_occ := {v : v ≠ a ∧ v ≠ b ∧ ¬ isGate v ∧ v ≠ z}`!
    let U_occ : V → Prop := fun v => v ≠ a ∧ v ≠ b ∧ ¬ isGate v ∧ v ≠ z
    have hU_pos : ∀ v, U_occ v → 1 ≤ C0 v := fun v ⟨h1, h2, h3, h4⟩ => hocc_outside v h1 h2 h3 h4
    have hA3_U : ∀ w, C0 w = 3 → U_occ w := fun w hCw =>
      ⟨fun h => by subst h; omega, fun h => by subst h; omega,
       fun h => by have := h.2.2.1; omega, fun h => by subst h; omega⟩
    let P_comp : V → Prop := fun v => U_occ v ∧ ∃ w : V, C0 w = 3 ∧ (v = w ∨ WalkIn G U_occ w v)
    let Q_comp : V → Prop := fun v => U_occ v ∧ ¬ P_comp v
    -- Every `q ∈ Q_comp` has `C0 q = 1`!
    have hQ_one : ∀ q, Q_comp q → C0 q = 1 := fun q ⟨hUq, hnP⟩ => by
      have hge1 := hU_pos q hUq
      have hle3 := hCle3 q
      have hne2 := hno_double q
      have hne3 : C0 q ≠ 3 := fun h3 => hnP ⟨hUq, q, h3, Or.inl rfl⟩
      omega
    -- No edges between `P_comp` and `Q_comp`:
    have hPQ_no_edge : ∀ u v, P_comp u → Q_comp v → ¬ G.adj u v := by
      intro u v ⟨hUu, w, hCw, hreach⟩ ⟨hUv, hnP⟩ huv
      apply hnP; refine ⟨hUv, w, hCw, Or.inr ?_⟩
      rcases hreach with rfl | hw
      · exact .edge huv
      · exact walkIn_trans hw hUu (.edge huv)
    -- Helper: any internal vertex of an `InternalPath G S u v xs` is reachable from `u` in `S`.
    have hwalk_of_ip_mem : ∀ {S : V → Prop} {u v : V} {xs : List V},
        InternalPath G S u v xs → ∀ x ∈ xs, WalkIn G S u x := by
      intro S u v xs hp; induction hp with
      | edge _ => intro _ hx; cases hx
      | @step a y b rest hay hSy _ _ _ _ ih =>
        intro x hx; rcases List.mem_cons.mp hx with rfl | hxr
        · exact .edge hay
        · exact walkIn_trans (.edge hay) hSy (ih x hxr)
    -- No component of `U_occ` contains TWO distinct triples!
    have hP_no_two_A3 : ∀ w1 w2 : V, C0 w1 = 3 → C0 w2 = 3 → w1 ≠ w2 → ¬ WalkIn G U_occ w1 w2 := by
      intro w1 w2 hC1 hC2 h12 hw
      rcases exists_internalPath_of_walkIn h12 hw with ⟨xs, hp, hw1_not⟩
      rcases internalPath_first_in (P := fun x => C0 x = 3) hp hw1_not h12 hC2 with
        ⟨w2', ys, hC2', h12', hpy, hw1_ny, _, _⟩
      rcases conveyor_reach hpy hw1_ny h12' C0 (by omega)
          (fun x hx => hU_pos x (internalPath_mem_S hpy x hx).1) with ⟨Y, hrY, _, hYw2', _, hYoth⟩
      have hYz : Y z = C0 z := hYoth z (fun h => by subst h; omega) (fun h => by subst h; omega)
        (fun hz_in => (internalPath_mem_S hpy z hz_in).1.2.2.2 rfl)
      have hY_A3 : ∀ u, C0 u = 3 → u ∉ [w1, w2'] → Y u = 3 := fun u hCu hun => by
        have hu1 : u ≠ w1 := fun h => hun (by simp [h])
        have hu2 : u ≠ w2' := fun h => hun (by simp [h])
        have huy : u ∉ ys := fun hy => (internalPath_mem_S hpy u hy).2 hCu
        rw [hYoth u hu1 hu2 huy, hCu]
      rcases hraise_via_z [w1, w2'] (by simp [h12']) (by simp)
          (fun u hu => by simp at hu; rcases hu with rfl | rfl; exact hC1; exact hC2') hYz hY_A3
        with ⟨wr, Z, hCwr, hwr_nb, hrZ, hZwr, hZoth⟩
      have hwr_ne2 : wr ≠ w2' := fun h => hwr_nb (by simp [h])
      have hZw2' : Z w2' = Y w2' := (hZoth a (Ne.symm hza) (by omega)).2 w2' (by simp)
      exact hwin (reach_trans hrY hrZ) hwr_ne2 (by omega) (by omega) hZwr (by omega)
    -- 4.4 No vertex of `P_comp` is adjacent to `a` or `b`!
    have hP_no_ab : ∀ (r r' : V), ((r = a ∧ r' = b) ∨ (r = b ∧ r' = a)) →
        ∀ v : V, P_comp v → ¬ G.adj v r := by
      intro r r' hr_ab v ⟨hUv, w, hCw, hreach⟩ hvr
      have hCr0 : C0 r = 0 := by rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hCa; exact hCb
      have hnr_w : ¬ G.adj w r := by
        rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hpile_nonadj w (by omega)).1
        · exact (hpile_nonadj w (by omega)).2
      have hw_walk_r : WalkIn G U_occ w r := by
        rcases hreach with rfl | hwv
        · exact absurd hvr hnr_w
        · exact walkIn_trans hwv hUv (.edge hvr)
      have hwr : w ≠ r := fun h => by subst h; omega
      rcases exists_internalPath_of_walkIn hwr hw_walk_r with ⟨xs, hpx, hw_nx⟩
      have hxs_no3 : ∀ x ∈ xs, C0 x ≠ 3 := fun x hx hCx3 => by
        have hwx : w ≠ x := fun h => hw_nx (h ▸ hx)
        exact hP_no_two_A3 w x hCw hCx3 hwx (hwalk_of_ip_mem hpx x hx)
      rcases conveyor_reach hpx hw_nx hwr C0 (by omega)
          (fun x hx => hU_pos x (internalPath_mem_S hpx x hx)) with ⟨Y, hrY, _, hYr, _, hYoth⟩
      have hYz : Y z = C0 z := hYoth z (fun h => by subst h; omega)
        (by rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hza; exact hzb)
        (fun hz_in => (internalPath_mem_S hpx z hz_in).2.2.2 rfl)
      have hY_A3 : ∀ u, C0 u = 3 → u ∉ [w] → Y u = 3 := fun u hCu hun => by
        have huw : u ≠ w := fun h => hun (by simp [h])
        have hur : u ≠ r := fun h => by subst h; omega
        have hux : u ∉ xs := fun hx => hxs_no3 u hx hCu
        rw [hYoth u huw hur hux, hCu]
      rcases hraise_via_z [w] (by simp) (by simp) (fun u hu => by simp at hu; subst hu; exact hCw) hYz hY_A3
        with ⟨wr, Z, hCwr, _, hrZ, hZwr, hZoth⟩
      have hrz : r ≠ z := fun h => by rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hza h.symm; exact hzb h.symm
      have hZr : 1 ≤ Z r := by
        have := (hZoth r hrz (by omega)).1; omega
      have hwr_r' : wr ≠ r' := fun h => by subst h; rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hnr'_wr : ¬ G.adj wr r' := by
        rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hpile_nonadj wr (by omega)).2
        · exact (hpile_nonadj wr (by omega)).1
      have hnr_wr : ¬ G.adj wr r := by
        rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hpile_nonadj wr (by omega)).1
        · exact (hpile_nonadj wr (by omega)).2
      rcases diam2_step hd hwr_r' with hadj | ⟨g, hwrg, hgr'⟩
      · exact absurd hadj hnr'_wr
      · have hwrg_ne : wr ≠ g := fun h => G.irrefl _ (h ▸ hwrg)
        have hgr'_ne : g ≠ r' := fun h => G.irrefl _ (h ▸ hgr')
        have hr_ne_wr : r ≠ wr := fun h => by subst h; omega
        have hr_ne_g : r ≠ g := fun h => hnr_wr (h ▸ hwrg)
        have hr_ne_r' : r ≠ r' := by rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hab; exact Ne.symm hab
        let Z1 := afterStep Z wr g
        let Z2 := afterStep Z1 wr g
        let Z3 := afterStep Z2 g r'
        have hr3 : Reach G Z Z3 :=
          .tail (.tail (reach_step (step_afterStep hwrg (by omega)))
            (step_afterStep hwrg (by simp [afterStep]; omega)))
            (step_afterStep hgr' (by simp [afterStep, Ne.symm hwrg_ne]))
        have hZ3r : 1 ≤ Z3 r := by simp [Z3, Z2, Z1, afterStep, hr_ne_wr, hr_ne_g, hr_ne_r']; exact hZr
        have hZ3r' : 1 ≤ Z3 r' := by simp [Z3, afterStep, Ne.symm hgr'_ne]
        apply hfail
        refine ⟨Z3, reach_trans (reach_trans hrY hrZ) hr3, fun u => ?_⟩
        rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · by_cases h1 : u = r; · subst h1; simp [addBoard, single, hab]; exact hZ3r
          · by_cases h2 : u = r'; · subst h2; simp [addBoard, single, h1]; exact hZ3r'
            · simp [addBoard, single, h1, h2]
        · by_cases h1 : u = r'; · subst h1; simp [addBoard, single, hab]; exact hZ3r'
          · by_cases h2 : u = r; · subst h2; simp [addBoard, single, h1]; exact hZ3r
            · simp [addBoard, single, h1, h2]
    -- 4.5 Connectivity and 2-connectivity of `z` to `r ∈ {a, b}` inside `Q_comp` via `ReachAvoid` potentials!
    have hfail_sym : ¬ CoversDist G C0 (addBoard (single b 1) (single a 1)) := by
      have heq : addBoard (single b 1) (single a 1) = addBoard (single a 1) (single b 1) :=
        funext fun w => by unfold addBoard; omega
      rw [heq]; exact hfail
    have hQ_conn : ∀ (r r' : V), ((r = a ∧ r' = b) ∨ (r = b ∧ r' = a)) →
        WalkIn G Q_comp z r ∧ ∀ v0 : V, Q_comp v0 → WalkIn G (fun x => Q_comp x ∧ x ≠ v0) z r := by
      intro r r' hr_ab
      have hne : r ≠ r' := by rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hab; exact Ne.symm hab
      have hfail_rr' : ¬ CoversDist G C0 (addBoard (single r 1) (single r' 1)) := by
        rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hfail; exact hfail_sym
      have hdel : Delivers G C0 r 2 := (piK_spec G hconn 2).1 r C0 (by rw [hC0m]; exact Nat.le_refl _)
      rcases delivers_two_restricted G hne hfail_rr' hdel with ⟨E, hrAvoid, hEr⟩
      let Forbid : V → Prop := fun u => u = r ∨ u = r' ∨ (G.adj u r ∧ G.adj u r')
      have hgate_forbid : ∀ g, isGate g → Forbid g := fun g hg => by
        have hb := hgate_both g hg
        rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr hb)
        · exact Or.inr (Or.inr ⟨hb.2, hb.1⟩)
      have hnf_class : ∀ u, ¬ Forbid u → u = z ∨ P_comp u ∨ Q_comp u := fun u hnf => by
        have hua : u ≠ a := fun h => by
          subst h; rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnf (Or.inl rfl)
          · exact hnf (Or.inr (Or.inl rfl))
        have hub : u ≠ b := fun h => by
          subst h; rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnf (Or.inr (Or.inl rfl))
          · exact hnf (Or.inl rfl)
        have hng : ¬ isGate u := fun hg => hnf (hgate_forbid u hg)
        by_cases huz : u = z
        · exact Or.inl huz
        · have hUu : U_occ u := ⟨hua, hub, hng, huz⟩
          by_cases hPu : P_comp u
          · exact Or.inr (Or.inl hPu)
          · exact Or.inr (Or.inr ⟨hUu, hPu⟩)
      have hCr0 : C0 r = 0 := by rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hCa; exact hCb
      have hzr_nonadj : ¬ G.adj z r := by
        rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hz_nonadj.1; exact hz_nonadj.2
      have hr_not_Q : ¬ Q_comp r := fun h => by
        rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h.1.1 rfl; exact h.1.2.1 rfl
      have hr_not_P : ¬ P_comp r := fun h => by
        rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h.1.1 rfl; exact h.1.2.1 rfl
      have hzr_ne : z ≠ r := by rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hza; exact hzb
      -- Part (i): `WalkIn G Q_comp z r` via `pot1(w, x) = (if Comp_rest w then x/2 else 0) + (if w = r then x else 0)`!
      have hwalk_zr : WalkIn G Q_comp z r := by
        apply Classical.byContradiction; intro hno_walk
        let Comp_rest : V → Prop := fun x => Q_comp x ∧ ¬ WalkIn G Q_comp z x
        let pot1 (w : V) (x : Nat) : Nat :=
          (if Comp_rest w then x / 2 else 0) + (if w = r then x else 0)
        have hgain1 : ∀ w y, pot1 w (y + 1) ≤ pot1 w y + 1 := fun w y => by
          dsimp only [pot1]
          by_cases hwr : w = r
          · subst hwr; have hnr : ¬ Comp_rest w := fun h => hr_not_Q h.1
            simp only [hnr, ↓reduceIte]; omega
          · simp only [hwr, ↓reduceIte]; by_cases hcr : Comp_rest w <;> simp only [hcr, ↓reduceIte] <;> omega
        have hstep1 : ∀ u v : V, G.adj u v → ¬ Forbid u → ∀ x y : Nat, 2 ≤ x →
            pot1 u (x - 2) + pot1 v (y + 1) ≤ pot1 u x + pot1 v y := by
          intro u v hadj hnf x y hge
          by_cases hCu : Comp_rest u
          · have hur : u ≠ r := fun h => hr_not_Q (h ▸ hCu.1)
            have hloss : pot1 u (x - 2) + 1 ≤ pot1 u x := by
              dsimp only [pot1]; simp only [hCu, hur, ↓reduceIte]; omega
            have := hgain1 v y; omega
          · -- `u ∉ Comp_rest` and `¬ Forbid u` ⇒ `v ∉ Comp_rest` and `v ≠ r`!
            have hv_nr : v ≠ r := by
              intro hvr; subst v
              rcases hnf_class u hnf with huz | hPu | hQu
              · subst u; exact hzr_nonadj hadj
              · exact hP_no_ab r r' hr_ab u hPu hadj
              · have hzu : WalkIn G Q_comp z u := Classical.byContradiction fun h => hCu ⟨hQu, h⟩
                exact hno_walk (walkIn_trans hzu hQu (.edge hadj))
            have hv_nCr : ¬ Comp_rest v := by
              intro ⟨hQv, hno_zv⟩
              rcases hnf_class u hnf with rfl | hPu | hQu
              · exact hno_zv (.edge hadj)
              · exact hPQ_no_edge u v hPu hQv hadj
              · have hzu : WalkIn G Q_comp z u := Classical.byContradiction fun h => hCu ⟨hQu, h⟩
                exact hno_zv (walkIn_trans hzu hQu (.edge hadj))
            dsimp only [pot1]
            have hur : u ≠ r := fun h => hnf (Or.inl h)
            simp only [hCu, hur, hv_nCr, hv_nr, ↓reduceIte]; omega
        have hmono := additive_potential_reachAvoid pot1 hstep1 hrAvoid
        have hinit : total G.verts (fun w => pot1 w (C0 w)) = 0 :=
          total_zero_of_all_zero fun w _ => by
            dsimp only [pot1]
            by_cases hcr : Comp_rest w
            · have hCw1 := hQ_one w hcr.1
              have hwr : w ≠ r := fun h => hr_not_Q (h ▸ hcr.1)
              simp only [hcr, hwr, ↓reduceIte, hCw1]
            · by_cases hwr : w = r
              · subst hwr; simp only [hcr, ↓reduceIte, hCr0]
              · simp only [hcr, hwr, ↓reduceIte]
        have hend : 2 ≤ total G.verts (fun w => pot1 w (E w)) := by
          have h1' : E r ≤ pot1 r (E r) := by dsimp only [pot1]; simp
          have h1 := le_total_of_mem (f := fun w => pot1 w (E w)) (G.complete r)
          omega
        omega
      -- Part (ii): `∀ v0, Q_comp v0 → WalkIn G (fun x => Q_comp x ∧ x ≠ v0) z r` via `7 < 8` potential!
      refine ⟨hwalk_zr, fun v0 hv0 => ?_⟩
      apply Classical.byContradiction; intro hno_walk
      let Q' : V → Prop := fun x => Q_comp x ∧ x ≠ v0
      let U_set : V → Prop := fun x => Q' x ∧ WalkIn G Q' z x
      let W_set : V → Prop := fun x => Q' x ∧ ¬ WalkIn G Q' z x
      let pot2 (w : V) (x : Nat) : Nat :=
        (if P_comp w then x / 2 else 0) +
        (if w = z then x else 0) +
        (if U_set w then 2 * (x / 2) else 0) +
        (if w = v0 then 2 * x else 0) +
        (if W_set w then 4 * (x / 2) else 0) +
        (if w = r then 4 * x else 0)
      -- Disjointness facts for the 6 regions:
      have hv0_nz : v0 ≠ z := hv0.1.2.2.2
      have hv0_nr : v0 ≠ r := fun h => hr_not_Q (h ▸ hv0)
      have hv0_nP : ¬ P_comp v0 := hv0.2
      have hz_nP : ¬ P_comp z := fun h => h.1.2.2.2 rfl
      have hz_nQ : ¬ Q_comp z := fun h => h.1.2.2.2 rfl
      have hgain_le4 : ∀ w y, pot2 w (y + 1) ≤ pot2 w y + 4 := fun w y => by
        dsimp only [pot2]
        by_cases hP : P_comp w
        · have h1 : w ≠ z := fun h => hz_nP (h ▸ hP)
          have h2 : ¬ U_set w := fun h => h.1.1.2 hP
          have h3 : w ≠ v0 := fun h => hv0_nP (h ▸ hP)
          have h4 : ¬ W_set w := fun h => h.1.1.2 hP
          have h5 : w ≠ r := fun h => hr_not_P (h ▸ hP)
          simp only [hP, h1, h2, h3, h4, h5, ↓reduceIte]; omega
        · by_cases hz' : w = z
          · subst hz'
            have h2 : ¬ U_set w := fun h => hz_nQ h.1.1
            have h4 : ¬ W_set w := fun h => hz_nQ h.1.1
            simp only [hP, h2, hv0_nz.symm, h4, hzr_ne, ↓reduceIte]; omega
          · by_cases hU' : U_set w
            · have h3 : w ≠ v0 := hU'.1.2
              have h4 : ¬ W_set w := fun h => h.2 hU'.2
              have h5 : w ≠ r := fun h => hr_not_Q (h ▸ hU'.1.1)
              simp only [hP, hz', hU', h3, h4, h5, ↓reduceIte]; omega
            · by_cases hv' : w = v0
              · subst hv'
                have h4 : ¬ W_set w := fun h => h.1.2 rfl
                simp only [hP, hz', hU', h4, hv0_nr, ↓reduceIte]; omega
              · by_cases hW' : W_set w
                · have h5 : w ≠ r := fun h => hr_not_Q (h ▸ hW'.1.1)
                  simp only [hP, hz', hU', hv', hW', h5, ↓reduceIte]; omega
                · by_cases hr' : w = r
                  · subst hr'; simp only [hP, hz', hU', hv', hW', ↓reduceIte]; omega
                  · simp only [hP, hz', hU', hv', hW', hr', ↓reduceIte]; omega
      have hgain_le2 : ∀ w y, ¬ W_set w → w ≠ r → pot2 w (y + 1) ≤ pot2 w y + 2 := fun w y hnW hnr => by
        dsimp only [pot2]
        by_cases hP : P_comp w
        · have h1 : w ≠ z := fun h => hz_nP (h ▸ hP)
          have h2 : ¬ U_set w := fun h => h.1.1.2 hP
          have h3 : w ≠ v0 := fun h => hv0_nP (h ▸ hP)
          simp only [hP, h1, h2, h3, hnW, hnr, ↓reduceIte]; omega
        · by_cases hz' : w = z
          · subst hz'
            have h2 : ¬ U_set w := fun h => hz_nQ h.1.1
            simp only [hP, h2, hv0_nz.symm, hnW, hnr, ↓reduceIte]; omega
          · by_cases hU' : U_set w
            · have h3 : w ≠ v0 := hU'.1.2
              simp only [hP, hz', hU', h3, hnW, hnr, ↓reduceIte]; omega
            · by_cases hv' : w = v0
              · subst hv'; simp only [hP, hz', hU', hnW, hnr, ↓reduceIte]; omega
              · simp only [hP, hz', hU', hv', hnW, hnr, ↓reduceIte]; omega
      have hgain_le1 : ∀ w y, ¬ U_set w → w ≠ v0 → ¬ W_set w → w ≠ r → pot2 w (y + 1) ≤ pot2 w y + 1 :=
        fun w y hnU hnv hnW hnr => by
          dsimp only [pot2]
          by_cases hP : P_comp w
          · have h1 : w ≠ z := fun h => hz_nP (h ▸ hP)
            simp only [hP, h1, hnU, hnv, hnW, hnr, ↓reduceIte]; omega
          · by_cases hz' : w = z
            · subst hz'; simp only [hP, hnU, hnv, hnW, hnr, ↓reduceIte]; omega
            · simp only [hP, hz', hnU, hnv, hnW, hnr, ↓reduceIte]; omega
      have hstep2 : ∀ u v : V, G.adj u v → ¬ Forbid u → ∀ x y : Nat, 2 ≤ x →
          pot2 u (x - 2) + pot2 v (y + 1) ≤ pot2 u x + pot2 v y := by
        intro u v hadj hnf x y hge
        rcases hnf_class u hnf with huz | hPu | hQu
        · -- `u = z`: loss 2, `v ∉ W_set`, `v ≠ r`!
          subst u
          have hloss : pot2 z (x - 2) + 2 ≤ pot2 z x := by
            dsimp only [pot2]
            have h2 : ¬ U_set z := fun h => hz_nQ h.1.1
            have h4 : ¬ W_set z := fun h => hz_nQ h.1.1
            simp only [hz_nP, h2, hv0_nz.symm, h4, hzr_ne, ↓reduceIte]; omega
          have hvnW : ¬ W_set v := fun ⟨hQ'v, hno⟩ => hno (.edge hadj)
          have hvnr : v ≠ r := fun h => hzr_nonadj (h ▸ hadj)
          have := hgain_le2 v y hvnW hvnr; omega
        · -- `P_comp u`: loss 1, `v ∉ Q_comp`, `v ≠ r`!
          have hloss : pot2 u (x - 2) + 1 ≤ pot2 u x := by
            dsimp only [pot2]
            have h1 : u ≠ z := fun h => hz_nP (h ▸ hPu)
            have h2 : ¬ U_set u := fun h => h.1.1.2 hPu
            have h3 : u ≠ v0 := fun h => hv0_nP (h ▸ hPu)
            have h4 : ¬ W_set u := fun h => h.1.1.2 hPu
            have h5 : u ≠ r := fun h => hr_not_P (h ▸ hPu)
            simp only [hPu, h1, h2, h3, h4, h5, ↓reduceIte]; omega
          have hvnQ : ¬ Q_comp v := fun hQv => hPQ_no_edge u v hPu hQv hadj
          have hvnr : v ≠ r := fun h => hP_no_ab r r' hr_ab u hPu (h ▸ hadj)
          have := hgain_le1 v y (fun h => hvnQ h.1.1) (fun h => hvnQ (h ▸ hv0)) (fun h => hvnQ h.1.1) hvnr
          omega
        · -- `Q_comp u`: split on `u = v0`, `U_set u`, `W_set u`!
          by_cases huv0 : u = v0
          · subst u
            have hloss : pot2 v0 (x - 2) + 4 ≤ pot2 v0 x := by
              dsimp only [pot2]
              have h2 : ¬ U_set v0 := fun h => h.1.2 rfl
              have h4 : ¬ W_set v0 := fun h => h.1.2 rfl
              simp only [hv0_nP, hv0_nz, h2, h4, hv0_nr, ↓reduceIte]; omega
            have := hgain_le4 v y; omega
          · have hQ'u : Q' u := ⟨hQu, huv0⟩
            by_cases hUu : U_set u
            · have hloss : pot2 u (x - 2) + 2 ≤ pot2 u x := by
                dsimp only [pot2]
                have hP : ¬ P_comp u := hQu.2
                have hz' : u ≠ z := hQu.1.2.2.2
                have h4 : ¬ W_set u := fun h => h.2 hUu.2
                have h5 : u ≠ r := fun h => hr_not_Q (h ▸ hQu)
                simp only [hP, hz', hUu, huv0, h4, h5, ↓reduceIte]; omega
              have hvnW : ¬ W_set v := fun ⟨hQ'v, hno⟩ => hno (walkIn_trans hUu.2 hQ'u (.edge hadj))
              have hvnr : v ≠ r := fun h => hno_walk (walkIn_trans hUu.2 hQ'u (.edge (h ▸ hadj)))
              have := hgain_le2 v y hvnW hvnr; omega
            · have hWu : W_set u := ⟨hQ'u, fun hw => hUu ⟨hQ'u, hw⟩⟩
              have hloss : pot2 u (x - 2) + 4 ≤ pot2 u x := by
                dsimp only [pot2]
                have hP : ¬ P_comp u := hQu.2
                have hz' : u ≠ z := hQu.1.2.2.2
                have h5 : u ≠ r := fun h => hr_not_Q (h ▸ hQu)
                simp only [hP, hz', hUu, huv0, hWu, h5, ↓reduceIte]; omega
              have := hgain_le4 v y; omega
      have hmono := additive_potential_reachAvoid pot2 hstep2 hrAvoid
      -- Compute `total G.verts (fun w => pot2 w (C0 w)) = A3.length + C0 z + 2 = 7`!
      have hinit_eq : total G.verts (fun w => pot2 w (C0 w)) = A3.length + C0 z + 2 := by
        dsimp only [pot2]
        rw [total_add, total_add, total_add, total_add, total_add]
        have ht1 : total G.verts (fun w => if P_comp w then C0 w / 2 else 0) = A3.length := by
          have heq : ∀ l : List V, total l (fun w => if P_comp w then C0 w / 2 else 0) =
              (l.filter (fun w => decide (C0 w = 3))).length := by
            intro l; induction l with
            | nil => simp
            | cons x rs ih =>
              simp only [total_cons, List.filter_cons]
              by_cases hx3 : C0 x = 3
              · have hPx : P_comp x := ⟨hA3_U x hx3, x, hx3, Or.inl rfl⟩
                have hc : decide (C0 x = 3) = true := decide_eq_true hx3
                rw [hc]; simp only [hPx, ↓reduceIte, List.length_cons, hx3]; omega
              · have hdiv0 : C0 x / 2 = 0 := by have := hCle3 x; have := hno_double x; omega
                have hc : decide (C0 x = 3) = false := decide_eq_false hx3
                rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte, hdiv0]
                by_cases hPx : P_comp x <;> simp only [hPx, ↓reduceIte] <;> omega
          exact heq G.verts
        have ht2 : total G.verts (fun w => if w = z then C0 w else 0) = C0 z := by
          rw [total_congr (g := fun w => if w = z then C0 z else 0) (fun w _ => if h : w = z then by subst h; rfl else by simp [h]),
              total_ite_eq G.nodup (G.complete z)]
        have ht3 : total G.verts (fun w => if U_set w then 2 * (C0 w / 2) else 0) = 0 :=
          total_zero_of_all_zero fun w _ => by
            by_cases h : U_set w
            · have := hQ_one w h.1.1; simp only [h, ↓reduceIte, this]
            · simp only [h, ↓reduceIte]
        have ht4 : total G.verts (fun w => if w = v0 then 2 * C0 w else 0) = 2 := by
          rw [total_congr (g := fun w => if w = v0 then 2 * C0 v0 else 0) (fun w _ => if h : w = v0 then by subst h; rfl else by simp [h]),
              total_ite_eq G.nodup (G.complete v0), hQ_one v0 hv0]
        have ht5 : total G.verts (fun w => if W_set w then 4 * (C0 w / 2) else 0) = 0 :=
          total_zero_of_all_zero fun w _ => by
            by_cases h : W_set w
            · have := hQ_one w h.1.1; simp only [h, ↓reduceIte, this]
            · simp only [h, ↓reduceIte]
        have ht6 : total G.verts (fun w => if w = r then 4 * C0 w else 0) = 0 := by
          rw [total_congr (g := fun w => if w = r then 4 * C0 r else 0) (fun w _ => if h : w = r then by subst h; rfl else by simp [h]),
              total_ite_eq G.nodup (G.complete r), hCr0]
        rw [ht1, ht2, ht3, ht4, ht5, ht6]
      have hsum5 : A3.length + C0 z = 5 := by
        rcases hz_cases with ⟨h1, h4, _⟩ | ⟨h0, h5, _, _⟩
        · change A3.length = 4 at h4; omega
        · change A3.length = 5 at h5; omega
      have hend : 8 ≤ total G.verts (fun w => pot2 w (E w)) := by
        have h1' : 4 * E r ≤ pot2 r (E r) := by dsimp only [pot2]; simp
        have h2 := le_total_of_mem (f := fun w => pot2 w (E w)) (G.complete r)
        omega
      omega
    -- 4.6 Final mixed delivery: Menger + rerouting in `Q_comp`, send `4 - C0 z` pairs from `A3` to `z`, then `conveyor_two_disjoint`!
    rcases hQ_conn a b (Or.inl ⟨rfl, rfl⟩) with ⟨hwalk_za, hnocut_za⟩
    rcases hQ_conn b a (Or.inr ⟨rfl, rfl⟩) with ⟨hwalk_zb, _⟩
    have hnz_Q : ¬ Q_comp z := fun h => h.1.2.2.2 rfl
    have hna_Q : ¬ Q_comp a := fun h => h.1.1 rfl
    have hnb_Q : ¬ Q_comp b := fun h => h.1.2.1 rfl
    rcases menger_two_paths hza hz_nonadj.1 hnz_Q hna_Q hwalk_za hnocut_za
      with ⟨xs1, xs2, hp1, hz1, hp2, hz2, hdisj12⟩
    rcases exists_internalPath_of_walkIn hzb hwalk_zb with ⟨xsb, hpb, hzb_not⟩
    rcases two_paths_to_ab hab hza hzb hnz_Q hna_Q hnb_Q hp1 hz1 hp2 hz2 hdisj12 hpb hzb_not
      with ⟨ysa, ysb, hpa, hza_n, hba_n, hpb', hzb_n, hab_n, hdisj⟩
    -- Build board `Z` reachable from `C0` with `4 ≤ Z z` and `∀ q, Q_comp q → Z q = 1`!
    have hex_Z : ∃ Z : Board V, Reach G C0 Z ∧ 4 ≤ Z z ∧ ∀ q, Q_comp q → 1 ≤ Z q := by
      rcases hz_cases with ⟨hCz1, hA3_4, _⟩ | ⟨hCz0, hA3_5, _, _⟩
      · change A3.length = 4 at hA3_4
        rcases exists_three_of_length_ge_three A3 (G.nodup.filter _) (by omega)
          with ⟨t1, t2, t3, hm1, hm2, hm3, h12, h13, h23⟩
        have hCt1 : C0 t1 = 3 := of_decide_eq_true (List.mem_filter.mp hm1).2
        have hCt2 : C0 t2 = 3 := of_decide_eq_true (List.mem_filter.mp hm2).2
        have hCt3 : C0 t3 = 3 := of_decide_eq_true (List.mem_filter.mp hm3).2
        have hzt1 := hz_all_A3 t1 hCt1; have hzt2 := hz_all_A3 t2 hCt2; have hzt3 := hz_all_A3 t3 hCt3
        have hzt1_ne : z ≠ t1 := fun h => G.irrefl _ (h ▸ hzt1)
        have hzt2_ne : z ≠ t2 := fun h => G.irrefl _ (h ▸ hzt2)
        have hzt3_ne : z ≠ t3 := fun h => G.irrefl _ (h ▸ hzt3)
        let Z1 := afterStep C0 t1 z
        let Z2 := afterStep Z1 t2 z
        let Z3 := afterStep Z2 t3 z
        refine ⟨Z3,
          .tail (.tail (reach_step (step_afterStep (G.symm hzt1) (by omega)))
            (step_afterStep (G.symm hzt2) (by simp [afterStep, Ne.symm h12, Ne.symm hzt2_ne]; omega)))
            (step_afterStep (G.symm hzt3) (by simp [afterStep, Ne.symm h13, Ne.symm h23, Ne.symm hzt3_ne]; omega)),
          by simp [Z3, Z2, Z1, afterStep, hzt1_ne, hzt2_ne, hzt3_ne]; omega,
          fun q hQq => by
            have hCq1 := hQ_one q hQq
            have hqz : q ≠ z := hQq.1.2.2.2
            have hqt1 : q ≠ t1 := fun h => by subst h; omega
            have hqt2 : q ≠ t2 := fun h => by subst h; omega
            have hqt3 : q ≠ t3 := fun h => by subst h; omega
            simp [Z3, Z2, Z1, afterStep, hqz, hqt1, hqt2, hqt3]; omega⟩
      · change A3.length = 5 at hA3_5
        have hex4 : ∃ t1 t2 t3 t4 : V, t1 ∈ A3 ∧ t2 ∈ A3 ∧ t3 ∈ A3 ∧ t4 ∈ A3 ∧
            t1 ≠ t2 ∧ t1 ≠ t3 ∧ t1 ≠ t4 ∧ t2 ≠ t3 ∧ t2 ≠ t4 ∧ t3 ≠ t4 := by
          cases hA : A3 with
          | nil => rw [hA] at hA3_5; simp at hA3_5
          | cons t1 l1 => cases l1 with
            | nil => rw [hA] at hA3_5; simp at hA3_5
            | cons t2 l2 => cases l2 with
              | nil => rw [hA] at hA3_5; simp at hA3_5
              | cons t3 l3 => cases l3 with
                | nil => rw [hA] at hA3_5; simp at hA3_5
                | cons t4 l4 =>
                  have hnd := G.nodup.filter (fun w => decide (C0 w = 3))
                  change A3.Nodup at hnd; rw [hA] at hnd
                  rw [List.nodup_cons] at hnd; have hnd1 := hnd.2; rw [List.nodup_cons] at hnd1
                  have hnd2 := hnd1.2; rw [List.nodup_cons] at hnd2
                  refine ⟨t1, t2, t3, t4,
                    hA.symm ▸ (List.Mem.head _ : t1 ∈ t1 :: t2 :: t3 :: t4 :: l4),
                    hA.symm ▸ (List.Mem.tail t1 (List.Mem.head _) : t2 ∈ t1 :: t2 :: t3 :: t4 :: l4),
                    hA.symm ▸ (List.Mem.tail t1 (List.Mem.tail t2 (List.Mem.head _)) : t3 ∈ t1 :: t2 :: t3 :: t4 :: l4),
                    hA.symm ▸ (List.Mem.tail t1 (List.Mem.tail t2 (List.Mem.tail t3 (List.Mem.head _))) : t4 ∈ t1 :: t2 :: t3 :: t4 :: l4),
                    fun h => hnd.1 (h ▸ List.Mem.head _),
                    fun h => hnd.1 (h ▸ List.Mem.tail _ (List.Mem.head _)),
                    fun h => hnd.1 (h ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))),
                    fun h => hnd1.1 (h ▸ List.Mem.head _),
                    fun h => hnd1.1 (h ▸ List.Mem.tail _ (List.Mem.head _)),
                    fun h => hnd2.1 (h ▸ List.Mem.head _)⟩
        rcases hex4 with ⟨t1, t2, t3, t4, hm1, hm2, hm3, hm4, h12, h13, h14, h23, h24, h34⟩
        have hCt1 : C0 t1 = 3 := of_decide_eq_true (List.mem_filter.mp hm1).2
        have hCt2 : C0 t2 = 3 := of_decide_eq_true (List.mem_filter.mp hm2).2
        have hCt3 : C0 t3 = 3 := of_decide_eq_true (List.mem_filter.mp hm3).2
        have hCt4 : C0 t4 = 3 := of_decide_eq_true (List.mem_filter.mp hm4).2
        have hzt1 := hz_all_A3 t1 hCt1; have hzt2 := hz_all_A3 t2 hCt2
        have hzt3 := hz_all_A3 t3 hCt3; have hzt4 := hz_all_A3 t4 hCt4
        have hzt1_ne : z ≠ t1 := fun h => G.irrefl _ (h ▸ hzt1)
        have hzt2_ne : z ≠ t2 := fun h => G.irrefl _ (h ▸ hzt2)
        have hzt3_ne : z ≠ t3 := fun h => G.irrefl _ (h ▸ hzt3)
        have hzt4_ne : z ≠ t4 := fun h => G.irrefl _ (h ▸ hzt4)
        let Z1 := afterStep C0 t1 z
        let Z2 := afterStep Z1 t2 z
        let Z3 := afterStep Z2 t3 z
        let Z4 := afterStep Z3 t4 z
        refine ⟨Z4,
          .tail (.tail (.tail (reach_step (step_afterStep (G.symm hzt1) (by omega)))
            (step_afterStep (G.symm hzt2) (by simp [afterStep, Ne.symm h12, Ne.symm hzt2_ne]; omega)))
            (step_afterStep (G.symm hzt3) (by simp [afterStep, Ne.symm h13, Ne.symm h23, Ne.symm hzt3_ne]; omega)))
            (step_afterStep (G.symm hzt4) (by simp [afterStep, Ne.symm h14, Ne.symm h24, Ne.symm h34, Ne.symm hzt4_ne]; omega)),
          by simp [Z4, Z3, Z2, Z1, afterStep, hzt1_ne, hzt2_ne, hzt3_ne, hzt4_ne],
          fun q hQq => by
            have hCq1 := hQ_one q hQq
            have hqz : q ≠ z := hQq.1.2.2.2
            have hqt1 : q ≠ t1 := fun h => by subst h; omega
            have hqt2 : q ≠ t2 := fun h => by subst h; omega
            have hqt3 : q ≠ t3 := fun h => by subst h; omega
            have hqt4 : q ≠ t4 := fun h => by subst h; omega
            simp [Z4, Z3, Z2, Z1, afterStep, hqz, hqt1, hqt2, hqt3, hqt4]; omega⟩
    rcases hex_Z with ⟨Z, hrZ, hZz, hZQ⟩
    rcases conveyor_two_disjoint hab hza hzb hpa hza_n hba_n hpb' hzb_n hab_n hdisj Z hZz
        (fun x hx => hZQ x (internalPath_mem_S hpa x hx))
        (fun x hx => hZQ x (internalPath_mem_S hpb' x hx)) with ⟨E_fin, hr_fin, hE_fin⟩
    exact hfail ⟨E_fin, reach_trans hrZ hr_fin, hE_fin⟩

/-! ## 7. Universal Diameter-2 `+4` Bound & Class-1 / `δ ≤ 2` Closures -/

/-- **Theorem 3(1):** For EVERY diameter-≤2 graph `G` and EVERY two distinct vertices `a ≠ b`,
      `π(G, e_a + e_b) ≤ π(G) + 4`. -/
theorem thm_diam2_plus4 {V : Type} [DecidableEq V] (G : Graph V)
    (hd : HasDiamAtMostTwo G) {a b : V} (hab : a ≠ b) :
    piDist G (connected_of_diam_le_two hd) (addBoard (single a 1) (single b 1)) ≤
      piK G (connected_of_diam_le_two hd) 1 + 4 := by
  classical
  let hconn := connected_of_diam_le_two hd
  have hord : 2 ≤ G.order := by
    have h1 := (inj_list_le_and_surj [a, b] G.verts (by simp [hab]) G.nodup id
      (fun w _ => G.complete w) (fun _ _ _ _ h => h)).1
    simpa [Graph.order] using h1
  apply piDist_le_of_upper
  intro C hCm_ge
  apply Classical.byContradiction; intro hfail
  have hpi1_ge : G.order ≤ piK G hconn 1 := by
    have := piK_ge_n_add_2t_sub_2 G hconn hord 1 (by omega); omega
  have hno_sub : ∀ (r r' : V), ((r = a ∧ r' = b) ∨ (r = b ∧ r' = a)) →
      ∀ A : Board V, leBoard A C → mass G A ≤ 4 → ¬ Solves G A r := by
    intro r r' hr_ab A hAle hAm hAsol
    let B : Board V := fun w => C w - A w
    have hCB : addBoard A B = C := funext fun w => by have := hAle w; unfold addBoard B; omega
    have hBm : mass G A + mass G B = mass G C := by have := mass_add G A B; rw [hCB] at this; omega
    have hBsol : Solves G B r' := (piK_spec G hconn 1).1 r' B (by omega)
    apply hfail
    rcases hr_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (coversDist_split G C (single r 1) (single r' 1)).mpr
        ⟨A, B, fun w => by rw [← hCB]; exact Nat.le_refl _,
         delivers_iff_coversDist_single.mp hAsol, delivers_iff_coversDist_single.mp hBsol⟩
    · have heq : addBoard (single r' 1) (single r 1) = addBoard (single r 1) (single r' 1) :=
        funext fun w => by unfold addBoard; omega
      exact (coversDist_split G C (single r' 1) (single r 1)).mpr
        ⟨B, A, fun w => by have := hAle w; unfold addBoard B; omega,
         delivers_iff_coversDist_single.mp hBsol, delivers_iff_coversDist_single.mp hAsol⟩
  have hCa : C a = 0 := by
    by_cases h : 1 ≤ C a
    · exact absurd ⟨single a 1, .refl _, by simp [single]⟩
        (hno_sub a b (Or.inl ⟨rfl, rfl⟩) (single a 1)
          (fun w => if hw : w = a then by subst hw; simp [single]; exact h else by simp [single, hw]) (by rw [mass_single]; omega))
    · omega
  have hCb : C b = 0 := by
    by_cases h : 1 ≤ C b
    · exact absurd ⟨single b 1, .refl _, by simp [single]⟩
        (hno_sub b a (Or.inr ⟨rfl, rfl⟩) (single b 1)
          (fun w => if hw : w = b then by subst hw; simp [single]; exact h else by simp [single, hw]) (by rw [mass_single]; omega))
    · omega
  have hpile_nonadj : ∀ w, 2 ≤ C w → ¬ G.adj w a ∧ ¬ G.adj w b := fun w hCw =>
    have hle_w : leBoard (single w 2) C := fun u =>
      if hu : u = w then by subst hu; simp [single]; exact hCw else by simp [single, hu]
    ⟨fun hwa => hno_sub a b (Or.inl ⟨rfl, rfl⟩) (single w 2) hle_w (by rw [mass_single]; omega)
        ⟨afterStep (single w 2) w a, reach_step (step_afterStep hwa (by simp [single])),
         by have : w ≠ a := fun h => G.irrefl _ (h ▸ hwa); simp [afterStep, Ne.symm this]⟩,
     fun hwb => hno_sub b a (Or.inr ⟨rfl, rfl⟩) (single w 2) hle_w (by rw [mass_single]; omega)
        ⟨afterStep (single w 2) w b, reach_step (step_afterStep hwb (by simp [single])),
         by have : w ≠ b := fun h => G.irrefl _ (h ▸ hwb); simp [afterStep, Ne.symm this]⟩⟩
  have hCle3 : ∀ w, C w ≤ 3 := fun w => by
    by_cases h4 : 4 ≤ C w
    · exfalso
      have hwa : w ≠ a := fun h => by subst h; omega
      rcases diam2_step hd hwa with hadj | ⟨g, hwg, hga⟩
      · exact (hpile_nonadj w (by omega)).1 hadj
      · have hwg_ne : w ≠ g := fun h => G.irrefl _ (h ▸ hwg)
        have hga_ne : g ≠ a := fun h => G.irrefl _ (h ▸ hga)
        let A := single w 4
        let A1 := afterStep A w g; let A2 := afterStep A1 w g; let A3 := afterStep A2 g a
        exact hno_sub a b (Or.inl ⟨rfl, rfl⟩) A
          (fun u => if hu : u = w then by subst hu; simp [A, single]; exact h4 else by simp [A, single, hu])
          (by unfold A; rw [mass_single]; exact Nat.le_refl _)
          ⟨A3, .tail (.tail (reach_step (step_afterStep hwg (by simp [A, single])))
            (step_afterStep hwg (by simp [A, afterStep, single])))
            (step_afterStep hga (by simp [A, afterStep, single, Ne.symm hwg_ne])),
           by simp [A3, afterStep, Ne.symm hga_ne]⟩
    · omega
  have hgate_empty : ∀ w g, 2 ≤ C w → G.adj w g → (G.adj g a ∨ G.adj g b) → C g = 0 := fun w g hCw hwg hgt => by
    by_cases h1 : 1 ≤ C g
    · exfalso
      have hwg_ne : w ≠ g := fun h => G.irrefl _ (h ▸ hwg)
      let A := addBoard (single w 2) (single g 1)
      have hAle : leBoard A C := fun u => by
        unfold A addBoard single; by_cases h1' : u = w; · subst h1'; simp [hwg_ne]; omega
        · by_cases h2' : u = g; · subst h2'; simp [h1']; omega
          · simp [h1', h2']
      have hAm : mass G A ≤ 4 := by unfold A; rw [mass_add, mass_single, mass_single]; omega
      rcases hgt with hga | hgb
      · have hga_ne : g ≠ a := fun h => G.irrefl _ (h ▸ hga)
        let A1 := afterStep A w g; let A2 := afterStep A1 g a
        exact hno_sub a b (Or.inl ⟨rfl, rfl⟩) A hAle hAm
          ⟨A2, .tail (reach_step (step_afterStep hwg (by simp [A, addBoard, single])))
            (step_afterStep hga (by simp [A, afterStep, addBoard, single, Ne.symm hwg_ne])),
           by simp [A2, afterStep, Ne.symm hga_ne]⟩
      · have hgb_ne : g ≠ b := fun h => G.irrefl _ (h ▸ hgb)
        let A1 := afterStep A w g; let A2 := afterStep A1 g b
        exact hno_sub b a (Or.inr ⟨rfl, rfl⟩) A hAle hAm
          ⟨A2, .tail (reach_step (step_afterStep hwg (by simp [A, addBoard, single])))
            (step_afterStep hgb (by simp [A, afterStep, addBoard, single, Ne.symm hwg_ne])),
           by simp [A2, afterStep, Ne.symm hgb_ne]⟩
    · omega
  have hgate_disj : ∀ w1 w2 g, w1 ≠ w2 → 2 ≤ C w1 → 2 ≤ C w2 →
      G.adj w1 g → G.adj w2 g → ¬ G.adj g a ∧ ¬ G.adj g b := fun w1 w2 g h12 hC1 hC2 h1g h2g => by
    have h1g_ne : w1 ≠ g := fun h => G.irrefl _ (h ▸ h1g)
    have h2g_ne : w2 ≠ g := fun h => G.irrefl _ (h ▸ h2g)
    let A := addBoard (single w1 2) (single w2 2)
    have hAle : leBoard A C := fun u => by
      unfold A addBoard single; by_cases hu1 : u = w1; · subst hu1; simp [h12]; omega
      · by_cases hu2 : u = w2; · subst hu2; simp [hu1]; omega
        · simp [hu1, hu2]
    have hAm : mass G A ≤ 4 := by unfold A; rw [mass_add, mass_single, mass_single]; omega
    refine ⟨fun hga => ?_, fun hgb => ?_⟩
    · have hga_ne : g ≠ a := fun h => G.irrefl _ (h ▸ hga)
      let A1 := afterStep A w1 g; let A2 := afterStep A1 w2 g; let A3 := afterStep A2 g a
      exact hno_sub a b (Or.inl ⟨rfl, rfl⟩) A hAle hAm
        ⟨A3, .tail (.tail (reach_step (step_afterStep h1g (by simp [A, addBoard, single])))
          (step_afterStep h2g (by simp [A, afterStep, addBoard, single, Ne.symm h12, h2g_ne])))
          (step_afterStep hga (by simp [A, afterStep, addBoard, single, Ne.symm h1g_ne, Ne.symm h2g_ne])),
         by simp [A3, afterStep, Ne.symm hga_ne]⟩
    · have hgb_ne : g ≠ b := fun h => G.irrefl _ (h ▸ hgb)
      let A1 := afterStep A w1 g; let A2 := afterStep A1 w2 g; let A3 := afterStep A2 g b
      exact hno_sub b a (Or.inr ⟨rfl, rfl⟩) A hAle hAm
        ⟨A3, .tail (.tail (reach_step (step_afterStep h1g (by simp [A, addBoard, single])))
          (step_afterStep h2g (by simp [A, afterStep, addBoard, single, Ne.symm h12, h2g_ne])))
          (step_afterStep hgb (by simp [A, afterStep, addBoard, single, Ne.symm h1g_ne, Ne.symm h2g_ne])),
         by simp [A3, afterStep, Ne.symm hgb_ne]⟩
  have hres := diam2_triple_raise_or_exceptional G hd hab (by omega) hfail
    hCa hCb hCle3 hpile_nonadj hgate_empty hgate_disj
  have hCeq : mass G C = G.order + 2 := hres.1
  omega

/-- **Theorem 3(2):** Every Class-1 diameter-≤2 graph (`G.order + 1 ≤ π(G)`) satisfies
      `G.order + 4 * t - 3 ≤ π_t(G)` for all `t ≥ 1`. -/
theorem thm_diam2_class1_piK {V : Type} [DecidableEq V] (G : Graph V)
    (hd : HasDiamAtMostTwo G) (hclass1 : G.order + 1 ≤ piK G (connected_of_diam_le_two hd) 1)
    (t : Nat) (ht : 1 ≤ t) :
    G.order + 4 * t - 3 ≤ piK G (connected_of_diam_le_two hd) t := by
  classical
  let hconn := connected_of_diam_le_two hd
  -- Since `G.order + 1 ≤ piK G hconn 1`, `(piK_spec G hconn 1).2` directly gives `r, C0` of mass `piK 1 - 1 ≥ G.order` failing `r`!
  rcases (piK_spec G hconn 1).2 (by omega) with ⟨r, C0, hC0m, hfail⟩
  have hCr : C0 r = 0 := by
    by_cases h : 1 ≤ C0 r; · exact absurd ⟨C0, .refl C0, h⟩ hfail
    · omega
  have hpile_nr : ∀ w, 2 ≤ C0 w → ¬ G.adj w r := fun w hCw hwr =>
    hfail ⟨afterStep C0 w r, reach_step (step_afterStep hwr hCw),
      by have : w ≠ r := fun h => G.irrefl _ (h ▸ hwr); simp [afterStep, Ne.symm this]⟩
  have hCle3 : ∀ w, C0 w ≤ 3 := fun w => by
    by_cases h4 : 4 ≤ C0 w
    · exfalso
      have hwr : w ≠ r := fun h => by subst h; omega
      rcases diam2_step hd hwr with hadj | ⟨g, hwg, hgr⟩
      · exact hpile_nr w (by omega) hadj
      · have hwg_ne : w ≠ g := fun h => G.irrefl _ (h ▸ hwg)
        have hgr_ne : g ≠ r := fun h => G.irrefl _ (h ▸ hgr)
        let X1 := afterStep C0 w g; let X2 := afterStep X1 w g; let X3 := afterStep X2 g r
        exact hfail ⟨X3, .tail (.tail (reach_step (step_afterStep hwg (by omega)))
          (step_afterStep hwg (by simp [afterStep]; omega)))
          (step_afterStep hgr (by simp [afterStep, Ne.symm hwg_ne])),
          by simp [X3, afterStep, Ne.symm hgr_ne]⟩
    · omega
  have hgate0 : ∀ w g, 2 ≤ C0 w → G.adj w g → G.adj g r → C0 g = 0 := fun w g hCw hwg hgr => by
    by_cases h1 : 1 ≤ C0 g
    · exfalso
      have hwg_ne : w ≠ g := fun h => G.irrefl _ (h ▸ hwg)
      have hgr_ne : g ≠ r := fun h => G.irrefl _ (h ▸ hgr)
      let X1 := afterStep C0 w g; let X2 := afterStep X1 g r
      exact hfail ⟨X2, .tail (reach_step (step_afterStep hwg hCw))
        (step_afterStep hgr (by simp [afterStep, Ne.symm hwg_ne]; omega)),
        by simp [X2, afterStep, Ne.symm hgr_ne]⟩
    · omega
  have hgate_disj : ∀ w1 w2 g, w1 ≠ w2 → 2 ≤ C0 w1 → 2 ≤ C0 w2 → G.adj w1 g → G.adj w2 g → ¬ G.adj g r :=
    fun w1 w2 g h12 hC1 hC2 h1g h2g hgr => by
      have h1g_ne : w1 ≠ g := fun h => G.irrefl _ (h ▸ h1g)
      have h2g_ne : w2 ≠ g := fun h => G.irrefl _ (h ▸ h2g)
      have hgr_ne : g ≠ r := fun h => G.irrefl _ (h ▸ hgr)
      let X1 := afterStep C0 w1 g; let X2 := afterStep X1 w2 g; let X3 := afterStep X2 g r
      exact hfail ⟨X3, .tail (.tail (reach_step (step_afterStep h1g hC1))
        (step_afterStep h2g (by simp [afterStep, Ne.symm h12, h2g_ne]; omega)))
        (step_afterStep hgr (by simp [afterStep, Ne.symm h1g_ne, Ne.symm h2g_ne])),
        by simp [X3, afterStep, Ne.symm hgr_ne]⟩
  -- Deduce `∃ w*, C0 w* = 3` by counting `|P| ≤ |G_r|`!
  let P := G.verts.filter (fun w => decide (2 ≤ C0 w))
  let A3 := G.verts.filter (fun w => decide (C0 w = 3))
  let Z := G.verts.filter (fun v => decide (v ≠ r ∧ C0 v = 0))
  have hex_g : ∀ w ∈ P, ∃ g : V, G.adj w g ∧ G.adj g r ∧ g ∈ Z := fun w hw => by
    have hCw : 2 ≤ C0 w := of_decide_eq_true (List.mem_filter.mp hw).2
    have hwr : w ≠ r := fun h => by subst h; omega
    rcases diam2_step hd hwr with hadj | ⟨g, hwg, hgr⟩
    · exact absurd hadj (hpile_nr w hCw)
    · exact ⟨g, hwg, hgr, List.mem_filter.mpr ⟨G.complete g,
        decide_eq_true ⟨fun h => G.irrefl _ (h ▸ hgr), hgate0 w g hCw hwg hgr⟩⟩⟩
  let fg (w : V) : V := if h : ∃ g : V, G.adj w g ∧ G.adj g r ∧ g ∈ Z then Classical.choose h else r
  have hfg : ∀ w ∈ P, G.adj w (fg w) ∧ G.adj (fg w) r ∧ fg w ∈ Z := fun w hw => by
    dsimp only [fg]; simp only [hex_g w hw, ↓reduceDIte]; exact Classical.choose_spec (hex_g w hw)
  have hP_le_Z : P.length ≤ Z.length :=
    (inj_list_le_and_surj P Z (G.nodup.filter _) (G.nodup.filter _) fg (fun w hw => (hfg w hw).2.2)
      (fun w1 h1 w2 h2 heq => Classical.byContradiction fun h12 => by
        have s1 := hfg w1 h1; have s2 := hfg w2 h2; rw [← heq] at s2
        exact hgate_disj w1 w2 (fg w1) h12 (of_decide_eq_true (List.mem_filter.mp h1).2)
          (of_decide_eq_true (List.mem_filter.mp h2).2) s1.1 s2.1 s1.2.1)).1
  have hcnt : mass G C0 + Z.length + 1 = G.order + P.length + A3.length := by
    have haux : ∀ l : List V, l.Nodup → r ∈ l →
        total l C0 + (l.filter (fun v => decide (v ≠ r ∧ C0 v = 0))).length + 1 =
        l.length + (l.filter (fun w => decide (2 ≤ C0 w))).length + (l.filter (fun w => decide (C0 w = 3))).length := by
      intro l hnd hr; induction l with
      | nil => cases hr
      | cons x rs ih =>
        rw [List.nodup_cons] at hnd; simp only [total_cons, List.filter_cons, List.length_cons]
        rcases List.mem_cons.mp hr with rfl | hrr
        · have cZ : decide (r ≠ r ∧ C0 r = 0) = false := decide_eq_false (fun h => h.1 rfl)
          have cP : decide (2 ≤ C0 r) = false := decide_eq_false (by omega)
          have c3 : decide (C0 r = 3) = false := decide_eq_false (by omega)
          rw [cZ, cP, c3]; simp only [Bool.false_eq_true, ↓reduceIte, hCr]
          have hrest : ∀ xs : List V, r ∉ xs →
              total xs C0 + (xs.filter (fun v => decide (v ≠ r ∧ C0 v = 0))).length =
              xs.length + (xs.filter (fun w => decide (2 ≤ C0 w))).length + (xs.filter (fun w => decide (C0 w = 3))).length := by
            intro xs hnr; induction xs with
            | nil => simp
            | cons y ys ihy =>
              have hyr : y ≠ r := fun h => hnr (h ▸ List.Mem.head ys)
              have ih' := ihy (fun h => hnr (List.Mem.tail y h))
              have hCy := hCle3 y
              simp only [total_cons, List.filter_cons, List.length_cons]
              rcases (by omega : C0 y = 0 ∨ C0 y = 1 ∨ C0 y = 2 ∨ C0 y = 3) with h0 | h1 | h2 | h3
              · have c1 : decide (y ≠ r ∧ C0 y = 0) = true := decide_eq_true ⟨hyr, h0⟩
                have c2 : decide (2 ≤ C0 y) = false := decide_eq_false (by omega)
                have c3' : decide (C0 y = 3) = false := decide_eq_false (by omega)
                simp only [c1, c2, c3', Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
              · have c1 : decide (y ≠ r ∧ C0 y = 0) = false := decide_eq_false (fun h => by omega)
                have c2 : decide (2 ≤ C0 y) = false := decide_eq_false (by omega)
                have c3' : decide (C0 y = 3) = false := decide_eq_false (by omega)
                simp only [c1, c2, c3', Bool.false_eq_true, ↓reduceIte]; omega
              · have c1 : decide (y ≠ r ∧ C0 y = 0) = false := decide_eq_false (fun h => by omega)
                have c2 : decide (2 ≤ C0 y) = true := decide_eq_true (by omega)
                have c3' : decide (C0 y = 3) = false := decide_eq_false (by omega)
                simp only [c1, c2, c3', Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
              · have c1 : decide (y ≠ r ∧ C0 y = 0) = false := decide_eq_false (fun h => by omega)
                have c2 : decide (2 ≤ C0 y) = true := decide_eq_true (by omega)
                have c3' : decide (C0 y = 3) = true := decide_eq_true h3
                simp only [c1, c2, c3', Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
          have := hrest rs hnd.1; omega
        · have hxr : x ≠ r := fun h => hnd.1 (h ▸ hrr)
          have ih' := ih hnd.2 hrr
          have hCx := hCle3 x
          rcases (by omega : C0 x = 0 ∨ C0 x = 1 ∨ C0 x = 2 ∨ C0 x = 3) with h0 | h1 | h2 | h3
          · have c1 : decide (x ≠ r ∧ C0 x = 0) = true := decide_eq_true ⟨hxr, h0⟩
            have c2 : decide (2 ≤ C0 x) = false := decide_eq_false (by omega)
            have c3' : decide (C0 x = 3) = false := decide_eq_false (by omega)
            simp only [c1, c2, c3', Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
          · have c1 : decide (x ≠ r ∧ C0 x = 0) = false := decide_eq_false (fun h => by omega)
            have c2 : decide (2 ≤ C0 x) = false := decide_eq_false (by omega)
            have c3' : decide (C0 x = 3) = false := decide_eq_false (by omega)
            simp only [c1, c2, c3', Bool.false_eq_true, ↓reduceIte]; omega
          · have c1 : decide (x ≠ r ∧ C0 x = 0) = false := decide_eq_false (fun h => by omega)
            have c2 : decide (2 ≤ C0 x) = true := decide_eq_true (by omega)
            have c3' : decide (C0 x = 3) = false := decide_eq_false (by omega)
            simp only [c1, c2, c3', Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
          · have c1 : decide (x ≠ r ∧ C0 x = 0) = false := decide_eq_false (fun h => by omega)
            have c2 : decide (2 ≤ C0 x) = true := decide_eq_true (by omega)
            have c3' : decide (C0 x = 3) = true := decide_eq_true h3
            simp only [c1, c2, c3', Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    exact haux G.verts G.nodup (G.complete r)
  have hex_w3 : ∃ w : V, C0 w = 3 := by
    cases hA : A3 with
    | nil => rw [hA] at hcnt; simp at hcnt; omega
    | cons w _ =>
      have hw : w ∈ A3 := hA.symm ▸ List.Mem.head _
      exact ⟨w, of_decide_eq_true (List.mem_filter.mp hw).2⟩
  rcases hex_w3 with ⟨w, hCw3⟩
  have hlift := piRooted_stack_lift G hconn (w := w) hfail t ht
  rw [hCw3] at hlift
  have hle_piK := piRooted_le_piK G hconn r t
  omega

/-- **Theorem 3(3):** Unconditional degree-2 lower bound `π_2(G) ≥ n + 4` when `minDeg G ≤ 2`
    and `4 ≤ G.order` (so every degree-≤2 vertex is non-universal), plus the STC saving whenever `π_2(G) ≥ π(G) + 5`. -/
theorem cor_diam2_prelim_closures {V : Type} [DecidableEq V] (G : Graph V)
    (hd : HasDiamAtMostTwo G) :
    (4 ≤ G.order → (∃ w : V, deg G w ≤ 2) → G.order + 4 ≤ piK G (connected_of_diam_le_two hd) 2) ∧
    (∀ a b : V, a ≠ b → piK G (connected_of_diam_le_two hd) 1 + 5 ≤ piK G (connected_of_diam_le_two hd) 2 →
      piDist G (connected_of_diam_le_two hd) (addBoard (single a 1) (single b 1)) + 1 ≤
        piK G (connected_of_diam_le_two hd) 2) := by
  classical
  let hconn := connected_of_diam_le_two hd
  refine ⟨fun hord ⟨w, hdeg⟩ => ?_, fun a b hab hgap => ?_⟩
  · -- Since `deg G w ≤ 2` and `4 ≤ G.order`, there exists `r ≠ w` with `¬ G.adj w r`!
    have hex_nr : ∃ r : V, r ≠ w ∧ ¬ G.adj w r := by
      apply Classical.byContradiction; intro hno
      let N := G.verts.filter (fun v => @decide (G.adj w v) (Classical.propDecidable _))
      have hsub : ∀ v ∈ G.verts.filter (fun v => decide (v ≠ w)), v ∈ N := fun v hv => by
        have hvw : v ≠ w := of_decide_eq_true (List.mem_filter.mp hv).2
        have hadj : G.adj w v := Classical.byContradiction fun hna => hno ⟨v, hvw, hna⟩
        exact List.mem_filter.mpr ⟨G.complete v, @decide_eq_true _ (Classical.propDecidable _) hadj⟩
      have hlen_le := (inj_list_le_and_surj _ N (G.nodup.filter _) (G.nodup.filter _) id hsub (fun _ _ _ _ h => h)).1
      have hrem : (G.verts.filter (fun v => decide (v ≠ w))).length + 1 = G.order := by
        have haux : ∀ l : List V, l.Nodup → w ∈ l → (l.filter (fun v => decide (v ≠ w))).length + 1 = l.length := by
          intro l hnd hw; induction l with
          | nil => cases hw
          | cons a rs ih =>
            rw [List.nodup_cons] at hnd; simp only [List.filter_cons, List.length_cons]
            rcases List.mem_cons.mp hw with rfl | hwr
            · have hc : decide (w ≠ w) = false := decide_eq_false (fun h => h rfl)
              simp only [hc, Bool.false_eq_true, ↓reduceIte]
              have hfeq : rs.filter (fun v => decide (v ≠ w)) = rs :=
                List.filter_eq_self.mpr fun v hv => decide_eq_true (fun h => hnd.1 (h ▸ hv))
              rw [hfeq]
            · have haw : a ≠ w := fun h => hnd.1 (h ▸ hwr)
              have hc : decide (a ≠ w) = true := decide_eq_true haw
              simp only [hc, ↓reduceIte, List.length_cons]; have := ih hnd.2 hwr; omega
        exact haux G.verts G.nodup (G.complete w)
      have hN_eq : N.length = deg G w := by
        unfold N deg; congr 1
      omega
    rcases hex_nr with ⟨r, hrw, hna⟩
    have hbd := theta_degree_lower_bound G hconn (Ne.symm hrw) hna 2 (by omega)
    have hle := piRooted_le_piK G hconn r 2
    omega
  · have hplus4 := thm_diam2_plus4 G hd hab
    omega

end GraphPebbling.PaperF

