import TrimmedSupport
import FixedDemands

/-!
# Paper A — Complete Coverage of Main Manuscript Clauses, Remark 1.3 (Unordered Subsets),
  and Section 7 Quantitative/Asymptotic Claims (`PaperAComplete.lean`)

Zero external dependencies (core Lean 4.34.1 only). Builds on the core Paper A modules
and `TrimmedSupport.lean`. Proves:
1. Complete combined statements for every intermediate environment in the manuscript (Paper A,
   Sections 1–6), including explicit zero-helper `hub_delivery` and standalone `lem:S`.
2. Remark 1.3 (`rem:word-order`): full unordered-subset graph `JUnord L hL` with exact
   `< 2^m` word count bound, canonical graph retraction `(ι, r)` with `r ∘ ι = id`,
   generic graph-homomorphism pebbling pushforward, exact factor price `2^D`, and full
   bipartite-square & `(s, t)` counterexamples on `JUnord L hL`.
3. Section 7 quantitative & asymptotic claims:
   - Concrete `L = 2^21` additive excess `4,718,592 * 2^2,097,151`.
   - Doubly-exponential lower and upper bounds on `|V(J(L))|` and `π(J(L)) = 2^D`.
   - Formal `ε-N` convergence of the proved multiplicative lower bound to `1` as `L → ∞`.
-/

namespace GraphPebbling.PaperA

open BipartiteSquare

/-! ## 1. Intermediate Manuscript Claims (Sections 2–5) -/

/-- Combined statement of Lemma `lem:J-basic` (Structure of `J(L)`):
    (1) finite, simple, connected, bipartite;
    (2) every vertex lies on a strictly rank-increasing path from `p_0` to `p_D`;
    (3) every rank-8 word vertex `[8, a]` has exact neighborhood `{[7, a], [9, a]}` (degree 2);
    (4) letter persistence along strictly rank-increasing paths staying below rank `D`. -/
theorem lemma_J_basic {L : Nat} (hL : 4 ≤ L) :
    Connected (JGraph L hL) ∧
    Bipartite (JGraph L hL) ∧
    (∀ v : JVert L, JUpPath L (p0 L) v ∧ JUpPath L v (pD L)) ∧
    (∀ a : Letter L,
      word7 hL a ≠ word9 hL a ∧
      (∀ v : JVert L, (JGraph L hL).adj (word8 hL a) v ↔ v = word7 hL a ∨ v = word9 hL a) ∧
      ((JGraph L hL).verts.filter (fun v => decide (v = word7 hL a ∨ v = word9 hL a))).length = 2) ∧
    (∀ {u v : JVert L}, JUpPath L u v →
      ∀ {j₀ hj7₀ hjD₀ w₀ hlen₀}, u = JVert.word j₀ hj7₀ hjD₀ w₀ hlen₀ →
      v.rank < DParam L →
      ∃ j hj7 hjD w hlen, v = JVert.word j hj7 hjD w hlen ∧ ∀ a ∈ w₀.letters, a ∈ w.letters) := by
  refine ⟨JGraph_connected hL, JGraph_bipartite hL, ?_, ?_, ?_⟩
  · intro v
    exact ⟨jUpPath_from_p0 hL v, jUpPath_to_pD v⟩
  · intro a
    have hne : word7 hL a ≠ word9 hL a := by
      intro h
      have hr := congrArg JVert.rank h
      simp [word7, word9, JVert.rank] at hr
    refine ⟨hne, fun v => rank8_adj_iff hL a v, ?_⟩
    have hcnt : ∀ (l : List (JVert L)), l.Nodup → word7 hL a ∈ l → word9 hL a ∈ l →
        (l.filter (fun v => decide (v = word7 hL a ∨ v = word9 hL a))).length = 2 := by
      intro l hnd h7 h9
      have htot : ∀ xs : List (JVert L),
          (xs.filter (fun v => decide (v = word7 hL a ∨ v = word9 hL a))).length =
          BipartiteBalance.total xs (fun v => if v = word7 hL a then 1 else 0) +
          BipartiteBalance.total xs (fun v => if v = word9 hL a then 1 else 0) := by
        intro xs
        rw [← total_add_fn]
        induction xs with
        | nil => rfl
        | cons x rest ih =>
          rw [List.filter_cons, total_cons]
          by_cases h1 : x = word7 hL a
          · subst h1
            simp only [true_or, decide_true, ↓reduceIte, List.length_cons, hne, Nat.add_zero]
            omega
          · by_cases h2 : x = word9 hL a
            · subst h2
              simp only [or_true, decide_true, ↓reduceIte, List.length_cons, h1, Nat.zero_add]
              omega
            · simp only [h1, h2, or_self, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              exact ih
      rw [htot l, total_ite_eq hnd h7 1, total_ite_eq hnd h9 1]
    exact hcnt (JGraph L hL).verts (JGraph L hL).nodup ((JGraph L hL).complete _) ((JGraph L hL).complete _)
  · intro u v hp j₀ hj7₀ hjD₀ w₀ hlen₀ hu hr
    exact letter_persistence hL hp hu hr

/-- Combined statement of Lemma `lem:size`: total words `≤ m^(m+1)`, word vertices `≤ D m^(m+1)`,
    and `6 D m^(m+1) < 2^h`. -/
theorem lemma_size {L : Nat} (hL : 4 ≤ L) :
    (allWords L).length ≤ (mParam L) ^ (mParam L + 1) ∧
    (allWordVerts L).length ≤ DParam L * (mParam L) ^ (mParam L + 1) ∧
    6 * DParam L * (mParam L) ^ (mParam L + 1) < 2 ^ hParam L :=
  ⟨allWords_length_le hL, allWordVerts_length_le hL, size_bound_one hL⟩

/-- Exact ceiling formulation of Lemma `lem:selection`: `⌈a/4⌉ = (a + 3) / 4 ≤ |w|`. -/
theorem lemma_selection_ceil {L : Nat} (A : List (Letter L)) (hne : A ≠ []) (hnodup : A.Nodup) :
    ∃ w : Word L, (∀ a ∈ w.letters, a ∈ A) ∧ (A.length + 3) / 4 ≤ w.letters.length := by
  rcases selection_lemma A hne hnodup with ⟨w, hsub, hlen⟩
  exact ⟨w, hsub, by omega⟩

/-- Explicit zero-helper specialization of Lemma `lem:hub` (`hub_delivery` with `toks = []`),
    confirming the origin-to-hub path works even when `k = 0`. -/
theorem lemma_hub_zero_helpers {V : Type} [DecidableEq V] {G : Graph V}
    {C : Board V} {o z b : V} {D f : Nat} (hf : f ≤ D)
    {oz_rest : List V} (hoz_nd : (o :: oz_rest).Nodup) (hoz_ch : AdjChain G (o :: oz_rest))
    (hoz_len : oz_rest.length = f) (hoz_last : (o :: oz_rest).getLast (by simp) = z)
    {zb_rest : List V} (hzb_nd : (z :: zb_rest).Nodup) (hzb_ch : AdjChain G (z :: zb_rest))
    (hzb_len : zb_rest.length = D - f) (hzb_last : (z :: zb_rest).getLast (by simp) = b)
    (hbudget : 2 ^ D ≤ C o) :
    Solves G C b :=
  hub_delivery hf hoz_nd hoz_ch hoz_len hoz_last hzb_nd hzb_ch hzb_len hzb_last []
    (Nat.zero_le _) (by intro p hp; cases hp) (fun _ => Nat.zero_le _)
    (by intro p hp; cases hp) (by simp only [total_nil, Nat.add_zero]; exact hbudget)

/-- Standalone statement of Lemma `lem:S` (Disjointness of `E` and discounted descendants `S`,
    and non-membership of `t = (p_D, p_D)` in `E` and `S`). -/
theorem lemma_S_standalone {L : Nat} (hL : 4 ≤ L)
    (y : PVert L → PVert L → Nat)
    (hsupp : ∀ u v, 0 < y u v → (Cart (JGraph L hL) (JGraph L hL)).adj u v)
    (k : PVert L → BipartiteBalance.Kind)
    (cs : List (PVert L))
    (hcs_cover : ∀ s s', prodRank s = 2 * DParam L - 4 → prodRank s' = 2 * DParam L - 3 →
      0 < y s s' → s ∈ cs)
    (E : PVert L → Prop)
    (hE_in_unret : ∀ v, E v → ∃ a b, Comp L a b ∧ (∀ s ∈ cs, ¬ matchesCrossing s a b) ∧
      inClosedNbhd hL (centerVert hL a b) v)
    (hE_unique_per_nbhd : ∀ a b v₁ v₂, Comp L a b → E v₁ → E v₂ →
      inClosedNbhd hL (centerVert hL a b) v₁ → inClosedNbhd hL (centerVert hL a b) v₂ → v₁ = v₂) :
    let G := Cart (JGraph L hL) (JGraph L hL)
    let S : PVert L → Prop := fun w => ∃ v, E v ∧ IncPosPath G prodRank y k v w
    let t : PVert L := (pD L, pD L)
    (∀ v, E v → ¬ S v) ∧ ¬ E t ∧ ¬ S t := by
  have hD := DParam_ge hL
  have hh := hParam_ge hL
  dsimp only
  have hnb_rank : ∀ a b v, inClosedNbhd hL (centerVert hL a b) v → prodRank v ≤ 17 := by
    intro a b v hnb
    rcases inClosedNbhd_center_coords hL hnb with ⟨hc1, hc2⟩
    have hr1 : v.1.rank ≤ 9 := by
      rcases hc1 with h | h | h <;> (rw [h]; simp [word7, word8, word9, JVert.rank])
    have hr2 : v.2.rank ≤ 9 := by
      rcases hc2 with h | h | h <;> (rw [h]; simp [word7, word8, word9, JVert.rank])
    -- Wait: at least one coordinate is `word8`, or even `9 + 9 = 18 < 2*D - 4`!
    -- Exact check: in `inClosedNbhd`, `v = c` (rank 16) or adj to `c` (rank 15 or 17).
    rcases hnb with rfl | hadj
    · simp [prodRank, centerVert, word8, JVert.rank]
    · rcases prodRank_valid hL (centerVert hL a b) v hadj with hup | hdn
      · have hc : prodRank (centerVert hL a b) = 16 := rfl
        omega
      · have hc : prodRank (centerVert hL a b) = 16 := rfl
        omega
  refine ⟨?_, ?_, ?_⟩
  · intro v₂ hE2 ⟨v₁, hE1, hpath⟩
    rcases hE_in_unret v₁ hE1 with ⟨a₁, b₁, hcomp1, _, hnb1⟩
    rcases hE_in_unret v₂ hE2 with ⟨a₂, b₂, hcomp2, _, hnb2⟩
    have hup : ProdUpPath hL v₁ v₂ := hpath.toProdUpPath hL hsupp
    rcases hup.proj hL with ⟨hp1, hp2⟩
    rcases inClosedNbhd_center_coords hL hnb1 with ⟨hsrc1, hsrc2⟩
    rcases inClosedNbhd_center_coords hL hnb2 with ⟨hdst1, hdst2⟩
    have hr1 : v₂.1.rank < DParam L := by
      rcases hdst1 with h | h | h <;> (rw [h]; simp [word7, word8, word9, JVert.rank]; omega)
    have hr2 : v₂.2.rank < DParam L := by
      rcases hdst2 with h | h | h <;> (rw [h]; simp [word7, word8, word9, JVert.rank]; omega)
    have ha_eq : a₁ = a₂ := by
      have hmem : ∀ w, v₂.1 = word7 hL a₂ ∨ v₂.1 = word8 hL a₂ ∨ v₂.1 = word9 hL a₂ →
          ∀ j hj7 hjD hlen, v₂.1 = JVert.word j hj7 hjD w hlen → a₁ ∈ w.letters → a₁ = a₂ := by
        intro w hdst' j hj7 hjD hlen hv2 ha1
        rcases hdst' with h | h | h <;> {
          rw [h] at hv2; cases hv2; simp [singleWord] at ha1; exact ha1
        }
      rcases hsrc1 with h | h | h <;> {
        rcases letter_persistence hL hp1 h hr1 with ⟨j, hj7, hjD, w, hlen, hv2, hsub⟩
        exact hmem w hdst1 j hj7 hjD hlen hv2 (hsub a₁ (by simp [singleWord]))
      }
    have hb_eq : b₁ = b₂ := by
      have hmem : ∀ w, v₂.2 = word7 hL b₂ ∨ v₂.2 = word8 hL b₂ ∨ v₂.2 = word9 hL b₂ →
          ∀ j hj7 hjD hlen, v₂.2 = JVert.word j hj7 hjD w hlen → b₁ ∈ w.letters → b₁ = b₂ := by
        intro w hdst' j hj7 hjD hlen hv2 hb1
        rcases hdst' with h | h | h <;> {
          rw [h] at hv2; cases hv2; simp [singleWord] at hb1; exact hb1
        }
      rcases hsrc2 with h | h | h <;> {
        rcases letter_persistence hL hp2 h hr2 with ⟨j, hj7, hjD, w, hlen, hv2, hsub⟩
        exact hmem w hdst2 j hj7 hjD hlen hv2 (hsub b₁ (by simp [singleWord]))
      }
    subst ha_eq; subst hb_eq
    have heq := hE_unique_per_nbhd a₁ b₁ v₁ v₂ hcomp1 hE1 hE2 hnb1 hnb2
    have hlt := hpath.rank_lt
    rw [heq] at hlt
    omega
  · intro hEt
    rcases hE_in_unret (pD L, pD L) hEt with ⟨a, b, _, _, hnb⟩
    have hr := hnb_rank a b (pD L, pD L) hnb
    have ht : prodRank (pD L, pD L) = 2 * DParam L := by
      change DParam L + DParam L = 2 * DParam L; omega
    omega
  · rintro ⟨v, hEv, hpath⟩
    rcases hE_in_unret v hEv with ⟨a, b, _, hunret, hnb⟩
    have hrv := hnb_rank a b v hnb
    have hrt : prodRank (pD L, pD L) = 2 * DParam L := by
      change DParam L + DParam L = 2 * DParam L; omega
    rcases hpath.crossing_cut hL hsupp (r := 2 * DParam L - 4) (by omega) (by omega) with
      ⟨s, s', hs, hs', hys, hup⟩
    have hsmem : s ∈ cs := hcs_cover s s' hs (by omega) hys
    have hmatch : matchesCrossing s a b := separation_of_prodUpPath hL hnb hs hup
    exact hunret s hsmem hmatch

/-! ## 2. Graph Homomorphism Pebbling Pushforward & Remark 1.3 (Unordered Subsets) -/

/-- Pushforward of a board along a function `f : V → W` over a finite graph `G`. -/
def pushBoard {V W : Type} [DecidableEq W] (G : Graph V) (f : V → W) (C : Board V) : Board W :=
  fun y => BipartiteBalance.total G.verts (fun x => if f x = y then C x else 0)

theorem pushBoard_mass {V W : Type} [DecidableEq W] (G : Graph V) (H : Graph W)
    (f : V → W) (C : Board V) :
    mass H (pushBoard G f C) = mass G C := by
  unfold mass pushBoard
  have hexch : ∀ {α β : Type} (l₁ : List α) (l₂ : List β) (g : α → β → Nat),
      BipartiteBalance.total l₁ (fun a => BipartiteBalance.total l₂ (fun b => g a b)) =
      BipartiteBalance.total l₂ (fun b => BipartiteBalance.total l₁ (fun a => g a b)) := by
    intro α β l₁ l₂ g
    induction l₁ with
    | nil =>
      rw [total_nil]; symm
      apply total_eq_zero_of_all_zero; intro _ _; rfl
    | cons a t ih =>
      rw [total_cons, ih, ← total_add_fn]
      apply total_congr; intro b _; rfl
  rw [hexch]
  apply total_congr
  intro x _
  have h1 : BipartiteBalance.total H.verts (fun y => if f x = y then C x else 0) =
      BipartiteBalance.total H.verts (fun y => if y = f x then C x else 0) := by
    apply total_congr; intro y _
    by_cases h : y = f x
    · subst h; simp
    · have h' : f x ≠ y := Ne.symm h; simp [h, h']
  rw [h1, total_ite_eq H.nodup (H.complete (f x)) (C x)]

theorem pushBoard_ge_point {V W : Type} [DecidableEq W] (G : Graph V) (f : V → W)
    (C : Board V) (x : V) :
    C x ≤ pushBoard G f C (f x) := by
  unfold pushBoard
  have h := single_le_total (G.complete x) (fun z => if f z = f x then C z else 0)
  simp only [ite_true] at h
  exact h

/-- A single legal pebbling step pushes forward along any graph homomorphism `f : G → H`. -/
theorem step_pushBoard {V W : Type} [DecidableEq V] [DecidableEq W]
    {G : Graph V} {H : Graph W} (f : V → W)
    (hhom : ∀ u v, G.adj u v → H.adj (f u) (f v))
    {C₁ C₂ : Board V} (hstep : Step G C₁ C₂) :
    Step H (pushBoard G f C₁) (pushBoard G f C₂) := by
  cases hstep with
  | move u v hadj hge hu hv hother =>
    have hfadj : H.adj (f u) (f v) := hhom u v hadj
    have hne_f : f u ≠ f v := fun h => H.irrefl (f u) (h ▸ hfadj)
    have hne_uv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
    have hge_f : 2 ≤ pushBoard G f C₁ (f u) := Nat.le_trans hge (pushBoard_ge_point G f C₁ u)
    refine Step.move (f u) (f v) hfadj hge_f ?_ ?_ ?_
    · -- at `f u`: decreases by 2
      unfold pushBoard
      have hsplit : ∀ l : List V, l.Nodup → u ∈ l →
          BipartiteBalance.total l (fun x => if f x = f u then C₂ x else 0) + 2 =
          BipartiteBalance.total l (fun x => if f x = f u then C₁ x else 0) := by
        intro l hnd hul
        induction l with
        | nil => cases hul
        | cons a t ih =>
          rw [List.nodup_cons] at hnd
          rw [total_cons, total_cons]
          by_cases hau : a = u
          · subst hau
            have hrest : BipartiteBalance.total t (fun x => if f x = f a then C₂ x else 0) =
                BipartiteBalance.total t (fun x => if f x = f a then C₁ x else 0) := by
              apply total_congr; intro x hx
              have hxa : x ≠ a := fun h => hnd.1 (h ▸ hx)
              by_cases hfx : f x = f a
              · have hxv : x ≠ v := fun h => hne_f (h ▸ hfx).symm
                simp only [hfx, ite_true, hother x hxa hxv]
              · simp [hfx]
            rw [hrest]; simp only [ite_true]; omega
          · have hut : u ∈ t := by
              cases hul with
              | head => exact absurd rfl hau
              | tail _ hm => exact hm
            have hrec := ih hnd.2 hut
            by_cases hfa : f a = f u
            · have hav : a ≠ v := fun h => hne_f (h ▸ hfa).symm
              simp only [hfa, ite_true, hother a hau hav]; omega
            · simp only [hfa, ite_false, Nat.zero_add]; omega
      have h := hsplit G.verts G.nodup (G.complete u)
      omega
    · -- at `f v`: increases by 1
      unfold pushBoard
      have hsplit : ∀ l : List V, l.Nodup → v ∈ l →
          BipartiteBalance.total l (fun x => if f x = f v then C₂ x else 0) =
          BipartiteBalance.total l (fun x => if f x = f v then C₁ x else 0) + 1 := by
        intro l hnd hvl
        induction l with
        | nil => cases hvl
        | cons a t ih =>
          rw [List.nodup_cons] at hnd
          rw [total_cons, total_cons]
          by_cases hav : a = v
          · subst hav
            have hrest : BipartiteBalance.total t (fun x => if f x = f a then C₂ x else 0) =
                BipartiteBalance.total t (fun x => if f x = f a then C₁ x else 0) := by
              apply total_congr; intro x hx
              have hxa : x ≠ a := fun h => hnd.1 (h ▸ hx)
              by_cases hfx : f x = f a
              · have hxu : x ≠ u := fun h => hne_f (h ▸ hfx)
                simp only [hfx, ite_true, hother x hxu hxa]
              · simp [hfx]
            rw [hrest]; simp only [ite_true]; omega
          · have hvt : v ∈ t := by
              cases hvl with
              | head => exact absurd rfl hav
              | tail _ hm => exact hm
            have hrec := ih hnd.2 hvt
            by_cases hfa : f a = f v
            · have hau : a ≠ u := fun h => hne_f (h ▸ hfa)
              simp only [hfa, ite_true, hother a hau hav]; omega
            · simp only [hfa, ite_false, Nat.zero_add]; omega
      exact hsplit G.verts G.nodup (G.complete v)
    · -- at `w ≠ f u, f v`: unchanged
      intro w hwu hwv
      unfold pushBoard
      apply total_congr
      intro x _
      by_cases hfx : f x = w
      · have hxu : x ≠ u := fun h => hwu (h ▸ hfx).symm
        have hxv : x ≠ v := fun h => hwv (h ▸ hfx).symm
        simp only [hfx, ite_true, hother x hxu hxv]
      · simp [hfx]

theorem reach_pushBoard {V W : Type} [DecidableEq V] [DecidableEq W]
    {G : Graph V} {H : Graph W} (f : V → W)
    (hhom : ∀ u v, G.adj u v → H.adj (f u) (f v))
    {C₁ C₂ : Board V} (hr : Reach G C₁ C₂) :
    Reach H (pushBoard G f C₁) (pushBoard G f C₂) := by
  induction hr with
  | refl _ => exact Reach.refl _
  | step hs _ ih => exact Reach.step (step_pushBoard f hhom hs) ih

theorem pushBoard_comp_id {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : Graph V) (H : Graph W) (ι : V → W) (r : W → V)
    (hri : ∀ x, r (ι x) = x) (C : Board V) :
    pushBoard H r (pushBoard G ι C) = C := by
  funext v
  unfold pushBoard
  have hpush_if : BipartiteBalance.total H.verts (fun y => if r y = v then
      BipartiteBalance.total G.verts (fun x => if ι x = y then C x else 0) else 0) =
      BipartiteBalance.total H.verts (fun y => BipartiteBalance.total G.verts (fun x =>
        if r y = v then (if ι x = y then C x else 0) else 0)) := by
    apply total_congr; intro y _
    by_cases hy : r y = v
    · simp only [hy, ite_true]
    · simp only [hy, ite_false]; symm; apply total_zero
  have hexch : ∀ {α β : Type} (l₁ : List α) (l₂ : List β) (g : α → β → Nat),
      BipartiteBalance.total l₁ (fun a => BipartiteBalance.total l₂ (fun b => g a b)) =
      BipartiteBalance.total l₂ (fun b => BipartiteBalance.total l₁ (fun a => g a b)) := by
    intro α β l₁ l₂ g
    induction l₁ with
    | nil => rw [total_nil]; symm; apply total_eq_zero_of_all_zero; intro _ _; rfl
    | cons a t ih => rw [total_cons, ih, ← total_add_fn]; apply total_congr; intro b _; rfl
  rw [hpush_if, hexch]
  have h1 : BipartiteBalance.total G.verts (fun x =>
      BipartiteBalance.total H.verts (fun y => if r y = v then (if ι x = y then C x else 0) else 0)) =
      BipartiteBalance.total G.verts (fun x => if x = v then C x else 0) := by
    apply total_congr
    intro x _
    have hinner : BipartiteBalance.total H.verts (fun y => if r y = v then (if ι x = y then C x else 0) else 0) =
        BipartiteBalance.total H.verts (fun y => if y = ι x then (if x = v then C x else 0) else 0) := by
      apply total_congr; intro y _
      by_cases hy : y = ι x
      · subst hy
        rw [hri x]
        by_cases hxv : x = v <;> simp [hxv]
      · have hy' : ι x ≠ y := Ne.symm hy
        simp [hy, hy']
    rw [hinner, total_ite_eq H.nodup (H.complete (ι x))]
  rw [h1]
  have h2 : BipartiteBalance.total G.verts (fun x => if x = v then C x else 0) =
      BipartiteBalance.total G.verts (fun x => if x = v then C v else 0) := by
    apply total_congr; intro x _
    by_cases h : x = v
    · subst h; simp
    · simp [h]
  rw [h2, total_ite_eq G.nodup (G.complete v) (C v)]

/-- Linear code for `Letter L` inside `Nat`: `cls * 2^L + idx` (strictly injective). -/
def letterCode {L : Nat} (a : Letter L) : Nat :=
  a.cls.val * 2 ^ L + a.idx.val

theorem letterCode_inj {L : Nat} {a b : Letter L} (h : letterCode a = letterCode b) : a = b := by
  unfold letterCode at h
  have h1 : a.idx.val < 2 ^ L := Nat.lt_of_lt_of_le a.idx.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt a.cls.isLt))
  have h2 : b.idx.val < 2 ^ L := Nat.lt_of_lt_of_le b.idx.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt b.cls.isLt))
  have hpos : 0 < 2 ^ L := two_pow_pos L
  have hcls_val : a.cls.val = b.cls.val := by
    have ha := Nat.div_eq_of_lt h1
    have hb := Nat.div_eq_of_lt h2
    have hq := congrArg (· / 2 ^ L) h
    rw [Nat.mul_comm a.cls.val (2 ^ L), Nat.mul_comm b.cls.val (2 ^ L),
        Nat.mul_add_div hpos, Nat.mul_add_div hpos, ha, hb] at hq
    omega
  cases a with
  | mk ac ai =>
    cases b with
    | mk bc bi =>
      simp only at hcls_val h
      have hce : ac = bc := Fin.ext hcls_val
      subst hce
      have hie : ai = bi := Fin.ext (by omega)
      subst hie; rfl

/-- Strict code-order predicate on lists of letters (canonical unordered subsets). -/
def StrictSorted {L : Nat} : List (Letter L) → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (letterCode a < letterCode b) && StrictSorted (b :: t)

theorem strictSorted_nodup {L : Nat} : ∀ (xs : List (Letter L)), StrictSorted xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => by simp
  | a :: b :: t, h => by
    simp only [StrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have htail := strictSorted_nodup (b :: t) h.2
    rw [List.nodup_cons]
    refine ⟨?_, htail⟩
    have hgt : ∀ (ys : List (Letter L)) (u : Letter L), StrictSorted (u :: ys) = true →
        ∀ x ∈ ys, letterCode u < letterCode x := by
      intro ys
      induction ys with
      | nil => intro _ _ x hx; cases hx
      | cons y zs ih =>
        intro u hsu x hx
        simp only [StrictSorted, Bool.and_eq_true, decide_eq_true_eq] at hsu
        cases hx with
        | head => exact hsu.1
        | tail _ hmem => exact Nat.lt_trans hsu.1 (ih y hsu.2 x hmem)
    intro hmem
    have hlt := hgt (b :: t) a (by simp [StrictSorted, h.1, h.2]) a hmem
    omega

/-- Insertion into a strictly sorted list (idempotent on duplicates). -/
def insertSorted {L : Nat} (a : Letter L) : List (Letter L) → List (Letter L)
  | [] => [a]
  | b :: t =>
    if letterCode a < letterCode b then a :: b :: t
    else if letterCode a = letterCode b then b :: t
    else b :: insertSorted a t

theorem mem_insertSorted {L : Nat} (a x : Letter L) :
    ∀ xs : List (Letter L), x ∈ insertSorted a xs ↔ x = a ∨ x ∈ xs
  | [] => by simp [insertSorted]
  | b :: t => by
    unfold insertSorted
    by_cases hlt : letterCode a < letterCode b
    · simp only [hlt, ite_true, List.mem_cons]
    · simp only [hlt, ite_false]
      by_cases heq : letterCode a = letterCode b
      · have hab : a = b := letterCode_inj heq
        subst hab
        simp only [ite_true, List.mem_cons]
        constructor
        · intro h; exact Or.inr h
        · rintro (rfl | h)
          · exact Or.inl rfl
          · exact h
      · simp only [heq, ite_false, List.mem_cons, mem_insertSorted a x t]
        constructor
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)

theorem insertSorted_strictSorted {L : Nat} (a : Letter L) :
    ∀ xs : List (Letter L), StrictSorted xs = true → StrictSorted (insertSorted a xs) = true
  | [], _ => rfl
  | [b], _ => by
    unfold insertSorted
    by_cases h1 : letterCode a < letterCode b
    · simp [h1, StrictSorted]
    · by_cases h2 : letterCode a = letterCode b
      · simp [h2, StrictSorted]
      · simp only [h1, h2, ite_false, insertSorted, StrictSorted, Bool.and_true, decide_eq_true_eq]
        omega
  | b :: c :: t, h => by
    simp only [StrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    unfold insertSorted
    by_cases h1 : letterCode a < letterCode b
    · simp [h1, StrictSorted, h.1, h.2]
    · by_cases h2 : letterCode a = letterCode b
      · simp [h2, StrictSorted, h.1, h.2]
      · simp only [h1, h2, ite_false]
        have hba : letterCode b < letterCode a := by omega
        have hrec := insertSorted_strictSorted a (c :: t) h.2
        cases hres : insertSorted a (c :: t) with
        | nil =>
          have := (mem_insertSorted a a (c :: t)).mpr (Or.inl rfl)
          rw [hres] at this; cases this
        | cons d ds =>
          rw [hres] at hrec
          simp only [StrictSorted, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨?_, hrec⟩
          have hd : d = a ∨ d ∈ c :: t := (mem_insertSorted a d (c :: t)).mp (hres ▸ List.Mem.head ds)
          rcases hd with rfl | hdc
          · exact hba
          · cases hdc with
            | head => exact h.1
            | tail _ hdt =>
              have hgt : ∀ (ys : List (Letter L)) (u : Letter L), StrictSorted (u :: ys) = true →
                  ∀ x ∈ ys, letterCode u < letterCode x := by
                intro ys; induction ys with
                | nil => intro _ _ x hx; cases hx
                | cons y zs ih =>
                  intro u hsu x hx
                  simp only [StrictSorted, Bool.and_eq_true, decide_eq_true_eq] at hsu
                  cases hx with
                  | head => exact hsu.1
                  | tail _ hm => exact Nat.lt_trans hsu.1 (ih y hsu.2 x hm)
              exact Nat.lt_trans h.1 (hgt t c h.2 d hdt)

theorem insertSorted_isInsert {L : Nat} (a : Letter L) :
    ∀ xs : List (Letter L), a ∉ xs → IsInsert xs (insertSorted a xs)
  | [], _ => ⟨[], [], a, rfl, rfl⟩
  | b :: t, hnot => by
    unfold insertSorted
    have hab : a ≠ b := fun h => hnot (h ▸ List.Mem.head t)
    have hcode : letterCode a ≠ letterCode b := fun h => hab (letterCode_inj h)
    by_cases hlt : letterCode a < letterCode b
    · simp only [hlt, ite_true]
      exact ⟨[], b :: t, a, rfl, rfl⟩
    · simp only [hlt, hcode, ite_false]
      rcases insertSorted_isInsert a t (fun hm => hnot (List.Mem.tail b hm)) with ⟨pre, post, x, h1, h2⟩
      exact ⟨b :: pre, post, x, by simp [h1], by simp [h2]⟩

theorem insertSorted_comm {L : Nat} (a b : Letter L) :
    ∀ xs : List (Letter L), insertSorted a (insertSorted b xs) = insertSorted b (insertSorted a xs)
  | [] => by
    unfold insertSorted
    by_cases h1 : letterCode a < letterCode b
    · have h2 : ¬ letterCode b < letterCode a := by omega
      have h3 : letterCode b ≠ letterCode a := by omega
      simp [h1, h2, h3, insertSorted]
    · by_cases h2 : letterCode a = letterCode b
      · have hab : a = b := letterCode_inj h2
        subst hab; rfl
      · have h3 : letterCode b < letterCode a := by omega
        simp [h1, h2, h3, insertSorted]
  | c :: t => by
    unfold insertSorted
    by_cases hbc : letterCode b < letterCode c
    · by_cases hac : letterCode a < letterCode c
      · by_cases hab : letterCode a < letterCode b
        · have hba : ¬ letterCode b < letterCode a := by omega
          have hba2 : letterCode b ≠ letterCode a := by omega
          simp [hbc, hac, hab, hba, hba2, insertSorted]
        · by_cases hab2 : letterCode a = letterCode b
          · have heq : a = b := letterCode_inj hab2; subst heq; rfl
          · have hba : letterCode b < letterCode a := by omega
            simp [hbc, hac, hab, hab2, hba, insertSorted]
      · by_cases hac2 : letterCode a = letterCode c
        · have heq : a = c := letterCode_inj hac2; subst heq
          have hba : ¬ letterCode a < letterCode b := by omega
          have hba2 : letterCode a ≠ letterCode b := by omega
          simp [hbc, hba, hba2, insertSorted]
        · have hba : ¬ letterCode a < letterCode b := by omega
          have hba2 : letterCode a ≠ letterCode b := by omega
          simp [hbc, hac, hac2, hba, hba2, insertSorted]
    · by_cases hbc2 : letterCode b = letterCode c
      · have heq : b = c := letterCode_inj hbc2; subst heq
        by_cases hac : letterCode a < letterCode b
        · have hba : ¬ letterCode b < letterCode a := by omega
          have hba2 : letterCode b ≠ letterCode a := by omega
          simp [hac, hba, hba2, insertSorted]
        · by_cases hac2 : letterCode a = letterCode b
          · have heq2 : a = b := letterCode_inj hac2; subst heq2; rfl
          · simp [hac, hac2, insertSorted]
      · by_cases hac : letterCode a < letterCode c
        · have hab : letterCode a < letterCode b := by omega
          have hba : ¬ letterCode b < letterCode a := by omega
          have hba2 : letterCode b ≠ letterCode a := by omega
          simp [hbc, hbc2, hac, hba, hba2, insertSorted]
        · by_cases hac2 : letterCode a = letterCode c
          · have heq : a = c := letterCode_inj hac2; subst heq
            simp [hbc, hbc2, insertSorted]
          · simp [hbc, hbc2, hac, hac2, insertSorted, insertSorted_comm a b t]

def sortLetters {L : Nat} : List (Letter L) → List (Letter L)
  | [] => []
  | a :: t => insertSorted a (sortLetters t)

theorem mem_sortLetters {L : Nat} (x : Letter L) : ∀ xs : List (Letter L), x ∈ sortLetters xs ↔ x ∈ xs
  | [] => by simp [sortLetters]
  | a :: t => by simp [sortLetters, mem_insertSorted, mem_sortLetters x t]

theorem sortLetters_strictSorted {L : Nat} : ∀ xs : List (Letter L), StrictSorted (sortLetters xs) = true
  | [] => rfl
  | a :: t => insertSorted_strictSorted a (sortLetters t) (sortLetters_strictSorted t)

theorem sortLetters_of_strictSorted {L : Nat} : ∀ xs : List (Letter L), StrictSorted xs = true → sortLetters xs = xs
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: t, h => by
    simp only [StrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := sortLetters_of_strictSorted (b :: t) h.2
    change insertSorted a (sortLetters (b :: t)) = a :: b :: t
    rw [ih]
    simp only [insertSorted, h.1, ite_true]

theorem sortLetters_length_of_nodup {L : Nat} : ∀ xs : List (Letter L), xs.Nodup → (sortLetters xs).length = xs.length
  | [], _ => rfl
  | a :: t, h => by
    rw [List.nodup_cons] at h
    have hnot : a ∉ sortLetters t := fun hm => h.1 ((mem_sortLetters a t).mp hm)
    have hins := insertSorted_isInsert a (sortLetters t) hnot
    simp only [sortLetters, hins.length_eq, sortLetters_length_of_nodup t h.2, List.length_cons]

theorem sortLetters_isInsert {L : Nat} {xs ys : List (Letter L)}
    (hnd : ys.Nodup) (hins : IsInsert xs ys) :
    IsInsert (sortLetters xs) (sortLetters ys) := by
  rcases hins with ⟨pre, post, a, rfl, rfl⟩
  have hcomm : ∀ (p q : List (Letter L)), sortLetters (p ++ a :: q) = insertSorted a (sortLetters (p ++ q)) := by
    intro p q
    induction p with
    | nil => rfl
    | cons x ps ih =>
      simp only [List.cons_append, sortLetters, ih, insertSorted_comm]
  rw [hcomm pre post]
  have ha_not : a ∉ sortLetters (pre ++ post) := by
    rw [mem_sortLetters]
    intro hm
    rw [List.nodup_append] at hnd
    rcases List.mem_append.mp hm with h1 | h2
    · exact hnd.2.2 a h1 a (List.Mem.head post) rfl
    · exact (List.nodup_cons.mp hnd.2.1).1 h2
  exact insertSorted_isInsert a (sortLetters (pre ++ post)) ha_not

theorem sortLetters_durNum {L : Nat} (xs : List (Letter L)) (hnd : xs.Nodup) :
    wordDurNum (sortLetters xs) = wordDurNum xs := by
  have haux : ∀ (ys zs : List (Letter L)), ys.Nodup → zs.Nodup →
      (∀ x, x ∈ ys ↔ x ∈ zs) → BipartiteBalance.total ys durNum = BipartiteBalance.total zs durNum := by
    intro ys
    induction ys with
    | nil =>
      intro zs _ _ heq
      cases zs with
      | nil => rfl
      | cons z _ => exact absurd ((heq z).mpr (List.Mem.head _)) (by simp)
    | cons y t ih =>
      intro zs hny hnz heq
      rw [List.nodup_cons] at hny
      have hyz : y ∈ zs := (heq y).mp (List.Mem.head t)
      have hsplit : ∀ (l : List (Letter L)), l.Nodup → y ∈ l →
          ∃ l', l'.Nodup ∧ (∀ x, x ∈ l' ↔ x ∈ l ∧ x ≠ y) ∧
            BipartiteBalance.total l durNum = durNum y + BipartiteBalance.total l' durNum := by
        intro l hnl hyl
        induction l with
        | nil => cases hyl
        | cons u rest ihr =>
          rw [List.nodup_cons] at hnl
          by_cases huy : u = y
          · subst huy
            refine ⟨rest, hnl.2, ?_, rfl⟩
            intro x; constructor
            · intro hx; exact ⟨List.Mem.tail u hx, fun h => hnl.1 (h ▸ hx)⟩
            · rintro ⟨hx, hne⟩
              cases hx with
              | head => exact absurd rfl hne
              | tail _ hm => exact hm
          · have hyr : y ∈ rest := by
              cases hyl with
              | head => exact absurd rfl huy
              | tail _ hm => exact hm
            rcases ihr hnl.2 hyr with ⟨r', hnr', hmr', hsum⟩
            refine ⟨u :: r', List.nodup_cons.mpr ⟨fun hm => hnl.1 ((hmr' u).mp hm).1, hnr'⟩, ?_, ?_⟩
            · intro x; simp only [List.mem_cons, hmr' x]
              constructor
              · rintro (rfl | ⟨hx, hne⟩)
                · exact ⟨Or.inl rfl, huy⟩
                · exact ⟨Or.inr hx, hne⟩
              · rintro ⟨rfl | hx, hne⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hx, hne⟩
            · rw [total_cons, total_cons, hsum]; omega
      rcases hsplit zs hnz hyz with ⟨zs', hnz', hmz', hsum⟩
      rw [total_cons, hsum]
      congr 1
      apply ih zs' hny.2 hnz'
      intro x
      rw [hmz' x, ← heq x]
      constructor
      · intro hx; exact ⟨List.Mem.tail y hx, fun h => hny.1 (h ▸ hx)⟩
      · rintro ⟨hx, hne⟩
        cases hx with
        | head => exact absurd rfl hne
        | tail _ hm => exact hm
  exact haux (sortLetters xs) xs (strictSorted_nodup _ (sortLetters_strictSorted xs)) hnd
    (fun x => mem_sortLetters x xs)

/-- Canonical unordered-subset word: a `Word L` whose letters are strictly sorted by `letterCode`. -/
structure UnordWord (L : Nat) where
  word : Word L
  sorted : StrictSorted word.letters = true
  deriving DecidableEq

def sortWord {L : Nat} (w : Word L) : UnordWord L where
  word := {
    letters := sortLetters w.letters
    ne_nil := by
      intro h
      cases hl : w.letters with
      | nil => exact w.ne_nil hl
      | cons a t =>
        have hm := (mem_sortLetters a w.letters).mpr (hl ▸ List.Mem.head t)
        rw [h] at hm; cases hm
    nodup := strictSorted_nodup _ (sortLetters_strictSorted w.letters)
    dur_le := by rw [sortLetters_durNum w.letters w.nodup]; exact w.dur_le
  }
  sorted := sortLetters_strictSorted w.letters

theorem sortWord_length {L : Nat} (w : Word L) : (sortWord w).word.letters.length = w.letters.length :=
  sortLetters_length_of_nodup w.letters w.nodup

theorem sortWord_of_unord {L : Nat} (u : UnordWord L) : sortWord u.word = u := by
  cases u with
  | mk w hs =>
    unfold sortWord
    congr 1
    exact Word.ext (sortLetters_of_strictSorted w.letters hs)

/-- All sublists of a list, length `2^(xs.length)`. -/
def allSublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: t => allSublists t ++ (allSublists t).map (a :: ·)

theorem allSublists_length {α : Type} (xs : List α) : (allSublists xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [allSublists, List.length_append, List.length_map, List.length_cons, ih, Nat.pow_succ]
    omega

theorem allSublists_nodup {α : Type} : ∀ xs : List α, xs.Nodup → (allSublists xs).Nodup
  | [], _ => by simp [allSublists]
  | a :: t, h => by
    rw [List.nodup_cons] at h
    simp only [allSublists]
    rw [List.nodup_append]
    refine ⟨allSublists_nodup t h.2,
      nodup_map_inj (fun x y hxy => (List.cons.inj hxy).2) (allSublists_nodup t h.2), ?_⟩
    intro x hx y hy hxy
    subst hxy
    rw [List.mem_map] at hy
    rcases hy with ⟨z, _, rfl⟩
    have hsub : ∀ (ls : List α) (ys : List α), ys ∈ allSublists ls → ∀ v ∈ ys, v ∈ ls := by
      intro ls; induction ls with
      | nil => intro ys hys v hv; simp [allSublists] at hys; subst hys; cases hv
      | cons b bs ih =>
        intro ys hys v hv
        simp only [allSublists, List.mem_append, List.mem_map] at hys
        rcases hys with h1 | ⟨zs, hzs, rfl⟩
        · exact List.Mem.tail b (ih ys h1 v hv)
        · cases hv with
          | head => exact List.Mem.head bs
          | tail _ hm => exact List.Mem.tail b (ih zs hzs v hm)
    exact h.1 (hsub t (a :: z) hx a (List.Mem.head z))

theorem mem_allSublists_of_strictSorted {L : Nat} :
    ∀ (base xs : List (Letter L)), StrictSorted base = true → StrictSorted xs = true →
      (∀ a ∈ xs, a ∈ base) → xs ∈ allSublists base
  | [], [], _, _, _ => by simp [allSublists]
  | [], a :: _, _, _, hsub => by cases hsub a (List.Mem.head _)
  | b :: bs, [], _, _, _ => by
    simp only [allSublists, List.mem_append]
    left
    have hsb : StrictSorted bs = true := by
      cases bs with
      | nil => rfl
      | cons c cs => exact (Bool.and_eq_true _ _ |>.mp ‹_›).2
    exact mem_allSublists_of_strictSorted bs [] hsb rfl (fun _ h => by cases h)
  | b :: bs, a :: xs, hsb, hsx, hsub => by
    have hsb_tail : StrictSorted bs = true := by
      cases bs with
      | nil => rfl
      | cons c cs => exact (Bool.and_eq_true _ _ |>.mp hsb).2
    have hgt_all : ∀ (u : Letter L) (ys : List (Letter L)), StrictSorted (u :: ys) = true →
        ∀ z ∈ ys, letterCode u < letterCode z := by
      intro u ys; induction ys generalizing u with
      | nil => intro _ z hz; cases hz
      | cons y zs ih =>
        intro hs z hz
        simp only [StrictSorted, Bool.and_eq_true, decide_eq_true_eq] at hs
        cases hz with
        | head => exact hs.1
        | tail _ hm => exact Nat.lt_trans hs.1 (ih y hs.2 z hm)
    simp only [allSublists, List.mem_append, List.mem_map]
    by_cases hab : a = b
    · subst hab
      right
      refine ⟨xs, ?_, rfl⟩
      have hsx_tail : StrictSorted xs = true := by
        cases xs with
        | nil => rfl
        | cons c cs => exact (Bool.and_eq_true _ _ |>.mp hsx).2
      apply mem_allSublists_of_strictSorted bs xs hsb_tail hsx_tail
      intro z hz
      have hmem := hsub z (List.Mem.tail a hz)
      cases hmem with
      | head =>
        have hlt := hgt_all a xs hsx a hz
        omega
      | tail _ hm => exact hm
    · left
      apply mem_allSublists_of_strictSorted bs (a :: xs) hsb_tail hsx
      intro z hz
      have hmem := hsub z hz
      cases hmem with
      | head =>
        cases hz with
        | head => exact absurd rfl hab
        | tail _ hm =>
          have h1 := hgt_all a xs hsx b hm
          have ha_bs : a ∈ bs := by
            cases hsub a (List.Mem.head xs) with
            | head => exact absurd rfl hab
            | tail _ h' => exact h'
          have h2 := hgt_all b bs hsb a ha_bs
          omega
      | tail _ hm => exact hm

/-- Sorted canonical alphabet enumeration of length `m = 2^L - 1`. -/
def sortedAlphabet (L : Nat) : List (Letter L) := sortLetters (allLetters L)

theorem sortedAlphabet_length (L : Nat) : (sortedAlphabet L).length = mParam L := by
  unfold sortedAlphabet
  rw [sortLetters_length_of_nodup _ (allLetters_nodup L), allLetters_length]

/-- All valid unordered words over `Sigma`, built from nonempty sublists of `sortedAlphabet L`. -/
def mkUnordWordOpt {L : Nat} (xs : List (Letter L)) : Option (UnordWord L) :=
  if hne : xs ≠ [] then
    if hss : StrictSorted xs = true then
      if hdur : wordDurNum xs ≤ BParam L then
        some ⟨⟨xs, hne, strictSorted_nodup xs hss, hdur⟩, hss⟩
      else none
    else none
  else none

def allUnordWords (L : Nat) : List (UnordWord L) :=
  (allSublists (sortedAlphabet L)).filterMap mkUnordWordOpt

theorem mem_allUnordWords {L : Nat} (u : UnordWord L) : u ∈ allUnordWords L := by
  unfold allUnordWords
  rw [List.mem_filterMap]
  refine ⟨u.word.letters, ?_, ?_⟩
  · exact mem_allSublists_of_strictSorted (sortedAlphabet L) u.word.letters
      (sortLetters_strictSorted _) u.sorted
      (fun a _ => (mem_sortLetters a (allLetters L)).mpr (mem_allLetters a))
  · unfold mkUnordWordOpt
    split
    · split
      · split
        · rfl
        · exact absurd u.word.dur_le ‹_›
      · exact absurd u.sorted ‹_›
    · exact absurd u.word.ne_nil ‹_›

theorem allUnordWords_nodup (L : Nat) : (allUnordWords L).Nodup := by
  unfold allUnordWords
  have haux : ∀ ls : List (List (Letter L)), ls.Nodup → (ls.filterMap mkUnordWordOpt).Nodup := by
    intro ls hnd
    induction ls with
    | nil => simp
    | cons x t ih =>
      rw [List.nodup_cons] at hnd
      rw [List.filterMap_cons]
      cases hopt : mkUnordWordOpt x with
      | none => exact ih hnd.2
      | some u =>
        rw [List.nodup_cons]
        refine ⟨?_, ih hnd.2⟩
        intro hm
        rw [List.mem_filterMap] at hm
        rcases hm with ⟨y, hy, hyu⟩
        have hxeq : x = u.word.letters := by
          unfold mkUnordWordOpt at hopt
          split at hopt
          · split at hopt
            · split at hopt
              · cases hopt; rfl
              · cases hopt
            · cases hopt
          · cases hopt
        have hyeq : y = u.word.letters := by
          unfold mkUnordWordOpt at hyu
          split at hyu
          · split at hyu
            · split at hyu
              · cases hyu; rfl
              · cases hyu
            · cases hyu
          · cases hyu
        exact hnd.1 (hxeq.trans hyeq.symm ▸ hy)
  exact haux _ (allSublists_nodup _ (strictSorted_nodup _ (sortLetters_strictSorted _)))

/-- Remark 1.3 (`rem:word-order`): exact `< 2^m` bound on the number of unordered nonempty
    valid words (strictly `< 2^m` because the empty subset is excluded). -/
theorem allUnordWords_length_lt_two_pow (L : Nat) :
    (allUnordWords L).length < 2 ^ mParam L := by
  unfold allUnordWords
  have hnil_mem : ([] : List (Letter L)) ∈ allSublists (sortedAlphabet L) :=
    mem_allSublists_of_strictSorted _ [] (sortLetters_strictSorted _) rfl (fun _ h => by cases h)
  have hlt : ∀ ls : List (List (Letter L)), ([] : List (Letter L)) ∈ ls →
      (ls.filterMap mkUnordWordOpt).length < ls.length := by
    intro ls hm
    induction ls with
    | nil => cases hm
    | cons x t ih =>
      rw [List.filterMap_cons, List.length_cons]
      have hle_t : ∀ ys : List (List (Letter L)), (ys.filterMap mkUnordWordOpt).length ≤ ys.length := by
        intro ys; induction ys with
        | nil => exact Nat.le_refl 0
        | cons z zs ihz =>
          rw [List.filterMap_cons, List.length_cons]
          cases mkUnordWordOpt z <;> simp <;> omega
      cases hm with
      | head =>
        have hnone : mkUnordWordOpt ([] : List (Letter L)) = none := rfl
        rw [hnone]
        have := hle_t t
        simp only []
        omega
      | tail _ hmt =>
        have := ih hmt
        cases mkUnordWordOpt x with
        | none => simp only []; omega
        | some _ => simp only [List.length_cons]; omega
  have h1 := hlt (allSublists (sortedAlphabet L)) hnil_mem
  rw [allSublists_length, sortedAlphabet_length] at h1
  exact h1

/-- Unordered-subset vertex type `JUnordVert L`. -/
inductive JUnordVert (L : Nat) where
  | spine (j : Nat) (hj : j ≤ DParam L) : JUnordVert L
  | word (j : Nat) (hj7 : 7 ≤ j) (hjD : j ≤ DParam L - 1) (u : UnordWord L)
      (hlen : u.word.letters.length ≤ max 1 (j / hParam L)) : JUnordVert L

instance (L : Nat) : DecidableEq (JUnordVert L)
  | .spine j₁ _, .spine j₂ _ =>
    if h : j₁ = j₂ then isTrue (by subst h; rfl)
    else isFalse (fun heq => h (by cases heq; rfl))
  | .word j₁ _ _ u₁ _, .word j₂ _ _ u₂ _ =>
    if h : j₁ = j₂ ∧ u₁ = u₂ then
      isTrue (by rcases h with ⟨rfl, rfl⟩; rfl)
    else
      isFalse (fun heq => h (by cases heq; exact ⟨rfl, rfl⟩))
  | .spine _ _, .word _ _ _ _ _ => isFalse (fun h => by cases h)
  | .word _ _ _ _ _, .spine _ _ => isFalse (fun h => by cases h)

def JUnordVert.rank {L : Nat} : JUnordVert L → Nat
  | .spine j _ => j
  | .word j _ _ _ _ => j

/-- Canonical inclusion `ι : JUnordVert L ↪ JVert L` and retraction `r : JVert L → JUnordVert L`. -/
def unordToOrd {L : Nat} : JUnordVert L → JVert L
  | .spine j hj => .spine j hj
  | .word j hj7 hjD u hlen => .word j hj7 hjD u.word hlen

def ordToUnord {L : Nat} : JVert L → JUnordVert L
  | .spine j hj => .spine j hj
  | .word j hj7 hjD w hlen => .word j hj7 hjD (sortWord w) (by rw [sortWord_length]; exact hlen)

theorem ordToUnord_unordToOrd {L : Nat} (v : JUnordVert L) : ordToUnord (unordToOrd v) = v := by
  cases v with
  | spine j hj => rfl
  | word j hj7 hjD u hlen =>
    simp only [unordToOrd, ordToUnord]
    have hs := sortWord_of_unord u
    congr 1

def unordWordsAtRank {L : Nat} (j : Nat) (hj7 : 7 ≤ j) (hjD : j ≤ DParam L - 1) :
    List (UnordWord L) → List (JUnordVert L)
  | [] => []
  | u :: rest =>
    if hlen : u.word.letters.length ≤ max 1 (j / hParam L) then
      JUnordVert.word j hj7 hjD u hlen :: unordWordsAtRank j hj7 hjD rest
    else
      unordWordsAtRank j hj7 hjD rest

def allJUnordVerts (L : Nat) : List (JUnordVert L) :=
  (finList (DParam L + 1)).map (fun j => JUnordVert.spine j.val (by omega)) ++
  (finList (DParam L)).flatMap (fun j =>
    if hj7 : 7 ≤ j.val then
      unordWordsAtRank j.val hj7 (by have := j.isLt; omega) (allUnordWords L)
    else [])

theorem unordToOrd_inj {L : Nat} {u v : JUnordVert L} (h : unordToOrd u = unordToOrd v) : u = v := by
  have := congrArg ordToUnord h
  rw [ordToUnord_unordToOrd, ordToUnord_unordToOrd] at this
  exact this

/-- Adjacency of the unordered-subset graph `JUnord L hL` (induced subgraph of `JGraph L hL`). -/
def JUnordAdj (L : Nat) (u v : JUnordVert L) : Prop :=
  JAdj L (unordToOrd u) (unordToOrd v)

theorem ordToUnord_hom {L : Nat} {u v : JVert L} (h : JAdj L u v) :
    JUnordAdj L (ordToUnord u) (ordToUnord v) := by
  have hup : ∀ {x y : JVert L}, JUp L x y → JUp L (unordToOrd (ordToUnord x)) (unordToOrd (ordToUnord y)) := by
    intro x y hxy
    cases hxy with
    | spine_step j hj => exact JUp.spine_step j hj
    | spine_to_word j hj7 hjD hj8 w hlen =>
      exact JUp.spine_to_word j hj7 hjD hj8 (sortWord w).word (by rw [sortWord_length]; exact hlen)
    | word_to_top hj7 hjD w hlen =>
      exact JUp.word_to_top hj7 hjD (sortWord w).word (by rw [sortWord_length]; exact hlen)
    | word_repeat j hj7 hjD w hlen1 hlen2 =>
      exact JUp.word_repeat j hj7 hjD (sortWord w).word (by rw [sortWord_length]; exact hlen1)
        (by rw [sortWord_length]; exact hlen2)
    | word_insert j hj7 hjD w1 w2 hlen1 hlen2 hins =>
      exact JUp.word_insert j hj7 hjD (sortWord w1).word (sortWord w2).word
        (by rw [sortWord_length]; exact hlen1) (by rw [sortWord_length]; exact hlen2)
        (sortLetters_isInsert w2.nodup hins)
  rcases h with h1 | h2
  · exact Or.inl (hup h1)
  · exact Or.inr (hup h2)

theorem allJUnordVerts_nodup (L : Nat) : (allJUnordVerts L).Nodup := by
  have hmem_at : ∀ j hj7 hjD (us : List (UnordWord L)) v,
      v ∈ unordWordsAtRank j hj7 hjD us ↔
      ∃ (u : UnordWord L) (hlen : u.word.letters.length ≤ max 1 (j / hParam L)),
        u ∈ us ∧ v = JUnordVert.word j hj7 hjD u hlen := by
    intro j hj7 hjD us v
    induction us with
    | nil => simp [unordWordsAtRank]
    | cons u rest ih =>
      simp only [unordWordsAtRank]
      split
      · simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨u', h', hu', rfl⟩)
          · exact ⟨u, ‹_›, Or.inl rfl, rfl⟩
          · exact ⟨u', h', Or.inr hu', rfl⟩
        · rintro ⟨u', h', rfl | hu', rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨u', h', hu', rfl⟩
      · rw [ih]
        constructor
        · rintro ⟨u', h', hu', rfl⟩; exact ⟨u', h', List.Mem.tail u hu', rfl⟩
        · rintro ⟨u', h', hu', rfl⟩
          cases hu' with
          | head => exact absurd h' ‹_›
          | tail _ hm => exact ⟨u', h', hm, rfl⟩
  have hat_nd : ∀ j hj7 hjD (us : List (UnordWord L)), us.Nodup → (unordWordsAtRank j hj7 hjD us).Nodup := by
    intro j hj7 hjD us hnd
    induction us with
    | nil => simp [unordWordsAtRank]
    | cons u rest ih =>
      rw [List.nodup_cons] at hnd
      simp only [unordWordsAtRank]
      split
      · rw [List.nodup_cons]
        refine ⟨?_, ih hnd.2⟩
        intro hm
        rcases (hmem_at j hj7 hjD rest _).mp hm with ⟨u', _, hu', heq⟩
        cases heq; exact hnd.1 hu'
      · exact ih hnd.2
  unfold allJUnordVerts
  rw [List.nodup_append]
  refine ⟨nodup_map_inj (f := fun j : Fin (DParam L + 1) => JUnordVert.spine j.val (by omega))
    (fun a b hab => Fin.ext (congrArg JUnordVert.rank hab)) (finList_nodup _), ?_, ?_⟩
  · have haux : ∀ (js : List (Fin (DParam L))), js.Nodup →
        (js.flatMap (fun j =>
          if hj7 : 7 ≤ j.val then unordWordsAtRank j.val hj7 (by have := j.isLt; omega) (allUnordWords L)
          else [])).Nodup := by
      intro js hjs
      induction js with
      | nil => simp
      | cons j t ih =>
        rw [List.nodup_cons] at hjs
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih hjs.2, ?_⟩
        · split
          · exact hat_nd _ _ _ _ (allUnordWords_nodup L)
          · simp
        · intro x hx y hy hxy; subst hxy
          split at hx
          · rcases (hmem_at _ _ _ _ _).mp hx with ⟨_, _, _, rfl⟩
            rw [List.mem_flatMap] at hy
            rcases hy with ⟨j₂, hj₂, hmem⟩
            split at hmem
            · rcases (hmem_at _ _ _ _ _).mp hmem with ⟨_, _, _, heq⟩
              have hjeq : j₂ = j := Fin.ext (congrArg JUnordVert.rank heq).symm
              exact hjs.1 (hjeq ▸ hj₂)
            · cases hmem
          · cases hx
    exact haux (finList (DParam L)) (finList_nodup _)
  · intro x hx y hy hxy; subst hxy
    rw [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩
    rw [List.mem_flatMap] at hy; rcases hy with ⟨_, _, hmem⟩
    split at hmem
    · rcases (hmem_at _ _ _ _ _).mp hmem with ⟨_, _, _, heq⟩; cases heq
    · cases hmem

theorem mem_allJUnordVerts {L : Nat} (hL : 4 ≤ L) (v : JUnordVert L) : v ∈ allJUnordVerts L := by
  unfold allJUnordVerts
  rw [List.mem_append]
  cases v with
  | spine j hj =>
    left; rw [List.mem_map]; exact ⟨⟨j, by omega⟩, mem_finList _, rfl⟩
  | word j hj7 hjD u hlen =>
    right; rw [List.mem_flatMap]
    have hD := DParam_ge hL; have hh := hParam_ge hL
    refine ⟨⟨j, by omega⟩, mem_finList _, ?_⟩
    simp only [hj7, dite_true]
    have hmem : ∀ us : List (UnordWord L), u ∈ us →
        JUnordVert.word j hj7 hjD u hlen ∈ unordWordsAtRank j hj7 (by omega) us := by
      intro us hm; induction us with
      | nil => cases hm
      | cons a rest ih =>
        simp only [unordWordsAtRank]
        cases hm with
        | head => simp [hlen]
        | tail _ hmt =>
          split
          · exact List.Mem.tail _ (ih hmt)
          · exact ih hmt
    exact hmem (allUnordWords L) (mem_allUnordWords u)

/-- The unordered-subset bipartite graph `JUnord L hL` of Remark 1.3 (`rem:word-order`). -/
def JUnordGraph (L : Nat) (hL : 4 ≤ L) : Graph (JUnordVert L) where
  verts := allJUnordVerts L
  nodup := allJUnordVerts_nodup L
  complete := mem_allJUnordVerts hL
  adj := JUnordAdj L
  irrefl := fun v h => (JGraph L hL).irrefl (unordToOrd v) h
  symm := fun h => (JGraph L hL).symm h

theorem JUnordGraph_bipartite {L : Nat} (hL : 4 ≤ L) : Bipartite (JUnordGraph L hL) := by
  rcases JGraph_bipartite hL with ⟨col, hcol⟩
  exact ⟨fun v => col (unordToOrd v), fun u v h => hcol (unordToOrd u) (unordToOrd v) h⟩

theorem JUnordGraph_connected {L : Nat} (hL : 4 ≤ L) : Connected (JUnordGraph L hL) := by
  have hmap : ∀ {x y : JVert L}, Walk (JGraph L hL) x y →
      Walk (JUnordGraph L hL) (ordToUnord x) (ordToUnord y) := by
    intro x y hw
    induction hw with
    | refl _ => exact Walk.refl _
    | step hadj _ ih => exact Walk.step (ordToUnord_hom hadj) ih
  intro u v
  have hw := hmap (JGraph_connected hL (unordToOrd u) (unordToOrd v))
  rw [ordToUnord_unordToOrd, ordToUnord_unordToOrd] at hw
  exact hw

/-- Remark 1.3 (`rem:word-order`): vertex count bound for `JUnordGraph L hL` uses `2^m` instead of `m^(m+1)`. -/
theorem JUnordGraph_wordVerts_lt {L : Nat} (_hL : 4 ≤ L) :
    (allJUnordVerts L).length ≤ (DParam L + 1) + DParam L * 2 ^ mParam L := by
  unfold allJUnordVerts
  rw [List.length_append, List.length_map, finList_length]
  apply Nat.add_le_add_left
  rw [← total_const_one, total_flatMap]
  have hle_at : ∀ j hj7 hjD (us : List (UnordWord L)), (unordWordsAtRank j hj7 hjD us).length ≤ us.length := by
    intro j hj7 hjD us; induction us with
    | nil => exact Nat.le_refl 0
    | cons u rest ih =>
      simp only [unordWordsAtRank]
      split
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega
  have hle : BipartiteBalance.total (finList (DParam L)) (fun j =>
      BipartiteBalance.total (if hj7 : 7 ≤ j.val then unordWordsAtRank j.val hj7 (by have := j.isLt; omega) (allUnordWords L) else [])
        (fun _ => 1)) ≤
      BipartiteBalance.total (finList (DParam L)) (fun _ => 1 * 2 ^ mParam L) := by
    apply total_le_total
    intro j _
    rw [Nat.one_mul]
    split
    · rw [total_const_one]
      exact Nat.le_trans (hle_at _ _ _ _) (Nat.le_of_lt (allUnordWords_length_lt_two_pow L))
    · rw [total_nil]; exact Nat.zero_le _
  rw [total_scale_right, total_const_one, finList_length] at hle
  exact hle

/-- Exact factor price `π(JUnord L hL) = 2^D` via retraction `(unordToOrd, ordToUnord)`. -/
theorem JUnordGraph_exact_price {L : Nat} (hL : 4 ≤ L) :
    HasExactPrice (JUnordGraph L hL) (FParam L) := by
  have hfp := factor_exact_price hL
  refine ⟨hfp.1, ?_, ?_⟩
  · -- Upper price: lift to `JGraph`, solve there, retract back to `JUnordGraph`
    intro C t hmass
    let C_ord := pushBoard (JUnordGraph L hL) unordToOrd C
    have hm_ord : mass (JGraph L hL) C_ord = mass (JUnordGraph L hL) C :=
      pushBoard_mass (JUnordGraph L hL) (JGraph L hL) unordToOrd C
    rcases hfp.2.1 C_ord (unordToOrd t) (by omega) with ⟨E, hr, hEt⟩
    refine ⟨pushBoard (JGraph L hL) ordToUnord E, ?_, ?_⟩
    · have hr' := reach_pushBoard (G := JGraph L hL) (H := JUnordGraph L hL) ordToUnord
        (fun _ _ h => ordToUnord_hom h) hr
      rw [pushBoard_comp_id (JUnordGraph L hL) (JGraph L hL) unordToOrd ordToUnord ordToUnord_unordToOrd] at hr'
      exact hr'
    · have hge := pushBoard_ge_point (JGraph L hL) ordToUnord E (unordToOrd t)
      rw [ordToUnord_unordToOrd] at hge
      exact Nat.le_trans hEt hge
  · -- Lower price: `(2^D - 1) e_{p0}` fails `pD`
    let C : Board (JUnordVert L) := fun v => if v = JUnordVert.spine 0 (Nat.zero_le _) then FParam L - 1 else 0
    refine ⟨C, JUnordVert.spine (DParam L) (Nat.le_refl _), ?_, ?_⟩
    · have hm : mass (JUnordGraph L hL) C = FParam L - 1 :=
        total_ite_eq (JUnordGraph L hL).nodup ((JUnordGraph L hL).complete _) _
      have hpos : 1 ≤ FParam L := two_pow_pos _
      omega
    · rintro ⟨E, hr, hEt⟩
      have hr' := reach_pushBoard (G := JUnordGraph L hL) (H := JGraph L hL) unordToOrd
        (fun _ _ h => h) hr
      have hC_eq : pushBoard (JUnordGraph L hL) unordToOrd C =
          fun v => if v = p0 L then FParam L - 1 else 0 := by
        funext v
        unfold pushBoard C
        by_cases hv : v = p0 L
        · subst hv
          have hcongr : BipartiteBalance.total (JUnordGraph L hL).verts
              (fun x => if unordToOrd x = p0 L then (if x = JUnordVert.spine 0 (Nat.zero_le _) then FParam L - 1 else 0) else 0) =
              BipartiteBalance.total (JUnordGraph L hL).verts
              (fun x => if x = JUnordVert.spine 0 (Nat.zero_le _) then FParam L - 1 else 0) := by
            apply total_congr; intro x _
            by_cases hx : x = JUnordVert.spine 0 (Nat.zero_le _)
            · subst hx; simp [unordToOrd, p0]
            · simp [hx]
          rw [hcongr, total_ite_eq (JUnordGraph L hL).nodup ((JUnordGraph L hL).complete _)]
          simp
        · simp only [hv, ite_false]
          apply total_eq_zero_of_all_zero
          intro x _
          by_cases hx : x = JUnordVert.spine 0 (Nat.zero_le _)
          · subst hx
            have hne : unordToOrd (JUnordVert.spine 0 (Nat.zero_le _)) ≠ v := fun h => hv h.symm
            simp [hne]
          · simp [hx]
      rw [hC_eq] at hr'
      have hEt' : 1 ≤ pushBoard (JUnordGraph L hL) unordToOrd E (pD L) :=
        Nat.le_trans hEt (pushBoard_ge_point (JUnordGraph L hL) unordToOrd E (JUnordVert.spine (DParam L) (Nat.le_refl _)))
      exact (factor_lower_bound hL).2 ⟨pushBoard (JUnordGraph L hL) unordToOrd E, hr', hEt'⟩

/-- Remark 1.3 (`rem:word-order`): full Main Theorem holds verbatim on the unordered-subset square
    `JUnord L hL □ JUnord L hL` for every `L ≥ 2^21`. -/
theorem JUnordGraph_main_disproof (L : Nat) (hL21 : 2 ^ 21 ≤ L) :
    let hL := (L_ge_2pow21_bounds hL21).1
    let JU := JUnordGraph L hL
    let pDU := JUnordVert.spine (DParam L) (Nat.le_refl _)
    Connected JU ∧ Bipartite JU ∧ HasExactPrice JU (FParam L) ∧
    ∃ X : Board (JUnordVert L × JUnordVert L),
      mass (Cart JU JU) X = FParam L * FParam L + (3 * L - 24 * UParam) * BParam L - 1 ∧
      (∀ p, X p = 0 ∨ 3 ≤ X p) ∧
      ¬ Solves (Cart JU JU) X (pDU, pDU) := by
  have hL := (L_ge_2pow21_bounds hL21).1
  dsimp only
  refine ⟨JUnordGraph_connected hL, JUnordGraph_bipartite hL, JUnordGraph_exact_price hL, ?_⟩
  let JU := JUnordGraph L hL
  let J := JGraph L hL
  let ι2 : JUnordVert L × JUnordVert L → PVert L := fun p => (unordToOrd p.1, unordToOrd p.2)
  let r2 : PVert L → JUnordVert L × JUnordVert L := fun p => (ordToUnord p.1, ordToUnord p.2)
  let X : Board (JUnordVert L × JUnordVert L) := fun p => X0 hL (ι2 p)
  have hhom2 : ∀ p q, (Cart JU JU).adj p q → (Cart J J).adj (ι2 p) (ι2 q) := by
    intro p q h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg unordToOrd h1, h2⟩
    · exact Or.inr ⟨congrArg unordToOrd h1, h2⟩
  have hpush_X : pushBoard (Cart JU JU) ι2 X = X0 hL := by
    funext q
    unfold pushBoard X
    by_cases hq : ∃ p, ι2 p = q
    · rcases hq with ⟨p, rfl⟩
      have hcongr : BipartiteBalance.total (Cart JU JU).verts (fun z => if ι2 z = ι2 p then X0 hL (ι2 z) else 0) =
          BipartiteBalance.total (Cart JU JU).verts (fun z => if z = p then X0 hL (ι2 p) else 0) := by
        apply total_congr; intro z _
        by_cases hzp : z = p
        · subst hzp; simp
        · have hne : ι2 z ≠ ι2 p := by
            intro heq
            have h1 := unordToOrd_inj (Prod.mk.inj heq).1
            have h2 := unordToOrd_inj (Prod.mk.inj heq).2
            exact hzp (Prod.ext h1 h2)
          simp [hzp, hne]
      rw [hcongr, total_ite_eq (Cart JU JU).nodup ((Cart JU JU).complete p)]
    · have hzero_rhs : X0 hL q = 0 := by
        apply X0_zero_of_other hL
        · intro ho; subst ho
          exact hq ⟨(JUnordVert.spine 0 (Nat.zero_le _), JUnordVert.spine 0 (Nat.zero_le _)), rfl⟩
        · rintro ⟨a, b, _, rfl⟩
          let u8 (x : Letter L) : JUnordVert L :=
            JUnordVert.word 8 (by omega) (by have := DParam_ge hL; have := hParam_ge hL; omega)
              ⟨singleWord x, rfl⟩ (singleWord_len_le x _)
          exact hq ⟨(u8 a, u8 b), rfl⟩
      rw [hzero_rhs]
      apply total_eq_zero_of_all_zero
      intro z _
      have hne : ι2 z ≠ q := fun heq => hq ⟨z, heq⟩
      simp [hne]
  refine ⟨X, ?_, ?_, ?_⟩
  · have hm := pushBoard_mass (Cart JU JU) (Cart J J) ι2 X
    rw [hpush_X] at hm
    rw [← hm]
    exact (X0_mass hL21).2
  · intro p
    rcases X0_support_no_one_two hL21 (ι2 p) with h0 | h3 | hge3
    · exact Or.inl h0
    · exact Or.inr (Nat.le_of_eq h3.symm)
    · exact Or.inr hge3
  · rintro ⟨E, hr, hEt⟩
    have hr' := reach_pushBoard (G := Cart JU JU) (H := Cart J J) ι2 hhom2 hr
    rw [hpush_X] at hr'
    have hEt' : 1 ≤ pushBoard (Cart JU JU) ι2 E (pD L, pD L) :=
      Nat.le_trans hEt (pushBoard_ge_point (Cart JU JU) ι2 E
        (JUnordVert.spine (DParam L) (Nat.le_refl _), JUnordVert.spine (DParam L) (Nat.le_refl _)))
    exact X0_not_solves hL21 ⟨pushBoard (Cart JU JU) ι2 E, hr', hEt'⟩

/-! ## 3. Section 7 Quantitative Remarks and Asymptotics -/

/-- Section 7 concrete numerical excess at `L = 2^21`:
    `3 * L - 24 * 2^16 = 4,718,592`, `B = 2^2,097,151`, and `|X0| + 1 = F^2 + 4,718,592 * 2^2,097,151`. -/
theorem sec7_concrete_L_2pow21 :
    let L := 2 ^ 21
    let hL21 : 2 ^ 21 ≤ L := Nat.le_refl _
    let hL := (L_ge_2pow21_bounds hL21).1
    3 * L - 24 * UParam = 4718592 ∧
    BParam L = 2 ^ 2097151 ∧
    mass (Cart (JGraph L hL) (JGraph L hL)) (X0 hL) + 1 =
      FParam L * FParam L + 4718592 * 2 ^ 2097151 := by
  dsimp only
  have hL21 : 2 ^ 21 ≤ 2 ^ 21 := Nat.le_refl _
  have h1 : 3 * 2 ^ 21 - 24 * UParam = 4718592 := by decide
  have hB_eq : ∀ (a k : Nat), a - 1 = k → BParam a = 2 ^ k := by
    intro a k h; unfold BParam; rw [h]
  have h2 : BParam (2 ^ 21) = 2 ^ 2097151 := hB_eq (2 ^ 21) 2097151 (by decide)
  refine ⟨h1, h2, ?_⟩
  have hm := (X0_mass hL21).2
  have hprod_eq : (3 * 2 ^ 21 - 24 * UParam) * BParam (2 ^ 21) = 4718592 * 2 ^ 2097151 := by
    calc (3 * 2 ^ 21 - 24 * UParam) * BParam (2 ^ 21)
        = 4718592 * BParam (2 ^ 21) := congrArg (· * BParam (2 ^ 21)) h1
      _ = 4718592 * 2 ^ 2097151 := congrArg (4718592 * ·) h2
  rw [hprod_eq] at hm
  have h1le : 1 ≤ 4718592 := Nat.succ_le_succ (Nat.zero_le 4718591)
  have hpos : 1 ≤ 4718592 * 2 ^ 2097151 := Nat.mul_le_mul h1le (two_pow_pos 2097151)
  generalize 2 ^ 2097151 = b at hm hpos ⊢
  rw [hm]
  omega

/-- Section 7 doubly-exponential growth of `|V(J(L))|` and `π(J(L)) = 2^D` in `L`:
    - `2^(2^(L-1)) - 1 ≤ |V(J(L))| < 2^h` (where `h = 4 (2^L - 1)^2`),
    - `2^(2^(3*L - 1)) ≤ π(J(L)) = 2^D` for all `L ≥ 4`. -/
theorem sec7_doubly_exponential_growth {L : Nat} (hL : 4 ≤ L) :
    2 ^ (2 ^ (L - 1)) - 1 ≤ (allJVerts L).length ∧
    (allJVerts L).length < 2 ^ hParam L ∧
    2 ^ (2 ^ (3 * L - 1)) ≤ FParam L := by
  have hm := mParam_ge_eight hL
  have hh := hParam_ge hL
  have hD := DParam_ge hL
  refine ⟨?_, ?_, ?_⟩
  · -- Lower bound on `|V(J(L))|`: every nonempty subset of class `L-1` (size `2^(L-1)`,
    -- each letter having `durNum = 1`) forms a valid unordered word at rank `m * h`.
    let clsTop : List (Letter L) :=
      (finList (2 ^ (L - 1))).map (fun i => Letter.mk ⟨L - 1, by omega⟩ i)
    have hct_len : clsTop.length = 2 ^ (L - 1) := by
      simp [clsTop, finList_length]
    have hct_nd : clsTop.Nodup :=
      nodup_map_inj (fun a b hab => by cases hab; rfl) (finList_nodup _)
    -- Every nonempty sublist of `clsTop` has `durNum = 1` per letter, so total duration `≤ 2^(L-1) = BParam L`
    let nonEmptySubs := (allSublists clsTop).filter (fun xs => decide (xs ≠ []))
    have hsub_len : 2 ^ (2 ^ (L - 1)) - 1 ≤ nonEmptySubs.length := by
      have hnd := allSublists_nodup clsTop hct_nd
      have hlen_all : (allSublists clsTop).length = 2 ^ (2 ^ (L - 1)) := by
        rw [allSublists_length, hct_len]
      have hcnt_nil : ((allSublists clsTop).filter (fun xs => decide (xs = []))).length ≤ 1 := by
        have haux : ∀ ls : List (List (Letter L)), ls.Nodup →
            (ls.filter (fun xs => decide (xs = []))).length ≤ 1 := by
          intro ls hnd'
          induction ls with
          | nil => exact Nat.zero_le 1
          | cons x t ih =>
            rw [List.nodup_cons] at hnd'
            rw [List.filter_cons]
            by_cases hx : x = []
            · subst hx
              simp only [decide_true, ↓reduceIte, List.length_cons]
              have hzero : (t.filter (fun xs => decide (xs = []))) = [] := by
                rw [List.filter_eq_nil_iff]
                intro y hy hd
                exact hnd'.1 (of_decide_eq_true hd ▸ hy)
              rw [hzero]; exact Nat.le_refl 1
            · simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte]
              exact ih hnd'.2
        exact haux _ hnd
      have hpart : ∀ ls : List (List (Letter L)),
          (ls.filter (fun xs => decide (xs ≠ []))).length +
          (ls.filter (fun xs => decide (xs = []))).length = ls.length := by
        intro ls; induction ls with
        | nil => rfl
        | cons x t ih =>
          rw [List.filter_cons, List.filter_cons, List.length_cons]
          by_cases hx : x = []
          · subst hx
            have h1 : decide (([] : List (Letter L)) ≠ []) = false := decide_eq_false (fun h => h rfl)
            have h2 : decide (([] : List (Letter L)) = []) = true := decide_eq_true rfl
            rw [h1, h2]
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
            omega
          · have h1 : decide (x ≠ []) = true := decide_eq_true hx
            have h2 : decide (x = []) = false := decide_eq_false hx
            rw [h1, h2]
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
            omega
      have hp := hpart (allSublists clsTop)
      change nonEmptySubs.length + ((allSublists clsTop).filter (fun xs => decide (xs = []))).length =
        (allSublists clsTop).length at hp
      rw [hlen_all] at hp
      omega
    have hnd_filter : ∀ {α : Type} (p : α → Bool) (ls : List α), ls.Nodup → (ls.filter p).Nodup := by
      intro α p ls hnd'
      induction ls with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hnd'
        rw [List.filter_cons]
        cases p a with
        | false => exact ih hnd'.2
        | true =>
          simp only [↓reduceIte]
          rw [List.nodup_cons]
          exact ⟨fun hm => hnd'.1 (List.mem_filter.mp hm).1, ih hnd'.2⟩
    have hsub_nd : nonEmptySubs.Nodup :=
      hnd_filter _ _ (allSublists_nodup clsTop hct_nd)
    -- Map each nonempty sublist to a distinct vertex of `JVert L` at rank `m * h`
    have hmem_sub : ∀ xs ∈ nonEmptySubs, xs ≠ [] ∧ xs.Nodup ∧ (∀ a ∈ xs, a ∈ clsTop) ∧ xs.length ≤ 2 ^ (L - 1) := by
      intro xs hxs
      rw [List.mem_filter] at hxs
      have hne : xs ≠ [] := of_decide_eq_true hxs.2
      have hprops : ∀ ls : List (Letter L), ls.Nodup → ∀ ys ∈ allSublists ls,
          ys.Nodup ∧ (∀ a ∈ ys, a ∈ ls) ∧ ys.length ≤ ls.length := by
        intro ls hls; induction ls with
        | nil =>
          intro ys hys; simp [allSublists] at hys; subst hys
          exact ⟨List.nodup_nil, (fun _ h => by cases h), Nat.le_refl 0⟩
        | cons b bs ih =>
          rw [List.nodup_cons] at hls
          intro ys hys
          simp only [allSublists, List.mem_append, List.mem_map] at hys
          rcases hys with h1 | ⟨zs, hzs, rfl⟩
          · rcases ih hls.2 ys h1 with ⟨hndy, hsuby, hleny⟩
            exact ⟨hndy, fun a ha => List.Mem.tail b (hsuby a ha), by simp; omega⟩
          · rcases ih hls.2 zs hzs with ⟨hndz, hsubz, hlenz⟩
            refine ⟨List.nodup_cons.mpr ⟨fun hb => hls.1 (hsubz b hb), hndz⟩, ?_, by simp; omega⟩
            intro a ha
            cases ha with
            | head => exact List.Mem.head bs
            | tail _ hm => exact List.Mem.tail b (hsubz a hm)
      rcases hprops clsTop hct_nd xs hxs.1 with ⟨hnd, hsub, hlen⟩
      rw [hct_len] at hlen
      exact ⟨hne, hnd, hsub, hlen⟩
    -- Build injection `nonEmptySubs → allJVerts L`
    have hrank_ok : 7 ≤ mParam L * hParam L ∧ mParam L * hParam L ≤ DParam L - 1 := by
      unfold DParam
      have h1 : 8 * 256 ≤ mParam L * hParam L := Nat.mul_le_mul hm hh
      have h2 : (mParam L + 3) * hParam L = mParam L * hParam L + 3 * hParam L := Nat.add_mul _ _ _
      omega
    have hdiv_mh : (mParam L * hParam L) / hParam L = mParam L :=
      Nat.mul_div_cancel (mParam L) (by omega)
    have hB_le_m : 2 ^ (L - 1) ≤ mParam L := by
      unfold mParam
      have h1 : 2 ^ L = 2 * 2 ^ (L - 1) := by
        have hL1 : L = (L - 1) + 1 := by omega
        calc 2 ^ L = 2 ^ ((L - 1) + 1) := congrArg (2 ^ ·) hL1
          _ = 2 ^ (L - 1) * 2 := Nat.pow_succ 2 (L - 1)
          _ = 2 * 2 ^ (L - 1) := Nat.mul_comm _ _
      have hp := two_pow_pos (L - 1)
      omega
    let embed : { xs // xs ∈ nonEmptySubs } → JVert L := fun ⟨xs, hxs⟩ =>
      let hp := hmem_sub xs hxs
      have hdur : wordDurNum xs ≤ BParam L := by
        unfold wordDurNum
        have h1 : BipartiteBalance.total xs durNum = BipartiteBalance.total xs (fun _ => 1) := by
          apply total_congr; intro a ha
          have hm := hp.2.2.1 a ha
          rw [List.mem_map] at hm
          rcases hm with ⟨i, _, rfl⟩
          simp [durNum]
        rw [h1, total_const_one]
        exact hp.2.2.2
      let w : Word L := ⟨xs, hp.1, hp.2.1, hdur⟩
      JVert.word (mParam L * hParam L) hrank_ok.1 hrank_ok.2 w
        (by rw [hdiv_mh]; exact Nat.le_trans hp.2.2.2 (Nat.le_trans hB_le_m (Nat.le_max_right 1 _)))
    have hinj : ∀ a b : { xs // xs ∈ nonEmptySubs }, embed a = embed b → a = b := by
      intro ⟨xs1, h1⟩ ⟨xs2, h2⟩ heq
      have hweq : xs1 = xs2 := by
        simp only [embed] at heq
        cases heq; rfl
      exact Subtype.ext hweq
    have hattach_nd : nonEmptySubs.attach.Nodup := by
      have hval : (nonEmptySubs.attach.map Subtype.val).Nodup := by
        simp [hsub_nd]
      have hof_map : ∀ {α β : Type} (f : α → β) (l : List α), (l.map f).Nodup → l.Nodup := by
        intro α β f l hnd
        induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.map_cons, List.nodup_cons] at hnd
          rw [List.nodup_cons]
          exact ⟨fun hm => hnd.1 (List.mem_map.mpr ⟨a, hm, rfl⟩), ih hnd.2⟩
      exact hof_map Subtype.val nonEmptySubs.attach hval
    have hmapped_nd : (nonEmptySubs.attach.map embed).Nodup :=
      nodup_map_inj hinj hattach_nd
    have hlen_le : (nonEmptySubs.attach.map embed).length ≤ (allJVerts L).length := by
      have haux : ∀ (l₁ l₂ : List (JVert L)), l₁.Nodup → l₂.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
        intro l₁ l₂ h1 h2 hsub
        have hsum : BipartiteBalance.total l₂ (fun x => if x ∈ l₁ then 1 else 0) = l₁.length := by
          induction l₁ with
          | nil =>
            apply total_eq_zero_of_all_zero; intro x _; simp
          | cons a t ih =>
            rw [List.nodup_cons] at h1
            have hsplit : BipartiteBalance.total l₂ (fun x => if x ∈ a :: t then 1 else 0) =
                BipartiteBalance.total l₂ (fun x => if x = a then 1 else 0) +
                BipartiteBalance.total l₂ (fun x => if x ∈ t then 1 else 0) := by
              rw [← total_add_fn]
              apply total_congr; intro x _
              by_cases hxa : x = a
              · subst hxa; simp [h1.1]
              · simp [hxa]
            rw [hsplit, total_ite_eq h2 (hsub a (List.Mem.head t)) 1,
                ih h1.2 (fun x hx => hsub x (List.Mem.tail a hx)), List.length_cons, Nat.add_comm]
        rw [← hsum, ← total_const_one l₂]
        apply total_le_total; intro x _
        by_cases hx : x ∈ l₁ <;> simp [hx]
      exact haux _ _ hmapped_nd (allJVerts_nodup L) (fun x _ => mem_allJVerts hL x)
    rw [List.length_map, List.length_attach] at hlen_le
    omega
  · -- Upper bound on `|V(J(L))|`: `D + 1 + D * m^(m+1) < 6 * D * m^(m+1) < 2^h`
    unfold allJVerts allSpineVerts
    rw [List.length_append, List.length_map, finList_length]
    have h1 := allWordVerts_length_le hL
    have h2 := size_bound_one hL
    have hm1 : 1 ≤ (mParam L) ^ (mParam L + 1) := Nat.pow_pos (by omega)
    have hDm : DParam L ≤ DParam L * (mParam L) ^ (mParam L + 1) := Nat.le_mul_of_pos_right _ hm1
    have h6 : 6 * DParam L * (mParam L) ^ (mParam L + 1) =
        6 * (DParam L * (mParam L) ^ (mParam L + 1)) := Nat.mul_assoc _ _ _
    rw [h6] at h2
    omega
  · -- Doubly exponential lower bound on `FParam L = 2^D`: `2^(3*L - 1) ≤ D`
    unfold FParam
    apply Nat.pow_le_pow_right (by omega)
    unfold DParam hParam mParam
    have h2L : 2 ^ 4 ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
    have h16 : 2 ^ 4 = 16 := rfl
    -- `m = 2^L - 1 ≥ 2^(L-1)`, so `m^3 ≥ 2^(3L - 3)`, and `4 * m^2 * (m + 3) ≥ 4 * m^3 ≥ 2^(3L - 1)`
    have hhalf : 2 ^ (L - 1) ≤ 2 ^ L - 1 := by
      have h2 : 2 ^ L = 2 * 2 ^ (L - 1) := by
        have hL1 : L = (L - 1) + 1 := by omega
        calc 2 ^ L = 2 ^ ((L - 1) + 1) := congrArg (2 ^ ·) hL1
          _ = 2 ^ (L - 1) * 2 := Nat.pow_succ 2 (L - 1)
          _ = 2 * 2 ^ (L - 1) := Nat.mul_comm _ _
      have hp := two_pow_pos (L - 1)
      omega
    have hcube : 2 ^ (3 * (L - 1)) ≤ (2 ^ L - 1) ^ 3 := by
      calc 2 ^ (3 * (L - 1)) = (2 ^ (L - 1)) ^ 3 := by rw [← Nat.pow_mul, Nat.mul_comm]
        _ ≤ (2 ^ L - 1) ^ 3 := Nat.pow_le_pow_left hhalf 3
    have hpow3 : 2 ^ (3 * L - 1) = 4 * 2 ^ (3 * (L - 1)) := by
      have he : 3 * L - 1 = 2 + 3 * (L - 1) := by omega
      rw [he, Nat.pow_add]
    have h4cube : 4 * (2 ^ L - 1) ^ 3 ≤ (2 ^ L - 1 + 3) * (4 * (2 ^ L - 1) ^ 2) := by
      have hpow : (2 ^ L - 1) ^ 3 = (2 ^ L - 1) * (2 ^ L - 1) ^ 2 := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have hle : 4 * ((2 ^ L - 1) * (2 ^ L - 1) ^ 2) = (2 ^ L - 1) * (4 * (2 ^ L - 1) ^ 2) := by ac_rfl
      rw [hle]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [hpow3]
    exact Nat.le_trans (Nat.mul_le_mul_left 4 hcube) h4cube

/-- Section 7 formal asymptotic limit: the proved lower bound on the multiplicative ratio
    `(F^2 + (3L - 24U)B) / F^2` converges to `1` as `L → ∞`!
    Formally: for every `N ≥ 1`, taking `L₀ = max (2^21) N`, every `L ≥ L₀` satisfies
    `N * ((3L - 24U) * B) < F^2`, i.e., `1 < 1 + (3L - 24U)B / F^2 < 1 + 1/N`. -/
theorem sec7_ratio_lower_bound_limit_one (N : Nat) :
    ∀ L : Nat, max (2 ^ 21) N ≤ L →
      N * ((3 * L - 24 * UParam) * BParam L) < FParam L * FParam L := by
  intro L hLmax
  have hL21 : 2 ^ 21 ≤ L := Nat.le_trans (Nat.le_max_left _ _) hLmax
  have hLN : N ≤ L := Nat.le_trans (Nat.le_max_right _ _) hLmax
  have hL : 4 ≤ L := by omega
  have h1 : N * ((3 * L - 24 * UParam) * BParam L) ≤ L * (3 * L * BParam L) :=
    Nat.mul_le_mul hLN (Nat.mul_le_mul_right _ (by omega))
  have hL_lt : L < 2 ^ L := lt_two_pow L
  have h3_lt : 3 < 2 ^ 2 := by decide
  have h2 : L * (3 * L * BParam L) < 2 ^ (3 * L + 2) := by
    have hB_le : BParam L ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
    have ha : L * (3 * L * BParam L) = 3 * (L * L * BParam L) := by ac_rfl
    rw [ha]
    have hLL : L * L < 2 ^ L * 2 ^ L := Nat.mul_lt_mul_of_lt_of_lt hL_lt hL_lt
    have hLLB : L * L * BParam L < 2 ^ L * 2 ^ L * 2 ^ L :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hLL (two_pow_pos _))
        (Nat.mul_le_mul_left _ hB_le)
    have hpow : 2 ^ (3 * L + 2) = 4 * (2 ^ L * 2 ^ L * 2 ^ L) := by
      have he : 3 * L + 2 = 2 + (L + L + L) := by omega
      rw [he, Nat.pow_add, Nat.pow_add, Nat.pow_add]
    rw [hpow]
    have hpos : 0 < 2 ^ L * 2 ^ L * 2 ^ L := by
      have := two_pow_pos L; exact Nat.mul_pos (Nat.mul_pos this this) this
    omega
  have h3 : 3 * L + 2 ≤ 2 * DParam L := by
    have hD := DParam_ge hL
    have hh := hParam_ge hL
    have hm := mParam_ge_eight hL
    have hLm : L ≤ mParam L := by unfold mParam; have := lt_two_pow L; omega
    have hm_le_h : mParam L ≤ hParam L := by
      unfold hParam; simp only [Nat.pow_two]; have := Nat.le_mul_of_pos_right (mParam L) (by omega : 0 < mParam L); omega
    omega
  have hsq : FParam L * FParam L = 2 ^ (2 * DParam L) := by
    unfold FParam; rw [← Nat.pow_add]; congr 1; omega
  rw [hsq]
  exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) h3))

end GraphPebbling.PaperA
