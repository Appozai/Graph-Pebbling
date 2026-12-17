/-
Paper E: Theorem B (Clique/`C_4` Partner Certification) (`PaperE_TheoremB_Steps.lean`)

Pure Lean 4.34.1 (no Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Imports `PebblingCore`, `PaperD_TwoPebbling`, `PaperE_SquareCert`, `PaperE_BlockAssemblies`.
-/

import PebblingCore
import PaperD_TwoPebbling
import PaperE_SquareCert
import PaperE_BlockAssemblies

open GraphPebbling.Core
open GraphPebbling.PaperD

namespace GraphPebbling.PaperE

section BlockAssemblyCore

noncomputable local instance (priority := low) classicalDecidableB (P : Prop) : Decidable P :=
  Classical.propDecidable P

/-! ## 4. Theorem B (Every Clique/`C_4` Assembly Passes `(S)` and `(D)`) -/

/-- Private `J`-score excess cap `scoreB r W` on root-zero boards (`X none = 0`). -/
def scoreB (r W : Nat) : Nat :=
  if r ≤ 1 then 0 else if r = 2 then 1 else 2 + (W / 2) * (r - 3)

/-- Root-avoiding single pebbling step (`u ≠ a ∧ v ≠ a`). -/
inductive StepPriv {V : Type} (G : Graph V) (a : V) : Board V → Board V → Prop where
  | mk (u v : V) (hu : u ≠ a) (hv : v ≠ a) (hadj : G.adj u v)
      {B C : Board V} (hu2 : 2 ≤ B u) (hu_eq : C u + 2 = B u) (hv_eq : C v = B v + 1)
      (hoth : ∀ w, w ≠ u → w ≠ v → C w = B w) : StepPriv G a B C

/-- Root-avoiding pebbling reachability. -/
inductive ReachPriv {V : Type} (G : Graph V) (a : V) : Board V → Board V → Prop where
  | refl (B : Board V) : ReachPriv G a B B
  | tail {A B C : Board V} : ReachPriv G a A B → StepPriv G a B C → ReachPriv G a A C

/-- Root-avoiding packet availability (`F a = 0` and moves avoid `a`). -/
def PrivPacketAvail {V : Type} (G : Graph V) (a : V) (X F : Board V) : Prop :=
  ∃ E : Board V, ReachPriv G a X E ∧ (∀ v, 2 * F v ≤ E v) ∧ F a = 0

theorem stepPriv_to_step {V : Type} (G : Graph V) (a : V) {B C : Board V}
    (hs : StepPriv G a B C) : Step G B C := by
  rcases hs with ⟨u, v, _, _, hadj, hu2, hu_eq, hv_eq, hoth⟩
  exact ⟨u, v, hadj, hu2, hu_eq, hv_eq, hoth⟩

theorem reachPriv_to_reach {V : Type} (G : Graph V) (a : V) {A E : Board V}
    (hr : ReachPriv G a A E) : Reach G A E := by
  induction hr with
  | refl => exact .refl _
  | tail _ hs ih => exact .tail ih (stepPriv_to_step G a hs)

theorem reachPriv_root_eq {V : Type} (G : Graph V) (a : V) {A E : Board V}
    (hr : ReachPriv G a A E) : E a = A a := by
  induction hr with
  | refl => rfl
  | tail _ hs ih =>
    rcases hs with ⟨u, v, hu, hv, _, _, _, _, hoth⟩
    rw [hoth a (Ne.symm hu) (Ne.symm hv), ih]

theorem reachPriv_trans {V : Type} (G : Graph V) (a : V) {A B C : Board V}
    (h1 : ReachPriv G a A B) (h2 : ReachPriv G a B C) : ReachPriv G a A C := by
  induction h2 with
  | refl => exact h1
  | tail _ hs ih => exact .tail ih hs

theorem stepPriv_mono {V : Type} (G : Graph V) (a : V) {A B C : Board V}
    (hle : leBoard A B) (hs : StepPriv G a A C) :
    ∃ D : Board V, StepPriv G a B D ∧ leBoard C D := by
  rcases hs with ⟨u, v, hu, hv, hadj, hu2, hu_eq, hv_eq, hoth⟩
  let D : Board V := fun w => if w = u then B u - 2 else if w = v then B v + 1 else B w
  have huv : u ≠ v := fun h => G.irrefl v (h ▸ hadj)
  have hBu2 : 2 ≤ B u := Nat.le_trans hu2 (hle u)
  refine ⟨D, ⟨u, v, hu, hv, hadj, hBu2, ?_, ?_, ?_⟩, fun w => ?_⟩
  · dsimp only [D]; simp only [↓reduceIte]; omega
  · dsimp only [D]; simp only [Ne.symm huv, ↓reduceIte]
  · intro w h1 h2; dsimp only [D]; simp only [h1, h2, ↓reduceIte]
  · dsimp only [D]
    by_cases h1 : w = u
    · subst h1; simp only [↓reduceIte]; have := hle w; omega
    · by_cases h2 : w = v
      · subst h2; simp only [h1, ↓reduceIte]; have := hle w; omega
      · simp only [h1, h2, ↓reduceIte]; rw [hoth w h1 h2]; exact hle w

theorem reachPriv_mono {V : Type} (G : Graph V) (a : V) {A B E : Board V}
    (hle : leBoard A B) (hr : ReachPriv G a A E) :
    ∃ E' : Board V, ReachPriv G a B E' ∧ leBoard E E' := by
  induction hr generalizing B with
  | refl => exact ⟨B, .refl B, hle⟩
  | tail _ hs ih =>
    rcases ih hle with ⟨B', hr', hle'⟩
    rcases stepPriv_mono G a hle' hs with ⟨D, hs', hD⟩
    exact ⟨D, .tail hr' hs', hD⟩

theorem reachPriv_add_left {V : Type} (G : Graph V) (a : V) (K : Board V) {A E : Board V}
    (hr : ReachPriv G a A E) : ReachPriv G a (addBoard K A) (addBoard K E) := by
  induction hr with
  | refl => exact .refl _
  | tail _ hs ih =>
    apply ReachPriv.tail ih
    rcases hs with ⟨u, v, hu, hv, hadj, hu2, hu_eq, hv_eq, hoth⟩
    exact ⟨u, v, hu, hv, hadj, by unfold addBoard; omega, by unfold addBoard; omega,
      by unfold addBoard; omega, fun w h1 h2 => by unfold addBoard; rw [hoth w h1 h2]⟩

theorem reachPriv_add_right {V : Type} (G : Graph V) (a : V) (K : Board V) {A E : Board V}
    (hr : ReachPriv G a A E) : ReachPriv G a (addBoard A K) (addBoard E K) := by
  have h1 : addBoard A K = addBoard K A := funext (fun w => Nat.add_comm _ _)
  have h2 : addBoard E K = addBoard K E := funext (fun w => Nat.add_comm _ _)
  rw [h1, h2]; exact reachPriv_add_left G a K hr

/-- Pushforward of a board `B` along an injective map `ι : V → W` (zero off the image).
    Uses classical decidability on `ι v = w` so callers never face `DecidableEq` instance mismatches. -/
noncomputable def pushBoard {V W : Type} (G : Graph V) (ι : V → W) (B : Board V) : Board W :=
  fun w => total G.verts (fun v => @ite Nat (ι v = w) (Classical.propDecidable _) (B v) 0)

theorem pushBoard_at {V W : Type} [DecidableEq V]
    (G : Graph V) (ι : V → W) (hinj : ∀ x y, ι x = ι y → x = y) (B : Board V) (u : V) :
    pushBoard G ι B (ι u) = B u := by
  unfold pushBoard
  have hc : total G.verts (fun v => @ite Nat (ι v = ι u) (Classical.propDecidable _) (B v) 0) =
      total G.verts (fun v => if v = u then B u else 0) :=
    total_congr (fun v _ => by
      by_cases h : v = u
      · subst h; simp
      · have hne : ι v ≠ ι u := fun heq => h (hinj v u heq)
        simp [h, hne])
  rw [hc, total_ite_eq G.nodup (G.complete u)]

theorem pushBoard_not_img {V W : Type}
    (G : Graph V) (ι : V → W) (B : Board V) (w : W) (h : ∀ u, ι u ≠ w) :
    pushBoard G ι B w = 0 :=
  total_zero_of_all_zero (fun v _ => by simp [h v])

/-- Embed a root-avoiding reach along an injective root-preserving adjacency homomorphism. -/
theorem reachPriv_embed_root {V W : Type} [DecidableEq V]
    (G : Graph V) (H : Graph W) (aG : V) (aH : W) (ι : V → W)
    (hinj : ∀ x y, ι x = ι y → x = y) (hroot : ι aG = aH)
    (hadj : ∀ u v, G.adj u v → H.adj (ι u) (ι v))
    {A E : Board V} (hr : ReachPriv G aG A E) :
    ReachPriv H aH (pushBoard G ι A) (pushBoard G ι E) := by
  induction hr with
  | refl => exact .refl _
  | @tail B C _ hs ih =>
    apply ReachPriv.tail ih
    rcases hs with ⟨u, v, hu, hv, huv, hu2, hu_eq, hv_eq, hoth⟩
    have hu' : ι u ≠ aH := fun h => hu (hinj u aG (h.trans hroot.symm))
    have hv' : ι v ≠ aH := fun h => hv (hinj v aG (h.trans hroot.symm))
    refine ⟨ι u, ι v, hu', hv', hadj u v huv, ?_, ?_, ?_, ?_⟩
    · rw [pushBoard_at G ι hinj]; exact hu2
    · rw [pushBoard_at G ι hinj, pushBoard_at G ι hinj]; exact hu_eq
    · rw [pushBoard_at G ι hinj, pushBoard_at G ι hinj]; exact hv_eq
    · intro w h1 h2
      by_cases hex : ∃ x, ι x = w
      · rcases hex with ⟨x, rfl⟩
        rw [pushBoard_at G ι hinj, pushBoard_at G ι hinj]
        exact hoth x (fun h => h1 (congrArg ι h)) (fun h => h2 (congrArg ι h))
      · have hne : ∀ x, ι x ≠ w := fun x hx => hex ⟨x, hx⟩
        rw [pushBoard_not_img G ι C w hne, pushBoard_not_img G ι B w hne]

/-- Embed ANY reach `Reach G A E` into a root-avoiding region (`∀ u, ι u ≠ aH`) of `H`. -/
theorem reach_embed_priv {V W : Type} [DecidableEq V]
    (G : Graph V) (H : Graph W) (aH : W) (ι : V → W)
    (hinj : ∀ x y, ι x = ι y → x = y) (hne : ∀ u, ι u ≠ aH)
    (hadj : ∀ u v, G.adj u v → H.adj (ι u) (ι v))
    {A E : Board V} (hr : Reach G A E) :
    ReachPriv H aH (pushBoard G ι A) (pushBoard G ι E) := by
  induction hr with
  | refl => exact .refl _
  | @tail B C _ hs ih =>
    apply ReachPriv.tail ih
    rcases hs with ⟨u, v, huv, hu2, hu_eq, hv_eq, hoth⟩
    refine ⟨ι u, ι v, hne u, hne v, hadj u v huv, ?_, ?_, ?_, ?_⟩
    · rw [pushBoard_at G ι hinj]; exact hu2
    · rw [pushBoard_at G ι hinj, pushBoard_at G ι hinj]; exact hu_eq
    · rw [pushBoard_at G ι hinj, pushBoard_at G ι hinj]; exact hv_eq
    · intro w h1 h2
      by_cases hex : ∃ x, ι x = w
      · rcases hex with ⟨x, rfl⟩
        rw [pushBoard_at G ι hinj, pushBoard_at G ι hinj]
        exact hoth x (fun h => h1 (congrArg ι h)) (fun h => h2 (congrArg ι h))
      · have hne' : ∀ x, ι x ≠ w := fun x hx => hex ⟨x, hx⟩
        rw [pushBoard_not_img G ι C w hne', pushBoard_not_img G ι B w hne']

/-- Embed ANY reach `Reach G A E` along an injective homomorphism via `pushBoard`. -/
theorem reach_embed_push {V W : Type} [DecidableEq V]
    (G : Graph V) (H : Graph W) (ι : V → W)
    (hinj : ∀ x y, ι x = ι y → x = y)
    (hadj : ∀ u v, G.adj u v → H.adj (ι u) (ι v))
    {A E : Board V} (hr : Reach G A E) :
    Reach H (pushBoard G ι A) (pushBoard G ι E) := by
  induction hr with
  | refl => exact .refl _
  | @tail B C _ hs ih =>
    apply Reach.tail ih
    rcases hs with ⟨u, v, huv, hu2, hu_eq, hv_eq, hoth⟩
    refine ⟨ι u, ι v, hadj u v huv, ?_, ?_, ?_, ?_⟩
    · rw [pushBoard_at G ι hinj]; exact hu2
    · rw [pushBoard_at G ι hinj, pushBoard_at G ι hinj]; exact hu_eq
    · rw [pushBoard_at G ι hinj, pushBoard_at G ι hinj]; exact hv_eq
    · intro w h1 h2
      by_cases hex : ∃ x, ι x = w
      · rcases hex with ⟨x, rfl⟩
        rw [pushBoard_at G ι hinj, pushBoard_at G ι hinj]
        exact hoth x (fun h => h1 (congrArg ι h)) (fun h => h2 (congrArg ι h))
      · have hne' : ∀ x, ι x ≠ w := fun x hx => hex ⟨x, hx⟩
        rw [pushBoard_not_img G ι C w hne', pushBoard_not_img G ι B w hne']

/-- Exact characterization of `T.W = 1`: `T` is a singleton-equivalent join of leaves (`T.K = 0`, no non-root vertices). -/
theorem BlockTree.W_eq_one_iff : ∀ T : BlockTree, T.W = 1 →
    T.K = 0 ∧ (NonRoot T → False) ∧ nonRootVerts T = []
  | .leaf, _ => ⟨rfl, fun x => Empty.elim x, rfl⟩
  | .join T₁ T₂, hW => by
    rw [BlockTree.W_join] at hW
    have h1pos := T₁.W_pos; have h2pos := T₂.W_pos
    have h1 := BlockTree.W_eq_one_iff T₁ (by omega)
    have h2 := BlockTree.W_eq_one_iff T₂ (by omega)
    refine ⟨by rw [BlockTree.K_join]; omega, ?_, ?_⟩
    · intro x; cases x with | inl a => exact h1.2.1 a | inr b => exact h2.2.1 b
    · change (nonRootVerts T₁).map Sum.inl ++ (nonRootVerts T₂).map Sum.inr = []
      rw [h1.2.2, h2.2.2]; rfl
  | .clique bs, hW => by
    rw [BlockTree.W_clique] at hW; have := bs.maxW_pos; omega
  | .twoGate opps g₁ g₂, hW => by
    rw [BlockTree.W_twoGate] at hW; have := opps.maxW_pos; omega

theorem BlockTree.W_even_of_ge_two (T : BlockTree) (h : 2 ≤ T.W) : T.W % 2 = 0 := by
  unfold BlockTree.W at h ⊢
  cases he : T.exp with
  | zero => rw [he] at h; simp at h
  | succ k => rw [Nat.pow_succ]; omega

/-- Helpers decomposing `mass`, `supportSize`, `pairSum`, `oddCount` into root + non-root (`privBoard`). -/
theorem blockTree_root_decomp (T : BlockTree) (X : Board (BVert T)) :
    mass T.graph X = X none + mass T.graph (privBoard X) ∧
    supportSize T.graph X = (if 0 < X none then 1 else 0) + supportSize T.graph (privBoard X) ∧
    pairSum T.graph X = X none / 2 + pairSum T.graph (privBoard X) ∧
    oddCount T.graph X = (if X none % 2 = 1 then 1 else 0) + oddCount T.graph (privBoard X) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold mass; rw [total_blockVerts, total_blockVerts]; simp [privBoard]
  · unfold supportSize support
    rw [filter_len_eq_total_prop, filter_len_eq_total_prop, total_blockVerts, total_blockVerts]
    simp [privBoard]; rfl
  · unfold pairSum; rw [total_blockVerts, total_blockVerts]; simp [privBoard]
  · unfold oddCount
    rw [filter_len_eq_total_prop, filter_len_eq_total_prop, total_blockVerts, total_blockVerts]
    simp [privBoard]; rfl

theorem blockTree_W1_stats (T : BlockTree) (hW1 : T.W = 1) (X : Board (BVert T)) :
    mass T.graph X = X none ∧
    supportSize T.graph X = (if 0 < X none then 1 else 0) ∧
    pairSum T.graph X = X none / 2 ∧
    oddCount T.graph X = (if X none % 2 = 1 then 1 else 0) ∧
    harvest T.graph none X = X none := by
  rcases BlockTree.W_eq_one_iff T hW1 with ⟨_, _, hnil⟩
  have hm : mass T.graph X = X none := by
    unfold mass; rw [total_blockVerts, hnil]; simp [total]
  have hs : supportSize T.graph X = if 0 < X none then 1 else 0 := by
    unfold supportSize support; rw [filter_len_eq_total_prop, total_blockVerts, hnil]; simp [total]
  have hp : pairSum T.graph X = X none / 2 := by
    unfold pairSum; rw [total_blockVerts, hnil]; simp [total]
  have ho : oddCount T.graph X = if X none % 2 = 1 then 1 else 0 := by
    unfold oddCount; rw [filter_len_eq_total_prop, total_blockVerts, hnil]; simp [total]
  have hh : harvest T.graph none X = X none := by
    have h1 : X none ≤ harvest T.graph none X := le_harvest_of_delivers _ ⟨X, .refl X, Nat.le_refl _⟩
    have h2 := delivers_le_mass _ (harvest_delivers T.graph none X)
    omega
  exact ⟨hm, hs, hp, ho, hh⟩

/-- Private `(S)` bound on root-zero boards (`X none = 0`). -/
def PrivS (T : BlockTree) : Prop :=
  ∀ X : Board (BVert T), X none = 0 →
    mass T.graph X + supportSize T.graph X ≤ 2 * T.K + scoreS (harvest T.graph none X) T.W

/-- Full `(S)` bound on ALL boards of `T`. -/
def FullS (T : BlockTree) : Prop :=
  ∀ X : Board (BVert T),
    mass T.graph X + supportSize T.graph X ≤ 2 * T.K + scoreS (harvest T.graph none X) T.W

/-- Private `(J)` bound on root-zero boards (`X none = 0`), with the two spare-pair clauses needed to
    discharge `X none = 1` when upgrading to `FullJ`. -/
def PrivJ (T : BlockTree) : Prop :=
  ∀ X : Board (BVert T), X none = 0 →
    ∃ F : Board (BVert T),
      PrivPacketAvail T.graph none X F ∧
      mass T.graph F = pairSum T.graph X ∧
      Jscore T.graph X F ≤ 2 * T.K + scoreB (harvest T.graph none X) T.W ∧
      (harvest T.graph none X = 2 → 2 * T.K < Jscore T.graph X F →
        ∃ u : BVert T, T.graph.adj u none ∧ 2 ≤ F u) ∧
      (T.W = 2 → 3 ≤ harvest T.graph none X →
        2 * T.K + (harvest T.graph none X - 1) ≤ Jscore T.graph X F →
        ∃ u : BVert T, T.graph.adj u none ∧ 2 ≤ F u)

/-- Full `(J)` bound on ALL boards of `T`. -/
def FullJ (T : BlockTree) : Prop :=
  ∀ X : Board (BVert T),
    ∃ F : Board (BVert T),
      PacketAvailable T.graph X F ∧
      mass T.graph F = pairSum T.graph X ∧
      Jscore T.graph X F ≤ 2 * T.K + scoreJ (harvest T.graph none X) T.W

theorem privS_imp_fullS (T : BlockTree) (hP : PrivS T) : FullS T := by
  intro X
  let c := X none
  let X' := privBoard X
  have hX'_root : X' none = 0 := rfl
  have hsp : X = addBoard X' (single none c) := by
    funext v; unfold addBoard single; dsimp only [X', c]
    cases v <;> simp [privBoard]
  have hd : harvest T.graph none X = harvest T.graph none X' + c := by
    rw [hsp, harvest_add_root]
  rcases blockTree_root_decomp T X with ⟨hm, hs, _, _⟩
  have hpriv := hP X' hX'_root
  by_cases hc0 : c = 0
  · have hEq : X = X' := by rw [hsp, hc0]; funext v; unfold addBoard single; split <;> omega
    rw [hEq]; exact hpriv
  · have hWpos : 1 ≤ T.W := T.W_pos
    by_cases hr0 : harvest T.graph none X' = 0
    · unfold scoreS at hpriv ⊢
      simp only [hr0, ↓reduceIte] at hpriv
      have hdpos : harvest T.graph none X ≠ 0 := by omega
      simp only [hdpos, ↓reduceIte]
      have h1 : 1 * (c - 1) ≤ T.W * (c - 1) := Nat.mul_le_mul_right (c - 1) hWpos
      have hposc : 0 < X none := by dsimp only [c] at hc0; omega
      have hdc : harvest T.graph none X = c := by omega
      rw [hdc]; simp only [hposc, ↓reduceIte] at hs; dsimp only [X', c] at hpriv hm h1 ⊢; omega
    · by_cases hW1 : T.W = 1
      · rcases blockTree_W1_stats T hW1 X' with ⟨_, _, _, _, hh'⟩
        rw [hX'_root] at hh'; exact absurd hh' hr0
      · have hW2 : 2 ≤ T.W := by omega
        unfold scoreS at hpriv ⊢
        simp only [hr0, ↓reduceIte] at hpriv
        have hdpos : harvest T.graph none X ≠ 0 := by omega
        simp only [hdpos, ↓reduceIte]
        have hposc : 0 < X none := by dsimp only [c] at hc0; omega
        simp only [hposc, ↓reduceIte] at hs
        have hsplitW : T.W * (harvest T.graph none X - 1) =
            T.W * (harvest T.graph none X' - 1) + T.W * c := by
          rw [← Nat.mul_add]; congr 1; omega
        have h2c : 2 * c ≤ T.W * c := Nat.mul_le_mul_right c hW2
        dsimp only [X', c] at hpriv hm hd hsplitW h2c ⊢; omega

theorem privJ_imp_fullJ (T : BlockTree) (hP : PrivJ T) : FullJ T := by
  intro X
  by_cases hW1 : T.W = 1
  · rcases BlockTree.W_eq_one_iff T hW1 with ⟨hK0, _, hnil⟩
    rcases blockTree_W1_stats T hW1 X with ⟨_, _, hp, ho, hh⟩
    refine ⟨halfFloor X, packetAvailable_direct T.graph X, ?_, ?_⟩
    · rfl
    · have hsF : supportSize T.graph (halfFloor X) = if 0 < X none / 2 then 1 else 0 :=
        (blockTree_W1_stats T hW1 (halfFloor X)).2.1
      have hmF : mass T.graph (halfFloor X) = X none / 2 :=
        (blockTree_W1_stats T hW1 (halfFloor X)).1
      unfold Jscore scoreJ scoreAlone
      rw [hK0, hW1, hh, hmF, ho, hsF]; simp only [↓reduceIte]; split <;> split <;> omega
  · have hWpos : 1 ≤ T.W := T.W_pos
    have hW2 : 2 ≤ T.W := by omega
    have hWev : T.W % 2 = 0 := BlockTree.W_even_of_ge_two T hW2
    let c := X none
    let X' := privBoard X
    have hX'_root : X' none = 0 := rfl
    have hsp : X = addBoard X' (single none c) := by
      funext v; unfold addBoard single; dsimp only [X', c]
      cases v <;> simp [privBoard]
    have hd : harvest T.graph none X = harvest T.graph none X' + c := by
      rw [hsp, harvest_add_root]
    rcases blockTree_root_decomp T X with ⟨_, _, hp, ho⟩
    rcases hP X' hX'_root with ⟨F', ⟨E', hrE', h2F', hF'0⟩, hF'm, hF'J, hcondA, hcondB⟩
    have hsupp_le : supportSize T.graph F' ≤ pairSum T.graph X' := by
      rw [← hF'm]; exact supportSize_le_mass T.graph F'
    -- Base extension `F_base`: put `c / 2` on `none` and `F'` off `none`.
    let F_base : Board (BVert T) := fun v => if v = none then c / 2 else F' v
    have hbase_avail : PacketAvailable T.graph X F_base := by
      refine ⟨addBoard E' (single none c), ?_, ?_⟩
      · rw [hsp]; exact reach_add_right T.graph (single none c) (reachPriv_to_reach T.graph none hrE')
      · intro v; unfold addBoard single; dsimp only [F_base]
        by_cases hv : v = none
        · subst hv; simp only [↓reduceIte]; omega
        · simp only [hv, ↓reduceIte, Nat.add_zero]; exact h2F' v
    have hbase_mass : mass T.graph F_base = pairSum T.graph X := by
      unfold mass; rw [total_blockVerts]
      have hF'm' : total (nonRootVerts T) (fun x => F' (some x)) = pairSum T.graph X' := by
        unfold mass at hF'm; rw [total_blockVerts, hF'0, Nat.zero_add] at hF'm; exact hF'm
      have hc1 : total (nonRootVerts T) (fun x => F_base (some x)) = total (nonRootVerts T) (fun x => F' (some x)) :=
        total_congr (fun x _ => by
          dsimp only [F_base]
          have hne : (some x : BVert T) ≠ none := fun h => by cases h
          simp [hne])
      rw [hc1, hF'm', hp]; dsimp only [F_base, X', c]; simp
    have hbase_supp : supportSize T.graph F_base = (if 2 ≤ c then 1 else 0) + supportSize T.graph F' := by
      unfold supportSize support
      rw [filter_len_eq_total_prop, filter_len_eq_total_prop, total_blockVerts, total_blockVerts]
      have hF'0s : (if 0 < F' none then 1 else 0) = 0 := by rw [hF'0]; simp
      have hc1 : total (nonRootVerts T) (fun x => if 0 < F_base (some x) then 1 else 0) =
          total (nonRootVerts T) (fun x => if 0 < F' (some x) then 1 else 0) :=
        total_congr (fun x _ => by
          dsimp only [F_base]
          have hne : (some x : BVert T) ≠ none := fun h => by cases h
          simp [hne])
      rw [hc1, hF'0s, Nat.zero_add]; dsimp only [F_base]; simp only [↓reduceIte]
      by_cases hc2 : 2 ≤ c
      · have h1 : 0 < c / 2 := by omega
        simp [hc2, h1]
      · have h1 : ¬ 0 < c / 2 := by omega
        simp [hc2, h1]
    have hbase_J : Jscore T.graph X F_base = Jscore T.graph X' F' + scoreAlone c := by
      unfold Jscore scoreAlone at *; rw [hbase_mass, hF'm, hp, ho, hbase_supp]; dsimp only [X', c] at *
      have h1 : (if X none % 2 = 1 then 1 else 0) = X none % 2 := by split <;> omega
      rw [h1]; split <;> omega
    -- Spare-pair upgrade helper (used when `c = 1` and `∃ u, adj u none ∧ 2 ≤ F' u`):
    have hfire_one : c = 1 → (∃ u : BVert T, T.graph.adj u none ∧ 2 ≤ F' u) →
        ∃ F_new : Board (BVert T), PacketAvailable T.graph X F_new ∧
          mass T.graph F_new = pairSum T.graph X ∧ Jscore T.graph X F_new + 1 = Jscore T.graph X' F' + 2 := by
      rintro hc1 ⟨u, hu_adj, hF'u⟩
      have hne_u : u ≠ none := fun h => T.graph.irrefl none (h ▸ hu_adj)
      let E_b : Board (BVert T) := addBoard E' (single none 1)
      have hr_Eb : Reach T.graph X E_b := by
        rw [hsp, hc1]; exact reach_add_right T.graph (single none 1) (reachPriv_to_reach T.graph none hrE')
      let E_new : Board (BVert T) := fun v => if v = u then E_b u - 2 else if v = none then E_b none + 1 else E_b v
      have hEb_u : 4 ≤ E_b u := by
        unfold E_b addBoard single; simp only [hne_u, ↓reduceIte, Nat.add_zero]; have := h2F' u; omega
      have hEb_0 : 1 ≤ E_b none := by
        unfold E_b addBoard single; simp only [↓reduceIte]; omega
      have hst : Step T.graph E_b E_new :=
        ⟨u, none, hu_adj, by omega, by dsimp only [E_new]; simp only [↓reduceIte]; omega,
         by dsimp only [E_new]; simp only [Ne.symm hne_u, ↓reduceIte],
         fun w h1 h2 => by dsimp only [E_new]; simp only [h1, h2, ↓reduceIte]⟩
      let F_new : Board (BVert T) := fun v => if v = none then 1 else if v = u then F' u - 1 else F' v
      have hnew_avail : PacketAvailable T.graph X F_new := by
        refine ⟨E_new, .tail hr_Eb hst, fun v => ?_⟩
        dsimp only [F_new, E_new, E_b, addBoard, single]
        by_cases h1 : v = none
        · subst h1; simp only [Ne.symm hne_u, ↓reduceIte]; omega
        · by_cases h2 : v = u
          · subst h2; simp only [h1, ↓reduceIte, Nat.add_zero]; have := h2F' v; omega
          · simp only [h1, h2, ↓reduceIte, Nat.add_zero]; exact h2F' v
      have hnew_mass : mass T.graph F_new = pairSum T.graph X := by
        have hF'm_eq : mass T.graph F_new + 1 = mass T.graph F' + 1 := by
          unfold mass
          have h1 : total T.graph.verts (fun v => F_new v + if v = u then 1 else 0) =
              total T.graph.verts (fun v => F' v + if v = none then 1 else 0) :=
            total_congr (fun v _ => by
              dsimp only [F_new]
              by_cases hv0 : v = none
              · subst hv0; simp only [Ne.symm hne_u, ↓reduceIte, hF'0]
              · by_cases hvu : v = u
                · subst hvu; simp only [hv0, ↓reduceIte]; omega
                · simp only [hv0, hvu, ↓reduceIte])
          rw [total_add, total_add, total_ite_eq T.graph.nodup (T.graph.complete u),
              total_ite_eq T.graph.nodup (T.graph.complete none)] at h1
          exact h1
        rw [hp]; dsimp only [X', c] at hF'm hc1 ⊢; rw [hc1]; omega
      have hnew_supp : supportSize T.graph F_new = supportSize T.graph F' + 1 := by
        unfold supportSize support
        rw [filter_len_eq_total_prop, filter_len_eq_total_prop]
        have h1 : total T.graph.verts (fun v => if 0 < F_new v then 1 else 0) =
            total T.graph.verts (fun v => (if 0 < F' v then 1 else 0) + (if v = none then 1 else 0)) :=
          total_congr (fun v _ => by
            dsimp only [F_new]
            by_cases hv0 : v = none
            · subst hv0; simp only [↓reduceIte, hF'0]; simp
            · by_cases hvu : v = u
              · subst hvu; simp only [hv0, ↓reduceIte]
                have h1 : 0 < F' v - 1 := by omega
                have h2 : 0 < F' v := by omega
                simp [h1, h2]
              · simp only [hv0, hvu, ↓reduceIte, Nat.add_zero])
        rw [h1, total_add, total_ite_eq T.graph.nodup (T.graph.complete none)]
      refine ⟨F_new, hnew_avail, hnew_mass, ?_⟩
      unfold Jscore at *; rw [hnew_mass, hF'm, hp, ho, hnew_supp]; dsimp only [X', c] at hc1 hsupp_le ⊢; rw [hc1]
      have hodd1 : (if 1 % 2 = 1 then 1 else 0) = 1 := by decide
      rw [hodd1]; omega
    -- Now case split on `c = 0`, `c = 1`, `c ≥ 2`!
    let r := harvest T.graph none X'
    by_cases hc0 : c = 0
    · refine ⟨F_base, hbase_avail, hbase_mass, ?_⟩
      have hsc : scoreAlone c = 0 := by rw [hc0]; decide
      have hle : scoreB r T.W ≤ scoreJ (r + c) T.W := by
        rw [hc0, Nat.add_zero]; unfold scoreB scoreJ
        by_cases hr0 : r = 0
        · simp [hr0, hW1]
        · by_cases hr1 : r ≤ 1
          · simp [hr0, hr1, hW1]
          · by_cases hr2 : r = 2
            · simp [hr2, hW1]
            · simp [hr0, hr1, hr2, hW1]
      rw [hd]; dsimp only [r] at hle; omega
    · by_cases hc1 : c = 1
      · by_cases hr1 : r ≤ 1
        · refine ⟨F_base, hbase_avail, hbase_mass, ?_⟩
          have hsc : scoreAlone c = 2 := by rw [hc1]; decide
          have hB0 : scoreB r T.W = 0 := by unfold scoreB; simp [hr1]
          have hJ2 : 2 ≤ scoreJ (r + c) T.W := by
            unfold scoreJ; simp only [hW1, show r + c ≠ 0 by omega, ↓reduceIte]; omega
          rw [hd]; dsimp only [r] at hB0 hJ2; omega
        · by_cases hr2 : r = 2
          · by_cases hgt : 2 * T.K < Jscore T.graph X' F'
            · rcases hfire_one hc1 (hcondA hr2 hgt) with ⟨F_new, ha, hm, hJ⟩
              refine ⟨F_new, ha, hm, ?_⟩
              have hB1 : scoreB r T.W = 1 := by unfold scoreB; simp [hr2]
              have hJ2 : scoreJ (r + c) T.W = 2 := by
                unfold scoreJ; rw [hr2, hc1]; simp [hW1]
              rw [hd]; dsimp only [r] at hB1 hJ2; omega
            · refine ⟨F_base, hbase_avail, hbase_mass, ?_⟩
              have hsc : scoreAlone c = 2 := by rw [hc1]; decide
              have hJ2 : scoreJ (r + c) T.W = 2 := by
                unfold scoreJ; rw [hr2, hc1]; simp [hW1]
              rw [hd]; dsimp only [r] at hJ2; omega
          · -- `r ≥ 3`, `c = 1`!
            have hr3 : 3 ≤ r := by omega
            by_cases hW4 : 4 ≤ T.W
            · refine ⟨F_base, hbase_avail, hbase_mass, ?_⟩
              have hsc : scoreAlone c = 2 := by rw [hc1]; decide
              have hdiff : scoreB r T.W + 2 ≤ scoreJ (r + c) T.W := by
                unfold scoreB scoreJ
                have hr_n1 : ¬ r ≤ 1 := by omega
                have hr_n2 : r ≠ 2 := by omega
                have hrc0 : r + c ≠ 0 := by omega
                simp only [hr_n1, hr_n2, hW1, hrc0, ↓reduceIte]
                have h1 : (T.W / 2) * (r + c - 3) = (T.W / 2) * (r - 3) + (T.W / 2) := by
                  have : r + c - 3 = (r - 3) + 1 := by omega
                  rw [this, Nat.mul_add, Nat.mul_one]
                omega
              rw [hd]; dsimp only [r] at hdiff; omega
            · have hW_eq2 : T.W = 2 := by omega
              have hB_eq : scoreB r T.W = r - 1 := by
                unfold scoreB; rw [hW_eq2]; simp [show ¬ r ≤ 1 by omega, show r ≠ 2 by omega]; omega
              have hJ_eq : scoreJ (r + c) T.W = r := by
                unfold scoreJ; rw [hW_eq2, hc1]; simp; omega
              by_cases htight : 2 * T.K + (r - 1) ≤ Jscore T.graph X' F'
              · rcases hfire_one hc1 (hcondB hW_eq2 hr3 htight) with ⟨F_new, ha, hm, hJ⟩
                refine ⟨F_new, ha, hm, ?_⟩
                rw [hd]; dsimp only [r] at hB_eq hJ_eq; omega
              · refine ⟨F_base, hbase_avail, hbase_mass, ?_⟩
                have hsc : scoreAlone c = 2 := by rw [hc1]; decide
                rw [hd]; dsimp only [r] at hJ_eq; omega
      · -- `c ≥ 2`!
        refine ⟨F_base, hbase_avail, hbase_mass, ?_⟩
        have hc2 : 2 ≤ c := by omega
        have hWdiv : 1 ≤ T.W / 2 := by omega
        have hle : scoreB r T.W + scoreAlone c ≤ scoreJ (r + c) T.W := by
          unfold scoreB scoreJ scoreAlone
          have hrc0 : r + c ≠ 0 := by omega
          simp only [hW1, hrc0, ↓reduceIte]
          by_cases hr1 : r ≤ 1
          · simp only [hr1, ↓reduceIte]
            have h1 : 1 * (r + c - 3) ≤ (T.W / 2) * (r + c - 3) := Nat.mul_le_mul_right _ hWdiv
            omega
          · by_cases hr2 : r = 2
            · simp only [hr2, ↓reduceIte]
              have h0 : (if (2 : Nat) ≤ 1 then 0 else 1) = 1 := rfl
              have h1 : 1 * (2 + c - 3) ≤ (T.W / 2) * (2 + c - 3) := Nat.mul_le_mul_right _ hWdiv
              rw [h0]; omega
            · simp only [hr1, hr2, ↓reduceIte]
              have h1 : (T.W / 2) * (r + c - 3) = (T.W / 2) * (r - 3) + (T.W / 2) * c := by
                rw [← Nat.mul_add]; congr 1; omega
              have h2 : 1 * c ≤ (T.W / 2) * c := Nat.mul_le_mul_right c hWdiv
              omega
        rw [hd]; dsimp only [r] at hle; omega

/-- Helper: `Jscore` sum over a `BranchList` `bs` with a root-avoiding packet `F : LVert bs → Nat`. -/
def listMass : ∀ (bs : BranchList), (LVert bs → Nat) → Nat
  | .one T, f => mass T.graph f
  | .cons T bs, f => mass T.graph (fun x => f (Sum.inl x)) + listMass bs (fun x => f (Sum.inr x))

def listSupp : ∀ (bs : BranchList), (LVert bs → Nat) → Nat
  | .one T, f => supportSize T.graph f
  | .cons T bs, f => supportSize T.graph (fun x => f (Sum.inl x)) + listSupp bs (fun x => f (Sum.inr x))

def listPairSum : ∀ (bs : BranchList), (LVert bs → Nat) → Nat
  | .one T, f => pairSum T.graph f
  | .cons T bs, f => pairSum T.graph (fun x => f (Sum.inl x)) + listPairSum bs (fun x => f (Sum.inr x))

def listOddCount : ∀ (bs : BranchList), (LVert bs → Nat) → Nat
  | .one T, f => oddCount T.graph f
  | .cons T bs, f => oddCount T.graph (fun x => f (Sum.inl x)) + listOddCount bs (fun x => f (Sum.inr x))

def listJscore (bs : BranchList) (f F : LVert bs → Nat) : Nat :=
  listMass bs F + 2 * listOddCount bs f - listSupp bs F

theorem listSupp_le_listMass : ∀ (bs : BranchList) (F : LVert bs → Nat),
    listSupp bs F ≤ listMass bs F
  | .one T, F => supportSize_le_mass T.graph F
  | .cons T bs, _F => Nat.add_le_add (supportSize_le_mass T.graph _) (listSupp_le_listMass bs _)

theorem listJscore_cons (T : BlockTree) (bs : BranchList) (f F : LVert (.cons T bs) → Nat) :
    listJscore (.cons T bs) f F =
      Jscore T.graph (fun x => f (Sum.inl x)) (fun x => F (Sum.inl x)) +
      listJscore bs (fun x => f (Sum.inr x)) (fun x => F (Sum.inr x)) := by
  have hs1 := supportSize_le_mass T.graph (fun x => F (Sum.inl x))
  have hs2 := listSupp_le_listMass bs (fun x => F (Sum.inr x))
  change (mass T.graph (fun x => F (Sum.inl x)) + listMass bs (fun x => F (Sum.inr x))) +
      2 * (oddCount T.graph (fun x => f (Sum.inl x)) + listOddCount bs (fun x => f (Sum.inr x))) -
      (supportSize T.graph (fun x => F (Sum.inl x)) + listSupp bs (fun x => F (Sum.inr x))) =
    (mass T.graph (fun x => F (Sum.inl x)) + 2 * oddCount T.graph (fun x => f (Sum.inl x)) -
      supportSize T.graph (fun x => F (Sum.inl x))) +
    (listMass bs (fun x => F (Sum.inr x)) + 2 * listOddCount bs (fun x => f (Sum.inr x)) -
      listSupp bs (fun x => F (Sum.inr x)))
  omega

theorem list_stats_eq_total : ∀ (bs : BranchList) (f : LVert bs → Nat),
    listMass bs f = total (listVerts bs) f ∧
    listSupp bs f = total (listVerts bs) (fun x => if 0 < f x then 1 else 0) ∧
    listPairSum bs f = total (listVerts bs) (fun x => f x / 2) ∧
    listOddCount bs f = total (listVerts bs) (fun x => if f x % 2 = 1 then 1 else 0)
  | .one T, f => by
    let f0 : Board (BVert T) := f
    refine ⟨rfl, ?_, rfl, ?_⟩
    · change supportSize T.graph f0 = _; unfold supportSize support; rw [filter_len_eq_total_prop]; rfl
    · change oddCount T.graph f0 = _; unfold oddCount; rw [filter_len_eq_total_prop]; rfl
  | .cons T bs, f => by
    rcases list_stats_eq_total bs (fun x => f (Sum.inr x)) with ⟨hm, hs, hp, ho⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold listMass; rw [hm, total_listVerts_cons]
    · unfold listSupp; rw [hs]
      have h1 : supportSize T.graph (fun x => f (Sum.inl x)) =
          mass T.graph (fun x => if 0 < f (Sum.inl x) then 1 else 0) := by
        unfold supportSize support mass; rw [filter_len_eq_total_prop]
      rw [h1, ← total_listVerts_cons T bs (fun x => if 0 < f x then 1 else 0)]
    · unfold listPairSum; rw [hp]
      change mass T.graph (fun x => f (Sum.inl x) / 2) + total (listVerts bs) (fun x => f (Sum.inr x) / 2) = _
      rw [← total_listVerts_cons T bs (fun x => f x / 2)]
    · unfold listOddCount; rw [ho]
      have h1 : oddCount T.graph (fun x => f (Sum.inl x)) =
          mass T.graph (fun x => if f (Sum.inl x) % 2 = 1 then 1 else 0) := by
        unfold oddCount mass; rw [filter_len_eq_total_prop]
      rw [h1, ← total_listVerts_cons T bs (fun x => if f x % 2 = 1 then 1 else 0)]

/-- Disjoint reachability inside a `BranchList` (no cross-branch edges). -/
def BranchList.disjGraph (bs : BranchList) : Graph (LVert bs) where
  verts := listVerts bs
  nodup := listVerts_nodup bs
  complete := listVerts_complete bs
  adj := fun u v => listDisjAdj bs u v = true
  irrefl := fun u h => by rw [listDisjAdj_irrefl bs u] at h; cases h
  symm := fun huv => by rw [listDisjAdj_symm]; exact huv

def ListPrivAvail (bs : BranchList) (f F : LVert bs → Nat) : Prop :=
  ∃ E : LVert bs → Nat, Reach bs.disjGraph f E ∧ ∀ x, 2 * F x ≤ E x

/-- Pure arithmetic single-branch bounds for `(S)` and `(J)` inside a clique block! -/
theorem single_branch_S_bound (W M d : Nat) (hWpos : 1 ≤ W) (hWM : W ≤ M) :
    scoreS d W ≤ 2 * W + 2 * M * (d / 2) ∧
    (1 ≤ d / 2 → scoreS d W ≤ 2 * W + 2 + 2 * M * (d / 2 - 1)) := by
  refine ⟨?_, ?_⟩
  · unfold scoreS
    by_cases hd0 : d = 0
    · simp [hd0]
    · simp only [hd0, ↓reduceIte]
      have h1 : W * (d - 1) ≤ W * (2 * (d / 2)) := Nat.mul_le_mul_left W (by omega)
      have h2 : W * (2 * (d / 2)) = 2 * W * (d / 2) := by rw [← Nat.mul_assoc, Nat.mul_comm W 2]
      have h3 : 2 * W * (d / 2) ≤ 2 * M * (d / 2) := Nat.mul_le_mul_right (d / 2) (by omega)
      omega
  · intro hk
    unfold scoreS
    have hd0 : d ≠ 0 := by omega
    simp only [hd0, ↓reduceIte]
    have h1 : W * (d - 1) ≤ W * (2 * (d / 2)) := Nat.mul_le_mul_left W (by omega)
    have h2 : W * (2 * (d / 2)) = 2 * W + 2 * W * (d / 2 - 1) := by
      have : 2 * (d / 2) = 2 + 2 * (d / 2 - 1) := by omega
      rw [this, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm W 2]
    have h3 : 2 * W * (d / 2 - 1) ≤ 2 * M * (d / 2 - 1) := Nat.mul_le_mul_right _ (by omega)
    omega

theorem single_branch_J_bound (W M d : Nat) (hWpos : 1 ≤ W) (hWM : W ≤ M)
    (hWev : W = 1 ∨ W % 2 = 0) :
    scoreJ d W ≤ 2 * W + scoreB (d / 2) (2 * M) ∧
    (2 ≤ d / 2 → scoreJ d W + (2 * M - 1) ≤ 2 * W + M * (d / 2)) ∧
    (d / 2 = 2 → 2 * W < scoreJ d W → W = 1 ∧ d = 5) ∧
    (M = 1 → 3 ≤ d / 2 → 2 * W + (d / 2 - 1) ≤ scoreJ d W → W = 1 ∧ 6 ≤ d) := by
  have h2M2 : (2 * M) / 2 = M := by omega
  rcases hWev with hW1 | hWev2
  · rw [hW1]; unfold scoreJ scoreAlone scoreB; simp only [↓reduceIte, h2M2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hk1 : d / 2 ≤ 1
      · simp only [hk1, ↓reduceIte]; omega
      · by_cases hk2 : d / 2 = 2
        · simp only [hk2, ↓reduceIte]
          have h0 : (if (2 : Nat) ≤ 1 then 0 else 1) = 1 := rfl
          rw [h0]; omega
        · simp only [show ¬ d / 2 ≤ 1 by omega, hk2, ↓reduceIte]
          have h1 : 1 * (d / 2 - 3) ≤ M * (d / 2 - 3) := Nat.mul_le_mul_right _ (by omega)
          omega
    · intro hk2
      have h1 : d / 2 - 2 ≤ M * (d / 2 - 2) := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : M * (d / 2) = 2 * M + M * (d / 2 - 2) := by
        have : d / 2 = 2 + (d / 2 - 2) := by omega
        calc M * (d / 2) = M * (2 + (d / 2 - 2)) := congrArg (M * ·) this
          _ = M * 2 + M * (d / 2 - 2) := Nat.mul_add _ _ _
          _ = 2 * M + M * (d / 2 - 2) := by rw [Nat.mul_comm M 2]
      omega
    · intro hk2 hgt; exact ⟨trivial, by omega⟩
    · intro _ hk3 _; exact ⟨trivial, by omega⟩
  · have hW2 : 2 ≤ W := by omega
    have hWn1 : W ≠ 1 := by omega
    unfold scoreJ scoreB; simp only [hWn1, ↓reduceIte, h2M2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hd0 : d = 0
      · simp [hd0]
      · simp only [hd0, ↓reduceIte]
        by_cases hk1 : d / 2 ≤ 1
        · simp only [hk1, ↓reduceIte]; have : d - 3 = 0 := by omega
          rw [this, Nat.mul_zero]; omega
        · by_cases hk2 : d / 2 = 2
          · simp only [hk2, ↓reduceIte]
            have h1 : (W / 2) * (d - 3) ≤ (W / 2) * 2 := Nat.mul_le_mul_left _ (by omega)
            omega
          · simp only [hk1, hk2, ↓reduceIte]
            have h1 : (W / 2) * (d - 3) ≤ (W / 2) * (2 * (d / 2 - 1)) := Nat.mul_le_mul_left _ (by omega)
            have h2 : (W / 2) * (2 * (d / 2 - 1)) = W * (d / 2 - 1) := by
              rw [← Nat.mul_assoc]; congr 1; omega
            have h3 : W * (d / 2 - 1) = 2 * W + W * (d / 2 - 3) := by
              have : d / 2 - 1 = 2 + (d / 2 - 3) := by omega
              calc W * (d / 2 - 1) = W * (2 + (d / 2 - 3)) := congrArg (W * ·) this
                _ = W * 2 + W * (d / 2 - 3) := Nat.mul_add _ _ _
                _ = 2 * W + W * (d / 2 - 3) := by rw [Nat.mul_comm W 2]
            have h4 : W * (d / 2 - 3) ≤ M * (d / 2 - 3) := Nat.mul_le_mul_right _ hWM
            omega
    · intro hk2
      have hd0 : d ≠ 0 := by omega
      simp only [hd0, ↓reduceIte]
      have h1 : (W / 2) * (d - 3) ≤ (W / 2) * (2 * (d / 2 - 1)) := Nat.mul_le_mul_left _ (by omega)
      have h2 : (W / 2) * (2 * (d / 2 - 1)) = W * (d / 2 - 1) := by rw [← Nat.mul_assoc]; congr 1; omega
      have h3 : W * (d / 2 - 1) + 2 * W = W * (d / 2) + W := by
        have : d / 2 = (d / 2 - 1) + 1 := by omega
        calc W * (d / 2 - 1) + 2 * W = W * (d / 2 - 1) + W + W := by omega
          _ = W * ((d / 2 - 1) + 1) + W := by rw [Nat.mul_add, Nat.mul_one]
          _ = W * (d / 2) + W := by rw [← this]
      have h4 : M * (d / 2) = W * (d / 2) + (M - W) * (d / 2) := by
        rw [← Nat.add_mul]; congr 1; omega
      have h5 : 2 * (M - W) ≤ (M - W) * (d / 2) := by
        rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left (M - W) hk2
      omega
    · intro hk2 hgt
      have hd0 : d ≠ 0 := by omega
      simp only [hd0, ↓reduceIte] at hgt
      have h1 : (W / 2) * (d - 3) ≤ (W / 2) * 2 := Nat.mul_le_mul_left _ (by omega)
      omega
    · intro hM1; omega

theorem scoreB_mono_r (r₁ r₂ W : Nat) (h : r₁ ≤ r₂) : scoreB r₁ W ≤ scoreB r₂ W := by
  unfold scoreB
  by_cases h1 : r₁ ≤ 1
  · simp [h1]
  · by_cases h2 : r₁ = 2
    · simp only [h2, ↓reduceIte]
      by_cases h2' : r₂ = 2
      · simp [h2']
      · simp [show ¬ r₂ ≤ 1 by omega, h2']; omega
    · simp only [h1, h2, ↓reduceIte, show ¬ r₂ ≤ 1 by omega, show r₂ ≠ 2 by omega]
      have := Nat.mul_le_mul_left (W / 2) (by omega : r₁ - 3 ≤ r₂ - 3); omega

theorem scoreB_mono_W (r W₁ W₂ : Nat) (h : W₁ ≤ W₂) : scoreB r W₁ ≤ scoreB r W₂ := by
  unfold scoreB
  split
  · exact Nat.le_refl 0
  · split
    · exact Nat.le_refl 1
    · have := Nat.mul_le_mul_right (r - 3) (by omega : W₁ / 2 ≤ W₂ / 2); omega

theorem scoreB_le_linear (r M : Nat) (hM : 1 ≤ M) (hr : 2 ≤ r) :
    scoreB r (2 * M) + (2 * M - 1) ≤ M * r := by
  unfold scoreB
  have h2M2 : (2 * M) / 2 = M := by omega
  simp only [show ¬ r ≤ 1 by omega, h2M2, ↓reduceIte]
  by_cases hr2 : r = 2
  · subst hr2; simp only [↓reduceIte]; omega
  · simp only [hr2, ↓reduceIte]
    have h1 : M * r = 3 * M + M * (r - 3) := by
      have : r = 3 + (r - 3) := by omega
      calc M * r = M * (3 + (r - 3)) := congrArg (M * ·) this
        _ = M * 3 + M * (r - 3) := Nat.mul_add _ _ _
        _ = 3 * M + M * (r - 3) := by rw [Nat.mul_comm M 3]
    omega

theorem bare_c4_j_arith (qa qb qc ra rb rc k1 k2 kk : Nat)
    (h1 : k1 + k2 = kk) (h2 : k1 + k2 ≤ 2 * rb + 2 * rc) :
    (qa + qb + qc + 2 * (ra + rb + rc) -
      ((qa - (qa - 1)) + ((qb - (qb - 1)) + k1) + ((qc - (qc - 1)) + k2))) + kk =
    (qa - 1 + 2 * ra) + (qb - 1 + 2 * rb) + (qc - 1 + 2 * rc) := by omega

/- **Modular Inductive Steps (`priv_S_J_*`, `list_S_J_*`) and Mutual Core:**
    Each block constructor is proved as a standalone helper lemma so the mutual recursion stays tiny
    and well within `-M1536`! -/
def ListSJ (bs : BranchList) (M : Nat) : Prop :=
  ∀ f : LVert bs → Nat,
    (listMass bs f + listSupp bs f ≤ 2 * bs.sumK + 2 * bs.sumW + scoreS (listHalfHarvest bs f) (2 * M)) ∧
    (∃ F : LVert bs → Nat,
      ListPrivAvail bs f F ∧
      listMass bs F = listPairSum bs f ∧
      listJscore bs f F ≤ 2 * bs.sumK + 2 * bs.sumW + scoreB (listHalfHarvest bs f) (2 * M) ∧
      (listHalfHarvest bs f = 2 → 2 * bs.sumK + 2 * bs.sumW < listJscore bs f F →
        ∃ u : LVert bs, isBranchRoot bs u = true ∧ 2 ≤ F u) ∧
      (M = 1 → 3 ≤ listHalfHarvest bs f →
        2 * bs.sumK + 2 * bs.sumW + (listHalfHarvest bs f - 1) ≤ listJscore bs f F →
        ∃ u : LVert bs, isBranchRoot bs u = true ∧ 2 ≤ F u))


end BlockAssemblyCore

end GraphPebbling.PaperE
