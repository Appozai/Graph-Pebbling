/-
Paper E: Theorem B (Clique/`C_4` Partner Certification) (`PaperE_TheoremB.lean`)

Pure Lean 4.34.1 (no Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Imports `PebblingCore`, `PaperD_TwoPebbling`, `PaperE_SquareCert`, `PaperE_BlockAssemblies`,
and `PaperE_TheoremB_Steps`.
-/

import PebblingCore
import PaperD_TwoPebbling
import PaperE_SquareCert
import PaperE_BlockAssemblies
import PaperE_TheoremB_Steps

open GraphPebbling.Core
open GraphPebbling.PaperD

namespace GraphPebbling.PaperE

section BlockAssemblyCore

noncomputable local instance (priority := low) classicalDecidableB2 (P : Prop) : Decidable P :=
  Classical.propDecidable P

private theorem congrArg₂ {α β γ : Type} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ :=
  ha ▸ hb ▸ rfl

private theorem priv_S_J_leaf : PrivS .leaf ∧ PrivJ .leaf := by
  refine ⟨fun X hX0 => ?_, fun X hX0 => ?_⟩
  · rcases blockTree_W1_stats .leaf rfl X with ⟨hm, hs, _, _, hh⟩
    rw [hm, hs, hh, hX0, BlockTree.K_leaf]; simp [scoreS]
  · rcases blockTree_W1_stats .leaf rfl X with ⟨hm, _, hp, ho, hh⟩
    refine ⟨fun _ => 0, ⟨X, .refl X, fun _ => Nat.zero_le _, rfl⟩, ?_, ?_, ?_, ?_⟩
    · rw [hp, hX0]; exact (blockTree_W1_stats .leaf rfl (fun _ => 0)).1
    · unfold Jscore; rw [(blockTree_W1_stats .leaf rfl (fun _ => 0)).1, ho, hX0]; simp
    · rw [hh, hX0]; intro h; omega
    · intro hW; rw [BlockTree.W_leaf] at hW; omega

private theorem privS_join (T₁ T₂ : BlockTree) (hS1 : PrivS T₁) (hS2 : PrivS T₂) :
    PrivS (.join T₁ T₂) := by
  have hW_eq := BlockTree.W_join T₁ T₂
  have hW1_le : T₁.W ≤ (BlockTree.join T₁ T₂).W := by rw [hW_eq]; omega
  have hW2_le : T₂.W ≤ (BlockTree.join T₁ T₂).W := by rw [hW_eq]; omega
  intro X hX0
  let X₁ := joinLeft X; let X₂ := joinRight X
  have hb1 := hS1 X₁ rfl; have hb2 := hS2 X₂ rfl
  have hh := harvest_join T₁ T₂ X; rw [hX0, Nat.zero_add] at hh
  have hm : mass (BlockTree.join T₁ T₂).graph X = mass T₁.graph X₁ + mass T₂.graph X₂ := by
    rw [mass_join_eq, hX0, Nat.zero_add]
    unfold mass; rw [total_blockVerts, total_blockVerts]
    change total (nonRootVerts T₁) (fun x => X (some (Sum.inl x))) + total (nonRootVerts T₂) (fun x => X (some (Sum.inr x))) =
      (0 + total (nonRootVerts T₁) (fun x => X (some (Sum.inl x)))) + (0 + total (nonRootVerts T₂) (fun x => X (some (Sum.inr x))))
    omega
  have hs : supportSize (BlockTree.join T₁ T₂).graph X = supportSize T₁.graph X₁ + supportSize T₂.graph X₂ := by
    unfold supportSize support
    rw [filter_len_eq_total_prop, filter_len_eq_total_prop, filter_len_eq_total_prop]
    have h1 := mass_join_eq T₁ T₂ (fun v => if 0 < X v then 1 else 0)
    unfold mass at h1; rw [h1, hX0]; simp only [Nat.lt_irrefl, ↓reduceIte, Nat.zero_add]
    rw [total_blockVerts, total_blockVerts]
    change total (nonRootVerts T₁) (fun x => if 0 < X (some (Sum.inl x)) then 1 else 0) +
      total (nonRootVerts T₂) (fun x => if 0 < X (some (Sum.inr x)) then 1 else 0) =
      (0 + total (nonRootVerts T₁) (fun x => if 0 < X (some (Sum.inl x)) then 1 else 0)) +
      (0 + total (nonRootVerts T₂) (fun x => if 0 < X (some (Sum.inr x)) then 1 else 0))
    omega
  let r₁ := harvest T₁.graph none X₁; let r₂ := harvest T₂.graph none X₂
  have hsc : scoreS r₁ T₁.W + scoreS r₂ T₂.W ≤ scoreS (r₁ + r₂) (BlockTree.join T₁ T₂).W := by
    unfold scoreS
    by_cases hr1 : r₁ = 0
    · simp only [hr1, Nat.zero_add, ↓reduceIte]
      by_cases hr2 : r₂ = 0
      · simp [hr2]
      · simp only [hr2, ↓reduceIte]; have := Nat.mul_le_mul_right (r₂ - 1) hW2_le; omega
    · by_cases hr2 : r₂ = 0
      · simp only [hr1, hr2, Nat.add_zero, ↓reduceIte]
        have := Nat.mul_le_mul_right (r₁ - 1) hW1_le; omega
      · simp only [hr1, hr2, show r₁ + r₂ ≠ 0 by omega, ↓reduceIte]
        by_cases hW1 : (BlockTree.join T₁ T₂).W = 1
        · have hT1W : T₁.W = 1 := by have := T₁.W_pos; omega
          have hh1 := (blockTree_W1_stats T₁ hT1W X₁).2.2.2.2
          exact absurd hh1 hr1
        · have hWpos := (BlockTree.join T₁ T₂).W_pos
          have hW2 : 2 ≤ (BlockTree.join T₁ T₂).W := by omega
          have h1 : T₁.W * (r₁ - 1) ≤ (BlockTree.join T₁ T₂).W * (r₁ - 1) := Nat.mul_le_mul_right _ hW1_le
          have h2 : T₂.W * (r₂ - 1) ≤ (BlockTree.join T₁ T₂).W * (r₂ - 1) := Nat.mul_le_mul_right _ hW2_le
          have h3 : (BlockTree.join T₁ T₂).W * (r₁ + r₂ - 1) =
              (BlockTree.join T₁ T₂).W * (r₁ - 1) + (BlockTree.join T₁ T₂).W * (r₂ - 1) + (BlockTree.join T₁ T₂).W := by
            have : r₁ + r₂ - 1 = (r₁ - 1) + (r₂ - 1) + 1 := by omega
            rw [this, Nat.mul_add, Nat.mul_add, Nat.mul_one]
          omega
  rw [hm, hs, hh, BlockTree.K_join]
  change mass T₁.graph X₁ + mass T₂.graph X₂ + (supportSize T₁.graph X₁ + supportSize T₂.graph X₂) ≤
    2 * (T₁.K + T₂.K) + scoreS (r₁ + r₂) (T₁.join T₂).W
  dsimp only [r₁, r₂, X₁, X₂] at hsc hb1 hb2 ⊢; omega

private theorem privJ_join (T₁ T₂ : BlockTree) (hJ1 : PrivJ T₁) (hJ2 : PrivJ T₂) :
    PrivJ (.join T₁ T₂) := by
  have hW_eq := BlockTree.W_join T₁ T₂
  have hW1_le : T₁.W ≤ (BlockTree.join T₁ T₂).W := by rw [hW_eq]; omega
  have hW2_le : T₂.W ≤ (BlockTree.join T₁ T₂).W := by rw [hW_eq]; omega
  intro X hX0
  let X₁ := joinLeft X; let X₂ := joinRight X
  rcases hJ1 X₁ rfl with ⟨F₁, ⟨E₁, hr1, h2F1, hF10⟩, hF1m, hF1J, hA1, hB1⟩
  rcases hJ2 X₂ rfl with ⟨F₂, ⟨E₂, hr2, h2F2, hF20⟩, hF2m, hF2J, hA2, hB2⟩
  let G := (BlockTree.join T₁ T₂).graph
  let ι₁ : BVert T₁ → BVert (.join T₁ T₂) := fun x => match x with | none => none | some v => some (Sum.inl v)
  let ι₂ : BVert T₂ → BVert (.join T₁ T₂) := fun x => match x with | none => none | some v => some (Sum.inr v)
  have hinj1 : ∀ x y, ι₁ x = ι₁ y → x = y := fun x y h => by
    cases x <;> cases y; rfl; cases h; cases h; exact congrArg some (Sum.inl.inj (Option.some.inj h))
  have hinj2 : ∀ x y, ι₂ x = ι₂ y → x = y := fun x y h => by
    cases x <;> cases y; rfl; cases h; cases h; exact congrArg some (Sum.inr.inj (Option.some.inj h))
  have hadj1 : ∀ u v, T₁.graph.adj u v → G.adj (ι₁ u) (ι₁ v) := fun u v huv => by
    cases u <;> cases v
    · exact False.elim (T₁.graph.irrefl none huv)
    · exact huv
    · exact huv
    · exact huv
  have hadj2 : ∀ u v, T₂.graph.adj u v → G.adj (ι₂ u) (ι₂ v) := fun u v huv => by
    cases u <;> cases v
    · exact False.elim (T₂.graph.irrefl none huv)
    · exact huv
    · exact huv
    · exact huv
  have hlift1 := reachPriv_embed_root T₁.graph G none none ι₁ hinj1 rfl hadj1 hr1
  have hlift2 := reachPriv_embed_root T₂.graph G none none ι₂ hinj2 rfl hadj2 hr2
  have hcomb := reachPriv_trans G none (reachPriv_add_right G none _ hlift1) (reachPriv_add_left G none _ hlift2)
  have hinit : leBoard (addBoard (pushBoard T₁.graph ι₁ X₁) (pushBoard T₂.graph ι₂ X₂)) X := fun w => by
    unfold addBoard
    cases w with
    | none =>
      have h1 : pushBoard T₁.graph ι₁ X₁ none = X₁ none := pushBoard_at T₁.graph ι₁ hinj1 X₁ none
      have h2 : pushBoard T₂.graph ι₂ X₂ none = X₂ none := pushBoard_at T₂.graph ι₂ hinj2 X₂ none
      have hsum : pushBoard T₁.graph ι₁ X₁ none + pushBoard T₂.graph ι₂ X₂ none = X₁ none + X₂ none :=
        congrArg₂ (· + ·) h1 h2
      have hle : X₁ none + X₂ none ≤ X none := by simp [X₁, X₂, joinLeft, joinRight]
      exact hsum.symm ▸ hle
    | some sv => cases sv with
      | inl v₁ =>
        have h1 : pushBoard T₁.graph ι₁ X₁ (some (Sum.inl v₁)) = X₁ (some v₁) :=
          pushBoard_at T₁.graph ι₁ hinj1 X₁ (some v₁)
        have h2 : pushBoard T₂.graph ι₂ X₂ (some (Sum.inl v₁)) = 0 :=
          pushBoard_not_img T₂.graph ι₂ X₂ (some (Sum.inl v₁)) (fun u h => by cases u <;> cases h)
        have hsum : pushBoard T₁.graph ι₁ X₁ (some (Sum.inl v₁)) + pushBoard T₂.graph ι₂ X₂ (some (Sum.inl v₁)) = X₁ (some v₁) + 0 :=
          congrArg₂ (· + ·) h1 h2
        have hle : X₁ (some v₁) + 0 ≤ X (some (Sum.inl v₁)) := by simp [X₁, joinLeft]
        exact hsum.symm ▸ hle
      | inr v₂ =>
        have h1 : pushBoard T₁.graph ι₁ X₁ (some (Sum.inr v₂)) = 0 :=
          pushBoard_not_img T₁.graph ι₁ X₁ (some (Sum.inr v₂)) (fun u h => by cases u <;> cases h)
        have h2 : pushBoard T₂.graph ι₂ X₂ (some (Sum.inr v₂)) = X₂ (some v₂) :=
          pushBoard_at T₂.graph ι₂ hinj2 X₂ (some v₂)
        have hsum : pushBoard T₁.graph ι₁ X₁ (some (Sum.inr v₂)) + pushBoard T₂.graph ι₂ X₂ (some (Sum.inr v₂)) = 0 + X₂ (some v₂) :=
          congrArg₂ (· + ·) h1 h2
        have hle : 0 + X₂ (some v₂) ≤ X (some (Sum.inr v₂)) := by simp [X₂, joinRight]
        exact hsum.symm ▸ hle
  rcases reachPriv_mono G none hinit hcomb with ⟨Ef, hrf, hEf⟩
  let F : Board (BVert (.join T₁ T₂)) := fun w => match w with
    | none => 0
    | some (Sum.inl x) => F₁ (some x)
    | some (Sum.inr x) => F₂ (some x)
  have hF_avail : PrivPacketAvail G none X F := by
    refine ⟨Ef, hrf, fun w => ?_, rfl⟩
    have hEfw := hEf w; unfold addBoard at hEfw
    cases w with
    | none => exact Nat.zero_le _
    | some sv => cases sv with
      | inl v₁ =>
        dsimp only [F]
        have h1 : pushBoard T₁.graph ι₁ E₁ (some (Sum.inl v₁)) = E₁ (some v₁) :=
          pushBoard_at T₁.graph ι₁ hinj1 E₁ (some v₁)
        have h2 : E₁ (some v₁) ≤ Ef (some (Sum.inl v₁)) :=
          h1 ▸ Nat.le_trans (Nat.le_add_right _ _) hEfw
        have h3 := h2F1 (some v₁); omega
      | inr v₂ =>
        dsimp only [F]
        have h1 : pushBoard T₂.graph ι₂ E₂ (some (Sum.inr v₂)) = E₂ (some v₂) :=
          pushBoard_at T₂.graph ι₂ hinj2 E₂ (some v₂)
        have h2 : E₂ (some v₂) ≤ Ef (some (Sum.inr v₂)) :=
          h1 ▸ Nat.le_trans (Nat.le_add_left _ _) hEfw
        have h3 := h2F2 (some v₂); omega
  have hjoin_add : ∀ (g : BVert (.join T₁ T₂) → Nat) (g₁ : BVert T₁ → Nat) (g₂ : BVert T₂ → Nat),
      g none = 0 → g₁ none = 0 → g₂ none = 0 →
      (∀ x, g (some (Sum.inl x)) = g₁ (some x)) → (∀ x, g (some (Sum.inr x)) = g₂ (some x)) →
      total G.verts g = total T₁.graph.verts g₁ + total T₂.graph.verts g₂ := fun g g₁ g₂ h0 h1 h2 hl hr => by
    have hm := mass_join_eq T₁ T₂ g
    unfold mass at hm; rw [hm, h0, Nat.zero_add, total_blockVerts, total_blockVerts, h1, h2, Nat.zero_add, Nat.zero_add]
    rw [total_congr (fun x _ => hl x), total_congr (fun x _ => hr x)]
  have hFm : mass G F = pairSum G X := by
    have h1 := hjoin_add F F₁ F₂ rfl hF10 hF20 (fun _ => rfl) (fun _ => rfl)
    have h2 := hjoin_add (fun v => X v / 2) (fun v => X₁ v / 2) (fun v => X₂ v / 2)
      (by rw [hX0]) (by simp [X₁, joinLeft]) (by simp [X₂, joinRight]) (fun _ => rfl) (fun _ => rfl)
    unfold mass pairSum at hF1m hF2m ⊢; omega
  have hJeq : Jscore G X F = Jscore T₁.graph X₁ F₁ + Jscore T₂.graph X₂ F₂ := by
    have hmF := hjoin_add F F₁ F₂ rfl hF10 hF20 (fun _ => rfl) (fun _ => rfl)
    have ho := hjoin_add (fun v => if X v % 2 = 1 then 1 else 0) (fun v => if X₁ v % 2 = 1 then 1 else 0)
      (fun v => if X₂ v % 2 = 1 then 1 else 0) (by rw [hX0]; decide) (by simp [X₁, joinLeft]) (by simp [X₂, joinRight]) (fun _ => rfl) (fun _ => rfl)
    have hs := hjoin_add (fun v => if 0 < F v then 1 else 0) (fun v => if 0 < F₁ v then 1 else 0)
      (fun v => if 0 < F₂ v then 1 else 0) rfl (by rw [hF10]; decide) (by rw [hF20]; decide) (fun _ => rfl) (fun _ => rfl)
    have hs1 := supportSize_le_mass T₁.graph F₁
    have hs2 := supportSize_le_mass T₂.graph F₂
    unfold supportSize support mass at hs1 hs2
    unfold Jscore mass oddCount supportSize support
    rw [filter_len_eq_total_prop] at hs1 hs2
    rw [filter_len_eq_total_prop, filter_len_eq_total_prop, filter_len_eq_total_prop,
        filter_len_eq_total_prop, filter_len_eq_total_prop, filter_len_eq_total_prop]
    omega
  let r₁ := harvest T₁.graph none X₁; let r₂ := harvest T₂.graph none X₂
  have hh : harvest G none X = r₁ + r₂ := by rw [harvest_join, hX0, Nat.zero_add]
  have hW_if_pos : ∀ (U : BlockTree) (B : Board (BVert U)), B none = 0 → 1 ≤ harvest U.graph none B → 2 ≤ U.W := by
    intro U B hB0 hrp
    by_cases h1 : U.W = 1
    · have := (blockTree_W1_stats U h1 B).2.2.2.2; omega
    · have := U.W_pos; omega
  have hscB : scoreB r₁ T₁.W + scoreB r₂ T₂.W ≤ scoreB (r₁ + r₂) (BlockTree.join T₁ T₂).W := by
    by_cases hr1 : r₁ ≤ 1
    · have h0 : scoreB r₁ T₁.W = 0 := by unfold scoreB; simp [hr1]
      rw [h0, Nat.zero_add]
      exact Nat.le_trans (scoreB_mono_W r₂ _ _ hW2_le) (scoreB_mono_r r₂ (r₁ + r₂) _ (by omega))
    · by_cases hr2 : r₂ ≤ 1
      · have h0 : scoreB r₂ T₂.W = 0 := by unfold scoreB; simp [hr2]
        rw [h0, Nat.add_zero]
        exact Nat.le_trans (scoreB_mono_W r₁ _ _ hW1_le) (scoreB_mono_r r₁ (r₁ + r₂) _ (by omega))
      · have hWge2 : 2 ≤ (BlockTree.join T₁ T₂).W := by
          have := hW_if_pos T₁ X₁ rfl (by dsimp only [r₁] at hr1; omega); omega
        have hWdiv : 1 ≤ (BlockTree.join T₁ T₂).W / 2 := by omega
        unfold scoreB
        simp only [hr1, hr2, show ¬ r₁ + r₂ ≤ 1 by omega, show r₁ + r₂ ≠ 2 by omega, ↓reduceIte]
        by_cases h1e : r₁ = 2 <;> by_cases h2e : r₂ = 2
        · simp [h1e, h2e]
        · simp only [h1e, h2e, ↓reduceIte]
          have hA : (T₂.W / 2) * (r₂ - 3) ≤ ((BlockTree.join T₁ T₂).W / 2) * (r₂ - 3) :=
            Nat.mul_le_mul_right _ (by omega)
          have hB : ((BlockTree.join T₁ T₂).W / 2) * (2 + r₂ - 3) =
              ((BlockTree.join T₁ T₂).W / 2) * (r₂ - 3) + 2 * ((BlockTree.join T₁ T₂).W / 2) := by
            have : 2 + r₂ - 3 = (r₂ - 3) + 2 := by omega
            rw [this, Nat.mul_add, Nat.mul_comm _ 2]
          omega
        · simp only [h1e, h2e, ↓reduceIte]
          have hA : (T₁.W / 2) * (r₁ - 3) ≤ ((BlockTree.join T₁ T₂).W / 2) * (r₁ - 3) :=
            Nat.mul_le_mul_right _ (by omega)
          have hB : ((BlockTree.join T₁ T₂).W / 2) * (r₁ + 2 - 3) =
              ((BlockTree.join T₁ T₂).W / 2) * (r₁ - 3) + 2 * ((BlockTree.join T₁ T₂).W / 2) := by
            have : r₁ + 2 - 3 = (r₁ - 3) + 2 := by omega
            rw [this, Nat.mul_add, Nat.mul_comm _ 2]
          omega
        · simp only [h1e, h2e, ↓reduceIte]
          have hA : (T₁.W / 2) * (r₁ - 3) ≤ ((BlockTree.join T₁ T₂).W / 2) * (r₁ - 3) :=
            Nat.mul_le_mul_right _ (by omega)
          have hB : (T₂.W / 2) * (r₂ - 3) ≤ ((BlockTree.join T₁ T₂).W / 2) * (r₂ - 3) :=
            Nat.mul_le_mul_right _ (by omega)
          have hC : ((BlockTree.join T₁ T₂).W / 2) * (r₁ + r₂ - 3) =
              ((BlockTree.join T₁ T₂).W / 2) * (r₁ - 3) + ((BlockTree.join T₁ T₂).W / 2) * (r₂ - 3) +
              3 * ((BlockTree.join T₁ T₂).W / 2) := by
            have : r₁ + r₂ - 3 = (r₁ - 3) + (r₂ - 3) + 3 := by omega
            rw [this, Nat.mul_add, Nat.mul_add, Nat.mul_comm _ 3]
          omega
  have hF1J' : Jscore T₁.graph X₁ F₁ ≤ 2 * T₁.K + scoreB r₁ T₁.W := hF1J
  have hF2J' : Jscore T₂.graph X₂ F₂ ≤ 2 * T₂.K + scoreB r₂ T₂.W := hF2J
  refine ⟨F, hF_avail, hFm, by rw [hJeq, hh, BlockTree.K_join]; omega, ?_, ?_⟩
  · rw [hh, hJeq, BlockTree.K_join]; intro hr2 hgt
    by_cases h1 : r₁ = 2
    · have hr2_0 : r₂ = 0 := by omega
      have hB20 : scoreB r₂ T₂.W = 0 := by rw [hr2_0]; rfl
      rcases hA1 h1 (by omega) with ⟨u1, hu1_adj, hu1_2⟩
      cases u1 with
      | none => rw [hF10] at hu1_2; omega
      | some v1 => exact ⟨some (Sum.inl v1), hu1_adj, hu1_2⟩
    · by_cases h2 : r₂ = 2
      · have hr1_0 : r₁ = 0 := by omega
        have hB10 : scoreB r₁ T₁.W = 0 := by rw [hr1_0]; rfl
        rcases hA2 h2 (by omega) with ⟨u2, hu2_adj, hu2_2⟩
        cases u2 with
        | none => rw [hF20] at hu2_2; omega
        | some v2 => exact ⟨some (Sum.inr v2), hu2_adj, hu2_2⟩
      · have hB10 : scoreB r₁ T₁.W = 0 := by unfold scoreB; simp [show r₁ ≤ 1 by omega]
        have hB20 : scoreB r₂ T₂.W = 0 := by unfold scoreB; simp [show r₂ ≤ 1 by omega]
        omega
  · rw [hh, hJeq, BlockTree.K_join]; intro hW2 hr3 htight
    by_cases h1 : r₁ = 0
    · have hB10 : scoreB r₁ T₁.W = 0 := by rw [h1]; rfl
      have hT2W : T₂.W = 2 := by
        have := hW_if_pos T₂ X₂ rfl (by omega); omega
      rcases hB2 hT2W (by omega) (by omega) with ⟨u2, hu2_adj, hu2_2⟩
      cases u2 with
      | none => rw [hF20] at hu2_2; omega
      | some v2 => exact ⟨some (Sum.inr v2), hu2_adj, hu2_2⟩
    · by_cases h2 : r₂ = 0
      · have hB20 : scoreB r₂ T₂.W = 0 := by rw [h2]; rfl
        have hT1W : T₁.W = 2 := by
          have := hW_if_pos T₁ X₁ rfl (by omega); omega
        rcases hB1 hT1W (by omega) (by omega) with ⟨u1, hu1_adj, hu1_2⟩
        cases u1 with
        | none => rw [hF10] at hu1_2; omega
        | some v1 => exact ⟨some (Sum.inl v1), hu1_adj, hu1_2⟩
      · have hB1_le : scoreB r₁ T₁.W ≤ r₁ - 1 := by
          have hT1W : T₁.W ≤ 2 := by omega
          unfold scoreB; split; omega; split; omega
          have : T₁.W / 2 ≤ 1 := by omega
          have := Nat.mul_le_mul_right (r₁ - 3) this; omega
        have hB2_le : scoreB r₂ T₂.W ≤ r₂ - 1 := by
          have hT2W : T₂.W ≤ 2 := by omega
          unfold scoreB; split; omega; split; omega
          have : T₂.W / 2 ≤ 1 := by omega
          have := Nat.mul_le_mul_right (r₂ - 3) this; omega
        omega

private theorem priv_S_J_clique (bs : BranchList) (hlist : ListSJ bs bs.maxW) :
    PrivS (.clique bs) ∧ PrivJ (.clique bs) := by
  refine ⟨?_, ?_⟩
  · intro X hX0
    let f : LVert bs → Nat := fun x => X (some x)
    have hS := (hlist f).1
    rcases list_stats_eq_total bs f with ⟨hm, hs, _, _⟩
    have hmX : mass (BlockTree.clique bs).graph X = listMass bs f := by
      unfold mass; rw [total_blockVerts, hX0, Nat.zero_add, hm]; rfl
    have hsX : supportSize (BlockTree.clique bs).graph X = listSupp bs f := by
      unfold supportSize support; rw [filter_len_eq_total_prop, total_blockVerts, hX0]; simp only [Nat.lt_irrefl, ↓reduceIte, Nat.zero_add]
      rw [hs]; rfl
    have hhX : harvest (BlockTree.clique bs).graph none X = listHalfHarvest bs f := by
      rw [harvest_clique, hX0, Nat.zero_add]
    rw [hmX, hsX, hhX, BlockTree.K_clique, BlockTree.W_clique]; omega
  · intro X hX0
    let f : LVert bs → Nat := fun x => X (some x)
    rcases (hlist f).2 with ⟨FL, ⟨EL, hrEL, h2FL⟩, hFLm, hFLJ, hLA, hLB⟩
    let G := (BlockTree.clique bs).graph
    let ιS : LVert bs → BVert (.clique bs) := some
    have hinjS : ∀ x y, ιS x = ιS y → x = y := fun _ _ h => Option.some.inj h
    have hlift := reach_embed_priv bs.disjGraph G none ιS hinjS
      (fun _ h => by cases h) (fun u v huv => listDisj_imp_clique bs u v huv) hrEL
    have hinit : leBoard (pushBoard bs.disjGraph ιS f) X := fun w => by
      cases w with
      | none =>
        have h0 : pushBoard bs.disjGraph ιS f none = 0 :=
          pushBoard_not_img bs.disjGraph ιS f none (fun _ h => by cases h)
        exact h0.symm ▸ Nat.zero_le _
      | some x =>
        have h1 : pushBoard bs.disjGraph ιS f (some x) = f x :=
          pushBoard_at bs.disjGraph ιS hinjS f x
        exact h1.symm ▸ Nat.le_refl (X (some x))
    rcases reachPriv_mono G none hinit hlift with ⟨Ef, hrf, hEf⟩
    let F : Board (BVert (.clique bs)) := fun w => match w with | none => 0 | some x => FL x
    have hFavail : PrivPacketAvail G none X F := by
      refine ⟨Ef, hrf, fun w => ?_, rfl⟩
      cases w with
      | none => exact Nat.zero_le _
      | some x =>
        dsimp only [F]
        have h1 : pushBoard bs.disjGraph ιS EL (some x) = EL x :=
          pushBoard_at bs.disjGraph ιS hinjS EL x
        have h2 : EL x ≤ Ef (some x) := h1 ▸ hEf (some x)
        have h3 := h2FL x; omega
    rcases list_stats_eq_total bs f with ⟨_, _, hp_f, ho_f⟩
    rcases list_stats_eq_total bs FL with ⟨hm_F, hs_F, _, _⟩
    have hF0 : F none = 0 := rfl
    have hFm : mass G F = pairSum G X := by
      unfold mass pairSum; rw [total_blockVerts, total_blockVerts, hF0, hX0]; simp only [Nat.zero_div, Nat.zero_add]
      change total (listVerts bs) FL = total (listVerts bs) (fun x => f x / 2)
      rw [← hm_F, ← hp_f, hFLm]
    have hJeq : Jscore G X F = listJscore bs f FL := by
      unfold Jscore listJscore mass oddCount supportSize support
      rw [filter_len_eq_total_prop, filter_len_eq_total_prop, total_blockVerts, total_blockVerts, total_blockVerts, hF0, hX0]
      simp only [Nat.zero_add, Nat.zero_mod, Nat.zero_ne_one, Nat.lt_irrefl, ↓reduceIte]
      have h1 : total (nonRootVerts (.clique bs)) (fun x => F (some x)) = total (listVerts bs) FL := rfl
      have h2 : total (nonRootVerts (.clique bs)) (fun x => if X (some x) % 2 = 1 then 1 else 0) =
          total (listVerts bs) (fun x => if f x % 2 = 1 then 1 else 0) := rfl
      have h3 : total (nonRootVerts (.clique bs)) (fun x => if 0 < F (some x) then 1 else 0) =
          total (listVerts bs) (fun x => if 0 < FL x then 1 else 0) := rfl
      rw [h1, h2, h3, ← hm_F, ← ho_f, ← hs_F]
    have hhX : harvest G none X = listHalfHarvest bs f := by rw [harvest_clique, hX0, Nat.zero_add]
    refine ⟨F, hFavail, hFm, ?_, ?_, ?_⟩
    · rw [hJeq, hhX, BlockTree.K_clique, BlockTree.W_clique]; omega
    · rw [hhX, hJeq, BlockTree.K_clique]; intro hr2 hgt
      rcases hLA hr2 (by omega) with ⟨u, hru, hu2⟩
      exact ⟨some u, hru, hu2⟩
    · rw [hhX, hJeq, BlockTree.K_clique, BlockTree.W_clique]; intro hW2 hr3 htight
      rcases hLB (by omega) hr3 (by omega) with ⟨u, hru, hu2⟩
      exact ⟨some u, hru, hu2⟩

private theorem privS_twoGate (o g₁ g₂ : BlockTree)
    (hSo_p : PrivS o) (hS1_p : PrivS g₁) (hS2_p : PrivS g₂) :
    PrivS (.twoGate (.one o) g₁ g₂) := by
  have hSo := privS_imp_fullS o hSo_p
  have hS1 := privS_imp_fullS g₁ hS1_p
  have hS2 := privS_imp_fullS g₂ hS2_p
  let G := (BlockTree.twoGate (.one o) g₁ g₂).graph
  have hK_eq : (BlockTree.twoGate (.one o) g₁ g₂).K = o.K + g₁.K + g₂.K + sqM o.W g₁.W g₂.W := by
    rw [BlockTree.K_twoGate, BranchList.sumK_one, BranchList.sumW_one, BranchList.maxW_one]
    unfold sqM; omega
  have hW_eq : (BlockTree.twoGate (.one o) g₁ g₂).W = sqW o.W g₁.W g₂.W := by
    rw [BlockTree.W_twoGate, BranchList.maxW_one]; unfold sqW; omega
  intro X hX0
  let Xo : Board (BVert o) := fun v => X (some (Sum.inl v))
  let X1 : Board (BVert g₁) := fun v => X (some (Sum.inr (Sum.inl v)))
  let X2 : Board (BVert g₂) := fun v => X (some (Sum.inr (Sum.inr v)))
  have b0 := hSo Xo; have b1 := hS1 X1; have b2 := hS2 X2
  have hsqS := thm_square_S o.exp g₁.exp g₂.exp (harvest o.graph none Xo) (harvest g₁.graph none X1) (harvest g₂.graph none X2)
  have hm : mass G X = mass o.graph Xo + mass g₁.graph X1 + mass g₂.graph X2 := by
    have h := mass_twoGate_eq (.one o) g₁ g₂ X
    rw [hX0, Nat.zero_add] at h; exact h
  have hs : supportSize G X = supportSize o.graph Xo + supportSize g₁.graph X1 + supportSize g₂.graph X2 := by
    unfold supportSize support
    rw [filter_len_eq_total_prop, filter_len_eq_total_prop, filter_len_eq_total_prop, filter_len_eq_total_prop]
    have h := mass_twoGate_eq (.one o) g₁ g₂ (fun v => if 0 < X v then 1 else 0)
    unfold mass at h; rw [hX0] at h; simp only [Nat.lt_irrefl, ↓reduceIte, Nat.zero_add] at h; exact h
  have hh : harvest G none X = twoGateHarvest (harvest o.graph none Xo / 2) (harvest g₁.graph none X1) (harvest g₂.graph none X2) := by
    rw [harvest_twoGate, hX0, Nat.zero_add]; rfl
  rw [hm, hs, hh, hK_eq, hW_eq]
  change _ ≤ 2 * (o.K + g₁.K + g₂.K + sqM (2 ^ o.exp) (2 ^ g₁.exp) (2 ^ g₂.exp)) +
    scoreS (twoGateHarvest (harvest o.graph none Xo / 2) (harvest g₁.graph none X1) (harvest g₂.graph none X2))
      (sqW (2 ^ o.exp) (2 ^ g₁.exp) (2 ^ g₂.exp))
  change mass o.graph Xo + supportSize o.graph Xo ≤ 2 * o.K + scoreS (harvest o.graph none Xo) (2 ^ o.exp) at b0
  change mass g₁.graph X1 + supportSize g₁.graph X1 ≤ 2 * g₁.K + scoreS (harvest g₁.graph none X1) (2 ^ g₁.exp) at b1
  change mass g₂.graph X2 + supportSize g₂.graph X2 ≤ 2 * g₂.K + scoreS (harvest g₂.graph none X2) (2 ^ g₂.exp) at b2
  omega

private theorem privJ_twoGate_bare (o g₁ g₂ : BlockTree)
    (hoW1 : o.W = 1) (h1W1 : g₁.W = 1) (h2W1 : g₂.W = 1) :
    PrivJ (.twoGate (.one o) g₁ g₂) := by
  let G := (BlockTree.twoGate (.one o) g₁ g₂).graph
  have hK_eq : (BlockTree.twoGate (.one o) g₁ g₂).K = o.K + g₁.K + g₂.K + sqM o.W g₁.W g₂.W := by
    rw [BlockTree.K_twoGate, BranchList.sumK_one, BranchList.sumW_one, BranchList.maxW_one]
    unfold sqM; omega
  have hW_eq : (BlockTree.twoGate (.one o) g₁ g₂).W = sqW o.W g₁.W g₂.W := by
    rw [BlockTree.W_twoGate, BranchList.maxW_one]; unfold sqW; omega
  have hW_ge4 : 4 ≤ (BlockTree.twoGate (.one o) g₁ g₂).W := by
    rw [hW_eq]; unfold sqW; have := o.W_pos; omega
  intro X hX0
  let Xo : Board (BVert o) := fun v => X (some (Sum.inl v))
  let X1 : Board (BVert g₁) := fun v => X (some (Sum.inr (Sum.inl v)))
  let X2 : Board (BVert g₂) := fun v => X (some (Sum.inr (Sum.inr v)))
  let x := harvest o.graph none Xo
  let y := harvest g₁.graph none X1
  let z := harvest g₂.graph none X2
  let r := twoGateHarvest (x / 2) y z
  have hh : harvest G none X = r := by rw [harvest_twoGate, hX0, Nat.zero_add]; rfl
  have hsqJ := thm_square_J o.exp g₁.exp g₂.exp x y z
  change scoreJ x o.W + scoreJ y g₁.W + scoreJ z g₂.W ≤
    sqShift x y z o.W g₁.W g₂.W + 2 * sqM o.W g₁.W g₂.W + sqCap r y z o.W g₁.W g₂.W at hsqJ
  rcases BlockTree.W_eq_one_iff o hoW1 with ⟨hoK0, hoEmpty, hoNil⟩
  rcases BlockTree.W_eq_one_iff g₁ h1W1 with ⟨h1K0, h1Empty, h1Nil⟩
  rcases BlockTree.W_eq_one_iff g₂ h2W1 with ⟨h2K0, h2Empty, h2Nil⟩
  let vo : BVert (.twoGate (.one o) g₁ g₂) := some (Sum.inl none)
  let v1 : BVert (.twoGate (.one o) g₁ g₂) := some (Sum.inr (Sum.inl none))
  let v2 : BVert (.twoGate (.one o) g₁ g₂) := some (Sum.inr (Sum.inr none))
  have hstats_2g : ∀ B : Board (BVert (.twoGate (.one o) g₁ g₂)), B none = 0 →
      mass G B = B vo + B v1 + B v2 ∧
      supportSize G B = (if 0 < B vo then 1 else 0) + (if 0 < B v1 then 1 else 0) + (if 0 < B v2 then 1 else 0) ∧
      pairSum G B = B vo / 2 + B v1 / 2 + B v2 / 2 ∧
      oddCount G B = (if B vo % 2 = 1 then 1 else 0) + (if B v1 % 2 = 1 then 1 else 0) + (if B v2 % 2 = 1 then 1 else 0) := by
    intro B hB0
    have htot : ∀ f : BVert (.twoGate (.one o) g₁ g₂) → Nat, f none = 0 →
        total G.verts f = f vo + f v1 + f v2 := fun f hf0 => by
      have hm := mass_twoGate_eq (.one o) g₁ g₂ f
      unfold mass at hm; rw [hf0, Nat.zero_add] at hm
      have hA : total (listVerts (.one o)) (fun u => f (some (Sum.inl u))) = f vo := by
        change total (blockVerts o) (fun u => f (some (Sum.inl u))) = f vo
        unfold blockVerts; rw [hoNil, List.map_nil, total_cons, total_nil, Nat.add_zero]
      have hB : total g₁.graph.verts (fun u => f (some (Sum.inr (Sum.inl u)))) = f v1 := by
        rw [total_blockVerts, h1Nil]; simp [total, v1]
      have hC : total g₂.graph.verts (fun u => f (some (Sum.inr (Sum.inr u)))) = f v2 := by
        rw [total_blockVerts, h2Nil]; simp [total, v2]
      rw [hm, hA, hB, hC]
    refine ⟨htot B hB0, ?_, htot (fun v => B v / 2) (by rw [hB0]), ?_⟩
    · unfold supportSize support; rw [filter_len_eq_total_prop]
      exact htot (fun v => if 0 < B v then 1 else 0) (by rw [hB0]; decide)
    · unfold oddCount; rw [filter_len_eq_total_prop]
      exact htot (fun v => if B v % 2 = 1 then 1 else 0) (by rw [hB0]; decide)
  have hx_eq : x = X vo := (blockTree_W1_stats o hoW1 Xo).2.2.2.2
  have hy_eq : y = X v1 := (blockTree_W1_stats g₁ h1W1 X1).2.2.2.2
  have hz_eq : z = X v2 := (blockTree_W1_stats g₂ h2W1 X2).2.2.2.2
  let g := sqShift x y z 1 1 1
  let s1 := if 1 ≤ g ∧ y = 1 then 1 else 0
  let s2 := g - s1
  have hg_bound : g ≤ (if y = 1 then 1 else 0) + (if z = 1 then 1 else 0) ∧ (1 ≤ g → g + 1 ≤ x / 2) := by
    dsimp only [g]; unfold sqShift; simp only [and_self, ↓reduceIte]; split <;> split <;> omega
  have hg_le2 : g ≤ 2 := by have := hg_bound.1; split at this <;> split at this <;> omega
  have hg_pos_x : 1 ≤ g → g + 1 ≤ x / 2 := hg_bound.2
  have hs1_01 : s1 = 0 ∨ s1 = 1 := by dsimp only [s1]; split <;> omega
  have hs_sum : s1 + s2 = g := by dsimp only [s1, s2]; split <;> omega
  have hs1_imp : s1 = 1 → y = 1 := by dsimp only [s1]; split <;> omega
  have hs2_props : s2 ≤ 1 ∧ (s2 = 1 → z = 1) := by
    have hb := hg_bound.1
    by_cases hy1 : y = 1 <;> by_cases hz1 : z = 1
    · simp only [hy1, hz1, ↓reduceIte] at hb; dsimp only [s2, s1]; simp only [hy1, and_true]; split <;> omega
    · simp only [hy1, hz1, ↓reduceIte] at hb; dsimp only [s2, s1]; simp only [hy1, and_true]; split <;> omega
    · simp only [hy1, hz1, ↓reduceIte] at hb; dsimp only [s2, s1]; simp only [hy1, and_false, ↓reduceIte]; omega
    · simp only [hy1, hz1, ↓reduceIte] at hb; dsimp only [s2, s1]; simp only [hy1, and_false, ↓reduceIte]; omega
  have hs2_le : s2 ≤ 1 := hs2_props.1
  have hs2_imp : s2 = 1 → z = 1 := hs2_props.2
  have hvo_v1 : G.adj vo v1 := rfl
  have hvo_v2 : G.adj vo v2 := rfl
  have hvo_ne0 : vo ≠ none := fun h => by dsimp only [vo] at h; cases h
  have hv1_ne0 : v1 ≠ none := fun h => by dsimp only [v1] at h; cases h
  have hv2_ne0 : v2 ≠ none := fun h => by dsimp only [v2] at h; cases h
  have hvo_ne_v1 : vo ≠ v1 := fun h => by dsimp only [vo, v1] at h; cases (Option.some.inj h)
  have hvo_ne_v2 : vo ≠ v2 := fun h => by dsimp only [vo, v2] at h; cases (Option.some.inj h)
  have hv1_ne_v2 : v1 ≠ v2 := fun h => by dsimp only [v1, v2] at h; cases (Sum.inr.inj (Option.some.inj h))
  let E1 : Board (BVert (.twoGate (.one o) g₁ g₂)) :=
    fun w => if w = vo then X vo - 2 * s1 else if w = v1 then X v1 + s1 else X w
  have hr1 : ReachPriv G none X E1 := by
    by_cases h1 : s1 = 0
    · have heq : E1 = X := funext (fun w => by
        dsimp only [E1]; rw [h1]
        by_cases hwa : w = vo; · subst hwa; simp
        · by_cases hwb : w = v1; · subst hwb; simp [hwa]
          · simp [hwa, hwb])
      rw [heq]; exact .refl X
    · have hs1_1 : s1 = 1 := by omega
      have h2x : 2 ≤ X vo := by have := hg_pos_x (by omega); omega
      refine .tail (.refl X) ⟨vo, v1, hvo_ne0, hv1_ne0, hvo_v1, h2x, ?_, ?_, ?_⟩
      · dsimp only [E1]; simp only [↓reduceIte, hs1_1]; omega
      · dsimp only [E1]; simp only [Ne.symm hvo_ne_v1, ↓reduceIte, hs1_1]
      · intro w hwa hwb; dsimp only [E1]; simp [hwa, hwb]
  let E2 : Board (BVert (.twoGate (.one o) g₁ g₂)) :=
    fun w => if w = vo then E1 vo - 2 * s2 else if w = v2 then E1 v2 + s2 else E1 w
  have hr2 : ReachPriv G none E1 E2 := by
    by_cases h2 : s2 = 0
    · have heq : E2 = E1 := funext (fun w => by
        dsimp only [E2]; rw [h2]
        by_cases hwa : w = vo; · subst hwa; simp
        · by_cases hwb : w = v2; · subst hwb; simp [hwa]
          · simp [hwa, hwb])
      rw [heq]; exact .refl E1
    · have hs2_1 : s2 = 1 := by omega
      have hE1_vo : 2 ≤ E1 vo := by
        dsimp only [E1]; simp only [↓reduceIte]; have := hg_pos_x (by omega); omega
      refine .tail (.refl E1) ⟨vo, v2, hvo_ne0, hv2_ne0, hvo_v2, hE1_vo, ?_, ?_, ?_⟩
      · dsimp only [E2]; simp only [↓reduceIte, hs2_1]; omega
      · dsimp only [E2]; simp only [Ne.symm hvo_ne_v2, ↓reduceIte, hs2_1]
      · intro w hwa hwb; dsimp only [E2]; simp [hwa, hwb]
  let F : Board (BVert (.twoGate (.one o) g₁ g₂)) :=
    fun w => if w = vo then x / 2 - g else if w = v1 then y / 2 + s1 else if w = v2 then z / 2 + s2 else 0
  have hF0 : F none = 0 := by
    dsimp only [F]; simp [Ne.symm hvo_ne0, Ne.symm hv1_ne0, Ne.symm hv2_ne0]
  have hFavail : PrivPacketAvail G none X F := by
    refine ⟨E2, reachPriv_trans G none hr1 hr2, fun w => ?_, hF0⟩
    dsimp only [F, E2, E1]
    by_cases hw0 : w = vo
    · subst hw0; simp only [↓reduceIte]; omega
    · by_cases hw1 : w = v1
      · subst hw1; simp only [hw0, ↓reduceIte, hv1_ne_v2]
        by_cases h : s1 = 1
        · have hy1 := hs1_imp h; rw [h]; omega
        · have h0 : s1 = 0 := by omega
          rw [h0]; omega
      · by_cases hw2 : w = v2
        · subst hw2; simp only [hw0, hw1, ↓reduceIte]
          by_cases h : s2 = 1
          · have hz1 := hs2_imp h; rw [h]; omega
          · have h0 : s2 = 0 := by omega
            rw [h0]; omega
        · simp only [hw0, hw1, hw2, ↓reduceIte]; exact Nat.zero_le _
  rcases hstats_2g X hX0 with ⟨_, _, hXp, hXo⟩
  rcases hstats_2g F hF0 with ⟨hFm_eq, hFs_eq, _, _⟩
  have hFvo : F vo = x / 2 - g := by dsimp only [F]; simp
  have hFv1 : F v1 = y / 2 + s1 := by dsimp only [F]; simp [Ne.symm hvo_ne_v1]
  have hFv2 : F v2 = z / 2 + s2 := by dsimp only [F]; simp [Ne.symm hvo_ne_v2, Ne.symm hv1_ne_v2]
  have hFm : mass G F = pairSum G X := by
    rw [hFm_eq, hXp, hFvo, hFv1, hFv2]
    have hg_le_x : g ≤ x / 2 := by
      by_cases hg0 : g = 0; omega; have := hg_pos_x (by omega); omega
    omega
  have hJ_le_sq : Jscore G X F + g = scoreAlone x + scoreAlone y + scoreAlone z := by
    unfold Jscore scoreAlone; rw [hFm, hXp, hXo, hFs_eq, hFvo, hFv1, hFv2, ← hx_eq, ← hy_eq, ← hz_eq]
    have hso : (if 0 < x / 2 - g then 1 else 0) = (if 0 < x / 2 then 1 else 0) := by
      by_cases hg0 : g = 0
      · rw [hg0, Nat.sub_zero]
      · have := hg_pos_x (by omega); simp [show 0 < x / 2 - g by omega, show 0 < x / 2 by omega]
    have hs1_eq : (if 0 < y / 2 + s1 then 1 else 0) = (if 0 < y / 2 then 1 else 0) + s1 := by
      by_cases h : s1 = 1
      · have hy1 := hs1_imp h; rw [h, hy1]; decide
      · have h0 : s1 = 0 := by omega
        rw [h0]; simp
    have hs2_eq : (if 0 < z / 2 + s2 then 1 else 0) = (if 0 < z / 2 then 1 else 0) + s2 := by
      by_cases h : s2 = 1
      · have hz1 := hs2_imp h; rw [h, hz1]; decide
      · have h0 : s2 = 0 := by omega
        rw [h0]; simp
    rw [hso, hs1_eq, hs2_eq]
    have hx_al : (if 0 < x / 2 then 1 else 0) = x / 2 - (x / 2 - 1) := by split <;> omega
    have hy_al : (if 0 < y / 2 then 1 else 0) = y / 2 - (y / 2 - 1) := by split <;> omega
    have hz_al : (if 0 < z / 2 then 1 else 0) = z / 2 - (z / 2 - 1) := by split <;> omega
    have hox : (if x % 2 = 1 then 1 else 0) = x % 2 := by split <;> omega
    have hoy : (if y % 2 = 1 then 1 else 0) = y % 2 := by split <;> omega
    have hoz : (if z % 2 = 1 then 1 else 0) = z % 2 := by split <;> omega
    have hs_le_odd : s1 + s2 ≤ 2 * (y % 2) + 2 * (z % 2) := by
      have a1 : s1 ≤ 2 * (y % 2) := by
        by_cases h : s1 = 1; · rw [h, hs1_imp h]; decide
        · have h0 : s1 = 0 := by omega
          rw [h0]; omega
      have a2 : s2 ≤ 2 * (z % 2) := by
        by_cases h : s2 = 1; · rw [h, hs2_imp h]; decide
        · have h0 : s2 = 0 := by omega
          rw [h0]; omega
      omega
    rw [hx_al, hy_al, hz_al, hox, hoy, hoz]
    exact bare_c4_j_arith (x / 2) (y / 2) (z / 2) (x % 2) (y % 2) (z % 2) s1 s2 g hs_sum hs_le_odd
  rw [hoW1, h1W1, h2W1] at hsqJ
  have hscoreJ1 : ∀ d, scoreJ d 1 = scoreAlone d := fun d => by unfold scoreJ; simp
  rw [hscoreJ1, hscoreJ1, hscoreJ1] at hsqJ
  have hJ_cap : Jscore G X F ≤ 2 * (BlockTree.twoGate (.one o) g₁ g₂).K + sqCap r y z 1 1 1 := by
    rw [hK_eq, hoK0, h1K0, h2K0, hoW1, h1W1, h2W1]; dsimp only [g] at hJ_le_sq; omega
  have hcap_le : sqCap r y z 1 1 1 ≤ scoreB r (BlockTree.twoGate (.one o) g₁ g₂).W := by
    rw [hW_eq, hoW1, h1W1, h2W1]; unfold sqCap scoreB
    by_cases hr2lt : r < 2
    · simp [hr2lt, show r ≤ 1 by omega]
    · by_cases hr2 : r = 2
      · simp [hr2]; split <;> omega
      · simp [hr2lt, hr2, show ¬ r ≤ 1 by omega]
  have hJ_cap' : Jscore (BlockTree.twoGate (.one o) g₁ g₂).graph X F ≤
      2 * (BlockTree.twoGate (.one o) g₁ g₂).K + sqCap r y z 1 1 1 := hJ_cap
  refine ⟨F, hFavail, hFm, by rw [hh]; omega, ?_, ?_⟩
  · rw [hh]; intro hr2 hgt
    have hcap_pos : 0 < sqCap r y z 1 1 1 := by omega
    rw [hr2] at hcap_pos; unfold sqCap at hcap_pos
    simp only [show ¬ (2 : Nat) < 2 by omega, ↓reduceIte] at hcap_pos
    have hmax4 : 4 ≤ max y z := by
      by_cases h : 4 ≤ max y z
      · exact h
      · simp [h] at hcap_pos
    by_cases hy4 : 4 ≤ y
    · exact ⟨v1, rfl, by rw [hFv1]; omega⟩
    · exact ⟨v2, rfl, by rw [hFv2]; omega⟩
  · intro hW2; omega

private theorem privJ_twoGate_nonbare (o g₁ g₂ : BlockTree)
    (hall1 : ¬ (o.W = 1 ∧ g₁.W = 1 ∧ g₂.W = 1))
    (hJo_p : PrivJ o) (hJ1_p : PrivJ g₁) (hJ2_p : PrivJ g₂) :
    PrivJ (.twoGate (.one o) g₁ g₂) := by
  have hJo := privJ_imp_fullJ o hJo_p
  have hJ1 := privJ_imp_fullJ g₁ hJ1_p
  have hJ2 := privJ_imp_fullJ g₂ hJ2_p
  let G := (BlockTree.twoGate (.one o) g₁ g₂).graph
  have hK_eq : (BlockTree.twoGate (.one o) g₁ g₂).K = o.K + g₁.K + g₂.K + sqM o.W g₁.W g₂.W := by
    rw [BlockTree.K_twoGate, BranchList.sumK_one, BranchList.sumW_one, BranchList.maxW_one]
    unfold sqM; omega
  have hW_eq : (BlockTree.twoGate (.one o) g₁ g₂).W = sqW o.W g₁.W g₂.W := by
    rw [BlockTree.W_twoGate, BranchList.maxW_one]; unfold sqW; omega
  have hW_ge4 : 4 ≤ (BlockTree.twoGate (.one o) g₁ g₂).W := by
    rw [hW_eq]; unfold sqW; have := o.W_pos; omega
  intro X hX0
  let Xo : Board (BVert o) := fun v => X (some (Sum.inl v))
  let X1 : Board (BVert g₁) := fun v => X (some (Sum.inr (Sum.inl v)))
  let X2 : Board (BVert g₂) := fun v => X (some (Sum.inr (Sum.inr v)))
  let x := harvest o.graph none Xo
  let y := harvest g₁.graph none X1
  let z := harvest g₂.graph none X2
  let r := twoGateHarvest (x / 2) y z
  have hh : harvest G none X = r := by rw [harvest_twoGate, hX0, Nat.zero_add]; rfl
  have hsqJ := thm_square_J o.exp g₁.exp g₂.exp x y z
  change scoreJ x o.W + scoreJ y g₁.W + scoreJ z g₂.W ≤
    sqShift x y z o.W g₁.W g₂.W + 2 * sqM o.W g₁.W g₂.W + sqCap r y z o.W g₁.W g₂.W at hsqJ
  rcases hJo Xo with ⟨Fo, ⟨Eo, hro, h2Fo⟩, hFom, hFoJ⟩
  rcases hJ1 X1 with ⟨F1, ⟨E1, hr1, h2F1⟩, hF1m, hF1J⟩
  rcases hJ2 X2 with ⟨F2, ⟨E2, hr2, h2F2⟩, hF2m, hF2J⟩
  let ιO : BVert o → BVert (.twoGate (.one o) g₁ g₂) := fun v => some (Sum.inl v)
  let ι1 : BVert g₁ → BVert (.twoGate (.one o) g₁ g₂) := fun v => some (Sum.inr (Sum.inl v))
  let ι2 : BVert g₂ → BVert (.twoGate (.one o) g₁ g₂) := fun v => some (Sum.inr (Sum.inr v))
  have hinjO : ∀ u v, ιO u = ιO v → u = v := fun _ _ h => Sum.inl.inj (Option.some.inj h)
  have hinj1 : ∀ u v, ι1 u = ι1 v → u = v := fun _ _ h => Sum.inl.inj (Sum.inr.inj (Option.some.inj h))
  have hinj2 : ∀ u v, ι2 u = ι2 v → u = v := fun _ _ h => Sum.inr.inj (Sum.inr.inj (Option.some.inj h))
  have hliftO := reach_embed_priv o.graph G none ιO hinjO (fun _ h => by cases h) (fun _ _ h => h) hro
  have hlift1 := reach_embed_priv g₁.graph G none ι1 hinj1 (fun _ h => by cases h) (fun _ _ h => h) hr1
  have hlift2 := reach_embed_priv g₂.graph G none ι2 hinj2 (fun _ h => by cases h) (fun _ _ h => h) hr2
  have hcomb := reachPriv_trans G none (reachPriv_add_right G none _ hliftO)
    (reachPriv_add_left G none _ (reachPriv_trans G none (reachPriv_add_right G none _ hlift1) (reachPriv_add_left G none _ hlift2)))
  have hinit : leBoard (addBoard (pushBoard o.graph ιO Xo)
      (addBoard (pushBoard g₁.graph ι1 X1) (pushBoard g₂.graph ι2 X2))) X := fun w => by
    unfold addBoard
    cases w with
    | none =>
      have h0 := pushBoard_not_img o.graph ιO Xo none (fun _ h => by cases h)
      have h1 := pushBoard_not_img g₁.graph ι1 X1 none (fun _ h => by cases h)
      have h2 := pushBoard_not_img g₂.graph ι2 X2 none (fun _ h => by cases h)
      have hs : pushBoard o.graph ιO Xo none + (pushBoard g₁.graph ι1 X1 none + pushBoard g₂.graph ι2 X2 none) = 0 + (0 + 0) :=
        congrArg₂ (· + ·) h0 (congrArg₂ (· + ·) h1 h2)
      exact hs.symm ▸ Nat.zero_le _
    | some s => cases s with
      | inl v =>
        have h0 : pushBoard o.graph ιO Xo (some (Sum.inl v)) = Xo v := pushBoard_at o.graph ιO hinjO Xo v
        have h1 : pushBoard g₁.graph ι1 X1 (some (Sum.inl v)) = 0 := pushBoard_not_img g₁.graph ι1 X1 (some (Sum.inl v)) (fun _ h => by cases (Option.some.inj h))
        have h2 : pushBoard g₂.graph ι2 X2 (some (Sum.inl v)) = 0 := pushBoard_not_img g₂.graph ι2 X2 (some (Sum.inl v)) (fun _ h => by cases (Option.some.inj h))
        have hs : pushBoard o.graph ιO Xo (some (Sum.inl v)) + (pushBoard g₁.graph ι1 X1 (some (Sum.inl v)) + pushBoard g₂.graph ι2 X2 (some (Sum.inl v))) = Xo v + (0 + 0) :=
          congrArg₂ (· + ·) h0 (congrArg₂ (· + ·) h1 h2)
        have hle : Xo v + (0 + 0) ≤ X (some (Sum.inl v)) := by simp [Xo]
        exact hs.symm ▸ hle
      | inr g => cases g with
        | inl v =>
          have h0 : pushBoard o.graph ιO Xo (some (Sum.inr (Sum.inl v))) = 0 := pushBoard_not_img o.graph ιO Xo (some (Sum.inr (Sum.inl v))) (fun _ h => by cases (Option.some.inj h))
          have h1 : pushBoard g₁.graph ι1 X1 (some (Sum.inr (Sum.inl v))) = X1 v := pushBoard_at g₁.graph ι1 hinj1 X1 v
          have h2 : pushBoard g₂.graph ι2 X2 (some (Sum.inr (Sum.inl v))) = 0 := pushBoard_not_img g₂.graph ι2 X2 (some (Sum.inr (Sum.inl v))) (fun _ h => by cases (Sum.inr.inj (Option.some.inj h)))
          have hs : pushBoard o.graph ιO Xo (some (Sum.inr (Sum.inl v))) + (pushBoard g₁.graph ι1 X1 (some (Sum.inr (Sum.inl v))) + pushBoard g₂.graph ι2 X2 (some (Sum.inr (Sum.inl v)))) = 0 + (X1 v + 0) :=
            congrArg₂ (· + ·) h0 (congrArg₂ (· + ·) h1 h2)
          have hle : 0 + (X1 v + 0) ≤ X (some (Sum.inr (Sum.inl v))) := by simp [X1]
          exact hs.symm ▸ hle
        | inr v =>
          have h0 : pushBoard o.graph ιO Xo (some (Sum.inr (Sum.inr v))) = 0 := pushBoard_not_img o.graph ιO Xo (some (Sum.inr (Sum.inr v))) (fun _ h => by cases (Option.some.inj h))
          have h1 : pushBoard g₁.graph ι1 X1 (some (Sum.inr (Sum.inr v))) = 0 := pushBoard_not_img g₁.graph ι1 X1 (some (Sum.inr (Sum.inr v))) (fun _ h => by cases (Sum.inr.inj (Option.some.inj h)))
          have h2 : pushBoard g₂.graph ι2 X2 (some (Sum.inr (Sum.inr v))) = X2 v := pushBoard_at g₂.graph ι2 hinj2 X2 v
          have hs : pushBoard o.graph ιO Xo (some (Sum.inr (Sum.inr v))) + (pushBoard g₁.graph ι1 X1 (some (Sum.inr (Sum.inr v))) + pushBoard g₂.graph ι2 X2 (some (Sum.inr (Sum.inr v)))) = 0 + (0 + X2 v) :=
            congrArg₂ (· + ·) h0 (congrArg₂ (· + ·) h1 h2)
          have hle : 0 + (0 + X2 v) ≤ X (some (Sum.inr (Sum.inr v))) := by simp [X2]
          exact hs.symm ▸ hle
  rcases reachPriv_mono G none hinit hcomb with ⟨Ef, hrf, hEf⟩
  let F : Board (BVert (.twoGate (.one o) g₁ g₂)) := fun w => match w with
    | none => 0
    | some (Sum.inl v) => Fo v
    | some (Sum.inr (Sum.inl v)) => F1 v
    | some (Sum.inr (Sum.inr v)) => F2 v
  have hFavail : PrivPacketAvail G none X F := by
    refine ⟨Ef, hrf, fun w => ?_, rfl⟩
    have hEfw := hEf w; unfold addBoard at hEfw
    cases w with
    | none => exact Nat.zero_le _
    | some s => cases s with
      | inl v =>
        dsimp only [F]
        have h0 : pushBoard o.graph ιO Eo (some (Sum.inl v)) = Eo v := pushBoard_at o.graph ιO hinjO Eo v
        have h1 : Eo v ≤ Ef (some (Sum.inl v)) := h0 ▸ Nat.le_trans (Nat.le_add_right _ _) hEfw
        have h2 := h2Fo v; dsimp only at h2; omega
      | inr g => cases g with
        | inl v =>
          dsimp only [F]
          have h0 : pushBoard g₁.graph ι1 E1 (some (Sum.inr (Sum.inl v))) = E1 v := pushBoard_at g₁.graph ι1 hinj1 E1 v
          have h1 : E1 v ≤ Ef (some (Sum.inr (Sum.inl v))) :=
            h0 ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_left _ _) hEfw)
          have h2 := h2F1 v; dsimp only at h2; omega
        | inr v =>
          dsimp only [F]
          have h0 : pushBoard g₂.graph ι2 E2 (some (Sum.inr (Sum.inr v))) = E2 v := pushBoard_at g₂.graph ι2 hinj2 E2 v
          have h1 : E2 v ≤ Ef (some (Sum.inr (Sum.inr v))) :=
            h0 ▸ Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_left _ _) hEfw)
          have h2 := h2F2 v; dsimp only at h2; omega
  have h2g_sum : ∀ f : BVert (.twoGate (.one o) g₁ g₂) → Nat, f none = 0 →
      total G.verts f = total o.graph.verts (fun v => f (some (Sum.inl v))) +
        total g₁.graph.verts (fun v => f (some (Sum.inr (Sum.inl v)))) +
        total g₂.graph.verts (fun v => f (some (Sum.inr (Sum.inr v)))) := fun f hf0 => by
    have hm := mass_twoGate_eq (.one o) g₁ g₂ f
    unfold mass at hm; rw [hf0, Nat.zero_add] at hm; exact hm
  have hFm : mass G F = pairSum G X := by
    unfold mass pairSum
    rw [h2g_sum F rfl, h2g_sum (fun v => X v / 2) (by rw [hX0])]
    change mass o.graph Fo + mass g₁.graph F1 + mass g₂.graph F2 =
      pairSum o.graph Xo + pairSum g₁.graph X1 + pairSum g₂.graph X2
    omega
  have hJeq : Jscore G X F = Jscore o.graph Xo Fo + Jscore g₁.graph X1 F1 + Jscore g₂.graph X2 F2 := by
    have hs0 := supportSize_le_mass o.graph Fo
    have hs1 := supportSize_le_mass g₁.graph F1
    have hs2 := supportSize_le_mass g₂.graph F2
    unfold supportSize support mass at hs0 hs1 hs2
    rw [filter_len_eq_total_prop] at hs0 hs1 hs2
    unfold Jscore mass oddCount supportSize support
    rw [filter_len_eq_total_prop, filter_len_eq_total_prop, filter_len_eq_total_prop, filter_len_eq_total_prop,
        filter_len_eq_total_prop, filter_len_eq_total_prop, filter_len_eq_total_prop, filter_len_eq_total_prop]
    rw [h2g_sum F rfl,
        h2g_sum (fun v => if X v % 2 = 1 then 1 else 0) (by rw [hX0]; decide),
        h2g_sum (fun v => if 0 < F v then 1 else 0) rfl]
    change (total o.graph.verts Fo + total g₁.graph.verts F1 + total g₂.graph.verts F2) +
        2 * (total o.graph.verts (fun v => if Xo v % 2 = 1 then 1 else 0) +
             total g₁.graph.verts (fun v => if X1 v % 2 = 1 then 1 else 0) +
             total g₂.graph.verts (fun v => if X2 v % 2 = 1 then 1 else 0)) -
        (total o.graph.verts (fun v => if 0 < Fo v then 1 else 0) +
         total g₁.graph.verts (fun v => if 0 < F1 v then 1 else 0) +
         total g₂.graph.verts (fun v => if 0 < F2 v then 1 else 0)) = _
    omega
  have hsh0 : sqShift x y z o.W g₁.W g₂.W = 0 := by unfold sqShift; simp [hall1]
  have hcap_le : sqCap r y z o.W g₁.W g₂.W ≤ scoreB r (BlockTree.twoGate (.one o) g₁ g₂).W := by
    rw [hW_eq]; unfold sqCap scoreB
    by_cases hr2lt : r < 2
    · simp [hr2lt, show r ≤ 1 by omega]
    · by_cases hr2 : r = 2
      · have hn : ¬ (o.W = 1 ∧ g₁.W = 1 ∧ g₂.W = 1 ∧ 4 ≤ max y z) := fun h => hall1 ⟨h.1, h.2.1, h.2.2.1⟩
        simp [hr2, hn]
      · simp [hr2lt, hr2, show ¬ r ≤ 1 by omega]
  have hcap2_0 : sqCap 2 y z o.W g₁.W g₂.W = 0 := by
    unfold sqCap
    have hn : ¬ (o.W = 1 ∧ g₁.W = 1 ∧ g₂.W = 1 ∧ 4 ≤ max y z) := fun h => hall1 ⟨h.1, h.2.1, h.2.2.1⟩
    simp [hn]
  have hFoJ' : Jscore o.graph Xo Fo ≤ 2 * o.K + scoreJ x o.W := hFoJ
  have hF1J' : Jscore g₁.graph X1 F1 ≤ 2 * g₁.K + scoreJ y g₁.W := hF1J
  have hF2J' : Jscore g₂.graph X2 F2 ≤ 2 * g₂.K + scoreJ z g₂.W := hF2J
  refine ⟨F, hFavail, hFm, by rw [hh, hJeq, hK_eq]; omega, ?_, ?_⟩
  · rw [hh, hJeq, hK_eq]; intro hr2 hgt; rw [hr2, hcap2_0] at hsqJ; omega
  · intro hW2; omega

private theorem list_S_J_one (T : BlockTree) (hSp : PrivS T) (hJp : PrivJ T)
    (M : Nat) (hWM : T.W ≤ M) : ListSJ (.one T) M := by
  intro f
  have hS := privS_imp_fullS T hSp f
  have hJ := privJ_imp_fullJ T hJp f
  have hWpos := T.W_pos
  have hWev : T.W = 1 ∨ T.W % 2 = 0 := by
    by_cases h1 : T.W = 1; exact Or.inl h1; exact Or.inr (BlockTree.W_even_of_ge_two T (by omega))
  let d := harvest T.graph none f
  refine ⟨?_, ?_⟩
  · rcases single_branch_S_bound T.W M d hWpos hWM with ⟨hs0, hs1⟩
    change mass T.graph f + supportSize T.graph f ≤ 2 * T.K + 2 * T.W + scoreS (d / 2) (2 * M)
    have hS' : mass T.graph f + supportSize T.graph f ≤ 2 * T.K + scoreS d T.W := hS
    unfold scoreS
    by_cases hk0 : d / 2 = 0
    · simp only [hk0, ↓reduceIte]; rw [hk0, Nat.mul_zero, Nat.add_zero] at hs0; omega
    · simp only [hk0, ↓reduceIte]; have := hs1 (by omega); omega
  · rcases single_branch_J_bound T.W M d hWpos hWM hWev with ⟨hj0, _, hjA, hjB⟩
    by_cases hW1 : T.W = 1
    · rcases BlockTree.W_eq_one_iff T hW1 with ⟨hK0, _, _⟩
      rcases blockTree_W1_stats T hW1 f with ⟨_, _, hp, ho, hh⟩
      have hsF := (blockTree_W1_stats T hW1 (halfFloor f)).2.1
      have hmF := (blockTree_W1_stats T hW1 (halfFloor f)).1
      have hJ_eq : Jscore T.graph f (halfFloor f) = scoreJ d T.W := by
        unfold Jscore scoreJ scoreAlone; rw [hW1]; simp only [↓reduceIte]; rw [hmF, ho, hsF]
        change (f none / 2 + 2 * if f none % 2 = 1 then 1 else 0) - (if 0 < f none / 2 then 1 else 0) =
          harvest T.graph none f / 2 - 1 + 2 * (harvest T.graph none f % 2)
        rw [hh]; split <;> split <;> omega
      refine ⟨halfFloor f, packetAvailable_direct T.graph f, by change mass T.graph (halfFloor f) = pairSum T.graph f; rw [hmF, hp]; rfl,
        by change Jscore T.graph f (halfFloor f) ≤ 2 * T.K + 2 * T.W + scoreB (d / 2) (2 * M); rw [hJ_eq]; omega, ?_, ?_⟩
      · intro hk2 _
        refine ⟨none, rfl, ?_⟩
        change 2 ≤ f none / 2; change harvest T.graph none f / 2 = 2 at hk2; omega
      · intro _ hk3 _
        refine ⟨none, rfl, ?_⟩
        change 2 ≤ f none / 2; change 3 ≤ harvest T.graph none f / 2 at hk3; omega
    · rcases hJ with ⟨F, hFav, hFm, hFJ⟩
      refine ⟨F, hFav, hFm,
        by change Jscore T.graph f F ≤ 2 * T.K + 2 * T.W + scoreB (d / 2) (2 * M); dsimp only [d] at hj0 ⊢; omega, ?_, ?_⟩
      · intro hk2 hgt
        have := hjA hk2 (by change 2 * T.K + 2 * T.W < Jscore T.graph f F at hgt; dsimp only [d] at *; omega)
        exact absurd this.1 hW1
      · intro hM1 hk3 htight
        have := hjB hM1 hk3 (by change 2 * T.K + 2 * T.W + (d / 2 - 1) ≤ Jscore T.graph f F at htight; dsimp only [d] at *; omega)
        exact absurd this.1 hW1

private theorem list_S_J_cons (T : BlockTree) (bs : BranchList)
    (hSp : PrivS T) (hJp : PrivJ T) (ihB : ∀ M, bs.maxW ≤ M → ListSJ bs M)
    (M : Nat) (hWM : (BranchList.cons T bs).maxW ≤ M) : ListSJ (.cons T bs) M := by
  intro f
  have hmax := BranchList.maxW_eq_max_cons T bs
  have hWTM : T.W ≤ M := by rw [hmax] at hWM; omega
  have hWBM : bs.maxW ≤ M := by rw [hmax] at hWM; omega
  have hMpos : 1 ≤ M := Nat.le_trans T.W_pos hWTM
  let fL : Board (BVert T) := fun x => f (Sum.inl x)
  let fR : LVert bs → Nat := fun y => f (Sum.inr y)
  let dL := harvest T.graph none fL
  let rL := dL / 2
  let rR := listHalfHarvest bs fR
  have hST := privS_imp_fullS T hSp fL
  have hJT := privJ_imp_fullJ T hJp fL
  have hB := ihB M hWBM fR
  have hr_eq : listHalfHarvest (.cons T bs) f = rL + rR := rfl
  have hWpos := T.W_pos
  have hWev : T.W = 1 ∨ T.W % 2 = 0 := by
    by_cases h1 : T.W = 1; exact Or.inl h1; exact Or.inr (BlockTree.W_even_of_ge_two T (by omega))
  refine ⟨?_, ?_⟩
  · have hSB := hB.1
    rcases single_branch_S_bound T.W M dL hWpos hWTM with ⟨hs0, hs1⟩
    change scoreS dL T.W ≤ 2 * T.W + 2 * M * rL at hs0
    change mass T.graph fL + supportSize T.graph fL ≤ 2 * T.K + scoreS dL T.W at hST
    change listMass bs fR + listSupp bs fR ≤ 2 * bs.sumK + 2 * bs.sumW + scoreS rR (2 * M) at hSB
    rw [BranchList.sumK_cons, BranchList.sumW_cons, hr_eq]
    change mass T.graph fL + listMass bs fR + (supportSize T.graph fL + listSupp bs fR) ≤
      2 * (T.K + bs.sumK) + 2 * (T.W + bs.sumW) + scoreS (rL + rR) (2 * M)
    by_cases hL0 : rL = 0
    · rw [hL0, Nat.zero_add]
      rw [hL0, Nat.mul_zero, Nat.add_zero] at hs0; omega
    · by_cases hR0 : rR = 0
      · rw [hR0, Nat.add_zero]
        have h0 : scoreS rR (2 * M) = 0 := by rw [hR0]; rfl
        have h1 : scoreS dL T.W ≤ 2 * T.W + 2 + 2 * M * (rL - 1) := hs1 (by omega)
        have hS_eq : scoreS rL (2 * M) = 2 + 2 * M * (rL - 1) := by unfold scoreS; simp [hL0]
        rw [hS_eq]; omega
      · have hS_R : scoreS rR (2 * M) = 2 + 2 * M * (rR - 1) := by unfold scoreS; simp [hR0]
        have hS_tot : scoreS (rL + rR) (2 * M) = 2 + 2 * M * (rL + rR - 1) := by
          unfold scoreS; simp only [show rL + rR ≠ 0 by omega, ↓reduceIte]
        have hmul : 2 * M * (rL + rR - 1) = 2 * M * rL + 2 * M * (rR - 1) := by
          rw [← Nat.mul_add]; congr 1; omega
        rw [hS_tot, hmul]; rw [hS_R] at hSB; omega
  · rcases single_branch_J_bound T.W M dL hWpos hWTM hWev with ⟨hj0, hjLin, hjA, hjB⟩
    have hFL_ex : ∃ FL : Board (BVert T), PacketAvailable T.graph fL FL ∧
        mass T.graph FL = pairSum T.graph fL ∧
        Jscore T.graph fL FL ≤ 2 * T.K + scoreJ dL T.W ∧
        (T.W = 1 → FL none = rL) := by
      by_cases hW1 : T.W = 1
      · rcases BlockTree.W_eq_one_iff T hW1 with ⟨hK0, _, _⟩
        rcases blockTree_W1_stats T hW1 fL with ⟨_, _, hp, ho, hh⟩
        have hsF := (blockTree_W1_stats T hW1 (halfFloor fL)).2.1
        have hmF := (blockTree_W1_stats T hW1 (halfFloor fL)).1
        refine ⟨halfFloor fL, packetAvailable_direct T.graph fL, by rw [hmF, hp]; rfl, ?_, ?_⟩
        · unfold Jscore scoreJ scoreAlone; rw [hW1]; simp only [↓reduceIte]; rw [hmF, ho, hsF]
          change (fL none / 2 + 2 * if fL none % 2 = 1 then 1 else 0) - (if 0 < fL none / 2 then 1 else 0) ≤
            2 * T.K + (harvest T.graph none fL / 2 - 1 + 2 * (harvest T.graph none fL % 2))
          rw [hh]; split <;> split <;> omega
        · intro _; dsimp only [rL, dL]; rw [hh]; rfl
      · rcases hJT with ⟨FL, ha, hm, hJ⟩
        exact ⟨FL, ha, hm, hJ, fun h => absurd h hW1⟩
    rcases hFL_ex with ⟨FL, ⟨EL, hrEL, h2FL⟩, hFLm, hFLJ, hFL_W1⟩
    rcases hB.2 with ⟨FR, ⟨ER, hrER, h2FR⟩, hFRm, hFRJ, hRA, hRB⟩
    change listJscore bs fR FR ≤ 2 * bs.sumK + 2 * bs.sumW + scoreB rR (2 * M) at hFRJ
    let Gc := (BranchList.cons T bs).disjGraph
    let ιL : BVert T → LVert (.cons T bs) := Sum.inl
    let ιR : LVert bs → LVert (.cons T bs) := Sum.inr
    have hinjL : ∀ u v, ιL u = ιL v → u = v := fun _ _ h => Sum.inl.inj h
    have hinjR : ∀ u v, ιR u = ιR v → u = v := fun _ _ h => Sum.inr.inj h
    have hliftL := reach_embed_push T.graph Gc ιL hinjL (fun _ _ h => h) hrEL
    have hliftR := reach_embed_push bs.disjGraph Gc ιR hinjR (fun _ _ h => h) hrER
    have hcomb := reach_trans (reach_add_right Gc _ hliftL) (reach_add_left Gc _ hliftR)
    have hinit : leBoard (addBoard (pushBoard T.graph ιL fL) (pushBoard bs.disjGraph ιR fR)) f := fun w => by
      unfold addBoard
      cases w with
      | inl v =>
        have h1 : pushBoard T.graph ιL fL (Sum.inl v) = fL v := pushBoard_at T.graph ιL hinjL fL v
        have h2 : pushBoard bs.disjGraph ιR fR (Sum.inl v) = 0 :=
          pushBoard_not_img bs.disjGraph ιR fR (Sum.inl v) (fun _ h => by cases h)
        have hs : pushBoard T.graph ιL fL (Sum.inl v) + pushBoard bs.disjGraph ιR fR (Sum.inl v) = fL v + 0 :=
          congrArg₂ (· + ·) h1 h2
        have hle : fL v + 0 ≤ f (Sum.inl v) := by simp [fL]
        exact hs.symm ▸ hle
      | inr v =>
        have h1 : pushBoard T.graph ιL fL (Sum.inr v) = 0 :=
          pushBoard_not_img T.graph ιL fL (Sum.inr v) (fun _ h => by cases h)
        have h2 : pushBoard bs.disjGraph ιR fR (Sum.inr v) = fR v := pushBoard_at bs.disjGraph ιR hinjR fR v
        have hs : pushBoard T.graph ιL fL (Sum.inr v) + pushBoard bs.disjGraph ιR fR (Sum.inr v) = 0 + fR v :=
          congrArg₂ (· + ·) h1 h2
        have hle : 0 + fR v ≤ f (Sum.inr v) := by simp [fR]
        exact hs.symm ▸ hle
    rcases reach_mono Gc hinit hcomb with ⟨Ef, hrf, hEf⟩
    let F : LVert (.cons T bs) → Nat := fun x => match x with | Sum.inl v => FL v | Sum.inr v => FR v
    have hFav : ListPrivAvail (.cons T bs) f F := by
      refine ⟨Ef, hrf, fun x => ?_⟩
      have hEfx := hEf x; unfold addBoard at hEfx
      cases x with
      | inl v =>
        dsimp only [F]
        have h0 : pushBoard T.graph ιL EL (Sum.inl v) = EL v := pushBoard_at T.graph ιL hinjL EL v
        have h1 : EL v ≤ Ef (Sum.inl v) := h0 ▸ Nat.le_trans (Nat.le_add_right _ _) hEfx
        have h2 := h2FL v; dsimp only at h2; omega
      | inr v =>
        dsimp only [F]
        have h0 : pushBoard bs.disjGraph ιR ER (Sum.inr v) = ER v := pushBoard_at bs.disjGraph ιR hinjR ER v
        have h1 : ER v ≤ Ef (Sum.inr v) := h0 ▸ Nat.le_trans (Nat.le_add_left _ _) hEfx
        have h2 := h2FR v; omega
    have hFm : listMass (.cons T bs) F = listPairSum (.cons T bs) f := by
      unfold listMass listPairSum; change mass T.graph FL + listMass bs FR = pairSum T.graph fL + listPairSum bs fR; omega
    have hJsplit : listJscore (.cons T bs) f F = Jscore T.graph fL FL + listJscore bs fR FR :=
      listJscore_cons T bs f F
    let BL := 2 * T.K + 2 * T.W
    let BR := 2 * bs.sumK + 2 * bs.sumW
    have hFL_B : Jscore T.graph fL FL ≤ BL + scoreB rL (2 * M) := by dsimp only [BL, rL]; omega
    have hFR_B : listJscore bs fR FR ≤ BR + scoreB rR (2 * M) := hFRJ
    have hstrict_both : BL < Jscore T.graph fL FL → BR < listJscore bs fR FR →
        Jscore T.graph fL FL + listJscore bs fR FR + M ≤ BL + BR + scoreB (rL + rR) (2 * M) ∧ 4 ≤ rL + rR := by
      intro hposL hposR
      have hrL2 : 2 ≤ rL := by
        by_cases h : rL ≤ 1
        · have hb0 : scoreB rL (2 * M) = 0 := by unfold scoreB; simp [h]
          omega
        · omega
      have hrR2 : 2 ≤ rR := by
        by_cases h : rR ≤ 1
        · have hb0 : scoreB rR (2 * M) = 0 := by unfold scoreB; simp [h]
          omega
        · omega
      have hL_lin : scoreJ dL T.W + (2 * M - 1) ≤ 2 * T.W + M * rL := hjLin hrL2
      have hR_lin := scoreB_le_linear rR M hMpos hrR2
      have hB_tot : scoreB (rL + rR) (2 * M) = 2 + M * (rL + rR - 3) := by
        unfold scoreB; simp only [show ¬ rL + rR ≤ 1 by omega, show rL + rR ≠ 2 by omega, ↓reduceIte]
        congr 2; omega
      have hM_mul : M * (rL + rR) = M * rL + M * rR := Nat.mul_add M rL rR
      have hM_3 : M * (rL + rR) = 3 * M + M * (rL + rR - 3) := by
        have : rL + rR = 3 + (rL + rR - 3) := by omega
        calc M * (rL + rR) = M * (3 + (rL + rR - 3)) := congrArg (M * ·) this
          _ = M * 3 + M * (rL + rR - 3) := Nat.mul_add _ _ _
          _ = 3 * M + M * (rL + rR - 3) := by rw [Nat.mul_comm M 3]
      dsimp only [BL, BR] at *; omega
    refine ⟨F, hFav, hFm, ?_, ?_, ?_⟩
    · rw [hJsplit, hr_eq, BranchList.sumK_cons, BranchList.sumW_cons]
      by_cases hposL : BL < Jscore T.graph fL FL
      · by_cases hposR : BR < listJscore bs fR FR
        · have := (hstrict_both hposL hposR).1; dsimp only [BL, BR] at this; omega
        · have hmono := scoreB_mono_r rL (rL + rR) (2 * M) (by omega)
          dsimp only [BL, BR] at *; omega
      · have hmono := scoreB_mono_r rR (rL + rR) (2 * M) (by omega)
        dsimp only [BL, BR] at *; omega
    · rw [hr_eq, hJsplit, BranchList.sumK_cons, BranchList.sumW_cons]; intro hr2 hgt
      by_cases hposL : BL < Jscore T.graph fL FL
      · by_cases hposR : BR < listJscore bs fR FR
        · have := (hstrict_both hposL hposR).2; omega
        · have hrL2 : rL = 2 := by
            by_cases h : rL ≤ 1
            · have hb0 : scoreB rL (2 * M) = 0 := by unfold scoreB; simp [h]
              omega
            · omega
          have hW1 := (hjA hrL2 (by dsimp only [BL] at hposL; omega)).1
          exact ⟨Sum.inl none, rfl, by dsimp only [F]; rw [hFL_W1 hW1, hrL2]; omega⟩
      · have hposR : BR < listJscore bs fR FR := by dsimp only [BL, BR] at *; omega
        have hrR2 : rR = 2 := by
          by_cases h : rR ≤ 1
          · have hb0 : scoreB rR (2 * M) = 0 := by unfold scoreB; simp [h]
            omega
          · omega
        rcases hRA hrR2 (by dsimp only [BR] at hposR; omega) with ⟨u, hru, hu2⟩
        exact ⟨Sum.inr u, hru, hu2⟩
    · rw [hr_eq, hJsplit, BranchList.sumK_cons, BranchList.sumW_cons]; intro hM1 hr3 htight
      by_cases hposL : BL < Jscore T.graph fL FL
      · by_cases hposR : BR < listJscore bs fR FR
        · have hst := (hstrict_both hposL hposR).1
          have hB_eq : scoreB (rL + rR) (2 * M) = rL + rR - 1 := by
            unfold scoreB; rw [hM1]; simp [show ¬ rL + rR ≤ 1 by omega, show rL + rR ≠ 2 by omega]; omega
          dsimp only [BL, BR] at hst; omega
        · have hB_eq : scoreB rL (2 * M) ≤ rL - 1 := by
            unfold scoreB; rw [hM1]; split; omega; split; omega; omega
          have hrR0 : rR = 0 := by dsimp only [BL, BR] at *; omega
          have hrL3 : 3 ≤ rL := by omega
          have hW1 := (hjB hM1 hrL3 (by dsimp only [BL, BR] at *; omega)).1
          exact ⟨Sum.inl none, rfl, by dsimp only [F]; rw [hFL_W1 hW1]; omega⟩
      · have hB_eq : scoreB rR (2 * M) ≤ rR - 1 := by
          unfold scoreB; rw [hM1]; split; omega; split; omega; omega
        have hrL0 : rL = 0 := by dsimp only [BL, BR] at *; omega
        have hrR3 : 3 ≤ rR := by omega
        rcases hRB hM1 hrR3 (by dsimp only [BL, BR] at *; omega) with ⟨u, hru, hu2⟩
        exact ⟨Sum.inr u, hru, hu2⟩

mutual
  theorem thm_block_priv_S_J : ∀ (T : BlockTree), IsCliqueC4 T → PrivS T ∧ PrivJ T
    | .leaf, _ => priv_S_J_leaf
    | .join T₁ T₂, ⟨h1, h2⟩ =>
        ⟨privS_join T₁ T₂ (thm_block_priv_S_J T₁ h1).1 (thm_block_priv_S_J T₂ h2).1,
         privJ_join T₁ T₂ (thm_block_priv_S_J T₁ h1).2 (thm_block_priv_S_J T₂ h2).2⟩
    | .clique bs, hcc => priv_S_J_clique bs (thm_block_list_S_J bs hcc bs.maxW (Nat.le_refl _))
    | .twoGate (.cons _ _) _ _, hcc => False.elim hcc
    | .twoGate (.one o) g₁ g₂, ⟨hcco, hcc1, hcc2⟩ =>
        ⟨privS_twoGate o g₁ g₂ (thm_block_priv_S_J o hcco).1 (thm_block_priv_S_J g₁ hcc1).1 (thm_block_priv_S_J g₂ hcc2).1,
         if hall1 : o.W = 1 ∧ g₁.W = 1 ∧ g₂.W = 1 then
           privJ_twoGate_bare o g₁ g₂ hall1.1 hall1.2.1 hall1.2.2
         else
           privJ_twoGate_nonbare o g₁ g₂ hall1 (thm_block_priv_S_J o hcco).2 (thm_block_priv_S_J g₁ hcc1).2 (thm_block_priv_S_J g₂ hcc2).2⟩

  theorem thm_block_list_S_J : ∀ (bs : BranchList), IsCliqueC4List bs → ∀ M : Nat, bs.maxW ≤ M →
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
    | .one T, hcc, M, hWM => list_S_J_one T (thm_block_priv_S_J T hcc).1 (thm_block_priv_S_J T hcc).2 M hWM
    | .cons T bs, ⟨hccT, hccB⟩, M, hWM =>
        list_S_J_cons T bs (thm_block_priv_S_J T hccT).1 (thm_block_priv_S_J T hccT).2 (thm_block_list_S_J bs hccB) M hWM
end

/-- Full `(S)` and `(J)` bounds for every clique/`C_4` assembly `T`. -/
theorem thm_block_full_S_J (T : BlockTree) (hcc : IsCliqueC4 T) : FullS T ∧ FullJ T :=
  ⟨privS_imp_fullS T (thm_block_priv_S_J T hcc).1, privJ_imp_fullJ T (thm_block_priv_S_J T hcc).2⟩

/-- **Theorem B (`thm_block_tests_TheoremB`):**
    Every clique/`C_4` block assembly `T` passes BOTH partner tests `(S)` and `(D)` at its
    exact rooted price `π(T, none) = T.K + 1`! -/
theorem thm_block_tests_TheoremB (T : BlockTree) (hcc : IsCliqueC4 T) :
    PassesTestS T.graph none (T.K + 1) ∧ PassesTestD T.graph none (T.K + 1) := by
  rcases thm_block_full_S_J T hcc with ⟨hS, hJ⟩
  refine ⟨?_, ?_⟩
  · intro X hX
    have h1 := hS X
    have hsc : scoreS (harvest T.graph none X) T.W ≤ 2 := by
      unfold scoreS
      by_cases h0 : harvest T.graph none X = 0
      · simp [h0]
      · have h1' : harvest T.graph none X = 1 := by omega
        rw [h1']; simp
    omega
  · intro X hX
    rcases hJ X with ⟨F, hFav, hFm, hFJ⟩
    have hsc : scoreJ (harvest T.graph none X) T.W ≤ 2 := by
      unfold scoreJ scoreAlone
      split
      · omega
      · split
        · omega
        · have : harvest T.graph none X - 3 = 0 := by omega
          rw [this, Nat.mul_zero]; omega
    exact ⟨F, hFav, hFm, by omega⟩

/-- **Product Closure (`thm_blockTree_clique_c4_product`):**
    ANY oriented two-gate/clique assembly `T₁` paired with ANY clique/`C_4` assembly `T₂`
    satisfies Graham's rooted product inequality `π(T₁ □ T₂, (none, none)) ≤ (T₁.K + 1) * (T₂.K + 1)`! -/
theorem thm_blockTree_clique_c4_product (T₁ T₂ : BlockTree) (h₂ : IsCliqueC4 T₂) :
    HasRootedUpper (Cart T₁.graph T₂.graph) (none, none) 1 ((T₁.K + 1) * (T₂.K + 1)) := by
  rcases thm_block_tests_TheoremB T₂ h₂ with ⟨hS, hD⟩
  exact thm_block_transfer_TheoremA T₁ T₂.graph none (T₂.K + 1)
    (blockTree_order_le_K_succ T₂) (blockTree_price_upper T₂) hS hD

/-- **Main Corollary (`thm_clique_c4_product`):**
    Any two clique/`C_4` assemblies `T₁, T₂` satisfy `π(T₁ □ T₂, (none, none)) ≤ π(T₁, none) * π(T₂, none)`! -/
theorem thm_clique_c4_product (T₁ T₂ : BlockTree) (_h₁ : IsCliqueC4 T₁) (h₂ : IsCliqueC4 T₂) :
    HasRootedUpper (Cart T₁.graph T₂.graph) (none, none) 1 ((T₁.K + 1) * (T₂.K + 1)) :=
  thm_blockTree_clique_c4_product T₁ T₂ h₂

end BlockAssemblyCore

end GraphPebbling.PaperE
