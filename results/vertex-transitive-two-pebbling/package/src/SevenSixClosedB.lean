import SevenSixShut
import SevenLeafSixSixB1b

/-! # Shape 6B: closed

    `Sext.joined`       : two groups in one part give two wins (`two_apart`, `root_all`, `All.closed`).
    `FFFs.delivers_two` : every `FFFs` board gives two wins; the board with three separate groups is `case_111`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

/-- The symmetric form, with the names of the three hubs. -/
theorem FFFs.sext_hubs {C : Board V} (D : FFFs G r C) : ∃ Q : Sext G r C, Q.h 0 = D.h₁ ∧ Q.h 1 = D.h₂ ∧ Q.h 2 = D.h₃ := by
  obtain ⟨a₁, b₁, a₁h, b₁h, e₁⟩ := FFFs.full_two_pairs_eq D D.f₁
  obtain ⟨a₂, b₂, a₂h, b₂h, e₂⟩ := FFFs.full_two_pairs_eq D D.f₂
  obtain ⟨a₃, b₃, a₃h, b₃h, e₃⟩ := FFFs.full_two_pairs_eq D D.f₃
  have all : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  refine ⟨{ up := D.up, conn := D.conn, z := D.z, d := fun i => if i = 0 then D.w₁ else if i = 1 then D.w₂ else D.w₃,
            h := fun i => if i = 0 then D.h₁ else if i = 1 then D.h₂ else D.h₃,
            a := fun i => if i = 0 then a₁ else if i = 1 then a₂ else a₃,
            b := fun i => if i = 0 then b₁ else if i = 1 then b₂ else b₃,
            dr := ?_, dd := ?_, zr := D.zr, dz := ?_, hh := ?_, Cr := D.root, Cd := ?_, Cz := D.cz, odd := ?_, hd := ?_, ah := ?_,
            bh := ?_, Ch := ?_, hr := ?_, hdn := ?_, fit := ?_ }, by simp, by simp, by simp⟩
  · intro i; rcases all i with e | e | e <;> subst e <;> simp [D.f₁.door.1, D.f₂.door.1, D.f₃.door.1]
  · intro i j; rcases all i with e | e | e <;> rcases all j with e' | e' | e' <;> subst e <;> subst e' <;>
      simp [D.dw₁₂, D.dw₁₃, D.dw₂₃, D.dw₁₂.symm, D.dw₁₃.symm, D.dw₂₃.symm]
  · intro i; rcases all i with e | e | e <;> subst e <;> simp [D.dz₁.symm, D.dz₂.symm, D.dz₃.symm]
  · intro i j; rcases all i with e | e | e <;> rcases all j with e' | e' | e' <;> subst e <;> subst e' <;>
      simp [D.dh₁₂, D.dh₁₃, D.dh₂₃, D.dh₁₂.symm, D.dh₁₃.symm, D.dh₂₃.symm]
  · intro i; rcases all i with e | e | e <;> subst e <;> simp [D.f₁.door.2, D.f₂.door.2, D.f₃.door.2]
  · intro v vr vz vd
    have v0 := vd 0; have v1 := vd 1; have v2 := vd 2
    simp at v0 v1 v2
    apply Classical.byContradiction; intro e
    rcases D.only_zero v ((D.not_O_iff_zero v).1 e) with h | h | h | h | h
    · exact vr h
    · exact v0 h
    · exact v1 h
    · exact v2 h
    · exact vz h
  · intro i; rcases all i with e | e | e <;> subst e <;> simp [D.f₁.hw, D.f₂.hw, D.f₃.hw]
  · intro i; rcases all i with e | e | e <;> subst e <;> simp [a₁h, a₂h, a₃h]
  · intro i; rcases all i with e | e | e <;> subst e <;> simp [b₁h, b₂h, b₃h]
  · intro i; rcases all i with e | e | e <;> subst e <;> simp [D.f₁.hub, D.f₂.hub, D.f₃.hub]
  · intro i; rcases all i with e | e | e <;> subst e <;> simp [D.h₁_nr, D.h₂_nr, D.h₃_nr]
  · intro i j; rcases all i with e | e | e <;> rcases all j with e' | e' | e' <;> subst e <;> subst e' <;>
      simp [D.h₁_nw₂, D.h₁_nw₃, D.h₂_nw₁, D.h₂_nw₃, D.h₃_nw₁, D.h₃_nw₂]
  · intro v
    have c := D.cover v
    rw [e₁ v, e₂ v, e₃ v] at c
    simp; omega

/-- **Two groups in one part: two wins.** -/
theorem Sext.joined {C : Board V} (Q : Sext G r C) {i j : Fin 3} (ij : i ≠ j) (near : Q.K i (Q.h j)) : Delivers G C r 2 := by
  have third : ∀ i j : Fin 3, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k := by decide
  obtain ⟨k, ik, jk⟩ := third i j ij
  by_cases far : Q.K i (Q.h k)
  · by_cases root : ∃ e, Q.K i e ∧ G.adj e r
    · obtain ⟨e, he, er⟩ := root; exact Q.root_all ij ik jk near far he er
    · have hub : ∀ l, Q.K i (Q.h l) := fun l => by
        rcases three_idx ij ik jk l with e | e | e <;> subst e
        · exact Sext.K.hub l
        · exact near
        · exact far
      exact Classical.byContradiction fun no => Sext.All.closed (Q := Q)
        ⟨fun l => (hub 0).symm.trans (hub l), fun u hu e => root ⟨u, (hub 0).trans hu, e⟩, no⟩
  · exact Q.two_apart ij ik jk near far

/-- **Shape 6B is closed.** -/
theorem FFFs.delivers_two {C : Board V} (D : FFFs G r C) : Delivers G C r 2 := by
  obtain ⟨Q, e₀, e₁, e₂⟩ := D.sext_hubs
  have tr : ∀ {i j : Fin 3} {x y : V}, i ≠ j → Q.h i = x → Q.h j = y → Join G D.O x y → Delivers G C r 2 := fun {i j x y} ij hx hy k => by
    subst hx; subst hy; exact Q.joined ij (k.mono fun v h => Q.O_iff.2 h)
  by_cases h₁₂ : D.K₁ D.h₂
  · exact tr (i := 0) (j := 1) (by decide) e₀ e₁ h₁₂
  by_cases h₁₃ : D.K₁ D.h₃
  · exact tr (i := 0) (j := 2) (by decide) e₀ e₂ h₁₃
  by_cases h₂₃ : D.K₂ D.h₃
  · exact tr (i := 1) (j := 2) (by decide) e₁ e₂ h₂₃
  exact FFFs.case_111 D h₁₂ h₁₃ h₂₃
end Seven
#print axioms Seven.FFFs.delivers_two
#check @Seven.FFFs.delivers_two
