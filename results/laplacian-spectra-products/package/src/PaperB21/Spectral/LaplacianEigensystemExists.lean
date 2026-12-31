import PaperB21.Spectral.LaplacianPseudoInverse
import PaperB21.Spectral.CartesianSpectrumComplete
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith

/-!
# Existence of Complete Laplacian Eigensystems for Connected Graphs

Constructs a `CompleteLaplacianEigensystem (Fintype.card X) X Γ` for every finite,
nonempty, connected simple graph `Γ` via the real-symmetric spectral theorem
(`Matrix.IsHermitian.eigenvectorBasis` / `eigenvalues₀`) and the Laplacian kernel
characterization (`SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable`).
-/

open Matrix Finset

namespace PaperB21.Spectral

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
variable (Γ : SimpleGraph X) [DecidableRel Γ.Adj]

private def finEquiv (X : Type*) [Fintype X] : Fin (Fintype.card X) ≃ X :=
  Fintype.equivOfCardEq (Fintype.card_fin _)

/-- Every finite, nonempty, connected simple graph admits a complete orthonormal
Laplacian eigensystem with sorted nonnegative eigenvalues, constant zero mode, and
strictly positive eigenvalues on all modes `i ≠ 0`. -/
def completeLaplacianEigensystemOfConnected (hconn : Γ.Connected) :
    CompleteLaplacianEigensystem (Fintype.card X) X Γ := by
  let hpsd : (Γ.lapMatrix ℝ).PosSemidef := SimpleGraph.posSemidef_lapMatrix ℝ Γ
  let hH : (Γ.lapMatrix ℝ).IsHermitian := hpsd.isHermitian
  let e : Fin (Fintype.card X) ≃ X := finEquiv X
  let eig : Fin (Fintype.card X) → ℝ := fun i => hH.eigenvalues₀ i.rev
  let bas : Fin (Fintype.card X) → X → ℝ := fun i => ⇑(hH.eigenvectorBasis (e i.rev))
  have heig_eq (i : Fin (Fintype.card X)) : hH.eigenvalues (e i.rev) = eig i := by
    simp [Matrix.IsHermitian.eigenvalues, eig, e, finEquiv]
  have horth : ∀ i j, innerProd (bas i) (bas j) = if i = j then 1 else 0 := by
    intro i j
    have h := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal (e i.rev) (e j.rev)
    have hdot : innerProd (bas i) (bas j) =
        @inner ℝ _ _ (hH.eigenvectorBasis (e i.rev)) (hH.eigenvectorBasis (e j.rev)) := by
      simp [innerProd, dotProduct, bas, EuclideanSpace.inner_eq_star_dotProduct, mul_comm]
    rw [hdot, h]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : e i.rev ≠ e j.rev := by
        intro he
        apply hij
        have hrev : i.rev = j.rev := e.injective he
        exact Fin.rev_injective hrev
      simp [hij, hne]
  have heigen : ∀ i, Γ.lapMatrix ℝ *ᵥ bas i = eig i • bas i := by
    intro i
    simpa [bas, heig_eq i] using hH.mulVec_eigenvectorBasis (e i.rev)
  have hsorted : ∀ i j, i ≤ j → eig i ≤ eig j := by
    intro i j hij
    exact hH.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)
  have hnonneg : ∀ i, 0 ≤ eig i := by
    intro i
    have hquad : 0 ≤ dotProduct (bas i) (Γ.lapMatrix ℝ *ᵥ bas i) := by
      have h := hpsd.dotProduct_mulVec_nonneg (bas i)
      simpa [star_trivial] using h
    have hnorm : dotProduct (bas i) (bas i) = 1 := by
      simpa [innerProd] using horth i i
    rw [heigen i, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at hquad
    exact hquad
  have hconst_of_zero : ∀ i, eig i = 0 → ∀ x y : X, bas i x = bas i y := by
    intro i hi x y
    have hz : Γ.lapMatrix ℝ *ᵥ bas i = 0 := by
      rw [heigen i, hi, zero_smul]
    exact (SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable Γ).mp hz x y
      (hconn.preconnected x y)
  have hzero_mode : ∀ (h0 : 0 < Fintype.card X), eig ⟨0, h0⟩ = 0 := by
    intro h0
    have hL1 : Γ.lapMatrix ℝ *ᵥ (1 : X → ℝ) = 0 :=
      SimpleGraph.lapMatrix_mulVec_one_eq_zero ℝ Γ
    have hLs : (Γ.lapMatrix ℝ)ᵀ = Γ.lapMatrix ℝ := (Γ.isSymm_lapMatrix ℝ).eq
    have hsum_zero : ∀ i, eig i * dotProduct (bas i) (1 : X → ℝ) = 0 := by
      intro i
      have hdot : dotProduct (bas i) (Γ.lapMatrix ℝ *ᵥ (1 : X → ℝ)) = 0 := by
        rw [hL1]; simp
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hLs, heigen i,
        smul_dotProduct, smul_eq_mul] at hdot
      exact hdot
    have hex : ∃ k : Fin (Fintype.card X), dotProduct (bas k) (1 : X → ℝ) ≠ 0 := by
      by_contra hall
      push Not at hall
      let oneE : EuclideanSpace ℝ X := WithLp.equiv 2 (X → ℝ) |>.symm (1 : X → ℝ)
      have hzeroE : ∀ x : X, @inner ℝ _ _ (hH.eigenvectorBasis x) oneE = 0 := by
        intro x
        let k := (e.symm x).rev
        have hk : e k.rev = x := by simp [k]
        have := hall k
        rw [← hk]
        simpa [oneE, bas, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, mul_comm] using this
      have hone_zero : oneE = 0 := hH.eigenvectorBasis.toBasis.ext_elem (by
        intro i
        have := hzeroE i
        simp [OrthonormalBasis.repr_apply_apply, this])
      let x₀ : X := Classical.arbitrary X
      have h10 : (1 : ℝ) = 0 := by
        have := congrFun (congrArg (WithLp.equiv 2 (X → ℝ)) hone_zero) x₀
        simp [oneE] at this
      norm_num at h10
    obtain ⟨k, hk⟩ := hex
    have heigk : eig k = 0 := (mul_eq_zero.mp (hsum_zero k)).resolve_right hk
    have hle : eig ⟨0, h0⟩ ≤ eig k := hsorted ⟨0, h0⟩ k (Fin.le_iff_val_le_val.mpr (Nat.zero_le k.val))
    linarith [hnonneg ⟨0, h0⟩]
  have hbasis_zero_const : ∀ (h0 : 0 < Fintype.card X) (x y : X),
      bas ⟨0, h0⟩ x = bas ⟨0, h0⟩ y := fun h0 => hconst_of_zero ⟨0, h0⟩ (hzero_mode h0)
  have hpos_eigs : ∀ (h0 : 0 < Fintype.card X) (i : Fin (Fintype.card X)),
      i ≠ ⟨0, h0⟩ → 0 < eig i := by
    intro h0 i hi
    by_contra hnot
    have heig_zero : eig i = 0 := le_antisymm (le_of_not_gt hnot) (hnonneg i)
    let x₀ : X := Classical.arbitrary X
    have hci : ∀ x, bas i x = bas i x₀ := fun x => hconst_of_zero i heig_zero x x₀
    have hc0 : ∀ x, bas ⟨0, h0⟩ x = bas ⟨0, h0⟩ x₀ := fun x => hbasis_zero_const h0 x x₀
    have hnorm0 : dotProduct (bas ⟨0, h0⟩) (bas ⟨0, h0⟩) = 1 := by
      simpa [innerProd] using horth ⟨0, h0⟩ ⟨0, h0⟩
    have hc0_ne : bas ⟨0, h0⟩ x₀ ≠ 0 := by
      intro hz
      have hzero : dotProduct (bas ⟨0, h0⟩) (bas ⟨0, h0⟩) = 0 := by
        unfold dotProduct
        simp_rw [hc0, hz, zero_mul, Finset.sum_const_zero]
      linarith
    have horth_i0 : dotProduct (bas ⟨0, h0⟩) (bas i) = 0 := by
      have hne : ⟨0, h0⟩ ≠ i := fun he => hi he.symm
      have h := horth ⟨0, h0⟩ i
      unfold innerProd at h
      rw [if_neg hne] at h
      exact h
    have hsum_ci : (Fintype.card X : ℝ) * (bas ⟨0, h0⟩ x₀ * bas i x₀) = 0 := by
      have hsum : (∑ x : X, bas ⟨0, h0⟩ x * bas i x) =
          (Fintype.card X : ℝ) * (bas ⟨0, h0⟩ x₀ * bas i x₀) := by
        simp_rw [hc0, hci]
        simp [Finset.sum_const, nsmul_eq_mul]
      exact hsum.symm.trans horth_i0
    have hcard_ne : (Fintype.card X : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ‹Nonempty X›).ne'
    have hci_zero : bas i x₀ = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hsum_ci).resolve_left hcard_ne)).resolve_left hc0_ne
    have hnormi : dotProduct (bas i) (bas i) = 1 := by
      simpa [innerProd] using horth i i
    have hzeroi : dotProduct (bas i) (bas i) = 0 := by
      unfold dotProduct
      simp_rw [hci, hci_zero, zero_mul, Finset.sum_const_zero]
    linarith
  exact {
    eigs := eig
    basis := bas
    orthonormal := horth
    eigen := heigen
    sorted := hsorted
    zero_mode := hzero_mode
    card_eq := rfl
    pos_eigs := hpos_eigs
    basis_zero_const := hbasis_zero_const
  }

/-- Convert a `CompleteLaplacianEigensystem` to a `CompleteFactorLaplacianEigensystem`. -/
def toCompleteFactorLaplacianEigensystem {n : ℕ}
    (sys : CompleteLaplacianEigensystem n X Γ) :
    CompleteFactorLaplacianEigensystem n X Γ where
  toLaplacianEigensystem := sys.toLaplacianEigensystem
  card_eq := sys.card_eq
  positive_nonzero := sys.pos_eigs

/-- Every finite, nonempty, connected simple graph admits a `CompleteFactorLaplacianEigensystem`. -/
def completeFactorLaplacianEigensystemOfConnected (hconn : Γ.Connected) :
    CompleteFactorLaplacianEigensystem (Fintype.card X) X Γ :=
  toCompleteFactorLaplacianEigensystem Γ (completeLaplacianEigensystemOfConnected Γ hconn)

/-- Unconditional product Laplacian characteristic polynomial factorization for any two
finite nonempty connected simple graphs. -/
theorem boxProd_lapMatrix_charpoly_of_connected
    {V W : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype W] [DecidableEq W] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.Connected) (hH : H.Connected) :
    let sysG := completeFactorLaplacianEigensystemOfConnected G hG
    let sysH := completeFactorLaplacianEigensystemOfConnected H hH
    Matrix.charpoly ((G.boxProd H).lapMatrix ℝ) =
      ∏ p : Fin (Fintype.card V) × Fin (Fintype.card W),
        (Polynomial.X - Polynomial.C (sysG.eigs p.1 + sysH.eigs p.2)) :=
  boxProd_lapMatrix_charpoly G H
    (completeFactorLaplacianEigensystemOfConnected G hG)
    (completeFactorLaplacianEigensystemOfConnected H hH)

/-- Unconditional algebraic connectivity formula `λ₂(G □ H) = min (λ₂(G), λ₂(H))` for any
two connected simple graphs on at least two vertices. -/
theorem boxProd_lambda2_of_connected
    {V W : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype W] [DecidableEq W] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.Connected) (hH : H.Connected)
    (hnV : 2 ≤ Fintype.card V) (hnW : 2 ≤ Fintype.card W) :
    let sysG := completeFactorLaplacianEigensystemOfConnected G hG
    let sysH := completeFactorLaplacianEigensystemOfConnected H hH
    let S := ((Matrix.charpoly ((G.boxProd H).lapMatrix ℝ)).roots.toFinset).filter (fun r => 0 < r)
    ∃ hS : S.Nonempty,
      S.min' hS = min (sysG.eigs ⟨1, by omega⟩) (sysH.eigs ⟨1, by omega⟩) :=
  boxProd_charpoly_min_positive_root_eq_min G H hnV hnW
    (completeFactorLaplacianEigensystemOfConnected G hG)
    (completeFactorLaplacianEigensystemOfConnected H hH)

end

end PaperB21.Spectral
