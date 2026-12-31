# Proof Map — Paper B21: Laplacian Spectra and Effective Resistance on Cartesian Products

This proof map links every mathematical statement in `main.tex` to its exact Lean 4.37.1 + Mathlib v4.37.1 declaration under `package/src/PaperB21/`, records exact hypotheses for each layer, and documents the independent exact rational verifier `package/verify.py`.

## Toolchain and pins

- Lean toolchain: `leanprover/lean4:v4.37.1` (`package/lean-toolchain`)
- Mathlib revision: `v4.37.1` / `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` (`package/lake-manifest.json`)
- Audit entrypoint: `package/src/PaperB21Audit.lean`
- Axiom whitelist: `{propext, Classical.choice, Quot.sound}` (zero `sorry`, zero custom `axiom`, zero `native_decide`)

## Module layout (14 library modules + audit)

### Spectral layer (`PaperB21.Spectral.*`)

1. `CartesianLaplacian.lean` — Kronecker-sum matrix identities (`boxProd_adjMatrix`, `boxProd_degMatrix`, `boxProd_lapMatrix` and `_real` specializations) and vertex/edge counts (`card_boxProd_vertices`, `boxProd_card_edgeSet`).
   - Hypotheses: finite simple graphs `G`, `H` with decidable adjacency/equality; arbitrary commutative ring `R` for matrix identities.
2. `CartesianDirichlet.lean` — Dirichlet energy `dirichletEnergy`, edge-difference quadratic form (`lapMatrix_quad_form_eq_edge_sum`), Kronecker factor actions (`kronecker_left_mulVec`, `kronecker_right_mulVec`), and additive fiber decomposition (`dirichlet_boxProd_decomp`).
   - Hypotheses: finite simple graphs `G`, `H`.
3. `CartesianSpectrum.lean` — `tensorFun`, `innerProd`, `tensor_orthonormal`, `tensor_eigenvector`, `LaplacianEigensystem`, `boxProdEigensystem`, `boxProd_spectrum_multiset`, `boxProd_lambda2_eq_min`.
   - Hypotheses: supplied `LaplacianEigensystem` records (sorted, mode 0 eigenvalue 0); positivity of `eigs 1` for `boxProd_lambda2_eq_min`.
4. `CartesianSpectrumComplete.lean` — `CompleteFactorLaplacianEigensystem` (adds `card_eq : Fintype.card X = n` and `positive_nonzero`), factor and tensor identity resolution (`completeFactorBasisMatrix_transpose_mul`, `boxProdTensorBasisMatrix_transpose_mul`), product spectral factorization (`boxProd_lapMatrix_eq_tensor_spectral`), characteristic polynomial (`boxProd_lapMatrix_charpoly`), multiplicity-preserving root multiset (`boxProd_lapMatrix_roots`), and least positive characteristic root (`boxProd_charpoly_min_positive_root_eq_min`).
   - Hypotheses: complete factor eigensystems only (no product eigensystem assumed).
5. `LaplacianPseudoInverse.lean` — scalar reciprocal `pseudoinv_eig`, `CompleteLaplacianEigensystem` (with `basis_zero_const`), `laplacianPseudoInverse`, four Moore–Penrose equations (`moore_penrose_one`..`four`), projection identities (`laplacian_mul_pseudoInverse_eq_projection`, `pseudoInverse_mul_laplacian_eq_projection`), Poisson existence/uniqueness (`pseudoInverse_mulVec_is_solution`, `pseudoInverse_mulVec_unique`), and singleton degeneration (`singleton_lapMatrix_eq_zero`, `singleton_laplacianPseudoInverse_eq_zero`, `singleton_projection_eq_zero`).
   - Hypotheses: `CompleteLaplacianEigensystem` (plus `Nonempty X` for projection/Poisson).
6. `CartesianPseudoInverse.lean` — `tensor_vecMulVec`, `boxProdLaplacianPseudoInverse` (Kronecker/outer-product sum), non-constant mode expansion (`boxProd_laplacianPseudoInverse_eq_sum_ne_zero`, `boxProd_laplacianPseudoInverse_apply`), basis action (`boxProd_pseudoInverse_mulVec_basis`).
   - Hypotheses: factor eigensystems (`CompleteLaplacianEigensystem` for positivity of non-`(0,0)` modes).
7. `CartesianPseudoInverseComplete.lean` — `boxProdLaplacianPseudoInverseComplete` (`Uᵀ D⁺ U`), all four Moore–Penrose equations directly for `(G.boxProd H).lapMatrix ℝ` (`boxProd_lapMatrix_mul_pseudoInverse_complete`, `boxProd_pseudoInverse_mul_lapMatrix_mul_pseudoInverse_complete`, `boxProd_lapMatrix_mul_pseudoInverse_transpose_complete`, `boxProd_pseudoInverse_mul_lapMatrix_transpose_complete`), equivalence with the tensor-sum operator (`boxProdLaplacianPseudoInverse_eq_actual_complete`), and transferred equations (`boxProd_tensorPseudoInverse_moorePenrose_one`..`four`).
   - Hypotheses: `CompleteFactorLaplacianEigensystem` for `G` and `H` only.
8. `CartesianProductPoisson.lean` — derives constant zero mode (`completeFactor_zero_mode_outer`) and vanishing positive mode sums (`completeFactor_positive_mode_sum_zero`) from `L 1 = 0` and positivity alone; proves two-sided zero-mean projector identities (`boxProd_lapMatrix_mul_pseudoInverse_eq_zeroMeanProjector`, `boxProd_pseudoInverseComplete_mul_lapMatrix_eq_zeroMeanProjector`), annihilating `1` (`boxProdLaplacianPseudoInverseComplete_mulVec_one_eq_zero`), zero-mean Poisson existence and uniqueness (`boxProd_zeroMean_poisson_solution`, `boxProd_zeroMean_poisson_unique`), and canonical dipole specialization (`boxProd_source_sink_zeroMean_potential`).
   - Hypotheses: `Nonempty V`, `Nonempty W`, and `CompleteFactorLaplacianEigensystem` for `G` and `H` only.
9. `LaplacianEigensystemExists.lean` — constructs `completeLaplacianEigensystemOfConnected` and `completeFactorLaplacianEigensystemOfConnected` from `Γ.Connected` via `Matrix.IsHermitian.eigenvectorBasis`, `eigenvalues₀`, `SimpleGraph.posSemidef_lapMatrix`, and `SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable`. Yields unconditional `boxProd_lapMatrix_charpoly_of_connected` and `boxProd_lambda2_of_connected`.
   - Hypotheses: finite nonempty connected simple graphs (zero spectral inputs assumed).

### Electrical layer (`PaperB21.Electrical.*`)

10. `UnitFlows.lean` — `Flow`, `divergence`, `sum_divergence_eq_zero`, `flowEnergy`, `flowEnergy_nonneg`, `stVector`, `sum_stVector`, `IsUnitFlow`, `potentialFlow`, `toPotentialFlow`, `divergence_potentialFlow`, `flowEnergy_potentialFlow`, `potentialFlow_dot_flow`, `subFlow`, `thomson_energy_decomposition`, `thomson_energy_minimization`.
11. `EffectiveResistance.lean` — `laplacianPseudoInverse_symm`, `effectiveResistance` (self-zero, symmetry, nonnegativity), `electricalPotential`, `lapMatrix_mulVec_electricalPotential`, `dirichletEnergy_of_potential_sol`, `dirichletEnergy_eq_effectiveResistance`, `electricalFlow`, `isUnitFlow_electricalFlow`, `flowEnergy_electricalFlow`, `thomson_effectiveResistance_le`, `thomson_exact_equality`.
12. `CartesianResistance.lean` — `horizontalSliceFlow`, `verticalSliceFlow`, `boxProdFlow`, `toBoxProdFlow`, `isUnitFlow_boxProdFlow`, `flowEnergy_boxProdFlow`, `boxProd_effectiveResistance_le`, `horizontal_fiber_resistance_le`, `vertical_fiber_resistance_le`, `avgTwoFlows`, `parallel_two_flow_resistance_bound`. (Strictly scoped: no graph-pebbling imports.)
13. `StrictFiberContraction.lean` — `rectangleForward`, `rectangleCycle`, `toRectangleCycleFlow`, `horizontalSlice_ne_potentialFlow`, `verticalSlice_ne_potentialFlow`, `flowEnergy_pos_of_ne`, `unitFlow_energy_gt_of_not_potentialFlow`, `isUnitFlow_horizontalSlice`, `isUnitFlow_verticalSlice`, `exists_nonzero_edge_from_unitFlow`, `horizontal_fiber_resistance_lt_of_adjacent`, `horizontal_fiber_resistance_lt_of_connected`, `vertical_fiber_resistance_lt_of_adjacent`, `vertical_fiber_resistance_lt_of_connected`.
14. `FactorProductResistance.lean` — factor-eigensystem-only API (`factorProductQ`, `factorProductPotential`, `factorProductResistance`, `factorProductPotential_sol`, `factorProductPotential_zeroMean`, `isUnitFlow_factorProductPotential`, `flowEnergy_factorProductPotential`, `factorProductResistance_le_unitFlow_energy`, `factorProductResistance_attained`, `factorProductResistance_le_sum`, `factorProductResistance_lt_horizontal`, `factorProductResistance_lt_vertical`) plus unconditional connected-graph corollaries (`connected_boxProd_resistance_le_sum`, `connected_boxProd_resistance_lt_horizontal`, `connected_boxProd_resistance_lt_vertical`, `connected_boxProd_resistance_attained`).

## Theorem-to-Lean correspondence

| Paper statement | Lean declaration(s) |
|---|---|
| Proposition 1 (Matrix & counts) | `boxProd_adjMatrix`, `boxProd_degMatrix`, `boxProd_lapMatrix`, `card_boxProd_vertices`, `boxProd_card_edgeSet` |
| Proposition 2 (Dirichlet energy) | `lapMatrix_quad_form_eq_edge_sum`, `dirichlet_boxProd_decomp` |
| Theorem 3 (Complete product spectrum) | `boxProd_lapMatrix_eq_tensor_spectral`, `boxProd_lapMatrix_charpoly`, `boxProd_lapMatrix_roots`, `boxProd_charpoly_min_positive_root_eq_min` |
| Theorem 4 (Existence from connectivity) | `completeLaplacianEigensystemOfConnected`, `boxProd_lapMatrix_charpoly_of_connected`, `boxProd_lambda2_of_connected` |
| Theorem 5 (Moore–Penrose & Poisson) | `boxProd_tensorPseudoInverse_moorePenrose_one`..`four`, `completeFactor_zero_mode_outer`, `completeFactor_positive_mode_sum_zero`, `boxProd_lapMatrix_mul_pseudoInverse_eq_zeroMeanProjector`, `boxProd_pseudoInverseComplete_mul_lapMatrix_eq_zeroMeanProjector`, `boxProd_zeroMean_poisson_solution`, `boxProd_zeroMean_poisson_unique`, `boxProd_source_sink_zeroMean_potential` |
| Lemma 6 (Thomson decomposition) | `thomson_energy_decomposition`, `thomson_energy_minimization`, `unitFlow_energy_gt_of_not_potentialFlow` |
| Theorem 7 (Resistance & strict contraction) | `factorProductResistance_attained`, `factorProductResistance_le_unitFlow_energy`, `factorProductResistance_le_sum`, `factorProductResistance_lt_horizontal`, `factorProductResistance_lt_vertical`, `connected_boxProd_resistance_attained`, `connected_boxProd_resistance_le_sum`, `connected_boxProd_resistance_lt_horizontal`, `connected_boxProd_resistance_lt_vertical` |
| Parallel two-flow bound | `parallel_two_flow_resistance_bound` |

## Independent exact rational verification

`package/verify.py` (standard library only, exact `fractions.Fraction` arithmetic, guarded with `if not __debug__: raise SystemExit(...)`) checks:
- Toolchain, Mathlib manifest revision, and `SOURCES.sha256` checksums.
- Kronecker-sum Laplacian, Newton power traces (k = 1..5), characteristic polynomial factorization (rational spectra), all four Moore–Penrose equations, two-sided zero-mean projector, zero-mean Poisson solution, Dirichlet/flow energy equality, subadditivity, and strict horizontal/vertical contractions for all ordered vertex pairs on `K_2 □ K_2`, `P_3 □ K_2`, `C_4 □ K_2`, `K_3 □ K_2`, and `C_5 □ K_2`.
