# Proof Map: Paper Y3 — Pebbling Schedules, Linear Independence and Polynomial Growth

This document maps every numbered definition, lemma, proposition, theorem, corollary, and concrete witness in `main.tex` sequentially to its exact declaration in the standalone Lean 4.37.1 + Mathlib v4.37.1 package (`package/src/PaperY3/`). All headline theorems are audited in `package/src/PaperY3Audit.lean`.

| Paper item | Statement summary | Lean module | Key declaration(s) |
|---|---|---|---|
| Definition 1 (`def:interface`) | Prefix deficit `D_P`, signed net change `Δ_P`, interface `I(P)`, composition `I ⊙ J`, validity | `PaperY3.Basic`, `PaperY3.Interface` | `scheduleDelta`, `prefixNeed`, `prefixRequirement`, `ScheduleInterface`, `composeInterface`, `scheduleInterface`, `ValidInterface` |
| Theorem 2(a) (`thm:interface`) | Exact execution iff `C ≥ D_P` and output `C + Δ_P`; uniqueness of least enabling stock | `PaperY3.Interface` | `execMoves_some_iff_prefixRequirement`, `execMoves_eq_some_iff`, `prefixRequirement_self_executes`, `prefixRequirement_unique_minimal`, `scheduleInterface_valid` |
| Theorem 2(b) (`thm:interface`) | Terminal lower bound characterization `max(D_P, (d - Δ_P)_+)` | `PaperY3.Interface` | `programSucceeds_iff_leastTraceRequirement` |
| Theorem 2(c) (`thm:interface`) | Empty identity, exact composition `I(P ++ Q) = I(P) ⊙ I(Q)`, associativity | `PaperY3.Interface` | `scheduleInterface_nil`, `composeInterface_identity_left`, `composeInterface_id_right_of_valid`, `scheduleInterface_append`, `scheduleInterface_associative` |
| Theorem 2(d) (`thm:interface`) | Repeated-edge batch `[(u, v)]^m` has interface `(2m e_u, -2m e_u + m e_v)` | `PaperY3.Interface` | `repeatedEdge_interface` |
| Theorem 2(e) (`thm:interface`) | Additive nonnegative reserve lifting | `PaperY3.Basic` | `execMoves_add_reserve` |
| Theorem 3 (`thm:obs-eq`) | Identical enabled domains and outputs iff `I(P) = I(Q)` | `PaperY3.Interface` | `ScheduleObservationallyEquivalent`, `observational_equivalence_iff_interface_eq` |
| Proposition 4 (`prop:replace`) | One-sided safe replacement (`D_P ≤ D_Q`, `Δ_Q ≤ Δ_P`) | `PaperY3.Interface` | `safe_schedule_replacement` |
| Proposition 5 (`prop:backward-bridge`) | Agreement of closed prefix deficit with recursive backward pullback demand (zero and general `d`) | `PaperY3.Interface` | `reverseStep`, `backwardDemand`, `leastTraceRequirement_eq_backwardDemand`, `prefixRequirement_eq_backwardDemand_zero` |
| Remark 6 (`edge validity`) | Non-edge move `[(0, 2)]` on `P_3` fails even from `D_P` | `PaperY3.Witnesses` | `nonedge_move_fails` |
| Proposition 7 (`prop:cancel-ce`) | Fixed-stage reserve cancellation counterexample on `C_4 = K_2 □ K_2` (`HV` fails after removing `b`, `VH` succeeds) | `PaperY3.Witnesses` | `c4H`, `c4V`, `c4`, `fixed_stage_reserve_cancellation_counterexample` |
| Operator setup (§3) | Occupation space `OccSpace K V M`, `[0] ≠ 0`, `T_{P++Q} = T_Q ∘ T_P`, `T_P = T_{I(P)}`, matrix entries | `PaperY3.JumpOperators` | `BoundedConfig`, `OccSpace`, `basisVec`, `basisVec_zero_ne_zero`, `compJumpOp_append`, `compJumpOp_execMoves_some`, `compJumpOp_execMoves_none`, `compJumpOp_eq_interfaceOp`, `interfaceOp_matrix_entry` |
| Theorem 8 (`thm:basis`) | Universal linear independence of distinct valid visible interfaces over ANY field `K` | `PaperY3.JumpOperators` | `interfaceOp_linearIndependent` |
| Corollary 9 (`cor:coeff-eq`) | Linear combinations agree iff grouped coefficients agree on every visible interface | `PaperY3.JumpOperators` | `interfaceSum_eq_iff` |
| Theorem 10 (`thm:recon`) | Downward subtraction on the finite demand poset reconstructs every visible coefficient from matrix entries | `PaperY3.JumpOperators` | `shiftEntry`, `reconCoeff`, `reconCoeff_eq` |
| Theorem 11(a) (`thm:cutoff`) | First distinguishing mass cutoff of any nontrivial linear combination is `min \|D\|` | `PaperY3.JumpOperators` | `first_cutoff_linearComb` |
| Theorem 11(b) (`thm:cutoff`) | Sharp two-word cutoff: `min(\|D_P\|, \|D_Q\|)` | `PaperY3.JumpOperators` | `sharp_two_schedule_cutoff` |
| Generated algebra (§3) | `schedAlgebra K G M` equals the `K`-linear span of all edge-valid schedule operators | `PaperY3.JumpOperators` | `schedAlgebra`, `compJumpOp_mem_schedAlgebra`, `schedAlgebra_eq_span_schedules` |
| Theorem 12 (`thm:growth-edgeless`) | Edgeless case: `a_0 = 1`, `a_ℓ = 0` (`ℓ ≥ 1`), `dim_K 𝒜_M = 1` | `PaperY3.GrowthUpper` | `edgeless_growthCount_zero`, `edgeless_growthCount_pos`, `edgeless_finrank_schedAlgebra` |
| Theorem 13 (`thm:growth-upper`) | Polynomial upper bounds on `a_ℓ` and `dim_K 𝒜_M` | `PaperY3.GrowthUpper` | `growthCount_le_poly`, `finrank_schedAlgebra_le_sum`, `finrank_schedAlgebra_le_poly` |
| Lemma 14 (`lem:altpad`) | Residual `≤ 1` on `{a, b}` and injectivity of alternating-edge prefix padding | `PaperY3.GrowthUpper` | `altPad`, `altPad_residual_le_one`, `scheduleInterface_altPad_append`, `altPad_padding_injective` |
| Theorem 15(a) (`thm:growth-lower`) | Four-stage construction + pigeonhole + padding: `a_ℓ = Ω_G(ℓ^{2n-1})` for all `ℓ ≥ C_G` | `PaperY3.GrowthUpper`, `PaperY3.PolynomialGrowth` | `pathDeliver_exec`, `stage1_interface`, `stage1_recover_x`, `growthCount_lower_bound` |
| Theorem 15(b) (`thm:growth-lower`) | Summing over `ℓ ∈ [⌊M/4⌋, ⌊M/2⌋]` and applying Theorem 8: `dim_K 𝒜_M = Ω_G(M^{2n})` over any field `K` | `PaperY3.PolynomialGrowth` | `finrank_schedAlgebra_lower_bound` |
| Witness 1 (§5) | Distinct schedules `[(0,1),(2,1)]` and `[(2,1),(0,1)]` on `P_3` with identical interface | `PaperY3.Witnesses` | `sameIf_ne`, `sameIf_interface_eq`, `sameIf_obs_eq` |
| Witness 2 (§5) | Same net change `(-3,0,0)`, unequal demands `(3,1,0)` vs `(3,2,0)`, vanish at `M=3`, separate at `M=4` | `PaperY3.Witnesses` | `sameShift_delta_eq`, `sameShift_demand_P`, `sameShift_demand_Q`, `sameShift_interface_ne`, `sameShift_vanish_at_3`, `sameShift_separated_at_4` |
| Witness 3 (§5) | Non-edge move `[(0,2)]` fails execution on `P_3` | `PaperY3.Witnesses` | `nonedge_move_fails` |
| Witness 4 (§5) | Fixed-stage reserve cancellation counterexample on `C_4 = K_2 □ K_2` | `PaperY3.Witnesses` | `fixed_stage_reserve_cancellation_counterexample` |
| Finite benchmarks (Table 2, §5) | All 1,927 words through length 4 on `K_2, P_3, K_3` (literal vs interface through mass 8, `GF(2)` ranks `29, 163, 526`, sharp cutoffs across all 3,244 distinct pairs with both demand masses `≤ 4`, downward reconstruction, 4-stage construction on `K_2, P_3, K_2 ⊔ K_2`) | `package/verify.py` | Independent Python 3.9+ stdlib checker (`python3 verify.py`; rejects `python3 -O`) |

## Lean vs. written/computational boundary

- **Lean-proved (universal):** Every definition, lemma, proposition, theorem, corollary, and concrete witness in Sections 2–4 and Section 5's witness list (1)–(4). All proofs apply to arbitrary finite simple undirected graphs `G : SimpleGraph V` (connected, disconnected, or edgeless) and arbitrary fields `K`.
- **Independently checked in Python (finite):** The exact benchmark table (`1,927` words, `GF(2)` ranks `29, 163, 526`), rational and `GF(2)` reconstruction test cases, finite parameter samples of the four-stage construction on `K_2, P_3, K_2 ⊔ K_2`, and exhaustive BFS of all `HV`-reachable states in Proposition 7.
- **No external unformalized dependencies:** Zero `sorry`, zero custom axioms, zero `native_decide`.
