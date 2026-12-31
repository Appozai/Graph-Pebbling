# Proof Map: Counting Losing and Maximal Losing Pebbling Configurations

This document maps every numbered result in `main.tex` sequentially to its formalized Lean 4.37.1 + Mathlib v4.37.1 declaration(s) inside `package/src/PaperX3/`, audited by `package/src/PaperX3Audit.lean`. All 56 audited declarations depend strictly on the standard axioms `{propext, Classical.choice, Quot.sound}`, with zero `sorry`, zero custom axioms, and zero `native_decide` / `Lean.ofReduceBool`.

## Sequential Theorem-to-Lean Map

1. **Lemma 1 (Elementary harvest inequalities)** — `PaperX3.Basic`
   - Single-token Lipschitz (`h(C) ≤ h(C+e_v) ≤ h(C)+1`): `PaperX3.harvest_add_unit_le` (and monotonicity in `Basic.lean`)
   - Exact target increment (`h(C+e_t) = h(C)+1`): `PaperX3.harvest_add_target`
   - Pure-pile lower bound (`∑ ⌊C_i/q_i⌋ ≤ h(C)`): `PaperX3.harvest_ge_sum_div`
   - Path-potential upper bound (`Q · h(C) ≤ Φ(C)`): `PaperX3.harvest_potential_le`
   - Ordinary pebbling pure price (`q_i = 2^{dist(i,t)}`): `PaperX3.purePrice_ordinary`

2. **Lemma 2 (Disjoint minimal-demand packing and dichotomy)** — `PaperX3.Reduction`
   - Ancestral token conservation: `PaperX3.traceTokenAncestry`
   - Pure-versus-mixed dichotomy (`w = q_i e_i` or `w_i < q_i` for all `i`): `PaperX3.minDemand_pure_or_mixed`
   - Exact packing equivalence (`C →_t k ↔` packing of `k` minimal demands `≤ C`): `PaperX3.canReachK_iff_packing`

3. **Theorem 3 (Uniform simultaneous reduction)** — `PaperX3.Reduction`
   - Pigeonhole prefix-sum reduction modulo `q_j` across all coordinates: `PaperX3.mixed_pigeonhole_reduce`
   - Short split packing (`≤ Q - 1` mixed demands): `PaperX3.exists_short_splitPacking`
   - Cutoff at target (`T_t = 0`): `PaperX3.elemCutoff_target`
   - Validity of `T_i = (Q - 1)(q_i - 1)`: `PaperX3.elemCutoff_valid`
   - Additive induction for any valid cutoff: `PaperX3.validCutoffs_add_sum`
   - *Lean-vs-prose note:* The comparison citing Paper X2's alternative `n^2 q_i` cutoff in Remark 4 is expository only.

4. **Lemma 5 (Unique decomposition and shift invariance)** — `PaperX3.Counting`
   - Exact harvest under base-box rebuild: `PaperX3.harvest_rebuild`
   - Shifted unit-increment invariance (including when `b + e_j` leaves the box): `PaperX3.harvest_rebuild_add_unit`
   - Maximal `N`-loser characterization (`h(C) = N - 1` and critical): `PaperX3.isMaximalLoser_iff_eq_and_critical`
   - Rebuild characterization of `A_N`: `PaperX3.isMaximalLoser_rebuild_iff`

5. **Theorem 6 (Exact counting formulas)** — `PaperX3.Counting`
   - Stars-and-bars identities: `PaperX3.card_exactComp`, `PaperX3.card_leComp`, `PaperX3.card_fullyActive`
   - Exact `L_N` formula: `PaperX3.totalLosers_eq`
   - Exact `A_N` formula: `PaperX3.maximalLosers_eq`
   - *Lean-vs-prose note:* Remark 7 on the `s = 0` boundary case is expository; Lean requires `T_t = 0`, so `t ∈ S(b)` and `s(b) ≥ 1` automatically.

6. **Theorem 8 (Bivariate rational generating functions)** — `PaperX3.GenFunc`
   - Formal geometric series inverse identity: `PaperX3.one_sub_mul_geomSeries`
   - Exact rational GF for `L_N`: `PaperX3.totalLosersGF_eq`
   - Exact rational GF for `A_N`: `PaperX3.maximalLosersGF_eq`

7. **Theorem 9 (Eventual polynomiality and leading coefficients)** — `PaperX3.EventualPoly`
   - Eventual polynomiality of `L_N` and `A_N` for `N > max_b h(b)`: `PaperX3.totalLosers_eventually_poly`, `PaperX3.maximalLosers_eventually_poly`
   - Degrees and leading coefficients (`Q / n!` and `c / (n - 1)!`): `PaperX3.totalLosersEventualPoly_degree_and_leading`, `PaperX3.maximalLosersEventualPoly_degree_and_leading`
   - Cutoff independence of `c`: `PaperX3.critActiveCount_indep`

8. **Theorem 10 (Sharp universal bounds `1 ≤ c ≤ Q / max_i q_i`)** — `PaperX3.SharpBounds`
   - Lower bound `1 ≤ c` (including `n = 1`): `PaperX3.critActiveCount_pos`
   - Upper bound `c ≤ Q / max_i q_i`: `PaperX3.critActiveCount_le_div`
   - Combined bounds: `PaperX3.critActiveCount_bounds`

9. **Theorem 11 (Sharpness for `K_{1,m}` and `K_{2,m}`)** — `PaperX3.SharpBounds`
   - Star harvest and `c(K_{1,m}) = 1`: `PaperX3.starGraph_harvest`, `PaperX3.starGraph_critActiveCount`
   - `K_{2,m}` harvest for `C_x ≥ 2m` and `c(K_{2,m}) = 2^m = Q / 4`: `PaperX3.k2mGraph_harvest_of_ge`, `PaperX3.k2mGraph_critActiveCount`

10. **Theorem 12 (All rooted trees: `c = Q / 2^{n-1}`)** — `PaperX3.RootedTrees`, `PaperX3.RootedTreeCount`
    - Exact tree harvest (`h(b) = col(b, t)`): `PaperX3.tree_harvest_eq` (`RootedTrees`)
    - Odd-stock parity criticality characterization: `PaperX3.tree_isCritical_iff_odd` (`RootedTrees`)
    - Exact count `c = Q / 2^{n-1}`: `PaperX3.tree_critActiveCount` (`RootedTreeCount`)

11. **Theorem 13 (Fixed-source recurrence, envelope, and exact earliest onset)** — `PaperX3.FixedSource`
    - Characterization of `β_K(H)`: `PaperX3.beta_le_iff`
    - Empty helper (`B = 0`) and target removal: `PaperX3.beta_empty_helpers`, `PaperX3.beta_remove_target`
    - Exact `β_{K+1}(H)` recurrence: `PaperX3.beta_succ_isLeast`
    - Envelope formula: `PaperX3.harvest_source_envelope_isGreatest`
    - Sufficient onset `p ≥ (κ - 1) B`: `PaperX3.harvest_source_period_sufficient`
    - Exact asymptotic characterization and earliest onset: `PaperX3.harvest_source_eq_maxGain_iff`, `PaperX3.exactOnset_isLeast`
    - Profile inversion for `β_K(H)`: `PaperX3.beta_eq_profile_min`

12. **Proposition 14 (`C_4` counterexample to onset `0`)** — `PaperX3.FixedSource`
    - `H = (0, 1, 0, 1)` on `C_4` (`t = 0`, `u = 2`, `κ = 4`): `h(H) = 0`, `h(H + 4 e_2) = 2`: `PaperX3.c4_onset_zero_counterexample`

13. **Theorem 15 (Quotient-simplex enumeration)** — `PaperX3.EnumerationAndMaxMass`
    - Exact prefilter count `C(N + n - 2, n - 1) · ∏_{v ≠ u,t} q_v`: `PaperX3.card_quotientCandidates`
    - Soundness and completeness: `PaperX3.quotient_enumeration_iff`
    - *Lean-vs-prose note:* Remark 16 (the pure-pile quotient prefilter alone does not decide maximality) is expository.

14. **Theorem 17 (Maximum-mass loser multiplicity)** — `PaperX3.EnumerationAndMaxMass`
    - Inclusion `M_N ⊆ A_N`: `PaperX3.isMaxMassLoser_isMaximalLoser`
    - Base max-mass attainment characterization: `PaperX3.mass_rebuild_eq_baseMaxMass_iff`
    - Exact `M_N` formula: `PaperX3.maxMassLosers_eq`
    - Eventual polynomiality of `M_N`: `PaperX3.maxMassLosers_eventually_poly`

## Verification Artifacts and Reproduction

- **Lean modules (`package/src/`):** `PaperX3/{Basic, Reduction, Counting, EventualPoly, GenFunc, SharpBounds, RootedTrees, RootedTreeCount, FixedSource, EnumerationAndMaxMass}.lean` and `PaperX3Audit.lean`.
- **Kernel replay:** `lake env leanchecker --fresh PaperX3Audit` exited with status `0`.
- **Axiom audit:** All 56 headline declarations in `PaperX3Audit.lean` use strictly `{propext, Classical.choice, Quot.sound}`.
- **Independent Python verifier (`package/verify.py`):** Python 3.9+ stdlib-only, single-threaded, fail-closed under `-O` (`python3 -O verify.py` exits `1`).
  - SHA-256 verification of all 15 pinned files in `package/SOURCES.sha256`: PASS.
  - Exact brute-force vs formula checks on `K_2`, `P_3`, `K_3`, `C_4` for `N = 1..5` (including `C_4`: `A_1..A_5 = 2, 10, 28, 60, 110`): PASS.
  - Sharpness families `K_{1,m}` (`m = 1..4`), `K_{2,m}` (`m = 1..4`), and 10 rooted trees (`n = 1..6`): PASS.
  - Fixed-source recurrence, envelope, sufficient and earliest exact onset, full-BFS `C_4` onset-0 counterexample, and quotient-simplex completeness across 129 helper profiles (10 with strictly positive earliest onset): PASS.
