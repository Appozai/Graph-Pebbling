# Proof Map — Paper C2: Joint Mass-Support Spectra and Exact Coverage Certificates

All formal proofs reside in the self-contained Lean 4.37.1 + Mathlib v4.37.1 package under `package/src/`. Every Lean declaration listed in the formalization map below is audited in `package/src/PaperC2Audit.lean` and depends strictly on `{propext, Classical.choice, Quot.sound}` with zero `sorry`, zero custom axioms, and zero `native_decide` / `Lean.ofReduceBool`. (The nine-excess theorem listed under *Non-Lean written & verified results* below is proved in `main.tex` without Lean formalization.)

## Formalization map

| Paper result | Lean module | Lean declaration(s) | Scope / key hypotheses |
|---|---|---|---|
| Excess clipping | `PaperC2.Basic` | `excess_clipping` | Any finite `V`, `mass C = M`, `1 ≤ s0 ≤ \|supp C\|`, `1 ≤ t ≤ C a` |
| Executable witness replay | `PaperC2.Basic` | `checkReachable_sound` | Any `SimpleGraph V`, decidable adjacency |
| Backward demand pullback (Theorem 1) | `PaperC2.Basic` | `backwardProg_append`, `execMoves_ge_iff_backwardProg` | Arbitrary finite edge list (no acyclicity/shortest-path assumption) |
| Ancestry extraction (Theorem 2) | `PaperC2.Basic` | `extractAncestry_exact`, `extractAncestry_le`, `extractAncestry_replays` | Any legal winning trace; returns no-larger replayable core |
| Antichain & box pruning | `PaperC2.Orthants` | `covered_erase_dominated`, `avoids_clipUpper`, `avoids_lowerFamily`, `avoids_cofactor`, `singleton_demand_cap` | Arbitrary `Config V` and finite demand family `T` |
| Intermediate mass & interval | `PaperC2.RectangleMass` | `exists_intermediate_mass`, `rectangleAvoiders_mass_interval`, `massSlice_covered_iff` | Finite `V`, `L ≤ U`, `WithBot ℕ` max for empty avoider set |
| Cofactor spectrum recurrence | `PaperC2.Spectrum` | `spectrum_cofactor_recurrence`, `spectrum_cofactor_or_shift` | Shifts `(M, s)` by `(c, 1_{c>0})` for `c ∈ [L_v, U_v]` |
| Skipped-variable factorization | `PaperC2.Spectrum` | `spectrum_skipped_var` | `∀ d ∈ T, d v = 0`; convolves single-coordinate factor |
| Safe truncation & `UNKNOWN` | `PaperC2.Spectrum` | `truncation_sound_within_caps`, `truncated_spectrum_cofactor_or_shift`, `queryTruncated_absent_iff`, `queryTruncated_out_of_caps` | Exact inside `(Mc, Sc)`; returns `unknownOutOfCaps` outside |
| Base cases | `PaperC2.Spectrum` | `empty_demand_spectrum`, `empty_demand_spectrum_or_shift`, `zero_demand_finite_spectrum_empty`, `empty_vertex_spectrum` | Empty family, zero demand, empty vertex set |
| Coverage & gap semantics | `PaperC2.Spectrum` | `spectrumZero_iff_covered`, `spectrumZero_portfolio_wins`, `present_pair_can_still_win` | Absent = universal coverage by `T`; present = gap in `T` only |
| Disjoint-block factorization | `PaperC2.Factorization` | `spectrum_disjoint_block_factor`, `zero_demand_annihilates_factor`, `shared_coord_breaks_naive_factorization` | Demands supported in `S` or `Sᶜ`; zero annihilates; shared coord breaks naive product |
| Positive-cover capacity UB | `PaperC2.Factorization` | `positive_cover_capacity_upper_bound` | Full alphabet `∀ v, M0 ≤ U v` with complete guards; tightness needs mass `M0 - 1` witness |
| Knapsack retirement | `PaperC2.Factorization` | `knapsack_retirement_sound`, `knapsack_retirement_guardrails` | Strict test `a + U < K` and valid bound `U` for remaining mass |
| Source-band lifting | `PaperC2.Certificates` | `walk_delivery`, `geodesic_delivery`, `source_reserve_delivery`, `source_band_additive_cap`, `nonwinner_mem_sourceBandBox`, `source_band_lifting` | Any connected `SimpleGraph V`, `a ≠ r`, `t < 2^{d(a,r)}` |
| Budget-clipped clique automaton | `PaperC2.Certificates` | `satAdd_assoc`, `budget_clip_sound`, `budget_clip_q_zero` | `Fs ≤ 1`; `L = 2q - Fs` (`L = 0` at `q = 0` even if `Fs = 1`) |
| One-hot exclusion clause | `PaperC2.Certificates` | `one_hot_exclusion_sound` | Verified winner `D` and nonwinner `C` at root `r` |
| Rational cofactor tree | `PaperC2.Certificates` | `combineRows_holds`, `CofactorTree.valid_sound` | Nonnegative multipliers on base/fixed rows; mass-bound or Farkas leaf over `ℚ` |
| Helper-mass interval & obstruction | `PaperC2.Certificates` | `helper_mass_interval_sound`, `scalar_threshold_obstruction` | Nonempty helper set `T`, `a ∉ T`, `q ≥ 1` |
| Small-graph certificates | `PaperC2.Examples` | `p3_all_mass_ge_4_win`, `p3_incomplete_present_gap_still_wins`, `k3_all_mass_ge_3_win`, `c4_all_mass_ge_4_win`, `c5_gap_stock_wins`, `toy_rational_tree_refutes` | Verified by `decide`/`omega`/`norm_num` (zero `native_decide`) |

## Non-Lean written & verified results

- **Nine-excess baseline-preserving activation** (Theorem in Section 6): complete written proof for any connected occupied induced graph `O` with `|O| ≥ 4` (baseline singletons preserved, excess ≥ 9 reaches a site ≥ 7 or ≥ 4 active sites). Independently verified in `package/verify.py` across all 38 connected labeled 4-vertex graphs and all 220 compositions of 9 (8,360 instances), plus the 8-excess sharpness witness on `P_4` with excess `(6, 0, 0, 2)` (22 reachable states, neither goal attained).
- **Spectrum benchmark verification** (`package/verify.py`): cofactor spectrum and factorized spectrum matched against direct brute-force enumeration on the five spectrum benchmarks `P_3`, `K_3`, `C_4`, `C_5`, and `K_{2,3}` (plus the 38 labeled connected four-vertex test graphs including `P_4` used for nine-excess activation above), including safe truncation, absent/present semantics, incomplete-family winning gaps (`P_3` `(2,1)`, `C_5` `(5,2)`), disjoint-block factorization, positive-cover capacity bounds and tightness witnesses, `C_4` source-band box `(a=2, t=2)`, 92,160 budget-clip continuation checks, and exact `Fraction` rational cofactor tree checking (with float-rejection controls). (Knapsack score retirement is verified in Lean only via `PaperC2.Factorization.knapsack_retirement_sound`.)

## Explicit semantic and scope guardrails

1. An absent pair `(M, s) ∉ Σ([L, U], W)` proves every stock in `[L, U]` of mass `M` and support `s` dominates some demand in `W` (and therefore wins whenever every demand in `W` has a verified winning trace).
2. A present pair `(M, s) ∈ Σ([L, U], W)` proves only a gap in the chosen family `W`; it does **not** prove unsolvability in `G`.
3. Any truncated or capped computation leaves queries outside its verified caps as `UNKNOWN` (`unknownOutOfCaps`).
4. A family containing the zero demand has empty spectrum, so any convolution with it is empty; shared coordinates (including budgets or guards) join components of the demand support hypergraph.
5. Positive-cover capacity upper bounds `≤ M0 - 1` hold only when mass `M0` is checked over the full excess alphabet with complete guards; exact equality `= M0 - 1` requires a separate losing witness of mass `M0 - 1`.
6. Knapsack score retirement requires a valid common upper bound `U ≥ score(f)` for the exact remaining mass budget and the strict test `a + U < K` (which already implies the domain condition `a < K` for `U ≥ 0`; never use a mass-blind projection).
7. Budget clipping sets cap `L = 0` at `q = 0` even when `F_s = 1`.
8. This paper is entirely self-contained and restricted to general mathematical theory and small independent test graphs. The spectrum benchmarks are `P_3`, `K_3`, `C_4`, `C_5`, and `K_{2,3}`. The nine-excess checks also cover all 38 connected labeled graphs on four vertices, including `P_4`.
