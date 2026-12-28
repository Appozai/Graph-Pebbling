# Proof Guide — Higher-Order Odd-Pebbling Counterexamples and Eccentricity-Three Growth

This guide maps every numbered statement in the compiled manuscript (`main.pdf`) to its proof architecture, its Core Lean 4.34.1 declarations under `lean/`, and its verification checks in `verify.py`.

## Definitions and conventions (Section 1)

- **Definition 1** (rooted odd-k-pebbling and standard k-pebbling): `|B| + o(B) > k * p` implies `h_r(B) >= k` under unrestricted legal moves. Formalized as `GraphPebbling.PaperP.HasRootedOddKPP` and `HasRootedStdKPP` in `OddPebblingCore.lean`, matching Paper D's convention. Theorems `oddCount_le_supportSize`, `oddKPP_failure_implies_std_failure`, and `not_stdKPP_of_not_oddKPP` prove that every odd-k-pebbling failure also refutes standard k-pebbling.

## Arbitrary-move lemmas for layered clique towers (Section 2)

| Statement | Proof method | Lean 4.34.1 declarations | Independent check |
|---|---|---|---|
| **Lemma 2** (Pool Dominance) | Single-pair simulation tracking invariants (I)–(III) across unrestricted moves | `GraphPebbling.PaperP.pool_dominance_delivers` (`OddPebblingCore.lean`) | Applied in Section 3.1 |
| **Lemma 3** (Universal Layer-Capacity Law) | Vertexwise-additive potential across BFS layers | `GraphPebbling.PaperP.layerCapVertex_step`, `layer_capacity_potential_lt`, `layer_capacity_no_solve` (`OddPebblingCore.lean`) | Checked structurally |
| **Lemma 4** (Convex-Slope Layer-Lifting) | Written integer-flow proof telescoping from `L_{D-1}` up to `L_{r+1}` and `L_0..L_r` under unrestricted moves, including the localized bottom-layer version through `L_{j_0}` allowing upper-layer pebbles and boundary inflow (applied at `j_0 = D - 4` in Theorem 14) | Component slope/move inequalities in `TowerBounds.lean`: `GraphPebbling.PaperP.phiCost_slope_bounds`, `clique_horiz_nondecreasing`, `phiCost_horiz_move`, `downward_move_nondecreasing` (graph-level flow telescoping is written) | Exact increments verified for `k = 3..7` |
| **Lemma 5** (Deficit Conservation) | Inductive conservation of `sum(M - inc_i) = L` under pairwise increment merging on base towers (`r = 1`, all leaves occupied) | `GraphPebbling.PaperP.deficit_sum_eq`, `odd_score_excess_identity` (`OddPebblingCore.lean`); `GraphPebbling.PaperP.all_five_deficit_conservation` (`TowerBounds.lean`) | Verified for all towers in `verify.py` |
| **Lemma 6** (Q-Leaf Lifting) | Explicit 3-connectivity, true-twin-freedom, upper-stack telescoping, and per-block `(F_1, F_2)` envelope `beta(0), beta(1) <= 2^{D_0} - 5`, `beta(2) <= 2^{D_0} - 4` | Scaling arithmetic proved in `TowerBounds.lean`: `GraphPebbling.PaperP.N_D_clq3_odd3pp_score` through `K_D_7_odd7pp_score` | Written proof (Section 2); base-block envelopes verified in `verify.py`; scaling arithmetic in Lean |

## Individual odd-k-pebbling counterexamples (Section 3)

Each order `k` in `{3, 4, 5, 6}` is proved unconditionally, while `k = 7` is stated conditionally (Proposition 13). Section 3.1 proves the exact same-routing `(F_1, F_2)` Pool-Reduction upper bound using `K_{L_{D-2}}` clique donors.

| Statement | Witness & depth range | Rooted price & donor score | Lean 4.34.1 coverage | `verify.py` coverage |
|---|---|---|---|---|
| **Theorem 7** (k = 3) | `N_5^{clq,3}` (`n = 30, m = 166`, `D >= 5`, `Q = 2^{D-5}`) | `pi = 32Q`, `q_x = 68Q - 1`, score `98Q = 3 * 32Q + 2Q` | `N5_clq3_stats`, `N_D_clq3_odd3pp_score` | Order, edges, exact `kappa = 3`, TTF, `ecc = diam = 5`, exact Pareto `F12` DP (`N=0: 25<=27, N=1: 27<=29, N=2: 32<=32`), replays (50 / 79 moves) |
| **Remark 8** (k = 3 alt.) | `K_6^{(3)}` (`n = 47, m = 377`, `D = 6`) | `pi = 64`, `q_x = 147`, score `194 = 3 * 64 + 2` | General deficit & slope lemmas | Sound zero-pruning `F12` DP (`N=1: 47 <= 61`, `N=2: 64, 59 <= 64`) |
| **Theorem 9** (k = 4) | `K_7^{(4)}` (`n = 96, m = 1524`, `D >= 7`, `Q = 2^{D-7}`) | `pi = 128Q`, `q_x = 420Q - 1`, score `514Q = 4 * 128Q + 2Q` | `K7_4_stats`, `K_D_4_odd4pp_score` | Order, edges, exact `kappa = 3`, TTF, `ecc = diam = 7`, `F12` DP (`N=1: 98 <= 125`, `N=2: 128, 122 <= 128`), replays (337 / 462 moves) |
| **Remark 10** (k = 4 compact) | `K_6^*` (`n = 57, m = 521`, `D >= 6`, `Q = 2^{D-6}`) | `pi = 64Q`, `q_x = 206Q - 1`, score `258Q = 4 * 64Q + 2Q` | `K6star_stats`, `K_D_star_odd4pp_score` | Order, edges, exact `kappa = 3`, TTF, `ecc = diam = 6`, exact 4-branch Pareto `F12` DP (`beta = (52, 52, 60)`), replays (166 / 227 moves) |
| **Theorem 11** (k = 5) | `K_8^{(5)}` (`n = 195, m = 6150`, `D >= 8`, `Q = 2^{D-8}`) | `pi = 256Q`, `q_x = 1092Q - 1`, score `1282Q = 5 * 256Q + 2Q` | `K8_5_stats`, `K_D_5_odd5pp_score` | Order, edges, exact `kappa = 3`, TTF, `ecc = diam = 8`, `F12` DP (`N=1: 201 <= 253`, `N=2: 256, 249 <= 256`), replays (928 / 1181 moves) |
| **Theorem 12** (k = 6) | `K_9^{(6)}` (`n = 394, m = 24730`, `D >= 9`, `Q = 2^{D-9}`) | `pi = 512Q`, `q_x = 2692Q - 1`, score `3074Q = 6 * 512Q + 2Q` | `K9_6_stats`, `K_D_6_odd6pp_score` | Order, edges, exact `kappa = 3`, TTF, `ecc = diam = 9`, `F12` DP (`N=1: 408 <= 509`, `N=2: 512, 504 <= 512`), replays (2367 / 2876 moves) |
| **Proposition 13** (k = 7, conditional) | `K_{10}^{(7)}` (`n = 793, m = 99202`, `D >= 10`, `Q = 2^{D-10}`) | `pi = 1024Q` (external 4-branch DP), `q_x = 6404Q - 1`, score `7170Q = 7 * 1024Q + 2Q` | `K10_7_stats`, `K_D_7_odd7pp_score` | Order, edges, exact `kappa = 3`, TTF, `ecc = diam = 10`, score, all 6 `T_4` donors under `P_2`; 4-branch DP external |

## Sparse-gap obstruction for all t >= 9 (Section 4)

- **Theorem 14** (All-`t >= 9` Sparse-Gap `T`-Chain Obstruction): Explicit binary configuration `C_gap^{(t)}` marking `p_{D-5}` on the `R = 2^{ceil(t/2) - 3} - 1 >= 3` heavy chains `T_h` with `h >= h_0 = floor(t/2) + 4`, plus `(2^{t+3} - 2^{t-1} - 1) e_x`, has mass `2^{t+3} + 2^{ceil(t/2) - 3} - 3 >= 2^{t+3} + 1` and avoids `v_0` under unrestricted legal moves (including all inter-heavy-chain horizontal pooling) via a written global integer-flow proof with `eps = 2^{5 - d_0}` (`R * eps < 8 < 30`). Component mass, base-vertex, and pooling inequalities are formalized in `TowerBounds.lean`: `sparse_gap_root_weight`, `sparse_gap_bottom_bound`, `sparse_gap_heavy_base`, `sparse_gap_heavy_horiz`, `sparse_gap_heavy_root`, `sparse_gap_mass_gt_twoD`, `sparse_gap_pooling_budget`, `sparse_gap_base_eps_bound`, and `sparse_gap_t9_concrete`. Checked numerically for `t = 9..20` in `verify.py`.
- **Remark 15** (Why a growing height cutoff is needed): Documents failure of the fixed cutoff `h_0 = 8` starting at `t = 12` via 31-chain horizontal pooling at `K_{L_{D-5}}` (cost `930 < 960`) and uniform sufficiency of `h_0 = floor(t/2) + 4` for all `t >= 9` (noting smaller individual cutoffs can still suffice at specific `t`, e.g., `h_0 = 9` at `t = 12`).
- **Remark 16** (Alternating doubling and open frontier): Distinguishes finite counts from limiting `1:3` ratio and proves the analytic geometric remainder bound (`< 1 / 49152` for `m >= 5`) in `main.tex`, paired with the Lean finite integer-arithmetic check `GraphPebbling.PaperP.alt_doubling_tail_bound` (`TowerBounds.lean`, verifying `16384 + 4096 + 256 + 1 + 1 < 49152 * 422 / 1000`); `t = 8` and `k >= 8` remain explicitly open.

## Rooted eccentricity-three growth (Section 5)

Strictly distinct from global diameter 3 for `k >= 2`: all three families have `ecc_G(a) = 3`, while `diam(H_k) = diam(B_k^+) = 4` and `diam(B_k) = 5` for `k >= 2` (at `k = 1`, all three have `diam = 3`).

| Statement | Content | Lean 4.34.1 declarations (`EccThreeGrowth.lean`) | Independent check (`verify.py`) |
|---|---|---|---|
| **Theorem 17** (Exact harvest, all `k >= 1`) | `h_a(7 sum e_{x_i}) = floor(k / 3)` simultaneously for `H_k, B_k, B_k^+` under unrestricted legal moves (including root departures) | `arm_potential_ineq_unrestricted`, `arms_sum_bound_unrestricted`, `harvest_upper_all_k_unrestricted`, `harvest_triple_feasible` (plus `b_i = 0` specializations `arm_potential_ineq`, `arm_nat_bound`, `arms_sum_bound`, `harvest_upper_all_k`) | Legal-move replays on `H_5, B_5, B_5^+` (`h = 1`) and `H_8, B_8, B_8^+` (`h = 2`) |
| **Theorem 18** (Exact rooted prices & edge-criticality) | `pi(H_k) = pi(B_k^+) = 15, 18, 21` for `k = 2, 3, 4` and `4k + 4` for `k >= 5`; `pi(B_k) = 4k + 7` for `k >= 2`; all 4 edge orbits of `B_5^+` critical | `H_small_exact`, `H_and_Bkp_max_avoid_all_k_ge_5`, `H_and_Bkp_attained_all_k_ge_5`, `B_max_avoid_all_k_ge_2`, `B_attained_all_k_ge_2`, `B_lower_witness_avoid_all_k_ge_2`, `B5p_orbit2_gw_del_no_win`, `B5p_orbit4_wz_del_no_win`, `B5p_four_orbit_masses` | Exhaustive bidirectional arm BFS over all 576 labelled states (`64` on `H_k`, `256` each on `B_k, B_k^+`), `H_4 = 21` guardrail, global BFS avoidance check on `B_3`, `2`-conn/bipartite/TTF/`ecc`/`diam`, all 4 orbit-deletion arm checks |
| **Corollary 19** (Price-8 refutation & unbounded excess) | `pi_2(H_5, a) >= 36 = pi + 12`, `pi_2(B_5, a) >= 36 = pi + 9`, `pi_2(B_5^+, a) >= 36 = pi + 12`; excess `>= m + 3` (`H, B^+`) and `>= m` (`B`) for `k = 3m + 2` | `H5_and_B5p_jump_12`, `B5_jump_9`, `H_and_Bkp_unbounded_excess`, `B_unbounded_excess` | Verified for `k = 5, 8` and formula checks `k = 2..10` |

## Companion verification package (Section 6)

- Core Lean 4.34.1 sources (`lean/`): `PebblingCore.lean`, `OddPebblingCore.lean`, `TowerBounds.lean`, `EccThreeGrowth.lean`, and `PaperPAudit.lean` (62 `#print axioms` targets).
- Manifest: the root `SOURCES.sha256` pins all five Lean source files.
- Fresh Core Lean 4.34.1 compilation, axiom inspection (62 `#print axioms` targets strictly within `{propext, Classical.choice, Quot.sound}`), and `leanchecker --fresh` kernel replay **PASSED** via `python3 ../../verify.py --paper P`.
- Standalone pure-Python verifier: `verify.py` (read-only, stdlib only).
