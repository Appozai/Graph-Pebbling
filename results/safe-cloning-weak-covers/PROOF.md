# Proof and Verification Guide — Paper R2

**Title:** *Safe Cloning, Chorded Pyramids, and Unbounded Weak-Cover Excess Ratios*  
**Author:** Sulaiman Appozai  
**Manuscript:** `main.tex` / `main.pdf` (16 pages)

This guide maps every numbered statement in Paper R2 to its proof location, its formalization status in Lean 4.37.1 + Mathlib v4.37.1 (over `SimpleGraph`), and the independent finite checks performed by `package/verify.py`.

## Complete Numbered-Statement Map

| Label | Paper statement | Proof status | Lean declaration(s) / location |
|---|---|---|---|
| **Theorem 1** | False-twin equivalence ($\pi_t(G + v'_{\mathrm{true}}, a) = \pi_t(G + v'_{\mathrm{false}}, a)$ for $v \ne a, t \ge 1$) and zero-departure / acyclic-inflow safe-clone equivalence | Flow twin-arc elimination in Lean 4.37.1; full 5-way topological-replay equivalence written (Section 2) | `PaperR2.false_twin_flow_equiv` (`SafeClone.lean`) |
| **Remark 2** | Twin-rerouting formalization note | Explanatory remark (Section 2) | `SafeClone.lean` |
| **Theorem 3** | Root-region structure, root-region killing, universal hitting-set lower bound $\pi^{\mathrm{cov}}(G, a) \ge n + \mathrm{OPT}_{\mathrm{LP}}(G, a)$, and pairwise complement intersection | Conditional reductions in Lean 4.37.1 (`SafeClone.lean`); graph-level region/avoidance arguments written (Section 2) | `PaperR2.liftRegionAvoid_avoids`, `PaperR2.hitting_set_lower_bound`, `PaperR2.root_region_killing`, `PaperR2.pairwise_comp_inter` (`SafeClone.lean`) |
| **Theorem 4** | Diameter-2 sharp safe-clone and Class 0 completion ($\operatorname{diam}(G) \le 2, p(G, r) > n \implies p(G, r) = n + 1$, safe clone exists, $\pi^{\mathrm{cov}}(G, r) = n + 1$) | Pile, common-neighbor, and counting bounds in Lean 4.37.1; global completion step written (Section 3) | `PaperR2.diam_two_pile_bound`, `PaperR2.diam_two_counting_bound`, `PaperR2.diam_two_three_pile_common_nbr` (`DiamTwo.lean`) |
| **Definition 5** | Pyramid expansions $P_{\min}(H)$ (single-chord, no gate-gate edges) and $P_{\mathrm{clq}}(H)$ (both chords, clique on $\{0\} \cup \{g_u\}$) | Definition (Section 4) | `PaperR2.pyrGraph`, `PaperR2.G13Prime` (`Pyramids.lean`) |
| **Lemma 6** | Single-pyramid exact capacity (both chorded and unchorded): $a, b, c_0 \le 3$, $\lvert C \rvert \le 6$, $\lvert C \rvert = 6 \iff (3, 3, 0)$ (safe), $\lvert C \rvert - 3 \le x_1 + x_2 + \mathbf{1}_{\lvert C \rvert = 6}$ | Lean 4.37.1 + written proof (Section 4) | `PaperR2.single_pyramid_cap`, `PaperR2.single_pyramid_extremal_safe` (`Pyramids.lean`) |
| **Theorem 7** | Exact matching formula $p(G, 0) = \lvert V(G) \rvert + \nu(H)$ for $P_{\min}(H) \subseteq G \subseteq P_{\mathrm{clq}}(H)$, factor-critical zero-safe-clone family, and $G_{13}'$ / $G_{13}$ ($p = 14$, $\pi^{\mathrm{cov}} = 15$, $G_{13}$ $0$-edge-critical) | Conditional numerical/set reductions (`Pyramids.lean`: assumes hitting inequalities & non-incidence); graph-level avoidance, matching lower bound & edge-criticality written + verified (Section 4) | `PaperR2.pyramid_matching_upper_bound`, `PaperR2.factor_critical_covers_all`, `PaperR2.g13_avoiders_structural`, `PaperR2.g13_prime_cov_ge_15` (`Pyramids.lean`) |
| **Remark 8** | Order 13 is not claimed to be minimal for safe-clone failure | Scope remark (Section 4) | `main.tex` |
| **Lemma 9** | $k$-pyramid chain capacity on $I^{\mathrm{chain}}(k)$: $\lvert C \rvert - (2k - 1) \le \sum x_i + \mathbf{1}[x_1 = \dots = x_k = 1]$, unique extremal $(3, 0, \dots, 0, 3)$ | Written proof (Section 5.1) | Finite checks for $k = 2, 3$ in `verify.py` |
| **Theorem 10** | Unbounded weak-cover excess ratio at constant diameter 3 via $G_M^{\mathrm{PG}(2, q)}$: $\liminf_{M\to\infty}(\pi^{\mathrm{cov}} - n)/(\pi - n) \ge q + \frac{1}{q+1} \to \infty$ | $\mathrm{PG}(2, q)$ averaging, multi-block hitting-set bound, and ratio arithmetic in Lean 4.37.1; end-to-end construction written (Section 5.1) | `PaperR2.pg2q_min_line_avg`, `PaperR2.pg2q_multi_block_excess_lower`, `PaperR2.pg2q_ratio_formula` (`WeakCoverBlowups.lean`) |
| **Remark 11** | Distinction between excess ratio (unbounded at diam 3) and total-price ratio (bounded $< (2^d - 1)/d$ at fixed eccentricity $d \ge 2$ in companion Paper R) | Scope remark (Section 5.1) | `main.tex` |
| **Theorem 12** | Global weak-cover blowups $G_M^{\mathrm{Pyr}}$ ($\liminf$ excess $\ge 3/2$, analytic $M \ge 119$; sharpened to $M \ge 13$ using unbundled box-search certificates $\pi(G_{13}')=16,\pi_2(G_{13}',0)=18$) and $G_M^{\mathrm{Fano}}$ ($\liminf$ excess $\ge 7/3$, $\operatorname{diam} = 4$ at $M = 1$, $5$ for $M \ge 2$, analytic $M \ge 617$) | Spider $(5, 1, 1, 1)$ safety & threshold arithmetic in Lean 4.37.1; end-to-end proofs written (Section 5.2) | `PaperR2.spider_extremal_safe`, `PaperR2.pyr_blowup_refutes_A`, `PaperR2.pyr_blowup_cert_refutes_A`, `PaperR2.fano_blowup_refutes_A` (`WeakCoverBlowups.lean`) |
| **Remark 13** | Single-graph sharp-weight obstruction on $(G_{13}, 0)$ ($\alpha = 1$; $\tau^* = 3/2$ for the restricted three-set LP and $\tau^* \ge 3/2$ for the full LP) and $\mathrm{PG}(2, r)$ ($\tau^* \ge r + \frac{1}{r+1}$) | Written remark (Section 5.2) | `main.tex` |
| **Proposition 14** | Antipode singleton-fibre obstruction (incl. 8-vertex $C_6$ all-root obstruction) | Lean 4.37.1 (assumes `hno_enter`) + written root-fibre step from Paper R (Section 6) | `PaperR2.antipode_singleton_fibre` (`SafeClone.lean`) |
| **Theorem 15** | Explicit BFS-tree Class 0 odd-2PP cover of order $1 + \sum_{u \ne a} 2^{\operatorname{dist}(u, a) - 1}$ and block-tree cover bound $\le 2^{d - 1} n$ | Written proof (Section 6; part (2) invokes the companion tree cover of Paper R) | `main.tex` |
| **Proposition 16** | Gate-separated half-stock LP barrier ($< 2p(G, 0)$) and exact Class 0 $\mathrm{LP}_{\mathrm{reach}}$ collapse ($\mathrm{LP}_{\mathrm{reach}}(G, a) = n = p(G, a)$) | Part 2 in Lean 4.37.1; Part 1 written (Section 6) | `PaperR2.reachable_excess_bound`, `PaperR2.lp_reach_class0_collapse` (`SafeClone.lean`) |

## Scope Boundaries

- Order $13$ is **not** claimed to be minimal for safe-clone failure.
- No product lower bound on $G_{13}' \square G_{13}'$ is claimed.
- Companion Paper R (`Exact Tree Weak Covers, Rerooting, and Structural Pebbling Bounds`) is cited for exact tree weak covers, the strict fixed-eccentricity total-price ratio $< (2^d - 1)/d$, exact two-connected weak-cover cost $c_2(G) = \pi(G) + \epsilon_G$, and tree rerooting.
- All Lean proofs use Lean `4.37.1` + Mathlib `v4.37.1` with minimal targeted imports, zero `sorry`, zero custom `axiom`, and zero `native_decide`.

## Package Contents (`package/`)

- `lean-toolchain` — pinned to `leanprover/lean4:v4.37.1`
- `lakefile.toml` / `lake-manifest.json` — pinned to Mathlib `v4.37.1`
- `src/PebblingBase.lean` — stocks, legal moves, flows, weak homomorphisms, monotonicity
- `src/SafeClone.lean` — twin graphs, unconditional twin-arc elimination, root regions, hitting-set bound, pairwise intersection, antipode singleton-fibre obstruction, `LP_reach` collapse
- `src/Pyramids.lean` — single-pyramid capacity (chorded & unchorded), extremal `(3, 3, 0)` safety, matching upper bound, factor-critical coverage, explicit `G13Prime` avoiders and $\pi^{\mathrm{cov}} \ge 15$
- `src/DiamTwo.lean` — diameter-2 pile, common-neighbor, and counting bounds
- `src/WeakCoverBlowups.lean` — spider `(5, 1, 1, 1)` safety, projective-plane averaging and multi-block hitting-set bound, ratio formula, and global blowup thresholds
- `src/PaperR2Audit.lean` — `#print axioms` audit of all 25 headline theorems
- `verify.py` — standalone read-only verifier (enforces `if not __debug__: raise SystemExit(...)` against `-O`)
- `SOURCES.sha256` — SHA-256 manifest of all pinned package files

## Reproducing the Checks

```sh
python3 package/verify.py        # passes all finite & manifest checks
python3 -O package/verify.py     # rejected with exit code 1
```

Finite checks corroborate definitions and explicit witnesses only; universal statements rest on the Lean formalization and written proofs mapped above.
