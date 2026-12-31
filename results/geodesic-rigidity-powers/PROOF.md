# Proof and Verification Map — Paper R4

**Title:** Geodesic Rigidity, Single-Helper Thresholds, and Exact Cartesian Powers
**Author:** Sulaiman Appozai (`appozai@proton.me`)
**Package:** Standalone Lean `4.37.1` + Mathlib `v4.37.1` (`package/src/`) plus pure-integer Python verifier (`package/verify.py`).

## 1. Theorem-to-Lean Declaration Map

| Paper statement | Lean module | Declaration(s) |
|---|---|---|
| Lemma 5(a) (Dyadic metric potential) | `MetricAndDelivery.lean` | `PaperR4.Metric.metricPotential_canReachK` |
| Lemma 5(b) (Pure-pile distance lower bound) | `MetricAndDelivery.lean` | `PaperR4.Metric.purePile_reach_lower_bound` |
| Lemma 5(c) (Walk & geodesic delivery) | `MetricAndDelivery.lean` | `PaperR4.Metric.walk_delivery`, `PaperR4.Metric.geodesic_delivery` |
| Lemma 6(a) (Token-ancestry tree realizability) | `SingleHelper.lean` | `PaperR4.SingleHelper.treeStock_leaf_counts`, `PaperR4.SingleHelper.treeStock_reaches_root` |
| Lemma 6(b) (Trace-to-tree extraction) | `SingleHelper.lean` | `PaperR4.SingleHelper.actual_trace_has_bounded_tree` |
| Lemma 6(c) (Unique helper trail decomposition) | `SingleHelper.lean` | `PaperR4.SingleHelper.oneHelper_tree_has_trail` |
| Theorem 1 (Exact single-helper threshold) | `SingleHelper.lean` | `PaperR4.SingleHelper.singleHelperThreshold`, `PaperR4.SingleHelper.singleHelperThreshold_exact` |
| Theorem 1, $v=r$ boundary case ($P=0$) | `SingleHelper.lean` | `PaperR4.SingleHelper.singleHelperThreshold_helper_at_root` |
| Theorem 1, off-geodesic obstruction | `SingleHelper.lean` | `PaperR4.SingleHelper.singleHelper_off_geodesic_obstruction` |
| Corollary 2(a) (General interval forcing) | `SingleHelper.lean` | `PaperR4.SingleHelper.universal_mass_power_forces_interval` |
| Corollary 2(b) (Rooted eccentricity form) | `SingleHelper.lean` | `PaperR4.SingleHelper.rooted_universal_power_forces_all_farthest_intervals` |
| Corollary 2(c) (Global diametric rigidity) | `SingleHelper.lean` | `PaperR4.SingleHelper.diameter_universal_power_forces_all_diametral_intervals` |
| Proposition 3 (Octahedron $K_{2,2,2}$ non-converse) | `SingleHelper.lean` | `PaperR4.SingleHelper.octahedron_connected`, `octahedron_diam`, `octahedron_interval_property`, `octahedron_not_universal_at_five`, `octahedron_not_universal_at_four`, `octahedron_universal_at_six` |
| Lemma 8 (Pushforward & power transfer) | `CartesianAndCube.lean` | `PaperR4.Cartesian.pushConfig_canReachK`, `universalAtMass_of_surjective`, `cartesianPower_universalAtMass`, `universalAtMass_flatten`, `universalAtMass_coordinateReindex` |
| Multiplicative power potential | `CartesianAndCube.lean` | `PaperR4.Cartesian.productWeight_canReachK` |
| Theorem 9 (Chung's hypercube theorem) | `CartesianAndCube.lean` | `PaperR4.Cartesian.cube_harvest_simultaneous`, `cube_universalAtMass`, `finTwoCube_universalAtMass` |
| Theorem 4(a) (Graph $F$ structure & $Q_4$ retraction) | `GraphFAndPowers.lean` | `PaperR4.GraphF.graphF_edge_card`, `graphF_connected`, `graphF_dist_eq`, `graphF_diam`, `graphF_interval_property`, `cube_F_edge`, `cube_F_section`, `cube_F_surjective` *(edge preservation of the section `s` is a written check in `main.tex`)* |
| Theorem 4(b) (Exact global powers $\pi(F^{\square k})=16^k$) | `GraphFAndPowers.lean` | `PaperR4.GraphF.power_pile_lower_bound`, `not_universal_below_power`, `exact_power_threshold_of_physical_cube_bound`, `fin_F_power_exact_threshold` |
| Explicit $k=0,1,2$ specializations | `GraphFAndPowers.lean` | `PaperR4.GraphF.F_zero_power_exact_1`, `F_one_global_16`, `F_square_global_256` |
| Single-graph root prices on $F$ (corner & center) | `GraphFAndPowers.lean` | `PaperR4.GraphF.F_root_3_exact_16`, `F_root_5_exact_16`, `F_root_4_not_at_7` |

## 2. Quantifier Scope Notes

- **Single-helper hypothesis:** Theorem 1 requires $z\ne v$, allowing $v=r$ (where $\tau_G(z,r,r)=0$ and $P=0$ suffices).
- **Direction of geodesic-interval rigidity:** Corollary 2 proves only the **necessary** direction ($\pi(G)=2^{\operatorname{diam}(G)}\implies$ interval property). Proposition 3 ($K_{2,2,2}$) explicitly disproves the converse at $k=1$. Eventual large-$k$ equivalence is cited from Paper X Theorem 2.
- **Global vs. designated-root prices on $F^{\square k}$:** Theorem 4 proves the **global** pebbling number $\pi(F^{\square k})=16^k$ for all $k\ge 0$ (including $k=0\mapsto 1$ and $k=2\mapsto 256$). By the opposite-corner lower bound, every extreme corner $r\in\{3,5\}^k$ satisfies $\pi(F^{\square k},r)=16^k$ (in particular, $\pi(F^{\square 2},(3,3))=256$). Exact rooted prices on $F$ are `[10,10,10,16,8,16,10,10]`. The unrestricted designated-root price at the non-extreme corner $(0,0)$ of $F^{\square 2}$ ($\deg_F(0)=2$, $\deg_{F^{\square 2}}(0,0)=4$) remains open.

## 3. Verification Split

- **Lean `4.37.1` + Mathlib `v4.37.1` (`PaperR4Audit.lean`):** All declarations listed above are compiled without `sorry`, custom axioms, or `native_decide`, and replayed via `lake env leanchecker PaperR4Audit` with axioms strictly within `{propext, Classical.choice, Quot.sound}`.
- **Python (`package/verify.py`, assertions enforced):**
  - Exact single-helper verification across all $696$ ordered triples $(z,v,r)$ with $z\ne v$ on $P_4$ ($48$), $C_5$ ($100$), $K_{2,3}$ ($100$), and $F$ ($448$).
  - Exact graph $F$ checks: 8 vertices, 10 edges, diameter 4, unique diametric pair $\{3,5\}$, interval property, all-root prices `[10, 10, 10, 16, 8, 16, 10, 10]` with exact losing boards, $Q_4\to P_3\square P_3\to F$ homomorphism and right inverse, explicit $Q_8\to F^{\square 2}$ power homomorphism (256 vertices, 64 images, 2,048 directed edges) and right inverse, and dyadic weights.
  - Non-converse witnesses $K_{2,2,2}$ ($\pi=6>4$) and $K_{2,2,2,2}$ ($\pi\ge 8>4$).
  - SHA-256 verification of all package files listed in `SOURCES.sha256`.
