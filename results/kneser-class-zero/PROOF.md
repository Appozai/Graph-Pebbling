# Paper J — Proof Guide & Theorem-to-Source Map

**Manuscript:** *The Pebbling Number of $K(9,4)$ and Class 0 Ranges for Kneser Graphs* (`main.tex`, `main.pdf`).  
**Formal sources:** `lean/` (191 Core Lean 4.34.1 files: the 188-module transitive closure of `PaperJAudit.lean` plus the 3 sub-suite audit wrappers `Gate126Audit.lean`, `BridgeAudit.lean`, and `BatchAudit.lean`; zero Mathlib; plus `verify.py` for independent graph and arithmetic checks).

All 94 headline declarations are collected and audited in `lean/PaperJAudit.lean`.

## Theorem-to-Lean Map

| Manuscript Result | Source File (`lean/`) | Exact Declaration(s) |
|---|---|---|
| **Theorem 1** ($\pi(K(9,4),r)=\pi(K(9,4))=126$, vertex-transitive Class 0) | `K94Graph.lean`, `K94Price.lean`, `Gate126.lean` | `Prepub.K94.masks_complete`, `Prepub.K94.masks_distinct`, `Prepub.K94.graph_order`, `Prepub.K94.transitive`, `Prepub.K94.connected`, `Prepub.K94.Packing.local126`, `Prepub.K94.Packing.upper126`, `Prepub.K94.Packing.exact126`, `Prepub.K94.Packing.every_root`, `Prepub.K94.Packing.exact_price`, `Prepub.K94.Packing.at_every_root`, `Prepub.K94.Packing.class_zero` |
| **Lemma 5** (Saturation and degree bound $3\le d_i+S+3s_i$, $15\le 2y+8S$) | `GateQuota.lean`, `GateTotals.lean`, `GatePivot.lean`, `GateSparse.lean`, `GateFloor.lean` | `Prepub.K94.Packing.side_bound`, `Prepub.K94.Packing.conservation`, `Prepub.K94.Packing.pivot_top`, `Prepub.K94.Packing.degrees`, `Prepub.K94.Packing.floor_five`, `Prepub.K94.Packing.quiet126` |
| **Lemma 6** (Ordered switch realization) | `SwitchForest.lean` | `Prepub.Weight.normalize`, `Prepub.Weight.realize` |
| $K(9,4)$ rank/profile/bonus/residual/pressure/spend chain | `GateRank.lean`, `GatePartition.lean`, `GateCut.lean`, `GateReach.lean`, `GateSparse.lean`, `GateSpend.lean`, `Gate126.lean` | `Prepub.K94.Packing.rank_bound`, `Prepub.K94.Packing.profile`, `Prepub.K94.Packing.off_profile`, `Prepub.K94.Packing.allowance`, `Prepub.K94.Packing.tiny`, `Prepub.K94.Packing.residual`, `Prepub.K94.Packing.charge_paths`, `Prepub.K94.Packing.pressure`, `Prepub.K94.Packing.one_forbidden`, `Prepub.K94.Packing.limited`, `Prepub.K94.Packing.upper127`, `Prepub.K94.Packing.trim`, `Prepub.K94.Packing.two_holes`, `Prepub.K94.Packing.terminal` |
| **Theorem 2** (Radius $\le 3$, $\operatorname{diam}\le 3$, and $5k\le 2n+1$ Kneser Class 0) | `BridgeMean.lean`, `BridgeClass.lean`, `BridgeRange.lean`, `BridgeDiameter.lean`, `PaperG_K73.lean` | `GraphPebbling.PaperG.K73_upper_35`, `Prepub.Paired.bridge_price`, `Prepub.Paired.boundary_upper`, `Prepub.Paired.transport_zero`, `Prepub.Paired.triple_model`, `Prepub.Paired.kneser_three`, `Prepub.Paired.step_interval`, `Prepub.Paired.short_walk`, `Prepub.Paired.shell`, `Prepub.Paired.radius_bound`, `Prepub.Paired.radius_three`, `Prepub.Paired.diameter_three` |
| **Lemma 7** (Single-gate weak strategy bound, $t=1$ and arbitrary $t\ge 1$) | `KneserClassZero.lean`, `KneserProducts.lean` | `Prepub.KneserClassZero.weakStrategy_bound`, `Prepub.KneserClassZero.class_zero_of_constant_sum`, `Prepub.KneserProd.weakStrategy_single_gate_t_bound` |
| **Theorem 3** (Binomial and quadratic Class 0 ranges, $k\ge 1, s\ge 3$) | `KneserClassZero.lean` | `Prepub.KneserClassZero.kneser_gate_overlap_count`, `Prepub.KneserClassZero.quad_implies_binom`, `Prepub.KneserClassZero.kneserWeight_valid`, `Prepub.KneserClassZero.kneserWeight_sum_const`, `Prepub.KneserClassZero.kneser_connected_of_weight`, `Prepub.KneserClassZero.kneser_class_zero_binom`, `Prepub.KneserClassZero.kneser_class_zero_quadratic` |
| **Theorem 4** ($t$-pebbling, Cartesian/strong product bounds, $3\le s\le k$ gives $<3/2$) | `KneserProducts.lean` | `Prepub.KneserProd.kneser_deg_eq`, `Prepub.KneserProd.kneser_order_eq`, `Prepub.KneserProd.kneser_t_pebbling_bound`, `Prepub.KneserProd.kneser_cartesian_product_bound`, `Prepub.KneserProd.kneser_cartesian_exact_of_slack`, `Prepub.KneserProd.kneser_deg_quarter_order`, `Prepub.KneserProd.kneser_products_3_2` |
| **Proposition 8** (Regular and vertex-transitive $\operatorname{diam}\le 2$ Class 0) | `RegularDiameter.lean` | `Prepub.Charge.first_degree`, `Prepub.Charge.second_degree`, `Prepub.Charge.regular_win`, `Prepub.Charge.regular_price`, `Prepub.Charge.transitive_price` |
| **Proposition 9** (Legal rounding and multi-level telescoping) | `BatchBound.lean`, `BatchLevels.lean` | `Prepub.Batching.rounding`, `Prepub.Batching.legal_rounding`, `Prepub.Batching.aggregate`, `Prepub.Batching.unfold_levels`, `Prepub.Batching.level_bound`, `Prepub.Batching.order_control` |
| **Theorem 10** (Universal `WeakCert` and `GateRow.Certificate` eccentricity–degree barriers) | `WeightFunctionBarrier.lean` | `Prepub.WeightBarrier.piRooted_le_of_weakCert`, `Prepub.WeightBarrier.weakCert_of_constant_sum`, `Prepub.WeightBarrier.weakStrategy_gate_decay`, `Prepub.WeightBarrier.weakCert_gate_distance_sum`, `Prepub.WeightBarrier.weakCert_ecc_price_lower`, `Prepub.WeightBarrier.no_class_zero_weakCert_of_deg_lt_pow`, `Prepub.WeightBarrier.gateStrategy_hub_decay`, `Prepub.WeightBarrier.gateCert_ecc_price_lower`, `Prepub.WeightBarrier.no_class_zero_gateCert_of_deg_lt_pow` |
| **Corollary 11** (Odd-graph, $K(7,3)$ constant-sum, and sparse-Kneser barriers) | `WeightFunctionBarrier.lean` | `Prepub.WeightBarrier.kneser_edge_overlap_bounds`, `Prepub.WeightBarrier.kneser_walk_overlap_bounds`, `Prepub.WeightBarrier.exists_kneser_overlap`, `Prepub.WeightBarrier.odd_graph_exists_dist_ge_k`, `Prepub.WeightBarrier.odd_graph_weakCert_price_lower`, `Prepub.WeightBarrier.odd_graph_no_class_zero_weakCert`, `Prepub.WeightBarrier.odd_graph_k3_no_const_weakCert`, `Prepub.WeightBarrier.odd_graph_gateCert_price_lower`, `Prepub.WeightBarrier.odd_graph_no_class_zero_gateCert`, `Prepub.WeightBarrier.kneser_exists_dist_ge`, `Prepub.WeightBarrier.kneser_sparse_weakCert_price_lower`, `Prepub.WeightBarrier.kneser_sparse_no_class_zero_weakCert` |

## Reproducible Build & Verification Commands

From the archive root:

```sh
python3 verify.py --paper J
python3 results/kneser-class-zero/verify.py
python3 build_papers.py --paper J
```
