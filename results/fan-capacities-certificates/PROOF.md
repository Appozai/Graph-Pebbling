# Proof Map — Paper T3: Fan Capacities, Shared Budgets, and Failure Certificates

This document maps every mathematical result in `main.tex` to its self-contained Lean 4.37.1 + Mathlib v4.37.1 formalization under `package/src/` and its independent Python verification in `package/verify.py`.

## Standalone Lean 4.37.1 Package (`package/src/`)

Toolchain: `leanprover/lean4:v4.37.1` · Mathlib: `v4.37.1` (`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`).
All 48 selected declarations audited in `PaperT3Audit.lean` depend strictly on `{propext, Classical.choice, Quot.sound}`.

| Paper result | Lean module | Key declaration(s) | Scope / key hypotheses |
|---|---|---|---|
| Lemma 1 (exact directed tree harvest) | `PebblingCore.lean` | `harvestTree_steps_frame`, `harvestTree_stock_exact`, `DirectedTreeSteps.transferInitial`, `DirectedTreeSteps.root_stock_bound`, `directedTreeExactMaximum` | Valid vertex-labelled rooted tree in `SimpleGraph V`; moves restricted to child-to-parent `TreeArc`s |
| Proposition 2 (allocation equivalence) | `FanResponse.lean` | `fanAllocationOutput_le_response`, `fanForestOutput_le_childResponse`, `fanAllocation_attained`, `fanForestAllocation_attained` | Pure arithmetic recurrence over `FanTree`; no graph realization claim |
| Remark 3 (sibling & nested targets) | `FanResponse.lean` | `two_target_leaves_response`, `nested_two_target_response` | Zero initial stocks; single shared budget `b` |
| Theorem 5 (selected-fan exact capacity & attainment) | `SelectedFanOptimality.lean` | `SelectedFanRun.feeder_account`, `SelectedFanRun.project_downstream`, `selectedFanRun_response_upper`, `selectedFanRun_response_attained`, `selectedFanRun_exact_capacity` | Explicit (H1)–(H5): valid `feeder` and `downstream`, `treeRoot feeder = fan`, disjoint vertex sets, `targets ⊆ treeVertices downstream`, `fan ∉ treeVertices downstream`, `∀ v ∈ targets, G.Adj fan v`; moves restricted to `SelectedFanMove` |
| Concrete nested-target example | `SelectedFanOptimality.lean` | `nested_target_concrete_exact` | 3-vertex graph (`0` fan, `1` target root, `2` target child), `C = (2B, 0, 0)` |
| Theorem 7 (bounded failure certificate exactness) | `FailureCertificates.lean` | `boundedFailureCertificate_iff_response_zero` | `fanTreeMass feeder + fanTreeMass downstream ≤ M`; exact feeder floor rows, downstream supersolutions, big-`M` one-hot selector |
| Corollary 8 (shared-stock failure families) | `FailureCertificates.lean` | `encodedPhysicalTrees_mass_le`, `selectedArchitectureLoses_iff_response_zero`, `boundedFailureCertificate_iff_selectedArchitectureLoses`, `physicalArchitectureCertificate_iff_loses`, `finiteArchitectureCertificates_iff_all_lose`, `sharedStockFamily_exists_iff` | Rules out *precisely the listed selected architectures* on the shared `C` with explicit `SharedStockBounds`; does **not** prove unrestricted unsolvability |
| Proposition 9 (selected-vs-unrestricted separation) | `package/verify.py` (and prose proof) | `verify_failure_families` | 5-cycle `C_5`, `C = (0,0,0,2,2)`, selected arch loses (max `0`), unrestricted move `4 → 0` wins (`1`) |
| Lemma 10(a) (aggregate cut bound) | `CollectorDecode.lean` | `aggregate_cut_capacity_ge` | `t ≤ ∑ supply`, pointwise `SingleSourceCutBound` on positive supply sites |
| Lemma 10(b) (integral directed max-flow/min-cut) | `FlowAndCuts.lean` | `exists_allocation_iff_cutFeasible`, `flow_satisfies_cutBounds`, `exists_integralFlow_of_cutBounds`, `exists_integralFlow_iff_cutBounds` | Finite vertex type, loopless nonnegative integral flow |
| Lemma 10(c) (simple-path decomposition) | `FlowAndCuts.lean` | `positive_divergence_has_simple_path_in_base`, `subtract_simplePath_preserves_balance`, `exists_simple_unit_fin_path_decomposition` | Distinct terminals `s ≠ t`; residual circulation may remain unused |
| Theorem 11 (collector cut ↔ physical path fan) | `CollectorDecode.lean` | `typedCutCapacity_eq_packetCut`, `singleSourceNetworkFlow_implies_cutBound`, `typedRouteFan_networkFlow`, `typedRouteFan_of_supportPhysicalPaths`, `decode_output_chain`, `decode_source_chain`, `singleSourceFlow_to_supportPhysicalPathFan`, `singleSourceCutBound_to_supportPhysicalPathFan`, `singleSourceCutBound_iff_physicalPathFan` | Retains fixed support `S`, absorbing ports `B`, protected tail `W`, and **strictly positive** quota `0 < t` explicitly |

## Boundary & Guardrail Summary

1. **Selected-fan optimality** covers all permitted interleavings of `feederArc`, `fanArc`, and `downstreamArc` under explicit hypotheses (H1)–(H5), including nested target subtrees.
2. **Shared-stock failure certificates** establish exact equivalence between joint feasibility of separate row systems on a shared `C` and loss across precisely the listed selected architectures. Unrestricted unsolvability requires a separate completeness proof.
3. **Collector cut/flow decoding** requires `0 < t` to extract `source ∈ S ∧ source ∉ B ∧ source ∉ tail`. At `t = 0`, `SingleSourceCutBound` holds vacuously for every vertex.
4. **Comparison with companion papers.** Paper Y treats global Hall/digraph characterizations and uniform multi-output fan two-inequality criteria; Paper T treats firing-component packing and sufficient root-wedge gluing. Paper T3 isolates selected-fan interleaving optimality (with nested targets), shared-stock failure-certificate families, and reverse collector flow decoding.

## Independent Verification (`package/verify.py`)

- Rejects `python3 -O verify.py` via `if not __debug__: raise SystemExit(...)`.
- Checks `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `SOURCES.sha256`, and static Lean hygiene.
- Checks 111 exhaustive BFS interleaving cases for selected-fan architectures (including nested target subtrees and odd-surplus sibling pooling).
- Checks 96 shared-stock configurations across two selected architectures (12 joint failures) plus the 5-cycle separation witness.
- Checks 8 flexible-collector cut/flow/decoding cases including repeated port quotas and the `t = 0` vacuous boundary.
