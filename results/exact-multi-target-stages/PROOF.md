# Proof Map — Paper D2

**Title:** *Exact Multi-Target Pebbling, Minimal Demands, and Prescribed Stage Sequences*  
**Formalization:** Standalone Lean `4.37.1` + Mathlib `v4.37.1` (`package/src/PaperD2Audit.lean`)  
**Standard axioms only:** `{propext, Classical.choice, Quot.sound}` — zero `sorry`, zero custom axioms, zero `native_decide`.

| Paper statement | Lean declaration | Module |
|---|---|---|
| Lemma 1(a) (Reserve lifting) | `PaperD2.steps_add_reserve`, `PaperD2.steps_add_reserve_left` | `PaperD2/Basic.lean` |
| Lemma 1(b) (Pointwise monotonicity) | `PaperD2.steps_monotone`, `PaperD2.canReachK_monotone` | `PaperD2/Basic.lean` |
| Lemma 1(c) (Exact mass drop) | `PaperD2.mass_steps_exact` | `PaperD2/Basic.lean` |
| Pushforward transport (helper) | `PaperD2.pushConfig_steps` | `PaperD2/Basic.lean` |
| Lemma 3 (Ancestral conservation & selection) | `PaperD2.traceTokenAncestry`, `PaperD2.traceSelectsOutputTokens` | `PaperD2/Allocation.lean` |
| Lemma 5(a) (Unit demand minimal) | `PaperD2.unitDemand_is_minimal` | `PaperD2/Allocation.lean` |
| Lemma 5(b) (Target-coordinate dichotomy) | `PaperD2.minimalDemand_target_coord`, `PaperD2.minimalDemand_eq_unit_of_pos` | `PaperD2/Allocation.lean` |
| Lemma 5(c) (Existence of minimal substock) | `PaperD2.exists_minimal_demand_below` | `PaperD2/Allocation.lean` |
| Theorem 6 (Multi-target minimal-demand packing) | `PaperD2.multioutput_allocation_necessity`, `PaperD2.allocation_sufficiency`, `PaperD2.multioutput_allocation_iff` | `PaperD2/Allocation.lean` |
| Remark 7 (Zero demand) | `PaperD2.multioutput_zero_demand` | `PaperD2/Allocation.lean` |
| Lemma 9 (Sink-avoiding minimal witnesses) | `PaperD2.exists_sinkSteps_first_hit`, `PaperD2.minimalDemand_has_sink_witness` | `PaperD2/SinkBounds.lean` |
| Theorem 10 (Sink-avoiding packing) | `PaperD2.sinkDemandPacking_has_sinkSteps`, `PaperD2.canReachK_iff_sinkDemandPacking` | `PaperD2/SinkBounds.lean` |
| Theorem 11 (Exact target-occupancy linearity) | `PaperD2.h_t_add_sinkStock` | `PaperD2/SinkBounds.lean` |
| Theorem 12(a) (Substock extraction & reachability) | `PaperD2.exists_substock_of_mass`, `PaperD2.universalAtMass_reaches_of_ge` | `PaperD2/LibraryBounds.lean` |
| Theorem 12(b) (Finite minimal-demand library completeness) | `PaperD2.minimalDemand_mass_le_of_universalAtMass`, `PaperD2.finiteMassLibrary_complete` | `PaperD2/LibraryBounds.lean` |
| Theorem 12(c) (Exact-mass shortcut & quotient bound) | `PaperD2.exists_exactMass_substocks`, `PaperD2.canReachK_of_universalAtMass_mul`, `PaperD2.h_t_ge_mass_div_of_universalAtMass` | `PaperD2/LibraryBounds.lean`, `PaperD2/SinkBounds.lean` |
| Corollary 13 (Support-preserving shortcut) | `PaperD2.canReachK_of_supportedAtMass_mul` | `PaperD2/LibraryBounds.lean` |
| Proposition 14 (Capped threshold caching) | `PaperD2.cappedDelivery_unsaturated_exact`, `PaperD2.cappedDelivery_saturated_lower`, `PaperD2.cappedDelivery_reuse_from_saturation`, `PaperD2.cappedDelivery_interval`, `PaperD2.cappedDelivery_interval_exact` | `PaperD2/SinkBounds.lean` |
| Lemma 16 (Interleaving ↔ independent fibre traces) | `PaperD2.firstInterleaving_iff_fibre_traces`, `PaperD2.secondInterleaving_iff_fibre_traces` | `PaperD2/WordReachability.lean` |
| Lemma 17 (Single-stage equivalence) | `PaperD2.firstFibreStage_iff_allocation`, `PaperD2.secondFibreStage_iff_allocation`, `PaperD2.firstInterleavedStage_iff_allocation`, `PaperD2.secondInterleavedStage_iff_allocation` | `PaperD2/WordReachability.lean` |
| Theorem 18(a) (Arbitrary-word multi-target equivalence) | `PaperD2.interleavedWordTrace_allocation_iff` | `PaperD2/WordReachability.lean` |
| Theorem 18(b) (Arbitrary-word single-target equivalence) | `PaperD2.interleavedWordTrace_canReachK_iff` | `PaperD2/WordReachability.lean` |
| Theorem 18(c) (Empty-word base case) | `PaperD2.interleavedWordTrace_nil_iff` | `PaperD2/WordReachability.lean` |
| Theorem 18(d) (Physical soundness / forgetting labels) | `PaperD2.interleavedWordTrace_forget` | `PaperD2/WordReachability.lean` |

## Independent Verification

- `package/verify.py`: pure-Python read-only verifier checking exact minimal-demand libraries (via BFS; memoized move-DFS on selected stock-demand examples), packing equivalence (with packing necessity checked on each reachable frontier element) on `P_2`, `P_3`, `K_3`, `C_4`, `C_5`, and `K_2 [] P_3`, contention witnesses, target-occupancy linearity (root `0`, `q=2` on `K_2 [] P_3`), mass-quotient bounds, capped-query intervals (excluding `K_2 [] P_3`), stage-word comparisons between product-stage BFS and per-fibre BFS maximal outputs across `["", "H", "V", "HV", "VH", "HVH", "VHV"]` (converse by Theorem 18), strict `VH` vs. `HV` separation on `K_2 [] P_3`, and manifest pins. Guarded against `-O`.
