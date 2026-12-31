# Proof & Verification Guide — Paper Y

**Title:** *Exact Combinatorial Characterizations of Graph Pebbling*  
**Author:** Sulaiman Appozai (`appozai@proton.me`)  
**Toolchain:** Lean `4.37.1` + Mathlib `v4.37.1` (pinned via `package/lean-toolchain`, `package/lakefile.toml`, and `package/lake-manifest.json`).

## Architecture of the Formalization (`package/src/`)

1. **`PebblingCore.lean`** — Core `SimpleGraph` pebbling semantics (`Step`, `Reaches`, `Covers`, `Delivers`, `Solves`), directed move-table balance equations, cycle removal (`exists_acyclic_paying_table`), directed integer-deficit reachability (`digraph_deficit_reachability`, following Bunde–Chambers–Cranston–Milans–West 2005 and extending Paper D's undirected baseline), common-reserve cancellation (`digraph_common_reserve_cancel`), and the clamped-weight ball-complement lower bound (`ball_complement_losing_board`, explicitly requiring `1 ≤ d ≤ ecc(r)`).
2. **`GlobalAndFlow.lean`** — Capacitated bipartite allocation theorems via Mathlib's Hall marriage theorem (`bipartite_alloc_iff`, `bipartite_ecap_alloc_iff`), Hall-inequality characterization of graph pebbling (`covers_iff_hall_ineq`), ordinary unit-source parity (`unit_source_parity`), box-monotonicity of clipped helper responses (`clipped_response_mono`), independent-emitter deletion IFF & singleton clipped budget (`thm_SC_cut_iff`, `cor_SC1_singleton_iff`), and joint donor-to-terminal cut theorem (`joint_cut_iff`).
3. **`ShellsAndFans.lean`** — Uniform multi-output fan two-inequality theorem (`fan_two_facet_iff`, with explicit `[Nonempty L]`), closed weighted path extra-stock formula summing `0 ≤ j < ℓ` including `C(v₀)` (`path_extra_stock_exact`, `weightedSum_ofFn`), backward demands & ancestry extraction (`backward_demand_iff`, `backProg_append`, `ancestry_extract_sound`), nonlinear clipped shell potential `P_h` (`clipped_shell_potential_step_le`, `clipped_shell_potential_necessary`), ordinary potential floor (`ordPot_necessary`), and identical-inward-neighborhood class quotient (`payload_class_quotient_max`).
4. **`StructureAndBounds.lean`** — Universal neighbor-gather bound (`universal_neighbor_gather_bound`), universal pile-box inequality (`universal_pile_box`), weak-homomorphism unfolding (`weak_hom_pushforward_solves`), exact false-twin monotone hull (`false_twin_monotone_hull_iff`), stars-and-bars false-twin labelled multiplicity (`weak_comp_count`, `false_twin_multiplicity_stars_bars`), telescopic dyadic mass identity summing `j ≥ 1` (`dyadic_mass_identity_general`, `dyadic_mass_identity_63`), seed-free mass bound `M > m + 2 deg(r)` (`seed_free_mass_bound`), distance-3 geodesic rectangle two-word miss ceilings `26/31/31/46` and witnesses (`geodesic_rect_*`), `P_4 □ P_4` joint `VH`/`HV` bound `4 * mass ≤ 161 + 2 * x_33` and mass-62 witness (`p4_grid_*`, `p4_witness_62_misses_both`), and sparse inward routing numeric layer bounds (`sparse_layer_extra_arcs_bound`, `binary_ancestry_layer_le`).
5. **`PaperYAudit.lean`** — Prints `#print axioms` for every flagship theorem above. Zero `sorry`, zero custom axioms, zero `native_decide`.

## Reproducing the Checks

All Lean compilations, `leanchecker`, and LaTeX builds are reproducible using standard pinned Lean `4.37.1` + Mathlib `v4.37.1` (from the paper directory):
```sh
(cd package && lake build && lake env leanchecker PaperYAudit)
python3 package/verify.py
```
`lake env leanchecker PaperYAudit` runs the ordinary checker against the compiled `.olean` environment (without re-replaying Mathlib). `python3 package/verify.py` runs standalone read-only finite checks and validates `package/SOURCES.sha256` (must be invoked without `-O`; running `python3 -O package/verify.py` exits nonzero by design).

## Written-Proof-Only Results (Not Formalized in Lean)

The following results have complete self-contained written proofs in `main.tex` (with finite checks in `verify.py` where applicable):
- Theorem 6(b) (two-maxflow minimum helper-loss formula `B - F_0`, Section 2).
- Theorem 7 (equality-shell distinct-export binary ancestry grammar `K(v)`).
- Theorem 8 (repeated-leaf covers and support rank `ρ(T)`).
- Theorem 9(a) (arbitrary-payload shell response `A(B)` and equality corollary).
- Theorem 13 (source-band lifting from Theorem 17, the pile-box lemma).
- Theorem 19(a) (external-stock pair/parity bisimulation).
- Corollary 24 (directional shadow bound `a ≥ 2^(D-1) + 2^(D-h)`).

## Relation to Companion Papers and Conventions

- Basic undirected integer-flow equivalence is cited to companion Paper D (`coversDist_iff_flowCovers`) rather than claimed as new.
- Outside/inside integral vertex cuts are cited to Paper Q; sole-pile parity is cited to Paper O; eventual linearity is cited to Paper X.
- Dyadic mass identity sums over `j ≥ 1` (`t = 2, 4, 8, ...`).
- Weighted path extra-stock formula sums over `0 ≤ j < ℓ` (including `C(v₀)`).
- Clamped-weight all-shell bound uses the clamped potential `F_d(C)` for `1 ≤ d ≤ ecc(r)` and explicitly notes the failure of the naive tensor shell independence bound.
