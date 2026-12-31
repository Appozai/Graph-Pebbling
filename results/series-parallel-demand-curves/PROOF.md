# Proof and Formalization Map — Paper D3

**Title:** Compressing Pebbling Demand Curves on Series–Parallel Networks  
**Author:** Sulaiman Appozai (`appozai@proton.me`)  
**Lean package:** `package/` (standalone Lean 4.37.1 + Mathlib v4.37.1, entry point `PaperD3Audit`)  
**Source modules:** `PaperD3/Network.lean`, `PaperD3/Compression.lean`, `PaperD3/Bounds.lean`  
**Independent verifier:** `package/verify.py` (single-threaded, stdlib-only, Python 3.9+, rejects `-O`)

Every numbered environment in `main.tex` is listed sequentially below with its exact Lean declaration, independent Python check, and formalization boundary. All audited Lean theorems rely strictly on `{propext, Classical.choice, Quot.sound}` with zero `sorry`, zero custom axioms, and zero `native_decide`.

| # | LaTeX environment (label) | Lean declaration(s) | `verify.py` check | Scope / boundary |
|---|---|---|---|---|
| 1 | Definition 1 (`def:valid`) | `PaperD3.SPNet`, `PaperD3.SPNet.Valid` (`Network.lean`) | `SPNet.validate` (all suites) | Fully Lean-formalized. |
| 2 | Proposition 2 (`prop:minpath`) | `PaperD3.SPNet.Valid.two_le_minPathCost`, `minPathCost_le_arcProduct`, `exists_minPath`, `PaperD3.SPNet.minPathCost_le_of_path` (`Network.lean`) | Suite (b) | Fully Lean-formalized. |
| 3 | Theorem 3 (`thm:comp`) | `PaperD3.SPNet.parallel_trace_split`, `series_trace_split`, `delivers_iff_demand_le` (`Network.lean`) | Suites (b), (c) | Fully Lean-formalized (both attainability and necessity under arbitrary legal interleavings). |
| 4 | Lemma 4 (`lem:merge`) | `PaperD3.CompressedCurve.sum_mergeSeq_eq_inf`, `eval_mergeCurve_exact` (`Compression.lean`) | Suite (b), (c) | Fully Lean-formalized. |
| 5 | Lemma 5 (`lem:block`) | `PaperD3.CompressedCurve.seriesMarginal_mono`, `series_intermediate_count_le` (`Compression.lean`) | Suite (b), (c) | Fully Lean-formalized via zero-extended `marginalZ` over disjoint integer blocks `B_q`. |
| 6 | Theorem 6 (`thm:compress`) | `PaperD3.CompressedCurve.evalFast_eq_eval`, `countLE_spec`, `compressNet_wellFormed`, `compressNet_eval`, `compressNet_evalFast`, `compressNet_mid_length_le_seriesCount`, `compressNet_tail_eq_minPathCost`, `compressNet_zeros_le_totalInternalStock`, `demand_convex`, `demand_le_mul_minPathCost`, `delivers_iff_compressNet` (`Compression.lean`) | Suites (b), (c) | Fully Lean-formalized. |
| 7 | Theorem 7 (`thm:sharp`) | `PaperD3.sharpFamily_valid`, `sharpFamily_seriesCount`, `sharpFamily_compress`, `sharpFamily_mid_length_eq_seriesCount` (`Bounds.lean`) | Suite (d) | Fully Lean-formalized for all `k = n + 1 ≥ 1`. |
| 8 | Proposition 8 (`prop:nonpow2`) | `PaperD3.threeEdgePath_valid`, `threeEdgePath_compress`, `threeEdgePath_demands` (`Bounds.lean`) | Suite (d) | Fully Lean-formalized (`(0, [6], 8)`, demands `0, 6, 14, 22`). |
| 9 | Theorem 9 (`thm:intervals`) | `PaperD3.demand_antitone_stock`, `demand_interval_bounds` (`Bounds.lean`) | Suite (e) | Fully Lean-formalized; endpoint sharpness is immediate by taking `C = U` and `C = L`. |
| 10 | Proposition 10 (`prop:cap`) | `PaperD3.capEval_eq_some_iff`, `capEval_eq_none_iff`, `truncProfile_getElem?_eq_capEval`, `truncProfile_length_le` (`Bounds.lean`) | Suite (e) | Fully Lean-formalized using `Option ℕ` (`none` = absent suffix). |
| 11 | Theorem 11 (`thm:complexity`) | `PaperD3.totalMidStored_le`, `totalNodeWork_le_four_mul_sq` (`Bounds.lean`); `minPathCost_le_arcProduct`, `demand_le_mul_minPathCost`, `compressNet_zeros_le_totalInternalStock` (`Network.lean`, `Compression.lean`) | Suite (b) | Parts (1), (2) (abstract node-cost model `2(E_A+E_B)+4`; unfused `seriesCurve` scans `countLE`, `sumTake`, `drop` separately), and the quantitative bounds of (3) (`λ ≤ Π(N)`, `F_N(C;q) ≤ qλ`, `z ≤ ∑ C`) are Lean-formalized. The asymptotic bit-complexity model, `O(\|N\|M)` dense-profile comparison (with `M` capping total stock), and literal move-replay separation in (3) are written arguments. |
| 12 | Proposition 12 (`prop:invert`) | `PaperD3.maxDeliverable_spec` (`Bounds.lean`) | Suite (b) | Fully Lean-formalized. |
| 13 | Proposition 13 (`prop:ambient`) | `PaperD3.embedded_sp_steps_lift`, `PaperD3.k3_ambient_separation` (`Bounds.lean`) | Suite (f) | Fully Lean-formalized. |

## Additional helper checks in `PaperD3Audit.lean`

`PaperD3Audit.lean` prints axioms for all 40 headline theorems across the three modules (including `source_ne_sink` from `Network.lean`), confirming that every audited declaration depends only on the standard Lean axioms `{propext, Classical.choice, Quot.sound}`.

## Artifact consistency

From `package/`:
- `lake build PaperD3Audit`: compiles `PaperD3Audit.lean` and prints axioms strictly within `{propext, Classical.choice, Quot.sound}`.
- `lake env leanchecker --fresh -v PaperD3Audit`: reproduces the fresh kernel replay.
- `python3 verify.py` (pass) and `python3 -O verify.py` (rejected).
- `SOURCES.sha256`: SHA-256 pins for all 8 files in `package/` (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `verify.py`, `src/PaperD3/Network.lean`, `src/PaperD3/Compression.lean`, `src/PaperD3/Bounds.lean`, `src/PaperD3Audit.lean`).
- `main.pdf`: compiled directly from `main.tex` via pdfLaTeX and BibTeX.
