# Verification record

The included [source pins](SOURCES.sha256) cover all 46 Lean files and the root toolchain selection. The [expected declarations](expected-axioms.tsv) record the module, declaration name and allowed axioms for each report. The [verifier](verify.py) checks both lists, compiles in a clean temporary directory and imports every module into a single module for fresh kernel replay.

| Check module | Axiom reports |
|---|---:|
| [CheckBridges](core/CheckBridges.lean) | 15 |
| [CheckAll](results/graham-bipartite-squares/lean/CheckAll.lean) | 22 |
| [CheckAllA](results/graham-bipartite-squares/lean/CheckAllA.lean) | 47 |
| [CheckAllB](results/incidence-squares/verification/CheckAllB.lean) | 30 |
| [CheckAxioms](results/incidence-squares/verification/CheckAxioms.lean) | 62 |
| [CheckAllC](results/growth/lean/CheckAllC.lean) | 19 |
| [CheckAllD](results/two-pebbling/lean/CheckAllD.lean) | 40 |
| [CheckAllE](results/positive-products/lean/CheckAllE.lean) | 45 |
| [CheckAllF](results/two-targets/lean/CheckAllF.lean) | 29 |
| [CheckAllG](results/odd-graph/lean/CheckAllG.lean) | 12 |

## Local run on 12 December 2026

- Lean 4.34.1 compiled the 46 modules. All 321 reports matched, covering 294 distinct names. The only permitted axioms were `propext`, `Classical.choice` and `Quot.sound`.
- `leanchecker --fresh -v Release` replayed all imported constants in a fresh environment. The test suite rejected a type mismatch and detected an admitted proof.
- The separate arithmetic checker for B passed and rejected five corrupted input logs.
- The [manuscript builder](build_papers.py) compiled all seven articles in isolation with shell escape disabled. The page counts for A–G were 23, 17, 2, 4, 8, 4 and 2.

The results cover the statements shipped here. D uses formal case proofs. E includes a prose argument passing from rooted representations to graphs without a specified root. Mathematical interpretation and references require human review.
