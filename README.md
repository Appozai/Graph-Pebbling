# Graph pebbling

**Twenty-one preprints with Lean proofs** · 275 pages · Core Lean 4.34.1

[Zenodo archive for v2.0.0 (DOI 10.5281/zenodo.25733109)](https://doi.org/10.5281/zenodo.25733109) · [Concept DOI (all versions)](https://doi.org/10.5281/zenodo.25340583) · [v1.0.0 snapshot for Papers A–G (DOI 10.5281/zenodo.25340584)](https://doi.org/10.5281/zenodo.25340584)

## Papers A–G (`v1.0.0`, 61 pages)

Start with **A** for the bipartite construction and prescribed demands. **B** gives a second construction using weighted incidence systems. Both concern the same product inequality. Papers C–G can be read separately.

| Paper | Manuscript | Scope | Materials |
|---|---|---|---|
| **A** | [Counterexamples to Graham’s pebbling conjecture](results/graham-bipartite-squares/paper/main.pdf) | Bipartite squares, unbounded additive excess and prescribed demands. | [TeX](results/graham-bipartite-squares/paper/main.tex) · [Guide](results/graham-bipartite-squares/PROOF.md) · [Lean](results/graham-bipartite-squares/lean/CheckAllA.lean) · [Hexagon](https://hexagonmath.org/2612.03582v1) |
| **B** | [Cartesian squares violating Graham’s pebbling inequality](results/incidence-squares/main.pdf) | Weighted incidence systems and explicit square examples. | [TeX](results/incidence-squares/main.tex) · [Guide](results/incidence-squares/PROOF.md) · [Lean](results/incidence-squares/verification/CheckAllB.lean) |
| **C** | [Large increments in the t-pebbling number](results/growth/main.pdf) | A diameter-four family violating two proposed growth bounds. | [TeX](results/growth/main.tex) · [Guide](results/growth/PROOF.md) · [Lean](results/growth/lean/CheckAllC.lean) |
| **D** | [Two-pebbling failures in a 3-connected Class 0 graph](results/two-pebbling/main.pdf) | A 16-vertex obstruction and a separate rooted extension. | [TeX](results/two-pebbling/main.tex) · [Guide](results/two-pebbling/PROOF.md) · [Lean](results/two-pebbling/lean/CheckAllD.lean) |
| **E** | [Rooted pebbling on products of clique and square assemblies](results/positive-products/main.pdf) | The product inequality for graphs joined at cut vertices. | [TeX](results/positive-products/main.tex) · [Guide](results/positive-products/PROOF.md) · [Lean](results/positive-products/lean/CheckAllE.lean) |
| **F** | [Two targets in graphs of diameter at most two](results/two-targets/main.pdf) | Joint delivery of two pebbles in diameter at most two. | [TeX](results/two-targets/main.tex) · [Guide](results/two-targets/PROOF.md) · [Lean](results/two-targets/lean/CheckAllF.lean) |
| **G** | [The pebbling number of the odd graph K(7,3)](results/odd-graph/main.pdf) | The exact price of this 35-vertex Kneser graph. | [TeX](results/odd-graph/main.tex) · [Guide](results/odd-graph/PROOF.md) · [Lean](results/odd-graph/lean/CheckAllG.lean) |

## Wave 1: Papers V, J, K, H, X, I, W (84 pages)

Seven independent follow-up manuscripts extending Papers **A–G**. Each paper ships a self-contained `lean/` directory and standalone Python checker and can be read and verified independently.

| Paper | Manuscript | Scope | Materials |
|---|---|---|---|
| **V** | [Counterexamples to the Target and Strong Target Pebbling Conjectures](results/target-counterexample/main.pdf) | A 340-vertex graph refuting the Target and Strong Target Conjectures at $t=2$. | [TeX](results/target-counterexample/main.tex) · [Guide](results/target-counterexample/PROOF.md) · [Lean](results/target-counterexample/lean/Audit.lean) · [Checks](results/target-counterexample/verify.py) · [Hexagon](https://hexagonmath.org/2612.10700v1) |
| **J** | [The Pebbling Number of $K(9,4)$ and Class 0 Ranges for Kneser Graphs](results/kneser-class-zero/main.pdf) | Exact $\pi(K(9,4))=126$, diameter-$\le 3$ and quadratic Class 0 ranges, and weight-function barriers. | [TeX](results/kneser-class-zero/main.tex) · [Guide](results/kneser-class-zero/PROOF.md) · [Lean](results/kneser-class-zero/lean/PaperJAudit.lean) · [Checks](results/kneser-class-zero/verify.py) · [Hexagon](https://hexagonmath.org/2612.10747v1) |
| **K** | [Order Bounds and Large Increments for Pebbling at Diameter Three](results/diameter-three-growth/main.pdf) | $\pi_t(G)\le \lfloor 3n/2\rfloor + 8t - 6$ at diameter $3$, a 34-vertex increment disproof, and an infinite family. | [TeX](results/diameter-three-growth/main.tex) · [Guide](results/diameter-three-growth/PROOF.md) · [Lean](results/diameter-three-growth/lean/PaperKAudit.lean) · [Checks](results/diameter-three-growth/verify.py) · [Hexagon](https://hexagonmath.org/2612.10718v1) |
| **H** | [Graham's Inequality Fails for Two-Pebbling Squares and Class 0 Squares](results/graham-squares-2pp-class0/main.pdf) | Counterexamples to Graham's inequality for global-2PP squares, Class 0 squares, and Strong Target squares. | [TeX](results/graham-squares-2pp-class0/main.tex) · [Guide](results/graham-squares-2pp-class0/PROOF.md) · [Lean](results/graham-squares-2pp-class0/lean/PaperHAudit.lean) · [Checks](results/graham-squares-2pp-class0/verify.py) · [Hexagon](https://hexagonmath.org/2612.10751v1) |
| **X** | [Eventual Linearity with an Explicit Threshold and Products of Fixed Graphs](results/eventual-linearity-products/main.pdf) | Explicit onset $t\ge 3n^2$ for stacked linearity, mixed-demand thresholds, and fixed-factor Cartesian products. | [TeX](results/eventual-linearity-products/main.tex) · [Guide](results/eventual-linearity-products/PROOF.md) · [Lean](results/eventual-linearity-products/lean/PaperXAudit.lean) · [Checks](results/eventual-linearity-products/verify.py) · [Hexagon](https://hexagonmath.org/2612.10738v1) |
| **I** | [Strong-Product Pebbling with a Tree or a Short Factor](results/strong-product-pebbling/main.pdf) | Exact $\pi(K_2\boxtimes T_6)=20$ refuting AHK Conjecture 4.4, exact $T\boxtimes K_2$ formula, short-factor bounds, and $G_{10}$ barrier. | [TeX](results/strong-product-pebbling/main.tex) · [Guide](results/strong-product-pebbling/PROOF.md) · [Lean](results/strong-product-pebbling/lean/PaperIAudit.lean) · [Checks](results/strong-product-pebbling/verify.py) |
| **W** | [Rooted Prisms of Two-Connected Graphs at Eccentricity Three](results/rooted-prisms-ecc3/main.pdf) | $\pi(G\square K_2,(r,0))\le 2\pi(G,r)$ for every $2$-connected graph with $\mathrm{ecc}_G(r)\le 3$, plus $3$-connected zero-loss moves. | [TeX](results/rooted-prisms-ecc3/main.tex) · [Guide](results/rooted-prisms-ecc3/PROOF.md) · [Lean](results/rooted-prisms-ecc3/lean/SevenGoalAudit.lean) · [Checks](results/rooted-prisms-ecc3/verify.py) |

## Wave 2: Papers L, M, O, Q, N, P, R (130 pages)

Seven independent manuscripts developing the broader theory extending Papers **A–G** and Wave 1. Each paper ships a self-contained `lean/` directory and standalone Python checker and can be read and verified independently.

| Paper | Manuscript | Scope | Materials |
|---|---|---|---|
| **L** | [Positive Target Pebbling and Universal Large-Demand Bounds](results/positive-target-pebbling/main.pdf) | Explicit thresholds $D(y)\ge 6n-1$ and $t>n(6n-2)$ for Strong Target, positive graph classes, exact common-neighbor prices, and finite tests. | [TeX](results/positive-target-pebbling/main.tex) · [Guide](results/positive-target-pebbling/PROOF.md) · [Lean](results/positive-target-pebbling/lean/PaperLAudit.lean) · [Checks](results/positive-target-pebbling/verify.py) |
| **M** | [Layered Graphs, Exact Zero-Loss Depth, and Two-Pebbling Thresholds](results/layered-graphs-zero-loss/main.pdf) | All-root Class 0 layered families, exact zero-loss depth $\max(0,l-2(p-8m))$, arbitrary even depth at any connectivity, and sharp four-nonneighbor odd-2PP. | [TeX](results/layered-graphs-zero-loss/main.tex) · [Guide](results/layered-graphs-zero-loss/PROOF.md) · [Lean](results/layered-graphs-zero-loss/lean/PaperMAudit.lean) · [Checks](results/layered-graphs-zero-loss/verify.py) |
| **O** | [Quantitative Bounds for Cartesian Product Pebbling](results/quantitative-product-bounds/main.pdf) | Universal $<2$ product envelope, $<7/4$ and $<3/2$ `Shared`/eccentricity-2 bounds, all-even ($7/4$) and corner-disjoint ($9/5$) board thresholds, $<5/4$ prisms, $<39/20$ diameter-3 bounds, and word-square comparisons. | [TeX](results/quantitative-product-bounds/main.tex) · [Guide](results/quantitative-product-bounds/PROOF.md) · [Lean](results/quantitative-product-bounds/lean/PaperOAudit.lean) · [Checks](results/quantitative-product-bounds/verify.py) |
| **Q** | [Exact Integral Vertex Cuts and Real-to-Integer Pebbling](results/integral-vertex-cuts/main.pdf) | Outside/inside integral vertex-cut criteria, $C_7$ integrality gap, exact real-to-integer equality analysis, unit-excess star test, and off-path antichain cuts. | [TeX](results/integral-vertex-cuts/main.tex) · [Guide](results/integral-vertex-cuts/PROOF.md) · [Lean](results/integral-vertex-cuts/lean/PaperQCoreAudit.lean) · [Checks](results/integral-vertex-cuts/verify.py) |
| **N** | [Positive-Surplus Products and Restricted Pebbling Schedules](results/positive-surplus-products/main.pdf) | Three-stage grids, exact two-nonneighbor product reduction to $C_5\square C_5$, active-row VHV schedules, $C_4\square Q_6$ separation, and 37 exact odd-torus certs. | [TeX](results/positive-surplus-products/main.tex) · [Guide](results/positive-surplus-products/PROOF.md) · [Lean](results/positive-surplus-products/lean/PaperNAudit.lean) · [Checks](results/positive-surplus-products/verify.py) |
| **P** | [Higher-Order Odd-Pebbling Counterexamples and Eccentricity-Three Growth](results/higher-order-odd-pebbling/main.pdf) | 3-connected true-twin-free odd-$k$-pebbling counterexamples ($k=3\ldots 6$ unconditional, $k=7$ conditional), all-$t\ge 9$ sparse-gap obstruction, and exact eccentricity-3 growth. | [TeX](results/higher-order-odd-pebbling/main.tex) · [Guide](results/higher-order-odd-pebbling/PROOF.md) · [Lean](results/higher-order-odd-pebbling/lean/PaperPAudit.lean) · [Checks](results/higher-order-odd-pebbling/verify.py) |
| **R** | [Exact Tree Weak Covers, Rerooting, and Structural Pebbling Bounds](results/weak-covers-rerooting/main.pdf) | Exact independent-fibre tree weak cover $\pi_t(F,s)=\pi_t(T,a)$, spanning-tree ratio, exact $2$-connected cover cost, weighted rerooting, and Cartesian-power growth rate. | [TeX](results/weak-covers-rerooting/main.tex) · [Guide](results/weak-covers-rerooting/PROOF.md) · [Lean](results/weak-covers-rerooting/lean/PaperRAudit.lean) · [Checks](results/weak-covers-rerooting/verify.py) |

## What was checked

The formal collection pins **1,420 Lean files** across Core Lean 4.34.1 without Mathlib: 46 shared-closure modules in `core/` and Papers **A–G**, 849 pinned files across Wave 1 (846 compiled modules across the seven audit closures, plus Paper **J**'s three legacy sub-suite audit wrappers), and 525 compiled modules across Wave 2. Clean builds checked **1,151 axiom reports** covering **1,098 distinct declaration names** (`321` across A–G/`core`, `356` across Wave 1, and `474` across Wave 2). The numbers count checked declarations, including overlaps across papers or audit wrappers; they do not count solved conjectures. Fresh `leanchecker --fresh` kernel replays succeeded across all 21 papers. The [verification record](VERIFICATION.md) describes the checks and their limits.

AI tools assisted with proof development, formalization, drafting and verification. External peer review is pending. The formal checks apply to the precise Lean statements and definitions; they do not establish every sentence in the articles. In particular:
- Paper **E** includes a prose argument passing from rooted representations to graphs without a specified root.
- Paper **W**'s Proposition 4 (`SixLaw` non-delivery for two small graphs of orders 12 and 13) rests on exact computational search reproduced by `results/rooted-prisms-ecc3/verify.py` rather than Lean, and Paper **X**'s concluding weighted-graph remark is unformalized.
- Paper **O**'s Corollary 21(1)–(2) cites separate Lean 4.37.0-rc1 + Mathlib verification not bundled in this zero-Mathlib archive (numerical parameter inequalities are checked by `results/quantitative-product-bounds/verify.py`).
- Parts II–III of Paper **Q**, Sections 5–7 of Paper **N** (including the 37 exact integer odd-torus certificates in `results/positive-surplus-products/certs/`), Sections 4–5 of Paper **R**, and the graph-level layer-lifting/flow proofs and computational DP checks of Paper **P** (with Proposition 13's $k=7$ upper bound explicitly conditional on an external 4-branch certificate) rely on written proofs and/or standalone Python verification as detailed in each paper's `PROOF.md` and [VERIFICATION.md](VERIFICATION.md).

## Reproduce the collection

Keep the directory together. Install Python 3.9 or later and [the pinned Lean toolchain](lean-toolchain), including `leanchecker`. No Mathlib or Lake project is required. For the paper builds use a TeX installation providing pdfLaTeX, BibTeX, Latin Modern and TikZ.

```sh
shasum -a 256 -c SHA256SUMS
python3 verify.py --with-fault-test
python3 results/incidence-squares/verification/verify_certificates.py --test-negative-controls
python3 build_papers.py
```

On systems with GNU coreutils the first command can be replaced by `sha256sum -c SHA256SUMS`. To check or build one paper append `--paper A` (substituting any of the 21 paper letters) to `verify.py` or `build_papers.py`, or append `--wave 0`, `--wave 1`, or `--wave 2` to select a single release group. The Lean verifier checks the full source inventory (`SOURCES.sha256`) before compiling the selected target(s). Papers **V, J, K, H, X, I, W** and **L, M, O, Q, N, P, R** also ship standalone read-only `results/<slug>/verify.py` checkers for graph invariants, certificates, potentials, and arithmetic bounds without invoking Lean. By default `build_papers.py` writes only to a temporary directory; the optional `--write` replaces the included PDFs, which changes `SHA256SUMS`.

The [shared definitions](core/PebblingCore.lean), [comparison lemmas](core/Bridges.lean) and [bridge checks](core/CheckBridges.lean) accompany Papers **A–G**. The [citation file](CITATION.cff) describes the software collection. The manuscripts list Sulaiman Appozai (`appozai@proton.me`) as the author.
