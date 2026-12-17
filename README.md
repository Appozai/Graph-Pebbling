# Graph pebbling

**Seven preprints with Lean proofs** · 60 pages · Core Lean 4.34.1

[Zenodo archive for v1.0.0 (DOI 10.5281/zenodo.25340584)](https://doi.org/10.5281/zenodo.25340584)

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

## What was checked

The formal collection contains 46 Lean modules. A clean build checked 321 axiom reports for 294 distinct declaration names. The numbers count checks, including repeated declarations. They do not count solved conjectures. A fresh kernel replay succeeded. The [verification record](VERIFICATION.md) describes the tests and their limits.

AI tools assisted with proof development, formalization, drafting and verification. External peer review is pending. The formal checks apply to the precise Lean statements and definitions. They do not establish every sentence in the articles.

## Reproduce the collection

Keep the directory together. Install Python 3.9 or later and [the pinned Lean toolchain](lean-toolchain), including `leanchecker`. No Mathlib or Lake project is required. For the paper builds use a TeX installation providing pdfLaTeX, BibTeX, Latin Modern and TikZ.

```sh
shasum -a 256 -c SHA256SUMS
python3 verify.py --with-fault-test
python3 results/incidence-squares/verification/verify_certificates.py --test-negative-controls
python3 build_papers.py
```

On systems with GNU coreutils the first command can be replaced by `sha256sum -c SHA256SUMS`. To check one paper append `--paper A` to either root Python command, substituting the desired letter. The Lean verifier checks the full source inventory before selecting the paper’s imports. By default the build writes only to a temporary directory. The optional `--write` replaces the included PDFs, which changes the archive checksums.

The [shared definitions](core/PebblingCore.lean), [comparison lemmas](core/Bridges.lean) and [bridge checks](core/CheckBridges.lean) accompany the per-paper sources. The [citation file](CITATION.cff) describes the software collection. The manuscripts list Sulaiman Appozai as the author.
