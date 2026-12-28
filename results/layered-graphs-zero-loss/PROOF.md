# Proof Guide — Layered Graphs, Exact Zero-Loss Depth, and Two-Pebbling Thresholds

Every theorem, lemma, proposition, and corollary in `main.tex` is formalized in Core Lean 4.34.1 without Mathlib, `sorry`, custom axioms, or `native_decide`. All source modules in the transitive import closure are located under `lean/` with SHA-256 digests recorded in the root `SOURCES.sha256`.

## Theorem-to-Lean Declaration Map

| Paper result | Lean module (`lean/`) | Formal declaration(s) |
|---|---|---|
| Lemma 1 (Marked forward sweep) | `WideSweep.lean` | `WideAll.marked_bound`, `WideAll.marked`, `WideAll.sweep` |
| Theorem 2 (All-root Class 0, linear prices, Strong Target, unbounded connectivity) | `WideAll.lean`, `WidePrice.lean`, `WideFailure.lean`, `LambdaAll.lean` | `WideAll.all_roots`, `WideAll.exact_profile`, `WideAll.class_zero`, `WideAll.linear`, `WideAll.connectivity`, `WideAll.profile_exists`, `WideAll.unbounded`, `StdAll.class_zero`, `StdAll.linear`, `StdAll.strong_target` |
| Lemma 3 (Bidirectional rounded sweep) | `SiteSweep.lean` | Included via `SiteAll.lean` / `SitePrism.lean` |
| Theorem 4 (All-root odd-2PP, PZL-2PP, uniform depth, prism price $2N$, standard family) | `SiteAll.lean`, `SitePrism.lean` | `WideAll.AllSites.noninitial`, `WideAll.AllSites.global_odd`, `WideAll.AllSites.exactly`, `WideAll.AllSites.uniform`, `WideAll.AllSites.full`, `WideAll.AllSites.prism_of_pzl`, `WideAll.AllSites.prism`, `WideAll.AllSites.standard` |
| Lemma 5 (General marked Cartesian lower bound) | `PairWeight.lean` | `PairWeight.mono`, `PairWeight.product_lower` |
| Theorem 6 (Exact prices, odd/support scores, ordinary vs. odd 2PP, extensions, prisms at $v_0$) | `OccupiedPrice.lean`, `OccupiedExact.lean`, `OccupiedExtension.lean`, `OccupiedPrism.lean`, `AttachScore.lean`, `LayerScore.lean`, `LayerPrism.lean` | `Occupied.exact_price`, `Occupied.exact_scores`, `Occupied.classification`, `Occupied.canonical`, `Occupied.truncated`, `Occupied.extended_price`, `Occupied.extended_scores`, `Occupied.extended_classification`, `Occupied.prism`, `Occupied.extended_prism`, `Sharp.canonical`, `Sharp.standard`, `Sharp.trunc`, `Sharp.prism`, `Sharp.attached`, `Sharp.wave_three` |
| Theorem 7 (Zero-loss monotonicity, sharp donor cutoff $q+b\ge 5m$, restricted-donor PZL) | `ZeroLift.lean`, `Receiver.lean`, `DonorPrice.lean` | `ZeroLift.mono`, `Receiver.budget`, `Donor.enough`, `Donor.tight`, `Donor.subset`, `Donor.canonical`, `Donor.truncated` |
| Initial $2\delta$ arbitrary-donor PZL and admissible supergraphs | `BlockPZL.lean`, `AttachBounds.lean` | `Blocks.steps`, `Blocks.all_donors`, `Blocks.canonical`, `Blocks.truncated`, `Blocks.standard`, `Attach.steps`, `Attach.general`, `Attach.canonical`, `Attach.wave_three` |
| Theorem 8 (Reusable zero-loss potential, halved $\delta$ step bound, exact standard depth, unbounded linear depth) | `ParityPlan.lean`, `ParityDepth.lean`, `ParityLower.lean`, `ParityExtend.lean`, `ParityAll.lean` | `Parity.plan`, `Parity.steps`, `Parity.depth`, `Parity.canonical`, `Parity.trunc`, `Parity.standard`, `Parity.attached_steps`, `Parity.attached`, `Parity.potential`, `Parity.exact_depth`, `Parity.exact_trunc`, `Parity.exact_attached`, `Parity.wave_three`, `Parity.unbounded` |
| Lemma 9 (Local donor row inequality, transfer debit bound, receiver dichotomy) | `OccupiedDonor.lean`, `WidthRows.lean`, `WidthPool.lean`, `WidthLoad.lean`, `WidthReceiver.lean` | Covered through `Width.steps` / `Occupied.depth` |
| Theorem 10 (Exact zero-loss depth $\max(0,l-2(p-8m))$ at budget $p$, or $p+t$ on an extension by $t$ vertices) | `WidthExact.lean`, `WidthExtend.lean`, `OccupiedDepth.lean` | `Width.minimum`, `Width.steps`, `Width.upper`, `Width.lower`, `Width.exact_depth`, `Width.canonical`, `Width.attached`, `Width.exact_attached`, `Occupied.depth`, `Occupied.extended_depth`, `Occupied.rooted_depth`, `Occupied.extended_rooted_depth` |
| Theorem 11 (Arbitrary even depth $2b$ at arbitrary connectivity) | `DepthSpectrum.lean` | `Spectrum.raise_width`, `Spectrum.realize` |
| Theorem 12 & Lemma 13 (Sharp four-missing-neighbor rooted odd-2PP and $\Delta(\bar G)\le 4$ corollary) | `FarCore.lean`, `FourFar.lean` | `Prepub.Far.four_far`, `Prepub.Far.degree_four` |

## Reproduction

### 1. Independent Python check (read-only)

```sh
python3 -B verify.py
```

Checks the 104-file `lean/` inventory (SHA-256 digests are verified by root `verify.py` / `SHA256SUMS`), validates layered-profile parameter identities and all three canonical phase regimes across $D=4,\ldots,8$, exhaustively verifies the local row inequality $O+L+6(F+O)\le 52+6e$ on 816 configurations, verifies the parity-collision move bound for $\delta=1,\ldots,4$, and checks the 8-vertex 5-nonneighbor sharpness witness from Paper D.

### 2. Core Lean 4.34.1 fresh build, axiom check, and kernel replay

```sh
python3 ../../verify.py --paper M
```

Compiled the complete transitive closure (103 modules plus `PaperMAudit.lean`) cleanly from scratch using Core Lean 4.34.1 with zero Mathlib, verified all 92 `#print axioms` targets in `PaperMAudit.lean` strictly within `{propext, Classical.choice, Quot.sound}`, and passed `leanchecker --fresh -v PaperMAudit`.

### 3. LaTeX build

```sh
pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
```
