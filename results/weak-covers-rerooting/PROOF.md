# Proof and Verification Guide — Paper R

**Title:** *Exact Tree Weak Covers, Rerooting, and Structural Pebbling Bounds*  
**Author:** Sulaiman Appozai  
**Manuscript:** `main.tex` / `main.pdf` (12 pages)

This guide maps every numbered statement in the paper to its proof location, its formalization status in Core Lean 4.34.1 (zero Mathlib dependencies), and the finite checks performed by `verify.py`.

## Complete Numbered-Statement Map

| Label | Paper statement | Proof status | Lean declaration(s) / location |
|---|---|---|---|
| **Theorem 1** | Exact tree weak cover: $\pi_t(F, s) = \pi_t(T, a) = N + 2^d(t - 1)$ for every finite rooted tree $(T, a)$ (including order $1$) and $t \ge 1$; single-site rootward harvest; $(F, s)$ is Class 0 at $s$ | Core Lean 4.34.1 + written proof (Section 2) | `RootCover.tree_and_cover`, `RootCover.cover_class_zero`, `RootCover.harvest` (`ExactPrice.lean`, `Harvest.lean`, `BlockTree.lean`) |
| **Remark 2** | Exact translation between `Forest` / `Stock` / `Fits` / `Step` / `Run` / `Wins` and ordinary finite simple graphs $T$ and $F$ | Explanatory remark (Section 2.2) | `BlockTree.lean`, `Harvest.lean`, `ExactPrice.lean` |
| **Corollary 3** | Spanning-tree bound: for $n \ge 2$ and $d = \operatorname{ecc}_G(a)$, $p_G(a) \le \pi^{\mathrm{cov}}(G, a) \le 1 + \frac{2^d - 1}{d}(n - 1)$, with strict ratio $< (2^d - 1)/d$ for $d \ge 2$ and ratio $1$ for $d = 1$ | Tree chain inequality in Core Lean 4.34.1; BFS graph composition written (Section 3) | `RootCover.chains`, `RootCover.depth_estimate`, `RootCover.strict_bound` (`Chains.lean`) |
| **Lemma 4** | Acyclic move vectors, $+2$ delivery Lipschitz ($h_b^G(C + 2e_w) \le h_b^G(C) + 1$ for $w \ne b$), and $\pi_{t+1}(G, b) \ge p_G(b) + 2t$ for connected order $\ge 2$ | Written proof (Section 4) | Self-contained in `main.tex` |
| **Lemma 5** | Cut-vertex delivery identity, common-root identity $p_G(a) = p_B(a) + p_K(a) - 1$, exact cut formula at $w \in V(B) \setminus \{a\}$, and $C(a) = 0$ on maximum-mass $r$-avoiders ($r \in V(K) \setminus \{a\}$) | Written proof (Section 4) | Self-contained in `main.tex` |
| **Lemma 6** | Root-fibre bound: $p_F(s) \ge p_G(a) + \lvert f^{-1}(a) \rvert - 1$ for every weak cover $f \colon (F, s) \to (G, a)$ | Written proof (Section 4) | Self-contained in `main.tex` |
| **Theorem 7** | Exact two-connected weak-cover cost: $c_2(G) = \max_a(p_G(a) + \mathbf{1}_{\{a\text{ is a cut vertex}\}}) = P_G + \epsilon_G$ for every connected simple graph on $n \ge 3$ vertices | Written proof (Section 4.1) | Self-contained in `main.tex` |
| **Proposition 8** | Weighted rerooting criterion (part 1) and proved classes (parts 2a–2e: trees, Class 0 roots, small rooted ratio, frozen-singleton avoiders, terminal rooted graphs) | Part 2a in Core Lean 4.34.1; parts 1 and 2b–2e written (Section 4.2) | `RootCover.weighted_reroot` (`Reroot.lean`) for part 2a; rest self-contained in `main.tex` |
| **Remark 9** | Lean encoding of spine reversal (`startAt b cs`, `endAt b cs`, `spinePile`) and hypotheses `far` and `pos : 0 < cs.length` | Explanatory remark (Section 4.2) | `Reroot.lean` |
| **Corollary 10** | Zero-cost two-connected covers: $\epsilon_G = 0$ and $c_2(G) = P_G$ for every tree and every connected graph with $P_G \le n + 1$ ($n \ge 3$) | Written proof (Section 4.2) | Self-contained in `main.tex` |
| **Theorem 11** | Cartesian-power growth rate: $\lim_{k \to \infty} \pi(G^{\square k})^{1/k} = \max(n, 2^{\operatorname{diam}(G)})$ | Written proof (Section 5) | Self-contained in `main.tex` |

## Open Problem

Whether the weighted rerooting inequality $\lvert C \rvert + C(a) \ge p_B(a)$ holds for every finite connected rooted graph $(B, a)$ with $\lvert V(B) \rvert \ge 2$ — and hence whether $\epsilon_G = 0$ holds for every connected graph on $n \ge 3$ vertices — remains **OPEN**. The rooted tree theorem (Theorem 1) and tree rerooting (Proposition 8(2a)) apply to single-rooted trees and do not establish an all-root assertion for general graphs with cycles.

## Reproducing the Lean Verification Package

The directory `lean/` contains six self-contained Core Lean 4.34.1 files pinned by the root `SOURCES.sha256`:

- `BlockTree.lean` — `Forest`, `Stock`, `Fits`, `Step`, `Run`, `Wins`, `potential`, `obstruction`, `extremal`
- `Harvest.lean` — `pairs`, `select_site`, `site_bound`, `send_one`, `drain`, `harvest`
- `ExactPrice.lean` — `project`, `raise_stock`, `price_upper`, `Exact`, `tree_and_cover`, `cover_class_zero`
- `Chains.lean` — `count`, `Partition`, `chains`, `ratio`, `depth_estimate`, `exp_strict`, `strict_bound`
- `Reroot.lean` — `startAt`, `endAt`, `spinePile`, `sideCost`, `spine_cost`, `side_stock`, `reverse_stock`, `weighted_reroot`
- `PaperRAudit.lean` — imports `Chains` and `Reroot` and emits 37 `#print axioms` checks

To re-verify from the paper directory (with Lean 4.34.1 installed):

```sh
(cd ../.. && shasum -a 256 -c SHA256SUMS)
python3 -B verify.py
python3 ../../verify.py --paper R
```

`python3 ../../verify.py --paper R` compiles all 6 modules from scratch, checks all 37 `#print axioms` reports strictly within `{propext, Classical.choice, Quot.sound}`, runs `leanchecker --fresh -v PaperRAudit`, and verifies the exact import closure matches the root `SOURCES.sha256`.

## Independent Finite Checks

`verify.py` checks the 6-file `lean/` inventory and runs exact brute-force legal-move checks on:

- **10 tree encodings** (all labelled rooted trees on orders $1$–$4$): **39** exact rooted thresholds ($t \in \{1, 2\}$, including covers with threshold $\le 10$) and **13** farthest-path rerooting checks.
- **42 connected labelled graphs** (orders $3$–$4$, **31** with cut vertices): **207** upstairs roots in the twin-cloned two-connected weak cover.

These finite checks corroborate the definitions and small instances only; they do not prove any universal theorem.
