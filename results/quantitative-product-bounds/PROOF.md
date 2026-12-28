# Proof Map — Paper O (*Quantitative Bounds for Cartesian Product Pebbling*)

This guide maps each result in `main.tex` to its formal declaration, verification toolchain, and provenance.

## 1. Pure Core Lean 4.34.1 Package (`lean/`, 142 modules, zero Mathlib)

Every module inside `lean/` uses only Core Lean 4.34.1 (zero Mathlib imports, zero `sorry`, zero custom axioms). The audit entry point `lean/PaperOAudit.lean` imports all 9 headline modules and checks 76 `#print axioms` reports.

| Paper O result | Lean declaration(s) | Module |
|---|---|---|
| Lemma 1 (`lem:affine`, affine-stack fibre bound) | `Prepub.Cartesian.affine`, `bound_both` | `CartesianRatio.lean` |
| Theorem 2 (`thm:envelope`, universal envelope & ceiling $<2$) | `Prepub.Cartesian.linear`, `finite_orders`, `universal_envelope` | `CartesianRatio.lean`, `CartesianFactor.lean` |
| Theorem 3 (`thm:shared`, `Shared` $\times$ any: $<7/4$, $<3/2$ for $p\ge 6$) | `Prepub.Cartesian.four`, `shared_partner`, `ratio_shared`, `shared_uniform`, `shared_large` | `CartesianRatio.lean`, `CartesianFactor.lean` |
| Theorem 5 (`thm:even74`, bipartite sweep & all-even $7/4$) | `Prepub.Product.cartesian_bipartite_bound`, `cartesian_odd_forcing`, `cartesian_even_7_4`, `strong_bipartite_bound`, `strong_even_7_4` | `SpanningProductBound.lean` |
| Theorem 6 (`thm:ordergap`, rich/poor & order-gap $1+b/a$) | `Prepub.Product.cartesian_rich_poor_bound`, `cartesian_order_ratio_bound`, `strong_order_ratio_bound`, `cartesian_ratio_of_order_gap`, `strong_ratio_of_order_gap`, `cartesian_corner_concentration` | `ProductRatioSharp.lean` |
| Theorem 7 (`thm:ecc2`, $\operatorname{ecc}\le 2$ affine stack & $7/4$ for $p\ge 16$) | `Prepub.Product.affine_stack_product_bound`, `ecc_two_affine_stack`, `ecc_two_product_bound`, `ecc_two_ratio_7_4` | `ProductRatioSharp.lean` |
| Theorem 9 (`thm:ball`, ball-volume tariff & Class-0 growth) | `Prepub.Barrier.ball_volume_tariff`, `ball_volume_lower`, `class_zero_ball_growth`, `class_zero_nonneighbor_deg_two`, `class_zero_dist_three_ball_two`, `outer_sphere_stacked_lower`, `ecc_three_level3_lower` | `BallVolumeBarrier.lean` |
| Theorem 10 (`thm:disjoint95`, corner-mass forcing & disjoint-rich $9/5$) | `Prepub.Barrier.cartesian_rich_count_gap`, `cartesian_corner_mass_forcing`, `cartesian_disjoint_rich_9_5` | `BallVolumeBarrier.lean` |
| Lemma 11 (`lem:twosweep`, two-sweep prism accounting) | `PrismRatio.both_sweeps`, `loss_budget` | `PrismRatio.lean` |
| Theorem 12 (`thm:prismprice`, connectivity-sensitive prism bound) | `PrismRatio.connected_budget`, `price_bound`, `test` | `PrismRatio.lean`, `PrismThreeBound.lean` |
| Theorem 13 (`thm:prism54`, universal $<5/4$ prism ratio) | `PrismRatio.any_root`, `involution`, `global` | `PrismRatio.lean` |
| Theorem 14 (`thm:prism4`, $2$-connected criteria & additive-$4$ prism bound) | `PrismRatio.within_three`, `diameter_three`; `Prepub.KneserProd.ecc_three_two_conn_prism_plus_4` | `PrismThreeBound.lean`, `KneserProducts.lean` |
| Theorem 16 (`thm:diam3`, $\operatorname{diam}\le 3$ prism $9/4$ & $\times$ any $<39/20$) | `Prepub.KneserProd.diam_three_prism_9_4_rooted`, `diam_three_prism_9_4_global`; `PrismRatio.unrestricted_partner`, `order_ratio`, `uniform_ratio` | `KneserProducts.lean`, `PrismThreeBound.lean` |
| Theorem 17 (`thm:pairweight`, flat-height-function lower bound) | `PairWeight.mono`, `replicated`, `product_lower` | `PairWeight.lean` |
| Theorem 18 (`thm:compare`, word-square bonus & $r(J(L),H)<r(J(S),J(S))$) | `LastSites.lower_price`, `square_bonus`, `class_zero_bonus`, `one_bonus`, `first_pair`, `size_small`, `exponent_jump`, `order_gap`, `partner`, `beats_all_later` | `LastRatio.lean`, `LastCompare.lean` |
| Lemma 19 (`lem:solepile`, sole-pile parity lemma) | `SolePile.last_entry`, `step_from_two`, `cost`, `inert`, `even_payment`, `bonus` | `SolePile.lean` |
| Theorem 20 (`thm:blocked`, general prism donor-obstruction theorem) | `PrismObstruction.edge_connected`, `receive`, `cross`, `blocked`, `Blocked.no_pzl`, `consequences` | `PrismObstruction.lean` |

### Controlling hypotheses verified against `.lean` signatures

- `ecc_two_ratio_7_4` requires **`16 ≤ piRooted G hG r 1`** (algebraic step tight at `p = 15` vs. `p = 16`).
- `cartesian_disjoint_rich_9_5` requires **`cornerMass = 0`** and **`2 ≤ H.order`**.
- `ecc_three_two_conn_prism_plus_4` requires **`IsKConnected G 2`**, **`Within G r`** (`ecc ≤ 3`), and **`2 * G.order ≤ piRooted G hG r 1 + 13`**.
- `PairWeight.product_lower` requires **`j ≠ i`**, **`mark r = false`**, **`mark x = false`**, **flat `f` on edges incident with marked sites**, and **`1 ≤ k`**.
- `LastSites.beats_all_later` requires **`16385 ≤ S < L`**.
- `PrismRatio.uniform_ratio` uses `order_ratio` for `P ≥ 20` and `universal_envelope` for `P ≤ 19`.

## 2. Prior Work by Gu and Separate Mathlib Toolchain

Corollary 21 (`cor:gu`) parts (1)–(2) are **strictly separated** from the zero-Mathlib Core Lean 4.34.1 package above and are **not bundled** inside `lean/` (Open Problem 22 asks for the exact value of $\beta^*$):

- **Corollary 21(1) ($D = 10^{32}$, $\beta^* \ge 1 + 2^{-10^{32}}$):** Prior graph construction and factor bound by **Qiyuan (Alex) Gu** (`hexagonmath.org/pdf/2612.02445v1`, Apache 2.0). The separate Mathlib-based translation, exact-price bridge, donor obstruction, and sole-pile $+1$ upgrade were verified independently under Lean **4.37.0-rc1 + Mathlib** `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` (3,281 declarations across 40 modules) rather than in this zero-Mathlib package.
- **Corollary 21(2) ($D = 10^{18}$, $\beta^* \ge 1 + 2^{-10^{18}}$):** Rescaled parameters ($y = 10^9$, $n = 10^{17}$, $L = 5\cdot 10^{17}$, $D = 2L = 10^{18}$) and modified row-selection lemma, built on top of Gu's upstream Mathlib repository together with author-written rescaling, vertex-count, and row-selection Lean modules, likewise verified separately under Lean **4.37.0-rc1 + Mathlib** `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` (3,284 declarations across 40 modules). Those Mathlib-dependent bridge and rescaling modules are intentionally omitted from this zero-Mathlib Core Lean 4.34.1 archive (available separately from the author upon request); Gu's upstream repository alone supplies the original $D = 10^{32}$ base construction, whereas the complete three-case proof of the modified row-selection lemma is presented in Corollary 21(2) of `main.tex` and all parameter and rational branch inequalities for both instances are independently verified by `verify.py`.

## 3. Reproduction

1. **Independent read-only Python checker** (zero disk writes, checks the 142-module import closure and hygiene, rational inequalities, threshold boundaries, `LastCompare` arithmetic, and both Gu parameter sets; SHA-256 digests are verified by root `verify.py` / `SHA256SUMS`):
   ```sh
   python3 -B verify.py
   ```
2. **Core Lean 4.34.1 fresh build, axiom check, and kernel replay** (compiled all 142 modules cleanly, verified all 76 `#print axioms` reports strictly within `{propext, Classical.choice, Quot.sound}`, and passed `leanchecker --fresh -v PaperOAudit`):
   ```sh
   python3 ../../verify.py --paper O
   ```
3. **PDF build:**
   ```sh
   pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
   ```
