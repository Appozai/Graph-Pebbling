# Paper X — Proof Guide & Theorem-to-Source Map

**Manuscript:** *Eventual Linearity with an Explicit Threshold and Products of Fixed Graphs* (`main.tex`, `main.pdf`).  
**Formal sources:** `lean/` (53 Core Lean 4.34.1 modules, zero Mathlib; `PaperXAudit.lean` audits 71 headline declarations across its 52 imported modules; plus `verify.py` for independent threshold, reserve, and small-graph checks).

## Theorem-to-Lean Map

| Manuscript Statement | Source File (`lean/`) | Key Lean Declaration(s) |
|---|---|---|
| **Theorem 1** (Fixed-factor Cartesian products) | `FixedProducts.lean` | `Prepub.Demand.eventually_left`, `swap_price`, `finite_rectangle`, `eventual_cartesian`, `no_fixed_witness` |
| **Theorem 2** (Equality in the diameter bound) | `IntervalExact.lean` | `Prepub.Demand.interval_sufficient`, `tight_iff`, `eventually_tight_iff`, `product_intervals`, `product_tight_iff` |
| **Theorem 3** (Explicit onset for stacked pebbling, $t \ge 3n^2$) | `StackStable.lean` | `Prepub.Table.repeat_loss`, `fixed_source`, `later_upper`, `rooted_tail`, `global_witness`, `global_tail` |
| **Theorem 4** (Uniform mixed-pattern onset & offset invariance) | `MixedTail.lean`, `MixedOffset.lean` | `Prepub.Demand.uniform`, `uniform_size`, `uniform_pile`, `uniform_witness`, `uniform_upper`, `uniform_ray`, `supporting_site`, `correction_eq` |
| **Theorem 5** (Exact linear tails for scaled tensor demands) | `DemandProduct.lean` | `Prepub.Demand.cart_dist`, `cart_diam`, `tensor_mass`, `tensor_bill`, `tensor_slope`, `product_tail`, `stack_product_tail` |
| Lemma 6 (Reserve allocation & price window) | `DemandBudget.lean`, `DemandMetric.lean`, `DemandLinear.lean` | `Prepub.Demand.allocate`, `budget_upper`, `window`, `stack_window` |
| Lemma 7 (Qualitative exact linear tail) | `DemandLinear.lean` | `Prepub.Demand.add_large`, `linear_tail`, `distribution_tail`, `stack_tail` |
| Lemma 8 (Move-table equivalence) | `MoveTable.lean` | `Prepub.Table.record`, `execute` |
| Lemma 9 (Optimal sparse tables, $\operatorname{width}(F) \le 2n$) | `SparseTable.lean`, `SparseWalk.lean` | `Prepub.Table.optimal`, `sparse` |
| Lemma 10 (Single-pebble drop & prescribed-source removal) | `MoveRemove.lean`, `SparseRemoval.lean` | `Prepub.Table.drop_one`, `strip_large`, `strip_distant`, `drop_distant` |
| Lemma 11 (Large-pile block exchange) | `MixedExchange.lean` | `Prepub.Demand.block_size`, `drop_units`, `drop_block`, `exchange_stack`, `exchange_list` |
| Lemma 12 (Source agreement on losing boards) | `MixedCosts.lean` | `Prepub.Demand.escape`, `maximal_pile`, `no_discount`, `same_costs` |
| Lemma 13 (Reverse cancellation & arbitrary extension) | `MixedShift.lean`, `MixedLift.lean` | `Prepub.Demand.reverse_block`, `reverse_unit`, `extend_any` |
| Lemma 14 (Outside-interval barrier) | `IntervalPrice.lean` | `Prepub.Demand.ignore_one`, `interval_necessary`, `size_price` |
| Lemma 15 (Fibre-routing arithmetic) | `IntervalFund.lean` | `Prepub.Demand.fund` |
| Proposition 16 (Interval-factor product tail) | `IntervalRows.lean`, `IntervalTail.lean` | `Prepub.Demand.row_pay`, `last_row`, `pay_rows`, `interval_pile`, `shortcut`, `interval_tail`, `full_window` |

`PaperXAudit.lean` imports `IntervalExact`, `StackStable`, and `MixedOffset` (transitively covering all 52 source modules) and runs 71 `#print axioms` checks.

## Separate Unformalized Remark

The weighted-graph remark in Section 6 (threshold $n(n^2+1)+n(R-1)$ for integer edge weights $a_{uv}\ge 2$) is not part of this Core Lean package and is noted solely as a separate unformalized extension.

## Reproducible Build & Verification Commands

From the archive root:

```sh
python3 verify.py --paper X
python3 results/eventual-linearity-products/verify.py
python3 build_papers.py --paper X
```
