# Proof guide for Priced Pebbling with Bounded Helpers and Multiple Demands

The model permits all ordinary moves on a finite connected simple graph. Suppliers have unlimited initial stock at fixed positive integer prices. Free tokens, suppliers and requests may overlap. The parameter $B$ counts **tokens**, including repeated free tokens at one vertex.

## Statement map

All names below are in [PaperL4](package/src/PaperL4.lean). The tests are in [verify.py](package/verify.py).

| Result | Support | Boundary for review |
|---|---|---|
| Theorem 1 | `optimum_certificate` is the budget equivalence for any offer predicate and cost. `binary_truncation` removes an arbitrary number of pure units given their exact unit price. | Shortest paths, the table algorithm and the bit-complexity estimate are written proofs. |
| Lemma 2 | `Play.append`, `Play.frame`, `Tree.run`, `Forest.run`, `extract`, `Tree.expand`, `Forest.expand`, `Forest.back`, `trivial_forest` and `reach_iff`. Additional separation of purchased and free stock uses `split_stock`, `allocation_iff` and `simultaneous`. | The theorem is about actual legal executions on a simple graph and a list of requested outputs with repetitions. An empty forest may retain arbitrary unused stock. |
| Lemma 3 | Written metric-potential lower bound and a shortest route from a minimizing supplier. Multiple outputs follow by Lemma 2. | Provides the single-output pure price hypotheses used by `binary_truncation`. |
| Theorem 4 | Written proof by exact helper vectors and last proper split, implemented by `table`. `leaf_partition` and `label_bound` prove the additive lower certificate by induction on a tree. | The shortest-path algorithm and completeness of the labels are written. |
| Proposition 5 | `remove_pure` extracts one pure output among more requests than the free mass. `binary_truncation` gives an equivalence at every budget, including budgets below the prepaid cost. | Apply at each vertex after ordering its requests first. The residual list can contain any other sites. |
| Theorem 6 | Written acyclic reduction and backward pricing on the two arcs. | Checked on the cycles of lengths 5, 8 and 11. |
| Proposition 7 | Written single-pair and induced-path argument. | All binary masks for one through five two-choice layers are checked by legal play. |

## Reading the formal interface

`Play` spends two physical tokens and creates one on an adjacent site. `bill` adds one unit per requested list entry. `Allocation` partitions the two stocks at every output. It permits unused tokens after the last demand. `Affordable` quantifies over available paid stocks, with an upper bound on cost and an unrestricted surplus board.

For the application of `binary_truncation`, use total mass for `mass`, support in the supplier set for `offer` and linear payment for `cost`. These satisfy the required splitting identities. The proof strips $d$ of $B+d$ requests at one vertex, tests that their charge fits, and decreases the remaining budget by exactly $d$ times the pure price. Both directions preserve all other demands.

The formal label statement uses a total price and total labels. For a finite resource box, cap the labels above a feasible total payment and extend them by zero outside the box. A sum inside the box has both parts inside it. Give unavailable sites the cap as their formal unit charge and exclude them through `offer`. Their assigned charge never enters a legal purchase. A cap at a trial budget plus one only certifies a threshold when the actual optimum exceeds that budget.

## Independent controls

The checker compares the compressed calculation, untruncated convolution and direct legal moves for 6,240 requests. It uses the three-vertex path and triangle, every nonempty choice of suppliers with each price one or three, free vectors up to $(2,1,1)$ and all demands of total at most two. It tests the lower inequalities including zero-part splits. For the path with a single free middle token and price three at the first site it also checks $10^{80}$ requests at the opposite end.

All four helper choices are checked by resource tables on each cycle. Legal-move threshold tests are also run for the two smaller cycles and for small budgets on the third. The general claims about cycles and exponential witness counts rely on the written arguments. The single-helper specialization in Section 3.1 recovers the shortest-path discount, including the helper-at-target case.

## Reproduce

From `package/`, verify the pinned inputs before building. Use Python 3.10 or newer on a POSIX system and the pinned Lean 4.37.1 and Mathlib v4.37.1. The dependency cache command requires a network connection on a clean machine.

```sh
shasum -a 256 -c SOURCES.sha256
python3 -B verify.py
python3 -O verify.py   # expected to exit nonzero
lake exe cache get
lake build PaperL4
lake env leanchecker PaperL4
lake env leanchecker --fresh -v PaperL4   # full fresh kernel replay
```
