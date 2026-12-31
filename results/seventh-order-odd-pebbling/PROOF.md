# Proof guide for Three-Layer Donor Bounds and Seventh-Order Odd Pebbling

This result applies to the seventh order and the stated tower only. The graph proof combines a written construction, a finite integer verification and Lean arithmetic. The root price is a rooted statement. The upper bound on terminal harvest permits all legal moves, including downward moves.

## Statement map

Lean names below belong to `PaperP2` in [the module](package/src/PaperP2.lean). The [finite checker](package/verify.py) is external to the kernel.

| Result | Support | Boundary for review |
|---|---|---|
| Theorem 1 | The written construction, Lemmas 2 and 4–6, and the two proofs of the theorem. `upper_layer`, `combine_blocks` and `donor` verify the request induction, final arithmetic and score. | The graph for every diameter, the physical interpretation of the recurrences and the distance argument are written. |
| Lemma 2 | `valuable_sum`, `fit_prefix`, `premium_bound`, `assign_high`, `assign_middle` and `five_bounds`. | Lean starts with numerical load and premium hypotheses. The choice of distinct owners, the realization of nested slots and the disjoint horizontal sends establish those hypotheses in the text. |
| Remark 3 | The prefix may miss at most three units of additional load. | This is the allowance used for the finite check. |
| Lemma 4 | `base`, `branch`, `m3`, `chain`, `summary`, `merge` and `witness` in Python. `envelope_numbers` checks the two numerical maxima after adding the allowance. | Lean does not enumerate the states. The proof that the compression bounds one common routing is in the text. |
| Lemma 5 | Written substitution on the ancestry of a surviving purchase. | The initial program has no horizontal leaf moves. Process extra leaf pairs before clique pairs. |
| Lemma 6 | Written summation of integral balances at the leaves, clique levels and independent layers. `compute_increments` and `greedy_replay_on_tower` check the base case data and the two attainments. | A successful replay proves attainability only. The arbitrary-direction inequality is essential for the upper bound. |
| Proposition 7 | Written proof comparing the prefix and the next upgrade after dropping enough single fallbacks. | The sharp constant two concerns the abstract menus. The main result only uses three. |

## Finite evidence

For the base graph the checker builds 793 vertices and 99,202 edges. It checks every layer distance from both endpoints, distinct closed neighborhoods and connectivity three. The two legal executions take 5,758 and 6,779 moves. It recomputes the first fourteen marginal costs with sum 3,202 in apex pairs.

For each stock, first choose a single local routing. Then charge **all five** expressions on it. At higher levels a tie permits either minimizing child choice. The bounds retain all such choices. At each fixed first-score difference the secondary maxima may come from different stocks because each bounds its own coordinate from above. The scores are never minimized independently.

The enumeration covers 65,536 aggregated branching states at height three, all chain bit vectors through height seven and every admissible higher merge up to transposition of the two identical children. The five scores including stock and rounding are

| Requested arrivals | First | Second | Third | Fourth | Fifth | Maximum |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 694 | 696 | 727 | 815 | 714 | 815 |
| 2 | 1024 | 1001 | 1015 | 982 | 986 | 1024 |

`witness` re-evaluates specific stocks without using compressed maxima. The first has mass 643, raw cost 86 apex pairs and no full singleton slot. This gives the fourth entry 815. The second is empty and costs 512 apex pairs. These witnesses concern the comparison table. No lower bound of 815 on the best possible one-output strategy is claimed.

The previous coarse estimate of 1,026 would miss the two-arrival budget by two pebbles. The new argument replaces that estimate using a bounded integer prefix. It does not require the earlier program to certify a common assignment.

## Reproduce

From `package/`, verify the pinned inputs before building. Use Python 3.10 or newer on a POSIX system and the pinned Lean 4.37.1 and Mathlib v4.37.1. The dependency cache command requires a network connection on a clean machine.

```sh
shasum -a 256 -c SOURCES.sha256
python3 -B verify.py
python3 -O verify.py   # expected to exit nonzero
lake exe cache get
lake build PaperP2
lake env leanchecker PaperP2
lake env leanchecker --fresh -v PaperP2   # full fresh kernel replay
```

The finite checker independently enforces the exact required file inventory (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `src/PaperP2.lean`, and `verify.py`) and SHA-256 digests against `SOURCES.sha256`, and rejects optimized Python (`python3 -O verify.py`).
