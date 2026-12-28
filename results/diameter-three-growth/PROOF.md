# Paper K — Proof Guide & Theorem-to-Source Map

**Manuscript:** *Order Bounds and Large Increments for Pebbling at Diameter Three* (`main.tex`, `main.pdf`).  
**Formal sources:** `lean/` (39 Core Lean 4.34.1 modules, zero Mathlib; `PaperKAudit.lean` audits 29 headline declarations across its 38 imported modules; plus `verify.py` for independent graph and arithmetic checks).

## Theorem-to-Lean Map

| Manuscript Item | Formal Declaration | Source File (`lean/`) | Scope Checked |
|---|---|---|---|
| Theorem 1 (HHH Conj. 3.8 order bound) | `ThreeOrder.order_bound`, `ThreeOrder.diameter_three`, `ThreeOrder.rooted_order_bound`, `ThreeOrder.every_board` | `OrderComplete.lean` | For every finite connected simple graph of diameter $\le 3$, every root $r$, and every $t \ge 1$: $\pi_t(G,r) \le \pi_t(G) \le \lfloor 3n/2 \rfloor + 8t - 6$. |
| Theorem 2 (34-vertex HHH Conj. 3.6 disproof) | `TriGrowth.Small.witness34` | `HarvestSmall.lean` | $G = T_8$ has order $34$, diameter $3$, $\pi_1(G) \le 40$, $\pi_3(G) \ge 57$, $\pi_1(G)+16 < \pi_3(G)$, and $\pi_2-\pi_1 \ge 9 \lor \pi_3-\pi_2 \ge 9$. |
| Theorem 3 (Infinite HHH Conj. 3.7 family) | `TriGrowth.Small.gap_family` | `HarvestSmall.lean` | For all $r \ge 0$, $T_{8+3r}$ has order $34+12r$, diameter $3$, and $\pi_1 + 8(r+2) + r < \pi_{r+3}$. |
| Theorem 4 (Increment-$\le 8$ window) | `Prepub.stack_lower`, `Prepub.large_increment`, `Prepub.growth_window`, `Prepub.small_order_growth`, `Prepub.all_t_bound` | `GrowthWindow.lean` | Increment $\le 8$ for all $t\ge 1$ iff it holds when $24(t+1)\le 7(n-1)$ and $6t+18 \le 4n-7$; automatic for $n\le 7$; $\pi_{t+1}(G) \le \lfloor 7(n-1)/3\rfloor + 1 + 8t$ for all $t \ge 1$. |
| Proposition 5 (Simultaneous-hit bound) | `ThreeOrder.simultaneous_hits` | `OrderComplete.lean` | Every configuration $C$ at root $r$ admits $h$ simultaneous deliveries with $2\lvert C\rvert \le 3(n-1) + 16h + 5$. |
| Lemma 6 (Shape classification) | `ThreeOrder.Shape.classification` | `OrderBase.lean` | All $(c,b,l,o)$ tuples with $c+b\le 3$: excess $\le 5$, 11 positive-excess tuples, large/even/five characterizations. |
| Lemma 7 (Batch ledger & five-packet count) | `ThreeOrder.settle_batch`, `ThreeOrder.sum_ledger`, `ThreeOrder.five_paths`, `ThreeOrder.records` | `OrderLedger.lean`, `OrderFive.lean`, `OrderComplete.lean` | Each retirement batch satisfies debit + fee + slack $=16$; slack $=0$ forces two $(7,3)$-packets in Step 2; terminal mode bounds. |
| Lemma 8 (Family $T_k$ & diameter 3) | `TriGrowth.TkGraph`, `TriGrowth.TkGraph_order`, `TriGrowth.connected`, `TriGrowth.diameter` | `ThreeGraph.lean` | Order $4k+2$, connected, exact diameter $3$ for all $k\ge 1$. |
| Proposition 9 (Improved upper bound) | `TriGrowth.Small.all_roots`, `TriGrowth.Small.improved` | `HarvestCases.lean`, `HarvestSmall.lean` | For all $k \ge 8$, $\pi_1(T_k) \le 4k + 8$. |
| Proposition 10 (Potential lower bound) | `TriGrowth.step`, `TriGrowth.bounded`, `TriGrowth.lower` | `ThreeLower.lean`, `ThreeCost.lean` | Starting from $7$ at each $x_i$, every reachable configuration satisfies $3B(a) \le k$, hence $\pi_{\lfloor k/3 \rfloor + 1}(T_k) \ge 7k + 1$ for $k \ge 1$. |
| Corollary 11 (Rooted affine excess at $a$) | Prose corollary of `TriGrowth.Small.improved`, `TriGrowth.bounded`, and `TriGrowth.diameter` | `HarvestSmall.lean`, `ThreeLower.lean`, `ThreeGraph.lean` | Follows in two lines since `bounded` directly rules out delivery of $r+3$ to root $a$ (eccentricity $3$) and $\pi_1(T_k,a) \le \pi_1(T_k) \le 4k+8$. |
| Earlier 686-vertex witness & negations | `TriGrowth.upper`, `TriGrowth.concrete`, `TriGrowth.unbounded`, `TriGrowth.refutes_increment`, `TriGrowth.refutes_affine` | `ThreeUpper.lean`, `ThreeGrowth.lean` | $T_{171}$ has order $686$, $\pi_1 \le 741$, $\pi_{58} \ge 1198$; refutes universal diameter-3 `Increment` and `Affine`. |
| Lemma 12 (Cheap-hit packing) | `Prepub.cheap3`, `Prepub.increment3` | `Growth3.lean` | If $7(n-1) < 3\lvert C\rvert$, some subconfiguration of mass $\le 8$ hits $r$. |

## Reproducible Build & Verification Commands

From the archive root:

```sh
python3 verify.py --paper K
python3 results/diameter-three-growth/verify.py
python3 build_papers.py --paper K
```
