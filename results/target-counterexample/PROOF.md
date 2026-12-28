# Paper V — Proof Guide & Theorem-to-Source Map

**Manuscript:** *Counterexamples to the Target and Strong Target Pebbling Conjectures* (`main.tex`, `main.pdf`).  
**Formal sources:** `lean/` (15 Core Lean 4.34.1 modules, zero Mathlib; plus `verify.py` for independent graph and arithmetic checks).

## Theorem-to-Lean Map

| Manuscript Item | Formal Declaration | Source File (`lean/`) | Scope Checked |
|---|---|---|---|
| Graph $G$ ($\lvert V\rvert=340$, $\lvert E\rvert=567$) | `Five.G`, `Five.small`, `Five.exact_order` | `Five.lean`, `ExactOrder.lean` | Finite simple undirected graph; `Five.small` proves `G.order ≤ 340`; `Five.exact_order` independently proves `G.order = 340`. |
| Connectivity of $G$ | `Five.conn` | `Routes.lean` | Every pair of vertices joined by a finite walk. |
| Lemma 2 (Grouping) | `Five.grouping`, `Five.two_false`, `Five.two_true` | `Grouping.lean` | Any $\ge 8$ portal tokens deliver $2$ pebbles to $A$ (`dest false`) or $B$ (`dest true`). |
| Lemma 3 (Routes) | `Five.to_pivot`, `Five.low_site`, `Five.high_dist` | `Routes.lean` | Pivot radius $\le 38$, low-to-pivot $\le 29$, non-low diameter $\le 46$. |
| Proposition 4 (All-root upper bound) | `Five.global_bound`, `Five.price_bound` | `Upper.lean` | `HasGlobalKUpper G 2 (388 * 2^55)` and `piK G conn 2 ≤ 388 * 2^55`. |
| Lemma 5 (Stopping deliveries) | `Five.before_last`, `coversDist_split` | `Loss.lean`, `Splitting.lean`, `SolePile.lean` | Disjoint split of simultaneous delivery and stopping just before final moves to $A,B$. |
| Lemma 6 (Portal quotas) | `Five.accounting`, `Five.cut_bound` (first clause) | `Weights.lean`, `Balance.lean` | Path weights $w_i$ enforce net portal outflow $P_i - R_i \le q_i$ whenever $L_i(X) \ge 8K$. |
| Lemma 7 (Cut bound for $U$) | `Five.accounting`, `Five.cut_bound` (second clause) | `Weights.lean`, `Balance.lean` | Second load $F_U$ satisfies $F_U(Y) + \sum c_i z_i \le \sum c_i q_i$ under unrestricted `Reach`. |
| Theorem 1 (Main separation & refutations) | `Five.loss`, `Five.prices`, `Five.separation`, `Five.exact_budget_failure`, `Five.counterexample`, `Five.refute_target`, `Five.refute_strong_target` | `Loss.lean`, `Result.lean` | $\pi_2(G) \le 388\cdot 2^{55} < 391\cdot 2^{55} < \pi(G, e_A+e_B)$, gap $\ge 3\cdot 2^{55}+1$, exact-budget witness, both universal negations. |

## Reproducible Build & Verification Commands

From the archive root:

```sh
python3 verify.py --paper V
python3 results/target-counterexample/verify.py
python3 build_papers.py --paper V
```
