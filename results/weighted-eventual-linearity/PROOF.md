# Proof Summary: Explicit Eventual Linearity in Edge-Weighted Graph Pebbling

## Scope

Let $G = (V, E)$ be a finite nonempty connected simple graph of order $n = |V| \ge 1$ with symmetric integer edge weights $a_{uv} = a_{vu} \ge 2$ on every edge $uv \in E$. For a fixed target $y \in V$, let $c_y(v)$ denote the minimum multiplicative product of edge weights along a walk from $v$ to $y$ ($c_y(y) = 1$), put $R_y = \max_v c_y(v)$, and put $R = \max_y R_y$.

Set $M = n^2$, $A = n(M + 1) = n(n^2 + 1)$, $T_y = A + n(R_y - 1)$, and $T = A + n(R - 1)$.

## Proof Architecture and Audit Status

All steps below are verified in Lean 4.37.1 with Mathlib v4.37.1 (zero `sorry`, zero custom axioms, zero `native_decide`):

1. **`WeightedGraph.lean` — Foundations, Potential, Price Window, and Single-Pebble Drop.**
   - Symmetric `WeightedGraph V` over `SimpleGraph V` with `conn : graph.Connected` and `wt_ge_two : ∀ u v, graph.Adj u v → 2 ≤ wt u v`.
   - Single-pebble drop lemma (`delivers_sub_one_of_add_unit`): ghost-pebble induction on play length (as a written observation this holds for arbitrary nonnegative integer edge tolls on loopless graphs; `WeightedGraph.lean` specializes to connected graphs with every edge toll `≥ 2`).
   - Minimum multiplicative walk cost (`cost`), cleared-denominator integer potential $\Phi_y(B) = \sum_v B(v)(L / c_y(v))$ where $L = \prod_v c_y(v)$, yielding monotonicity (`step_pot_le`, `reachable_pot_le`), maximum delivery `mu`, reserve bound $|B| \le R_y \mu_y(B) + n(R_y - 1)$, and price window $tR_y \le \pi_t(G, a, y) \le tR_y + n(R_y - 1)$.

2. **`WeightedTable.lean` — Acyclic Move-Table Equivalence and Coordinate Periodicity.**
   - Move-table equivalence (`exists_acyclic_table`, `solves_of_acyclic_pays`): minimizing total moves eliminates shortest simple directed cycles (slack rises by $a_{uv} - 1 \ge 1$ per cycle vertex); any nonzero finite acyclic table has a vertex with $O_u > 0, I_u = 0$ by pigeonhole.
   - Support width bound (`card_add_width_le_sq`): $n + \mathrm{width}(F) \le n + n(n-1) = n^2$ (note this holds for $n = 1$ as well).
   - Natural-number ceiling identities (`ceilDiv_ceilDiv`, `mul_ceilDiv_sub_one_lt`, `lt_ceilDiv_iff`).
   - Coordinate periodicity (`mu_add_cost_eq`, `mu_add_mul_cost_eq`): rounded available paths with inductive slack bound, $w_y = 0$, $w_x \ge 1$, vertex and edge inequalities summing to cancel weighted flow $\sum_u w_u I_u$, yielding $P(x) + n \le n^2 q$, contradicting $P(x) \ge (n^2 + 1) q$.

3. **`WeightedOnset.lean` — Finite Residual Formula and Main Theorems.**
   - Coordinatewise reduction (`reduceBoard`), residual bound (`mu_lt_Aparam_of_isResidual`), and exact finite residual formula (`piRoot_eq_finite_residual`) for all $t \ge A$.
   - Rooted explicit eventual linearity (`rooted_eventual_linear`) with offset bound $0 \le \gamma_y \le (n - 1)(R_y - 1)$ and persistent witness (`rooted_persistent_witness`) for all $t \ge T_y$.
   - Global explicit eventual linearity (`global_eventual_linear`) with offset bound $0 \le \gamma \le (n - 1)(R - 1)$ and persistent worst-root/source witness (`global_persistent_witness`) for all $t \ge T$.
   - One-vertex boundary case (`one_vertex_price`): $R = 1$, $T = 2$, $\pi_t = t$ for all $t \ge 0$.

4. **`PaperX2Examples.lean` — Formalized Small Weighted Graphs.**
   - `K1_summary`: $K_1$ has $R = 1, T = 2, \pi_t = t$.
   - `K2_piRoot_exact`, `K2_piGlob_exact`: weighted $K_2$ with weight $a \ge 2$ has $R = a$ and $\pi_t = at$ for all $t \ge 0$.
   - `K3Shortcut_cost_0_2`: in $K_3(2, 2, 5)$, the direct edge of weight $5$ is strictly suboptimal to the walk $0\text{--}1\text{--}2$ of weight $4$.
   - `P3_23_R_roots`: in $P_3(2, 3)$, center root $1$ has slope $3$ while endpoint roots $0, 2$ have slope $6$.

5. **`PaperX2Audit.lean` — Axiom Audit.**
   - Prints `#print axioms` for 29 selected exported declarations (including theorems and examples; additional helper exports such as `WeightedPebbling.Examples.K2_cost` are compiled and checked in the same library closure).
   - Standard axioms only: `{propext, Classical.choice, Quot.sound}`.

## Summary of Presentation Notes

- Single-pebble drop is proved by direct ghost-pebble induction on play length (in `WeightedGraph.lean` under `wt_ge_two`; the written observation extends to arbitrary nonnegative integer edge tolls on loopless graphs).
- Denominators in the potential argument are cleared using $L = \prod_v c_y(v)$, avoiding rational arithmetic entirely.
- Explicit offset upper bounds $0 \le \gamma_y \le (n - 1)(R_y - 1)$ and $0 \le \gamma \le (n - 1)(R - 1)$ and persistent worst-root/source losing-board witnesses are proved in both rooted and global theorems.
- The weighted bound $T = n(n^2+1) + n(R-1)$ is separate from Paper X's unweighted bound $3n^2$ (strictly smaller for $n \ge 3$), and weighted mixed demands lie outside the theorem statements.
- Weighted $K_2(a)$ has exact price $\pi_t = at$ (zero offset), whereas $P_3(2,3)$, $P_3(3,3)$, $K_3(2,2,2)$, and $K_3(2,3,4)$ exhibit strictly positive offsets when rooted at the center for the two $P_3$ examples (the global offsets of both $P_3$ examples vanish because an endpoint slope dominates; $K_3(2,3,4)$ has an all-$t \ge 1$ written proof in Section 5 showing $\pi_t(2) = 4t + 1 > 4t = \pi_t(0)$).
