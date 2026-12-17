# Counterexamples to Graham’s pebbling conjecture

[Manuscript](paper/main.pdf) · [LaTeX](paper/main.tex) · [References](paper/refs.bib) · [Verification guide](README.md)

The two main results below have formal proofs in core Lean 4.34.1. Both appendices also have Lean proofs.

## Statement

Write $\pi_k(G,r)$ for the number of pebbles that guarantees delivery of $k$ pebbles together at $r$, and $\pi_k(G)$ for the maximum over roots. Write $\pi(G)=\pi_1(G)$.

For every positive integer $N$ and nonnegative integer $R$, there is a connected bipartite graph $J$ with a root $r$ such that $\pi_k(J,r)=\pi_k(J)=k\pi(J)$ for every positive $k$. For every positive pair $s,t$ with $st\le N$,

$$
\pi_{st}(J\square J,(r,r))>\pi_s(J)\pi_t(J)+R.
$$

The graph is chosen for the range and margin. The starting configuration may vary with the pair. Every occupied site can have at least three pebbles. The case $s=t=1$ gives counterexamples to the ordinary product inequality with arbitrarily large additive excess.

## Proof guide

1. Sections 2–3 construct a bipartite word graph and prove its exact single-factor price. This step controls every target.
2. Sections 4–5 place the product configuration and use a cut and integer move counts to exclude every successful play at the chosen target.
3. Section 6 changes the reserve for a prescribed number of simultaneous deliveries. It controls all pairs in the stated range.
4. Appendix A treats asymmetric products with many starting sites. Appendix B studies a real-move relaxation with two constraints.

## Formal statements

| Statement | Lean source and declaration |
|---|---|
| Ordinary counterexample | [Main.lean](lean/Main.lean) · `BipartiteSquare.refutes_universal_graham` |
| Identical bipartite factors | [Main.lean](lean/Main.lean) · `BipartiteSquare.refutes_universal_graham_square_bipartite` |
| Uniform finite demand range | [FixedDemands.lean](lean/FixedDemands.lean) · `BipartiteSquare.Many.simultaneous_range` |
| Example with both demands two | [CheckAll.lean](lean/CheckAll.lean) · `concrete_s2_t2_bound` |

Read [the graph and move definitions](lean/Model.lean) and [the simultaneous delivery definition](lean/FixedLoss.lean) before comparing the theorem statements. For the numbered product conjectures see [the published definitions and statements](https://glennhurlbert.github.io/Papers/GOGPCpub.pdf#page=3).

The [extended checks](lean/CheckAllA.lean) cover the prescribed-demand formulations, [many-origin construction](lean/AppendixA_ManyOrigin.lean) and [real relaxation](lean/AppendixB_RealRelaxation.lean). The original 22 reports are retained alongside the expanded checks.

From the collection root, run `python3 verify.py --paper A` to check the Lean declarations and their imports. Run `python3 build_papers.py --paper A` for a temporary manuscript build.
