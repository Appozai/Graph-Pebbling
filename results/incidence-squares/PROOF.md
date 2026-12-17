# Cartesian squares violating Graham’s pebbling inequality

[Manuscript](main.pdf) · [LaTeX](main.tex) · [References](references.bib) · [Verification guide](README.md)

The core incidence theorem and square constructions have Lean proofs. The manuscript and the supplementary semantic checks describe the precise scope.

## Statement

For every integer $n\ge48$ the construction gives a connected graph $J_n$ with diameter $6n-1$ and $\pi(J_n)=2^{6n-1}$. Its Cartesian square satisfies

$$
\pi(J_n\square J_n)-\pi(J_n)^2
\ge \sum_{i=1}^{n}\lfloor n/i\rfloor-4(n+1)>0.
$$

Here $n$ counts arms of the construction. The graph has many more than $n$ vertices. There are also explicit examples with diameters 255 and 199. These parameters describe this construction and do not establish a minimum counterexample diameter.

## Proof guide

1. Define the incidence system and the two endpoints. Track which marked pairs can contribute during any legal play on the square.
2. Prove the lower bound on the square using this invariant and the exact one-factor price using an all-target argument.
3. Use marked pairs satisfying $ij\le n$ to obtain the divisor sum. The compact example uses a separate mask count.

## Formal statements

In [IncidenceSquare.lean](verification/IncidenceSquare.lean), the principal declarations in namespace `IncidenceSquare` are

- `FactorSystem.general_weighted_incidence_square_disproof`
- `graham_disproved_on_J48_square`
- `uniform_family_disproof_all_ge_48`
- `unbounded_additive_gap_square_disproof`
- `graham_disproved_on_J48_compact`

[SemanticBridge.lean](verification/SemanticBridge.lean) checks auxiliary statements. [Further results](verification/PaperB_Complete.lean) and [their exact statements](verification/CheckAllB.lean) cover the asymptotic estimates, numerical table and weighted example. A lower bound on a ratio tending to one does not establish the same limit for the ratio itself.

From the collection root, run `python3 verify.py --paper B` to check the Lean declarations and their imports. Run `python3 build_papers.py --paper B` for a temporary manuscript build.
