# Counterexamples to Graham’s pebbling conjecture

[PDF](paper/main.pdf) · [TeX](paper/main.tex) · [Checked statements](lean/CheckAllA.lean) · [All seven papers](../../README.md) · [Proof guide](PROOF.md)

Bipartite squares, unbounded additive excess and prescribed demands.

From the collection root, run `python3 verify.py --paper A` to check the Lean declarations and their imports. Run `python3 build_papers.py --paper A` for a temporary manuscript build.

The local command `sh verify_all.sh --with-fault-test` checks the paper manifest, the formal development and a manuscript build. Add `--skip-pdf` to omit TeX. Keep the collection together for the shared verifier.
