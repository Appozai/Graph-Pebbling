# Rooted pebbling on products of clique and square assemblies

[PDF](main.pdf) · [TeX](main.tex) · [Checked statements](lean/CheckAllE.lean) · [All seven papers](../../README.md)

For a rooted assembly the capacity at zero harvest plus one gives the rooted price. First inspect [the assembly definitions](lean/PaperE_BlockAssemblies.lean) and `blockTree_exact_price`. Theorem `thm_block_transfer_TheoremA` requires an upper price and two tests on the partner. Theorem `thm_block_tests_TheoremB` verifies the tests on rooted clique and square assemblies. The [arithmetic certificate](lean/PaperE_SquareCert.lean) treats arbitrary dyadic slopes.

The product declaration `thm_clique_c4_product` uses two rooted representations. The text explains how to orient the block incidence tree from an arbitrary target and then take maxima. The paper concerns single-vertex attachments. It does not cover arbitrary overlaps.

## Reproduction

From the collection root, run `python3 verify.py --paper E` to check the Lean declarations and their imports. Run `python3 build_papers.py --paper E` for a temporary manuscript build.
