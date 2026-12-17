# The pebbling number of the odd graph K(7,3)

[PDF](main.pdf) · [TeX](main.tex) · [Checked statements](lean/CheckAllG.lean) · [All seven papers](../../README.md)

In the graph on triples from a seven-element set, edges join disjoint triples. Placing one pebble on each nontarget vertex proves the lower bound 35. The upper bound uses four weighted trees whose last layer is selected using the configuration, then a routing argument on the remaining edges.

The [formal proof](lean/PaperG_K73.lean) gives `K73_pi_eq_35`. Its scope is this particular graph. The manuscript cites the earlier bounds and explains how the tree strategy is modified.

## Reproduction

From the collection root, run `python3 verify.py --paper G` to check the Lean declarations and their imports. Run `python3 build_papers.py --paper G` for a temporary manuscript build.
