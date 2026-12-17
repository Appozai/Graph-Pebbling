# Two targets in graphs of diameter at most two

[PDF](main.pdf) · [TeX](main.tex) · [Checked statements](lean/CheckAllF.lean) · [All seven papers](../../README.md)

For a finite connected graph of diameter at most two and any $a,b$, the joint demand $e_a+e_b$ has price at most $\pi_2(G)$. The equal-target case follows from the definition. The distinct-target proof compares deliveries from disjoint subconfigurations.

The [main proof](lean/PaperF_Diam2TwoTarget.lean) ends in `thm_diam2_two_target`. See also [the general bounds](lean/PaperF_Universal.lean) and [the splitting argument](../../core/Splitting.lean). The article makes no unrestricted claim for larger diameters or total demands.

## Reproduction

From the collection root, run `python3 verify.py --paper F` to check the Lean declarations and their imports. Run `python3 build_papers.py --paper F` for a temporary manuscript build.
