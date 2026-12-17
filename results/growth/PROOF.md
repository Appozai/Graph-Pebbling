# Large increments in the t-pebbling number

[PDF](main.pdf) · [TeX](main.tex) · [Checked statements](lean/CheckAllC.lean) · [All seven papers](../../README.md)

For $k\ge2$ the graph $T_k$ has $4k+2$ vertices and diameter four. For $t=\lfloor3k/5\rfloor+1$ the bounds are $\pi(T_k)\le5k+151$ and $\pi_t(T_k)\ge15k+1$. At $k=400$, $6001>2151+240\cdot16$. Summing the first 240 consecutive increases shows that one must exceed 16.

Read the [construction and bounds](lean/PaperC_Tk.lean) and [arithmetic lemmas](lean/DemandArithmetic.lean). The declarations `refutes_HHH_Conj_3_6` and `refutes_HHH_Conj_3_7` state the two consequences. The unbounded excess varies the graph.

## Reproduction

From the collection root, run `python3 verify.py --paper C` to check the Lean declarations and their imports. Run `python3 build_papers.py --paper C` for a temporary manuscript build.
