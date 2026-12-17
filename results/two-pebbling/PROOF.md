# Two-pebbling failures in a 3-connected Class 0 graph

[PDF](main.pdf) · [TeX](main.tex) · [Checked statements](lean/CheckAllD.lean) · [All seven papers](../../README.md)

The [finite graph proof](lean/PaperD_G16.lean) checks that all seven target representatives have one-pebble price 16. The declaration `g16_global_class0` transports the bounds to all vertices. A configuration with 19 pebbles on vertex 15 and a singleton at every vertex from 8 to 14 has mass 26, support eight and eight odd piles. Theorem `thm_g16_refutes_odd2pp_and_2pp` proves it cannot deliver two at vertex zero.

The [layered family](lean/PaperD_LambdaFamily.lean) has a different scope. Read `thm_lambda_single_delivery_bound` and `thm_lambda_high_conn_odd2pp_failure` for the delivery threshold and the constant-width construction at a specified root. This family does not establish the all-target price for arbitrarily large connectivity. The accompanying formal files supply the case proofs invoked in the article.

## Reproduction

From the collection root, run `python3 verify.py --paper D` to check the Lean declarations and their imports. Run `python3 build_papers.py --paper D` for a temporary manuscript build.
