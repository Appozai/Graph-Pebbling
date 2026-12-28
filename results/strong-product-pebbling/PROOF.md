# Paper I — Proof Guide & Theorem-to-Source Map

**Manuscript:** *Strong-Product Pebbling with a Tree or a Short Factor* (`main.tex`, `main.pdf`).  
**Formal sources:** `lean/` (124 Core Lean 4.34.1 modules, zero Mathlib; `PaperIAudit.lean` audits 80 headline declarations across all 123 imported modules; plus `verify.py` for independent combinatorial witness checks).

## Theorem-to-Lean Map

| Manuscript Item | Formal Declaration(s) | Primary Source (`lean/`) | Key Hypotheses & Scope |
|---|---|---|---|
| Theorem 1 (AHK 4.4 refutation & exact price 20) | `Prepub.broom_upper`, `Prepub.edge_upper`, `Prepub.loss`, `Prepub.refutes_AHK44`, `Prepub.Twin.exact_twenty` | `StrongProduct.lean`, `StrongPrice.lean` | $T_6$ (6 vertices), $K_2$ (2 vertices): $\pi(T_6)=17$, $\pi(K_2)=2$, AHK 4.4 bound $=19$ (variant $=17$), $\pi(K_2\boxtimes T_6)=20$. |
| Lemma 2 (Quota certificates) | `Prepub.Tree.certificate_iff`, `Prepub.Tree.ordinary_iff` | `TreeQuota.lean`, `TreeCertificate.lean`, `TreePlain.lean` | Finite connected rooted tree $T$ ($\lvert T\rvert\ge 2$), $i\in\{0,1\}$, $t\ge 0$. Exact iff characterization of failure. |
| Theorem 3 (Exact $T\boxtimes K_2$ formula) | `Prepub.Tree.to_plain`, `Prepub.Tree.exact`, `Prepub.Tree.increments` | `TreeTransfer.lean`, `TreePrice.lean` | $\lvert T\rvert\ge 2$, any root $r$, either copy $i$, any $t\ge 1$: $\pi_t(T\boxtimes K_2,(r,i))=\pi_t(T,r)+L_r+1$. |
| Corollary 4 (Unbounded spider excess) | `Prepub.Tree.Spider.price_lower`, `Prepub.Tree.Spider.product_lower`, `Prepub.Tree.Spider.arbitrary_gap`, `Prepub.Tree.Spider.beyond_conjecture` | `TreeSpider.lean`, `TreeGap.lean` | $S_{m,3}$ ($3m+1$ vertices): $\pi(S_{m,3})\ge 7m+1$, $\pi_t(S_{m,3}\boxtimes K_2)\ge \pi_t(S_{m,3})+m$. |
| Theorem 5 (Fibre projection & cliques) | `Prepub.Fibre.upper`, `Prepub.Fibre.strong_bound`, `Prepub.Fibre.clique_all`, `Prepub.Fibre.clique_product`, `Prepub.Fibre.class_zero` | `FibreProjection.lean`, `FibrePrice.lean` | $G$ connected, $\lvert G\rvert\ge 2$, $t\ge 1$: $\pi_t(P,(r,s(r)))\le \pi_t(G,r)+g(h-1)$; clique corollary $\le h\pi_t(G)$; Class 0 preservation. |
| Theorem 6(a) (Triple intersection) | `Prepub.Diagonal.rooted`, `Prepub.Diagonal.rooted_product`, `Prepub.Diagonal.product`, `Prepub.Diagonal.weak`, `Prepub.Diagonal.class_zero`, `Prepub.Diagonal.stacked`, `Prepub.Diagonal.global_stacked`, `Prepub.Diagonal.necessary` | `DiagonalBound.lean`, `DiagonalStack.lean`, `DiagonalLimit.lean` | $\forall x,y,\,N_G[x]\cap N_G[y]\cap N_G[r]\ne\varnothing$; arbitrary connected $H$; stacked requires $\lvert G\rvert,\lvert H\rvert\ge 2$ and $a,b\ge 1$. |
| Theorem 6(b) (Both $\operatorname{diam}\le 2$) | `Prepub.Diagonal.small_diameter` | `DiagonalTwo.lean` | Connected $G,H$, $\lvert G\rvert,\lvert H\rvert\ge 2$, $\operatorname{diam}(G),\operatorname{diam}(H)\le 2$: $\pi=\pi(r,s)=\lvert G\rvert\,\lvert H\rvert$. |
| Theorem 7 (One-short-factor bound) | `Prepub.GateRow.price`, `Prepub.GateRow.one_side`, `Prepub.GateRow.rooted`, `Prepub.GateRow.global_order`, `Prepub.GateRow.product`, `Prepub.GateRow.necessary` | `GateRowPrice.lean` | $\operatorname{ecc}_G(r)\le 2$ (global: $\operatorname{diam}\le 2$). Class 0 corollary requires $\lvert H\rvert\ge 2$. |
| Lemma 8 & Eq. (5) (Weighted gate covers) | `Prepub.GateRow.strategy_price`, `Prepub.GateRow.strategy_product`, `Prepub.GateRow.exclusions`, `Prepub.GateSharp.sum_weighted_bounds`, `Prepub.GateSharp.weighted_cover_price` | `GateWeights.lean`, `GateEstimate.lean`, `GateCoverPrice.lean`, `GateCoverSharp.lean` | Connected $G,H$, $\lvert H\rvert\ge 2$; rescues $(\pi(H,s)-\lvert H\rvert)K$. |
| Theorem 9 (Eccentricity-3 gate covers) | `Prepub.GateSharp.ecc_three_weighted_cover`, `ecc_three_strong_product_order_5_3`, `ecc_three_strong_product_5_3`, `ecc_three_strong_product_high_ratio`, `diam_three_strong_product_global_5_3`, `diam_three_strong_product_global_high_ratio`, `double_gate_ecc_three_cert`, `double_gate_ecc_three_strong_product`, `double_gate_diam_three_global` | `GateCoverSharp.lean` | Universal $<5/3$ (global $\le 5/3$); exact under $3\lvert H\rvert\le\pi(H,s)$ ($\lvert H\rvert\ge 2$) or double-gate map on $L_2(r)$. |
| Theorem 10 (Star-forest compression) | `Prepub.StrongDom.exists_dominating_forest`, `strong_star_affine_bound`, `strong_domination_rooted`, `strong_non_class0_7_4`, `strong_both_non_class0_11_8`, `strong_high_ratio_5_3`, `strong_exact_of_affine_slack`, `strong_global_non_class0_7_4`, `strong_global_exact_of_affine_slack` | `StrongDomination.lean` | Diameter-free; $7/4$ requires $2\lvert V\rvert\le\pi$ (one factor), $11/8$ requires both, $5/3$ requires $3\lvert V\rvert\le\pi$ (one factor). |
| Section 5 table (Affine envelopes) | `Prepub.StrongSharp.diam_three_strong_product_5_4_rooted`, `_global`, `_exact_5_4_rooted`, `_exact_5_4_global`, `_3_2`, `_7_4`, `_uniform_39_20`, `ecc_three_two_conn_strong_rooted`, `_exact`, `_7_4`, `strong_shared_exact`, `strong_shared_linear` | `StrongProductSharp.lean` | $5/4$ retains $+32\pi(G)-28$ after $\times 4$; exact under $5\lvert H\rvert+32\le 4\pi(H)$; `Shared` exact under $\lvert H\rvert+6\le\pi(H)$. |
| Theorem 11 (Universal gate-cover barrier) | `Prepub.GateRow.limit_cost`, `Prepub.WeightBarrier.gateCert_ecc_price_lower`, `no_class_zero_gateCert_of_deg_lt_pow`, `odd_graph_gateCert_price_lower`, `odd_graph_no_class_zero_gateCert` | `GateCoverLimit.lean`, `WeightFunctionBarrier.lean` | $\operatorname{dist}(x,r)\ge d+2 \Rightarrow \lvert G\rvert+2^d\le p+\lvert N_G[r]\rvert$; Odd graphs $K(2k+1,k)$ for $k\ge 5$. The bound $\pi(Q_5)=32$ is cited from Chung (1989) (formalized in Paper E). |
| Theorem 12 ($G_{10}$ obstruction) | `Prepub.GateSharp.G10_diam3_two_connected`, `G10_diam3_diam_three`, `G10_diam3_dual`, `G10_diam3_cert_ge_13`, `G10_diam3_no_cert_of_le_12`, `Prepub.Returned.g10_all`, `g10_exact`, `g10_gap` | `G10Diam3Refutation.lean`, `G10Complete.lean` | 10 vertices, 17 edges, 2-connected, Hamiltonian, exact diameter 3; all 10 roots $\le 12$, $\pi(G_{10},0)=\pi(G_{10})=12$, $\mathrm{Cert}(G_{10},0,p)\Rightarrow p\ge 13$. |

## Reproducible Build & Verification Commands

From the archive root:

```sh
python3 verify.py --paper I
python3 results/strong-product-pebbling/verify.py
python3 build_papers.py --paper I
```
