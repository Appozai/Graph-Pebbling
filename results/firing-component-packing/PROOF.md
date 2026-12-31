# Paper T — Proof & Verification Map

**Title:** Firing-Component Packing, Fibre Delivery, and Sufficient Root-Wedge Gluing  
**Author:** Sulaiman Appozai (`appozai@proton.me`)  
**Toolchain:** Lean `4.37.1` + Mathlib `v4.37.1` (pinned in `package/lean-toolchain` and `package/lake-manifest.json`), targeted imports only (no wholesale `import Mathlib`).

## Scope & Open Status

- **Unrestricted general root-wedge gluing remains OPEN.** Every gluing claim in Paper T explicitly states its sufficient hypothesis (tree piece-incidence graph, $q > h$ with sufficient surplus or arm count, $\delta(H)\ge 2$ with $q \ge 2h-5$, general $q \ge 2h-3$, or universal root).
- **Empty-row $+|U|$ caveat:** In empty-row slack comparisons on Class 0 partners ($q = h$), the occupied shared-stock term $+\lvert U\rvert$ is preserved explicitly ($Z_0 + \sum \Delta_i = O_0 - 1 + \lvert U\rvert$). Dropping $+\lvert U\rvert$ requires an independent proof that $U = 0$.
- **Unconditional pyramid bounds:** Corollary 12 (`49 / 35 / 25`) is self-contained using the directly proved lower bound $\delta_X(a)\ge\nu(J)$ (exact equality $\delta_X(a)=\nu(J)$ is cited from Paper R2, Theorem 7(1)); sharper price-4 pyramid bounds are outside the scope of this paper.
- **Background citations:** Results from published Paper D (notably `thm_signed_transfer_duality`, `thm_mu_odd_star_lift`, and `thm_mu_odd_Kn_lift`) and Paper E (positive-product baselines and cut-vertex clique/square assemblies) are cited directly rather than re-proved.

## Theorem-to-Lean Audit Map

| Paper T Result | Status | Lean Module / Declaration |
|---|---|---|
| First-departure & outside-padding principles | Lean 4.37.1 + Mathlib | `PebblingCore`: `first_departure_principle`, `avoider_of_first_departure`, `outside_padding_avoider`, `outside_padding_avoider_le_one`, `pad_unreachable_avoider`, `mass_add_unreachable_le`, `card_le_rooted_pebbling` |
| Theorem 1 (Exact firing-component packing & Class 0 iff) | Lean 4.37.1 + Mathlib | `FiringPacking`: `packing_upper_bound`, `packing_lower_bound`, `exact_packing_formula`, `class0_iff_firing_packing` |
| Remark 2 (Live-complex additivity) | Written + engine in Lean | First-departure engine in `PebblingCore` |
| Corollary 3 (Product surplus identity) | Lean 4.37.1 + Mathlib | `FiringPacking`: `product_surplus_identity` |
| Lemma 4 (Factor-slice bound) | Written proof | Self-contained outside-padding argument in Section 2 |
| Theorem 5 (Factor charging) | Corollary in Lean; lifting written | `BoundedInterfaces`: `uncolored_excess_gt_product` |
| Lemma 6 (Overweight local structure) | Lean (counting bound) + written | `BoundedInterfaces`: `overweight_structure_bound` |
| Lemma 7 (Extraction admissible price) | Lean 4.37.1 + Mathlib | `RootWedgeSurplus`: `extraction_admissible`, `self_price_admissible` |
| Theorem 8 (Two directional product bounds) | Lean 4.37.1 + Mathlib | `RootWedgeSurplus`: `directional_product_arith`, `boxed_implies_directional`, `directional_product_bound` |
| Theorem 9 (Root-wedge prices & convolution) | Algebraic Lean + written + Python | `RootWedgeSurplus`: `wedge_surplus_sum`, `wedge_price_admissible`; `verify.py` checks $F_W(k)$ on $K_2\vee K_2$, $K_2\vee K_3$ |
| Corollary 10 (Sufficient arm-count gluing, $q > h$) | Arithmetic Lean + written | `RootWedgeSurplus`: `equal_price_arm_count_gluing`, `arbitrary_price_arm_gluing`, `board_specific_refinement` |
| Theorem 11 (First-gate localization) | Case split in Lean + written | `BoundedInterfaces`: `first_gate_size_bound`, `minimal_gate_at_most_two` |
| Corollary 12 (Unconditional pyramids: `49 / 35 / 25`) | Arithmetic Lean + written + Python | `RootWedgeSurplus`: `pyramid_bounds_cor6_1`; `verify.py` checks Table 1 (`6,7,6,8,7,6`) |
| Theorem 13 (Fibre Delivery Alternative) | Lean 4.37.1 + Mathlib + Python | `FibreDeliveryExact`: `fibre_delivery_alternative`; `verify.py` checks $C_3,C_4,C_5$, diamond |
| Theorem 14 (Min-deg-2 gluing, $q \ge 2h-5$, cycle bouquets) | Numeric Lean + written (graph gluing & (c)) | `FibreDeliveryAndGluing`: `indispensable_arm_mindeg2_single`, `indispensable_arms_mindeg2_sum`, `gluing_threshold_mindeg2`, `cycle_threshold_arith`, `cycle_seven_avoider_mass8` (c cites Herscovici 2003) |
| Corollary 15 (Sparse target-fibre bound $\lvert U\rvert\le h-3$) | Numeric Lean + written | `FibreDeliveryAndGluing`: `sparse_target_fibre_bound` |
| Proposition 16 (General arm bound & universal root) | Numeric Lean + written | `FibreDeliveryAndGluing`: `indispensable_arm_general_single`, `indispensable_arms_general_sum`, `gluing_threshold_general`, `universal_root_gluing_bound` |
| Theorem 17 (Forest & cyclic shared-fibre bounds) | Accounting Lean + written (cyclic Class 0 caveat noted) | `BoundedInterfaces`: `forest_gluing_binary`, `forest_gluing_multi`, `cyclic_gluing_bound` |
| Lemma 18 (Empty-row $+\lvert U\rvert$ & allocated-row identities) | Lean 4.37.1 + Mathlib (signed over $\mathbb{Z}$; $d_i\ge 0$ needs arm bounds) | `FibreDeliveryAndGluing`: `empty_row_slack_identity`, `allocated_row_identity` |
| Proposition 19 ($P_3$ transfer & $P_3\square P_3$ obstruction) | Nonneg formula, witness & const arith in Lean; signed proof written; $E_1,E_2$ & $0..4$ in Python | `BoundedInterfaces`: `p3_nonneg_iff`, `witness_mass`, `witness_avoids_root`, `scalar_credit_obstruction_arith` |
| Remark 20 (One-far-vertex & vacuous $C_4$ profile) | Arithmetic implications Lean + written derivation | `BoundedInterfaces`: `one_far_forces_tight`, `one_far_excludes_three_arms`, `one_far_deg_cost_bound`, `c4_residual_profile` |
| Lemma 21 (Geodesic pooling & parity lift) | Lean 4.37.1 + Mathlib | `FibreDeliveryAndGluing`: `geodesic_pooling_threshold`, `pooling_parity_lift` |

## Reproduction

```bash
# 1. Standalone Python verification (must pass without -O, reject with -O)
python3 package/verify.py
python3 -O package/verify.py   # exits non-zero

# 2. Lean 4.37.1 + Mathlib v4.37.1 compilation & kernel check (requires pinned Mathlib build)
(cd package && lake build PaperTAudit && lake env lean src/PaperTAudit.lean)

# 3. PDF build (from the paper directory, with standard TeX Live / pdflatex + bibtex)
pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
```
