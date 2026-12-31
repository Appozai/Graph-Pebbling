# Proof map — Independent Product Bounds for Graphs Failing Two-Pebbling

This proof map links every theorem and lemma in `main.tex` to its exact verification method: Lean 4.37.1 (`package/src/`), pure-integer Python (`package/verify.py`), or self-contained written proof.

## Lean 4.37.1 + Mathlib v4.37.1 modules (`package/src/`)

Toolchain: `leanprover/lean4:v4.37.1`, Mathlib `v4.37.1` (`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`). Zero `sorry`, zero custom axioms, zero `native_decide`. Kernel replay via `lake env leanchecker PaperSAudit`; axioms restricted to `{propext, Classical.choice, Quot.sound}`.

| Module | Key declarations | Paper reference |
|---|---|---|
| `Core.lean` | `two_mul_ceilHalfMass_eq`, `oddScore_le_supportScore`, `moves_floorHalfMass_le`, `step_floorHalfMass_zero_loss_iff`, `stdTPP_implies_oddTPP`, `std2PP_implies_odd2PP`, `strongStd2PP_implies_strongOdd2PP`, `odd_peeling_step`, `std_peeling_step`, `odd_34_implies_all_ge_3`, `odd_2pp_implies_all_even`, `strongOdd2PP_of_odd2PP_and_odd3PP`, `not_delivers_all_ones_off_root`, `card_le_of_solvesPrice`, `delivers_cross_k2`, `delivers_cart_pair_both` | Def. 1, Lemma 5 |
| `TreesAndHealing.lean` | `RTree.all_leaves_tree_identity`, `RTree.branch1_drop_ge`, `RTree.branch2_price_eq`, `RTree.strong2pp_tree_induction_step`, `strongOdd2PP_k2_price`, `strongOdd2PP_cartProd_K2`, `to2pp_singleton`, `to2pp_cartProd_K2`, `to2pp_mono_spanning`, `wedge_so2pp_arith`, `strongOdd2PP_of_pair_collapse` | Thm. 7(a)–(b),(d) (path-list & scalar arith. lemmas only), Thm. 8, Thm. 9 |
| `ReductionsAndFamilies.lean` | `step_pairMass_le`, `moves_pairMass_le`, `pairMass_barrier`, `pzl2pp_implies_k2_price'`, `testS_amplification`, `testD_amp_arith`, `twoGate_capacity_bound`, `mark_edge_allowance`, `mark_square_slack_k0`, `mark_square_slack_kpos`, `blowupProj_mass_loss`, `blowupProj_oddScore_loss`, `blowupProj_sim_moves`, `blowupProj_delivers_nonclique`, `blowup_solvesPrice_nonclique`, `blowup_oddTPP_nonclique`, `s2pd_iff`, `positive_alpha_singleton_slack`, `radius2_dense_class0_bound` | Lemma 6, Thm. 3(b), Sec. 6.1, Sec. 6.3 |
| `PaperSAudit.lean` | `#print axioms` audit over 46 selected exported declarations | Verification receipt |

## Standalone Python verifier (`package/verify.py`)

Pure Python 3 standard library, integer arithmetic only, single-threaded, assertions mandatory (`python3 -O verify.py` exits nonzero).

| Section | What is independently checked | Paper reference |
|---|---|---|
| Section 1 | Connectivity, pairwise non-isomorphism, exact Class-0 prices ($\pi=8$ across all $176$ roots), exact $24$ odd-2PP and $144$ support-count 2PP exceptions, $2{,}880/2{,}880$ one-step zero-loss `PZL-2PP` prism pairs, explicit 10-move `M3` replay on $L_{13}\square K_2$, and $L_{13}\cong$ ID 3 | Thm. 3(a), Table 1 |
| Section 2 | Exhaustive $t=1$ odd-2PP healing on $L_{11}^{\mathrm{crit}}\square K_2$ ($1{,}138$ symmetry-reduced $X$, $100{,}791$ tested boards: $100{,}789$ of score $17$ and $2$ of score $18$), $\mathcal{P}_9$ classification ($304$ $0$-losing $X$, $5{,}715$ pairs, exact $7$ pieces), and $28/28$ replayed pair-collapse witnesses on both $L_{11}^{\mathrm{crit}}\square K_2$ and $L_{13}\square K_2$ | Thm. 2(b)–(c) |
| Section 3 | Exhaustive $C_5$ Stage-2 tables ($10$ minimal pieces, $28$ nonzero losing $L$, $141$ $h_0=1$ configs, max reach-slack surplus $\lvert T\rvert-\sigma(P)-\sigma(L_y)-\sigma(L_b)=1$, unique $L_b=(0,0,1,1,0)$, unique $T=\{2,3\}$ after strict-extension filtering; $42$ tuples over $9$ pairs before filtering), Case A automaton ($104$ states, max depth $4$), Case B joint automaton ($343$ states, max depth $7$) | Thm. 4(b), Sec. 6.2 |
| Section 4 | Private square-block inequalities for arbitrary dyadic slopes and harvests ($10$ bases, $22$ rays, $10{,}240$ base checks, $22{,}528$ directional checks) | Thm. 4(a), Sec. 6.1 |
| Section 5 | Exact all-root prices of $L_{11}^{\mathrm{crit}}$ (`[8,10,8,10,8,10,8,8]`) and $L_{13}$ (`[8,8,8,8,8,8,8,8]`), plus explicit forward-replayed wins on $Q_3$ ($63$ moves at mass $64$), $C_4$ ($20$ moves at mass $32$), and $C_5$ ($26$ moves at mass $40$) products | Thm. 2(c), Thm. 4(a)–(b) |
| Section 6 | Exact single-factor all-root prices of the separate 8-vertex, 10-edge graph $L_{10}$ (`[10,10,10,16,8,16,10,10]`, global $\pi(L_{10})=16$) | Sec. 7 |

## Written-proof clauses (not yet formalized end-to-end in Lean)

- Exact rooted-tree graph-level isomorphism connecting `RTree` path partitions to `SimpleGraph` trees, the partition transformations and graph-level pruning arguments of Thm. 7(a)–(b) (Lean formalizes only the path-list and scalar arithmetic lemmas `all_leaves_tree_identity`, `branch1_drop_ge`, `branch2_price_eq`, and `strong2pp_tree_induction_step`), leaf-collapse harvest preservation (Thm. 7(c)), and the case-analysis induction closing $L_{11}^{\mathrm{crit}}\square T$ and $L_{13}\square T$ (Thm. 2(a)).
- Graph-level wedge-sum composition of the strengthened reachable triple invariant `(T-O2PP^+)` (where clause `(III^+)` requires `D ⇝ B'_b(D) ⊗ e_b` by legal moves in `G × H` allowing unused pebbles outside `G × {b}`; its arithmetic core `wedge_so2pp_arith` is formalized in Lean).
- Local square-clique capacity, edge allowance, and square-slack inequalities (its scalar inequalities are formalized in Lean; the local square certificate is verified in `verify.py` Section 4; a full end-to-end all-root global charge-gluing induction is not yet proved here, so Theorem 4(a) is stated conditionally on that induction).
- $\Psi$-potential parity argument showing the $\binom{m+3}{4}$ exact odd-2PP exceptions of $L_{13}[K_m]$ and clique-root cases of Thm. 3(b).
- Note that the 22 eight-vertex Class-0 non-2PP graphs are verified as a *listed* pairwise non-isomorphic collection, not claimed here as an exhaustive census of all $11{,}117$ connected $8$-vertex graphs.
- Note that for $L_{10}\square L_{10}$, the roots in $\{(3,3),(3,5),(5,3),(5,5)\}$ satisfy $\pi(L_{10}\square L_{10},r)=256$ (matching the global price $256$ established in published Paper E's released Lean supplement `PaperE_PositiveProducts_Part1.lean` via `thm_L10_powers` and `thm_L10_sq_256`, and the distance-$8$ lower bound), whereas the exact unrestricted price at root $(0,0)$ remains open.
