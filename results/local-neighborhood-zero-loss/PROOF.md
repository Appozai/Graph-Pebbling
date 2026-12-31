# Paper M2 — Proof Map and Verification Summary

Title: **Local Neighborhoods, All-Multiplicity Bounds, and Zero-Loss Transfers**  
Author: Sulaiman Appozai (`appozai@proton.me`)  
Toolchain: Lean `4.37.1` with Mathlib `v4.37.1` over `SimpleGraph` (zero `sorry`, zero custom `axiom`, zero `native_decide`, zero wholesale `import Mathlib`).

## Theorem-by-Theorem Mapping

| Paper Statement | Proof Status | Lean `4.37.1` Module & Declaration(s) | Written / Computational Support |
| --- | --- | --- | --- |
| Theorem 1 (Optimal affine-loss invariant) | Lean 4 + Mathlib (cheap-free at $p-1$) + Written | `AffineAndSupport.lean`: `optimal_affine_loss`, `affine_bound_of_cheapFree_mass_le` | Arbitrary optimal-$L$ maximum written in `main.tex` §2 |
| Theorem 2 (All-$t$ affine bound for $\le 5$ nonneighbors; unique-gate ecc-2 extension) | Lean 4 + Mathlib (ecc $\le 2$, slope 4) + Written (ecc $\ge 3$) | `Ecc2PrismsAndPi2.lean`: `ecc2_unique_gate_affine`, `five_nonneighbors_ecc2_affine` | Written path-partition & saturation proof for ecc $\ge 3$ in `main.tex` §2; 8-vertex 5-nonneighbor odd-2PP failure contrast checked in `package/verify.py` |
| Theorem 3 (Rooted 2PP $\implies$ support-score $t$-PP for all $t \ge 2$) | Lean 4 + Mathlib | `AffineAndSupport.lean`: `twoPP_implies_tPP`, `twoPP_implies_tPP_ceilMass` | Full 6-line inductive proof in `main.tex` §2 |
| Theorem 4 (Universal piece-excess bound $\lvert P\rvert - \lvert R_G(P)\rvert \le \pi(G, a) - \lvert V\rvert$) | Lean 4 + Mathlib | `AffineAndSupport.lean`: `universal_piece_excess` | Full proof in `main.tex` §2 |
| Lemma 5 (Exact all-odd substock extraction IFF) | Lean 4 + Mathlib | `AffineAndSupport.lean`: `all_odd_extraction_iff` | Full proof in `main.tex` §2 |
| Theorem 6(1) (Exact subset $\Phi$-conservation law) | Lean 4 + Mathlib | `PhiAndBallLift.lean`: `phi_conservation_law` | Full proof in `main.tex` §3 |
| Theorem 6(2) (Nested-cut $\Phi$-parity with interior 3-pile islands) | Lean 4 + Mathlib (core induction) + Written (full islands) | `PhiAndBallLift.lean`: `nested_cut_loss_ge_two_pow` | Full proof with interior 3-pile islands in `main.tex` §3 |
| Corollary 7(1) (Ball-complement lower bound $\pi(G, a) \ge \lvert V_{\ge D}\rvert + 2^D - 1$) | Lean 4 + Mathlib | `PhiAndBallLift.lean`: `ball_complement_lower_bound` | Verified on $C_6$ in `package/verify.py` |
| Corollary 7(2) (Disjoint-neighborhood depth-$D$ weight inequality) | Written | — | Full proof (with disjoint-neighborhood & no-$P_+$-neighbor hypotheses and $-\lvert P_+(B)\cap B_{D-2}(a)\rvert$) in `main.tex` §3 |
| Theorem 8 (Universal $2^{r+1}$-modular ball-lift & 5-to-7 lift) | Lean 4 + Mathlib | `TreeAndModular.lean`: `exists_ancTree_of_canDeliver`, `modular_ball_lift`, `modular_ball_lift_iff`, `five_to_seven_lift` | Sharpness obstructions $G_5$ (multi-pile) and $G_8$ ($N_1$-only) checked in `package/verify.py` |
| Theorem 9 (Exact losing 2-split IFF $h_a(2e_x + \mathbf{1}_O) = 0$) | Lean 4 + Mathlib | `PhiAndBallLift.lean`: `exact_losing_two_split_iff` | Verified on $C_6$ in `package/verify.py` |
| Theorem 10 (Clone–Menger multi-drop PZL-2PP on $r$-connected odd components) | Written | — | Full minimum-total-length Clone–Menger proof in `main.tex` §3 |
| Theorem 11 (Sharp ecc-2 bound $\pi_2(G, a) \le \max(p + 4, \lfloor(3n-1)/2\rfloor)$) | Lean 4 + Mathlib | `Ecc2PrismsAndPi2.lean`: `ecc2_pi2_bound` | $C_5$ sharpness ($\pi = 5, \pi_2 = 9$) exhaustively checked in `package/verify.py` |
| Theorem 12 (All-$k$ odd-$k$-pebbling at ecc $\le 2$) | Written | — | Complete proof for all $k \ge 2$ (no 2-connectivity required) in `main.tex` §4 |
| Theorem 13(1) (Rooted prism $\pi(G \square K_2, (a, 0)) \le 2\pi(G, a)$ at ecc $\le 2$) | Lean 4 + Mathlib (from odd-2PP) | `Ecc2PrismsAndPi2.lean`: `prism_le_two_pi_of_odd2PP` | Combined with Theorem 12 ($k=2$) in `main.tex` §4 |
| Theorem 13(2) (Leaf-rooted claw $\pi(G \square K_{1,3}, (a, b)) \le 5\pi(G, a)$ at ecc $\le 2$) | Written | — | Complete proof via Theorem 12 ($k=2,4$) and Theorem 13(1) in `main.tex` §4 |
| Theorem 14(1)–(2) (Tree mass-surplus law $f(h,m)=2^h(m+1)-2h-3$ for $h\le 2$ trees and all-$h$ paths) | Lean 4 + Mathlib (recursive upper bounds) + Written | `TreeAndModular.lean`: `tree_mass_surplus_le_two`, `path_mass_surplus_all_h` | Path attainment & identification with unrestricted graph harvest written; formula checked for $h\le 5, m\le 5$ in `package/verify.py` |
| Theorem 14(3) (Height-3 arbitrary-branching phase transition) | Written + Python | — | Explicit unbounded construction ($d$ arms of $7@w_i$) verified in `package/verify.py` |
| Theorem 15 (Unconditional $a_0 \ge 15$, $D \le 3$ closed, $D=4$ candidates $\{15,\dots,23,25,26,27\}$) | Written | — | Unconditional $a_0\ge 15$, modular $4\leftrightarrow 7$ closure of $D=3$, and $D=4$ rounding reduction in `main.tex` §5 (not in Lean; $a_0=15$ remains open for $D\ge 4$) |

## Package Contents (`package/`)

- `lean-toolchain`: pinned to `leanprover/lean4:v4.37.1`
- `lakefile.toml`, `lake-manifest.json`: Mathlib pinned to `v4.37.1`
- `src/PebblingDefs.lean`, `src/AffineAndSupport.lean`, `src/PhiAndBallLift.lean`, `src/TreeAndModular.lean`, `src/Ecc2PrismsAndPi2.lean`, `src/PaperM2Audit.lean`
- `SOURCES.sha256`: SHA-256 digests of the six Lean files, three toolchain/manifest files, and `verify.py`
- `verify.py`: standalone read-only Python verifier (rejects `python3 -O`)

## Verification Summary

- All 6 Lean modules compile cleanly with exit code `0`.
- All 20 `#print axioms` reports in `PaperM2Audit.lean` (emitted by compiling via `lake build PaperM2Audit`) lie strictly within `{propext, Classical.choice, Quot.sound}`.
- Kernel replay via `lake env leanchecker --fresh PaperM2Audit` is distinct from `#print axioms` and runs independently against the archived Lean sources.
- `python3 package/verify.py` passes all 7 check groups with 0 failures (including harvest cap `2` on `G_5` and `G_8`, two mass-8 `C_5` boards plus `104` bounded mass-9 root-empty boards, and two `O` choices on `C_6`; it does not exhaustively verify `π(C_5)=5` or all `O` subsets); `python3 -O package/verify.py` exits non-zero as required.
