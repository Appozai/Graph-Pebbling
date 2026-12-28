# Paper H — Proof Guide & Theorem-to-Source Map

**Manuscript:** *Graham's Inequality Fails for Two-Pebbling Squares and Class 0 Squares* (`main.tex`, `main.pdf`).  
**Formal sources:** `lean/` (45 Core Lean 4.34.1 modules, zero Mathlib; `PaperHAudit.lean` audits 49 headline declarations across its 44 imported modules; plus `verify.py` for independent arithmetic and hygiene checks).

## Theorem-to-Lean Map

### Family 1: Global-2PP Bipartite Word Graphs $J(L)$

| Manuscript Item | Lean Declaration | Source File (`lean/`) |
|---|---|---|
| Theorem 1(1) (exact-budget square) | `WordBridge.exact_square` | `TwoPPSquare.lean` |
| Theorem 1(2) (finite-window $(s,t)$) | `WordBridge.simultaneous` | `TwoPPSquare.lean` |
| Theorem 1(3) (unbounded & refutation) | `WordBridge.unbounded`, `WordBridge.refutes_graham_for_global_two` | `TwoPPSquare.lean` |
| Lemma 7(1) (size bounds) | `BipartiteSquare.word_size` | `WordTPP.lean` |
| Lemma 7(2) (interior budget $K$) | `BipartiteSquare.inside_solve` | `WordCredit.lean` |
| Lemma 7(3a) (forward endpoint $2r$) | `BipartiteSquare.word_forward` | `WordCredit.lean` |
| Lemma 7(3b) (reverse endpoint $2r$) | `BipartiteSquare.word_reverse` | `WordCredit.lean` |
| Endpoint reservation split | `BipartiteSquare.path_reserve` | `PathReserve.lean` |
| Global std. $k$-PP on $J(L)$ ($k \ge 2$) | `BipartiteSquare.word_all_demands` | `WordTPP.lean` |
| Shared Core price & 2PP bridge | `WordBridge.exact_global`, `WordBridge.exact_one`, `WordBridge.standard`, `WordBridge.global_two` | `WordBridge.lean` |

*Reused from Paper A (v1.0.0) without republishing:* $J(L)$ construction, selection lemma, letter persistence, initial word reduction, exact prices $\pi_k(J(L)) = k \cdot 2^D$, and losing product stocks (`WordGraph.lean`, `FactorPrice.lean`, `ProductLoss.lean`, `FixedLoss.lean`, `FixedDemands.lean`, `Main.lean`). Paper A's `TrimmedSupport.lean` is intentionally excluded and cited rather than duplicated.

### Family 2: Class-0 Clique-Tower Squares $H(L)$

| Manuscript Item | Lean Declaration | Source File (`lean/`) |
|---|---|---|
| Theorem 2 (Class 0, all $k$, $(s,t)$, unbounded) | `Tower.class_zero`, `Tower.all_k`, `Tower.unbounded`, `Tower.simultaneous`, `Tower.refutes_graham_for_class_zero` | `ClassZeroSquare.lean` |
| Lemma 8(1) (parameters, order $F$) | `Tower.small`, `Tower.arithmetic`, `Tower.fits`, `Tower.order` | `Tower.lean` |
| Lemma 8(2) (weak cover & transfer) | `CliqueLift.cover`, `CliqueLift.connected`, `CliqueLift.lift_play`, `WordBridge.project_price`, `WordBridge.class_zero_transfer` | `CliqueLift.lean`, `CoverTransfer.lean` |
| Freely directed layer dispatch | `LayerMoves.dispatch_layer` | `LayerMoves.lean` |
| Five-site & singleton ports, cap bound | `Tower.goodFive`, `Tower.arrangement` | `WordPorts.lean` |
| Lemma 9 (arm-sweep invariant) | `ArmCount.account`, `ArmCount.arm_bound`, `LayerMoves.legal_sweep` | `ArmCount.lean`, `LegalSweep.lean` |
| Lemma 10 (convexity, short arms, endpoints) | `LayerMoves.pow_back`, `LayerMoves.Wide.fit_step`, `LayerMoves.Trace.short_bound`, `LayerMoves.endpoint_obstruction` | `SweepBound.lean` |
| Spine & port targets; Remark 12 (bare chain) | `LayerMoves.spine_target`, `LayerMoves.side_target`, `LayerMoves.Chain.Layout.ports`, `LayerMoves.Chain.Layout.upper`, `LayerMoves.Chain.Layout.chain_class_zero` | `SweepBound.lean`, `PortPrice.lean` |
| Proposition 11 (endpoint closure & all-root) | `Tower.reduce`, `Tower.extremes`, `Tower.upper` | `TowerEndpoints.lean` |

### Sharpened Final-Arrival Bound and Ratio Improvement

| Manuscript Item | Lean Declaration | Source File (`lean/`) |
|---|---|---|
| Theorem 3 ($(L - 16384st)B$ & $L_0 = 16385$) | `LastSites.lower_price`, `LastSites.square_bonus`, `LastSites.class_zero_bonus`, `LastSites.first_pair` | `LastRatio.lean` |
| Lemma 13(1) (final-arrival record) | `FinalFlow.stacked` | `FinalFlow.lean` |
| Lemma 13(2) (silent-level lemma) | `FinalFlow.silent` | `SilentLevel.lean` |
| Singleton rank-$(7,7)$ obstruction (`unitCost = 2^14`) | `LastSites.necessary_one`, `LastSites.failure` | `LastSingle.lean` |

### Strong Target Property Obstruction

| Manuscript Item | Lean Declaration | Source File (`lean/`) |
|---|---|---|
| Theorem 4 (triangular, linear-price, & square failure) | `TargetSaving.triangular`, `TargetSaving.strong_of_linear`, `TargetSaving.word_strong`, `TargetSaving.class_zero_strong`, `TargetSaving.strong_squares` | `TargetTriangle.lean`, `TargetObstruction.lean` |
| Remark 14 (least-counterexample inequalities) | `TargetSaving.strong_obstruction`, `TargetSaving.ordinary_obstruction` | `TargetObstruction.lean` |

## Reproducible Build & Verification Commands

From the archive root:

```sh
python3 verify.py --paper H
python3 results/graham-squares-2pp-class0/verify.py
python3 build_papers.py --paper H
```
