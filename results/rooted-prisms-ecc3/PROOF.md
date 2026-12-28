# Paper W — Proof Guide and Complete Module Index

**Manuscript:** *Rooted Prisms of Two-Connected Graphs at Eccentricity Three* (`main.tex`, `main.pdf`).  
**Formal sources:** `lean/` (382 Core Lean 4.34.1 modules, 169,140 lines total, zero Mathlib: the 381-module transitive closure of `SevenGoalAudit.lean` plus `SevenReadback.lean`; plus `verify.py` for independent DAG, hygiene, and Proposition 4 witness checks).

## Theorem-to-Lean Map

| Paper Claim | Exact Lean Declaration | Module (`lean/`) | Closure Size | Evidence |
|---|---|---|---|---|
| **Theorem 1** (main bound) | `Seven.goal_unfolded`, `Seven.goal_holds` | `SevenGoalAudit.lean`, `SevenSixGoal.lean` | 381 | Core Lean 4.34.1 |
| **Theorem 1** (budget-doubling equivalence) | `SevenReadback.equivalent`, `SevenReadback.all_boards`, `SevenReadback.prism_edges` | `SevenReadback.lean` | 382 | Core Lean 4.34.1 |
| **Theorem 2** (small receiver, all prices) | `Prepub.Last.prism`, `Prepub.Last.two_price`, `Prepub.Last.four_odd` | `PrismComplete.lean` | 67 | Core Lean 4.34.1 |
| Theorem 2, $p\le 9$ | `Prepub.SmallPrice.receiver`, `Prepub.SmallPrice.prism`, `Prepub.SmallPrice.donor` | `SmallPrism.lean` | 58 | Core Lean 4.34.1 |
| Theorem 2, $p\in\{10,11\}$ | `Last.border`, `Last.few`, `LastBound` | `LastCount.lean`, `LastGuard.lean`, `LastBound.lean` | $\subseteq 67$ | Core Lean 4.34.1 |
| Theorem 2, $p\ge 12$ | `Ten.two_price`, `Prism.two_price` | `TenPrism.lean`, `PrismPrice.lean` | $\subseteq 67$ | Core Lean 4.34.1 |
| Minimal-loss reduction | `Seven.goal_of_measure`, `Seven.goal_iff_least` | `SevenFewTools.lean`, `SevenLeast.lean` | $\subseteq 381$ | Core Lean 4.34.1 |
| Six-part decomposition | `Seven.goal_iff_parts`, `Seven.goal_of_parts` | `SevenParts.lean` | $\subseteq 381$ | Core Lean 4.34.1 |
| `NearLeft` closure | `Seven.nearLeft_holds`, `Seven.goal_iff_tight`, `Seven.SixLoss.no_shared_door` | `SevenNearClosed.lean` | $\subseteq 381$ | Core Lean 4.34.1 |
| `ManyTight` $\to$ `LeafSix` | `Seven.manyTight_of_leafSix` | `SevenLeafSixCore.lean`, `SevenRigid.lean` | $\subseteq 381$ | Core Lean 4.34.1 |
| Four alternatives of `LeafSix` | `Filled.finish65`, `Seven.leafSix_of_six`, `Seven.goal_of_six` | `SevenLeafSixBridge.lean`, `SevenSparePair.lean` | $\subseteq 381$ | Core Lean 4.34.1 |
| 7-pair leaf | `Seven.leafSix_seven` | `SevenLeafSixSeven.lean` | $\subseteq 381$ | Core Lean 4.34.1 |
| 5-from-6 leaf | `Seven.leafSix_fiveB` | `SevenLeafSixFive.lean` | $\subseteq 381$ | Core Lean 4.34.1 |
| Case 6-NF-A (one fill step left) | `Seven.sixSpare_holds` | `SevenQuintDone.lean`, `SevenSpareAudit.lean` | $\subseteq 381$ | Core Lean 4.34.1 |
| Case 6-FF Shape 6A ($2,2,1,1$) | `Seven.FFHH.delivers_two` | `SevenLeafSixSixA6.lean` | $\subseteq 381$ | Core Lean 4.34.1 |
| Case 6-FF Shape 6B ($2,2,2,0$) | `Seven.FFFs.delivers_two`, `Seven.FFFs.sext_hubs`, `Seven.Sext.joined`, `Seven.Sext.All.closed`, `Seven.Sext.thin`, `Seven.Sext.Trio.no_way`, `Seven.Sext.Trio.shut_lose` | `SevenSixClosedB.lean`, `SevenSixShut.lean`, `SevenLeafSixSixB1b.lean` | $\subseteq 381$ | Core Lean 4.34.1 |
| Case 6-FF assembly & final goal | `Seven.leafSix_six`, `Seven.sixFull_holds`, `Seven.goal_holds` | `SevenSixGoal.lean` | 381 | Core Lean 4.34.1 |
| Matching / centre split | `Seven.SixLoss.split`, `Seven.coreSix_iff_centres` | `SevenSixMatch.lean`, `SevenSixSplit.lean`, `SevenSixTwo.lean` | $\subseteq 381$ | Core Lean 4.34.1 |
| **Theorem 3** (3-conn zero-loss move) | `Prepub.Zero.zero_loss`, `Prepub.Zero.Quiet.impossible` | `ZeroLoss.lean` | 52 | Core Lean 4.34.1 |
| **Proposition 4** (`SixLaw` failure, $n=12,13$) | Not formalized in Lean | `verify.py` (exact search) | — | Two separate exact computational searches reproduced in `verify.py` (forward reachability over 168,420 and 661,564 reachable boards confirming two-pebble delivery is impossible, plus separate exhaustive mass-$n$ losing-board searches confirming exact rooted prices 12 and 13) |

## Complete Module-Group Roster (All 382 Lean Modules)

- **G1 — Core & Papers D–F libraries (6 modules, 12,851 lines):** `PaperD_TwoPebbling`, `PaperE_PositiveProducts`, `PaperE_PositiveProducts_Part1`, `PaperF_Universal`, `PebblingCore`, `Splitting`
- **G2 — Routing, $\operatorname{ecc}\le 2$, transfers, cuts (41 modules, 4,924 lines):** `DemandBudget`, `DemandChunks`, `DemandLinear`, `DemandMetric`, `DemandProduct`, `EccTwo`, `FarChain`, `FarCore`, `FarCosts`, `FarFive`, `FarFour`, `FarGuard`, `FarPaths`, `FarPeak`, `FarSix`, `FourFar`, `GateCopies`, `GateCover`, `GateLeaf`, `Growth3`, `KneserTargets`, `LocalTools`, `MoveTable`, `Pentagonal`, `Play`, `Routing`, `SolePile`, `StrongTarget`, `TransferExact`, `TransferLimit`, `TransferStep`, `TwoFarArithmetic`, `TwoFarCapacity`, `TwoFarCores`, `TwoFarCount`, `TwoFarPrice`, `TwoFarProducts`, `TwoPebbling`, `VertexBalance`, `VertexExact`, `VertexFree`
- **G3 — 3-connected zero-loss move (10 modules, 989 lines):** `ZLAssign`, `ZLBalance`, `ZLBase`, `ZLBounce`, `ZLBoundary`, `ZLCount`, `ZLMoves`, `ZLPath`, `ZeroLift`, `ZeroLoss`
- **G4 — Receiver $\le 2$: `Small`, `Ten`, `Last` & `PrismBase` (26 modules, 2,585 lines):** `LastBound`, `LastCount`, `LastGuard`, `PrismBase`, `PrismCharge`, `PrismComplete`, `PrismCross`, `PrismFull`, `PrismGroups`, `PrismObstruction`, `PrismPack`, `PrismPrice`, `PrismRatio`, `PrismRoute`, `PrismTight`, `SmallBound`, `SmallExtra`, `SmallGuard`, `SmallPeak`, `SmallPrism`, `SmallStock`, `TenBase`, `TenBoost`, `TenCharge`, `TenLimit`, `TenPrism`
- **G5 — General reductions, measure, flows & `Parts` wiring (135 modules, 53,121 lines):** `SevenAlone`, `SevenBalance`, `SevenBarrier`, `SevenBiFlow`, `SevenBlank`, `SevenBlob`, `SevenBound`, `SevenBudget`, `SevenBypass`, `SevenCan`, `SevenCentral`, `SevenCentreRoad`, `SevenCollect`, `SevenCommonGate`, `SevenContract`, `SevenConvoy`, `SevenCopies`, `SevenCoreShape1`, `SevenCost`, `SevenCount`, `SevenCrown`, `SevenCutFlow`, `SevenDebt`, `SevenDoubleCount`, `SevenDrain`, `SevenE1`, `SevenExits`, `SevenExpensive`, `SevenFan`, `SevenFeed`, `SevenFerry`, `SevenFewClosure`, `SevenFewFill`, `SevenFewTools`, `SevenFill`, `SevenFillFree`, `SevenFive`, `SevenFlow`, `SevenFourLines`, `SevenFull`, `SevenGap`, `SevenGate`, `SevenGateLaw`, `SevenGateShut`, `SevenGates`, `SevenGather`, `SevenGatherTwo`, `SevenGives`, `SevenGroups`, `SevenGuard`, `SevenHaul`, `SevenHeads`, `SevenHome`, `SevenHub`, `SevenHubFamily`, `SevenIdle`, `SevenJoined`, `SevenKept`, `SevenKnot`, `SevenKnotEnd`, `SevenLane`, `SevenLanes`, `SevenLeast`, `SevenLedger`, `SevenLegs`, `SevenLift`, `SevenLines`, `SevenLinked`, `SevenLoad`, `SevenLoan`, `SevenLobe`, `SevenLock`, `SevenManyDouble`, `SevenManyFull`, `SevenNarrow`, `SevenNoJoined`, `SevenNoTouch`, `SevenOpen`, `SevenPairDoor`, `SevenParity`, `SevenParts`, `SevenPass`, `SevenPassHole`, `SevenPassage`, `SevenPatch`, `SevenPile`, `SevenPileCore`, `SevenPileEnd`, `SevenPileExit`, `SevenPileShut`, `SevenPorts`, `SevenPull`, `SevenPush`, `SevenRaised`, `SevenReady`, `SevenRegion`, `SevenRelay`, `SevenResidual`, `SevenRest`, `SevenRich`, `SevenRichEnd`, `SevenRichShut`, `SevenRootLane`, `SevenRootWalk`, `SevenRound`, `SevenRules`, `SevenSaturate`, `SevenSeal`, `SevenServed`, `SevenShip`, `SevenSides`, `SevenSidesEnd`, `SevenSplit`, `SevenSplitLeaf`, `SevenSpread`, `SevenSpreadCount`, `SevenStart`, `SevenStraight`, `SevenSurplus`, `SevenSwitch`, `SevenThree`, `SevenTight`, `SevenTightAll`, `SevenTightNarrow`, `SevenToken`, `SevenTopUp`, `SevenTwinGate`, `SevenTwoFlow`, `SevenTwoSink`, `SevenUnits`, `SevenVoid`, `SevenWeb`, `SevenWeights`, `SevenWork`, `SevenZeros`
- **G6 — Law, one-centre & solo-centre reductions (23 modules, 4,859 lines):** `SevenLawEnd`, `SevenLawFour`, `SevenLawFrame`, `SevenLawMain`, `SevenLawNet`, `SevenLawParts`, `SevenLawPiece`, `SevenLawPrice`, `SevenLawSeal`, `SevenLawShape`, `SevenLawTree`, `SevenLawWeight`, `SevenOne`, `SevenOneCentre`, `SevenOneCopy`, `SevenOneEnd`, `SevenOneFill`, `SevenOneJoined`, `SevenOneLeft`, `SevenOneShape`, `SevenOneTarget`, `SevenSolo`, `SevenSoloOne`
- **G7 — `Wide` branch (10 modules, 2,275 lines):** `SevenWideCount`, `SevenWideDescent`, `SevenWideFree`, `SevenWideHub`, `SevenWideLast`, `SevenWideOne`, `SevenWideRest`, `SevenWideShape`, `SevenWideSix`, `SevenWideSmall`
- **G8 — `CoreSix` star / shape-1 branch (13 modules, 2,747 lines):** `SevenCoreEnd`, `SevenCoreFill`, `SevenCoreFive`, `SevenCoreFlow`, `SevenCoreFrame`, `SevenCoreLane`, `SevenCoreLine`, `SevenCoreMain`, `SevenCorePile`, `SevenCoreRest`, `SevenCoreShape`, `SevenCoreSpare`, `SevenCoreStar`
- **G9 — `FarLeft` 0/1/2 branch (6 modules, 4,857 lines):** `SevenFarOne`, `SevenFarOneClosed`, `SevenFarRepair`, `SevenFarShut`, `SevenFarTwoClosed`, `SevenFarZero`
- **G10 — `NearLeft`, `Quad`, `Tri`, `Shared` & two-layer branches (32 modules, 10,323 lines):** `SevenDoors`, `SevenNear`, `SevenNearClosed`, `SevenNearDoors`, `SevenNearHoles`, `SevenNearRest`, `SevenNearShut`, `SevenNearUnits`, `SevenQuad`, `SevenQuadDoors`, `SevenQuadShut`, `SevenShared`, `SevenSharedDoor`, `SevenSharedFour`, `SevenSharedTail`, `SevenSharedThree`, `SevenTri`, `SevenTriEnd`, `SevenTriSeal`, `SevenTriSide`, `SevenTwoAway`, `SevenTwoDone`, `SevenTwoEnd`, `SevenTwoFold`, `SevenTwoHoles`, `SevenTwoJoined`, `SevenTwoLast`, `SevenTwoLeft`, `SevenTwoLow`, `SevenTwoRoot`, `SevenTwoTools`, `SevenTwoTriples`
- **G11 — `LeafSix` core, 7-pair, 5-from-6, `Rigid`/`Ten` & `Trio` (20 modules, 38,367 lines):** `SevenLeafFive`, `SevenLeafJoined`, `SevenLeafOne`, `SevenLeafSixBridge`, `SevenLeafSixCore`, `SevenLeafSixEmptyHub`, `SevenLeafSixEngines`, `SevenLeafSixEvenPile`, `SevenLeafSixFive`, `SevenLeafSixSeven`, `SevenLeafSixSevenA`, `SevenLeafSixSevenB1`, `SevenLeafSixSevenB2`, `SevenLeafSixTools`, `SevenLeafSixTrio`, `SevenRigid`, `SevenTen`, `SevenTrio`, `SevenTrioPlay`, `SevenTrioWin`
- **G12 — Case 6-NF-A (one fill step left, `SevenSpare`/`Quint`) (23 modules, 5,450 lines):** `SevenQuint`, `SevenQuintAim`, `SevenQuintAlone`, `SevenQuintDone`, `SevenQuintDoor`, `SevenQuintFlow`, `SevenQuintFree`, `SevenQuintGate`, `SevenQuintHold`, `SevenQuintInner`, `SevenQuintNeck`, `SevenQuintNut`, `SevenQuintOutlet`, `SevenQuintPen`, `SevenQuintPlay`, `SevenQuintPockets`, `SevenQuintStar`, `SevenQuintThree`, `SevenQuintTriple`, `SevenQuintTwo`, `SevenSpareAudit`, `SevenSpareFive`, `SevenSparePair`
- **G13 — Six-pair centre split & matching (12 modules, 2,231 lines):** `SevenSixContact`, `SevenSixCross`, `SevenSixLine`, `SevenSixMatch`, `SevenSixMeet`, `SevenSixNear`, `SevenSixPair`, `SevenSixPlain`, `SevenSixRest`, `SevenSixSplit`, `SevenSixStack`, `SevenSixTwo`
- **G14 — Case 6-FF Shape 6A (loads 2,2,1,1) (7 modules, 15,990 lines):** `SevenLeafSixSixA0`, `SevenLeafSixSixA1`, `SevenLeafSixSixA2`, `SevenLeafSixSixA3`, `SevenLeafSixSixA4`, `SevenLeafSixSixA5`, `SevenLeafSixSixA6`
- **G15 — Case 6-FF Shape 6B (loads 2,2,2,0), `Goal` & Audit (17 modules, 7,490 lines):** `SevenGoalAudit`, `SevenLeafSixSixB1`, `SevenLeafSixSixB1b`, `SevenSixArms`, `SevenSixAway`, `SevenSixBeta`, `SevenSixClosedB`, `SevenSixDoors`, `SevenSixForm`, `SevenSixGate`, `SevenSixGoal`, `SevenSixPotential`, `SevenSixPrice`, `SevenSixRootAll`, `SevenSixRootSplit`, `SevenSixShut`, `SevenSixTouch`
- **R0 — Independent board readback (1 module, 81 lines):** `SevenReadback`

## Reproducible Build & Verification Commands

From the archive root:

```sh
python3 verify.py --paper W
python3 results/rooted-prisms-ecc3/verify.py
python3 build_papers.py --paper W
```
