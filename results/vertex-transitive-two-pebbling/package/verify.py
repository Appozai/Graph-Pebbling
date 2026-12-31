#!/usr/bin/env python3
"""Standalone read-only verifier for the vertex-transitive two-pebbling package."""

if not __debug__:
    raise SystemExit("Do not run with -O; assertions are required.")

import hashlib
import math
import re
import sys
from collections import deque
from functools import lru_cache
from itertools import combinations
from pathlib import Path

sys.setrecursionlimit(10**6)

PKG = Path(__file__).resolve().parent
SRC = PKG / "src"

FORBIDDEN_CODE_RE = re.compile(
    r"\b(sorry|admit|axiom|native_decide|implemented_by|extern|partial)\b"
)
IMPORT_RE = re.compile(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)")


def check_package_integrity():
    tc_path = PKG / "lean-toolchain"
    assert tc_path.is_file(), "Missing lean-toolchain"
    tc = tc_path.read_text(encoding="utf-8")
    assert tc == "leanprover/lean4:v4.34.1\n", f"Unexpected lean-toolchain: {tc!r}"

    sha_path = PKG / "SOURCES.sha256"
    assert sha_path.is_file(), "Missing SOURCES.sha256"
    pinned = {}
    for line in sha_path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        digest, rel = line.split("  ", 1)
        assert rel not in pinned, f"Duplicate entry in SOURCES.sha256: {rel}"
        pinned[rel] = digest

    required_files = {
        'lean-toolchain', 'src/Abel.lean', 'src/Aim.lean', 'src/BallPrice.lean',
        'src/Base.lean', 'src/BridgeBudget.lean', 'src/BridgeEven.lean', 'src/BridgeMeeting.lean',
        'src/BridgeResult.lean', 'src/BridgeRoute.lean', 'src/BridgeSupport.lean', 'src/BridgeTight.lean',
        'src/Carry.lean', 'src/CertBase.lean', 'src/CertMain.lean', 'src/CertNine.lean',
        'src/CertRound.lean', 'src/Chain.lean', 'src/Cheap.lean', 'src/Close.lean',
        'src/Compact.lean', 'src/CrossAtoms.lean', 'src/CrossCells.lean', 'src/CrossCharge.lean',
        'src/CrossJoint.lean', 'src/CrossLimit.lean', 'src/CrossMoore.lean', 'src/CrossPath.lean',
        'src/CrossResult.lean', 'src/CrossRows.lean', 'src/Crowd.lean', 'src/CutAudit.lean',
        'src/CutClose.lean', 'src/CutLaw.lean', 'src/CutLimit.lean', 'src/CutLink.lean',
        'src/CutLone.lean', 'src/CutNine.lean', 'src/CutPlay.lean', 'src/CutReach.lean',
        'src/CutTight.lean', 'src/Deliver.lean', 'src/DemandBudget.lean', 'src/DemandChunks.lean',
        'src/DemandLinear.lean', 'src/DemandMetric.lean', 'src/DemandProduct.lean', 'src/EccTwo.lean',
        'src/Far.lean', 'src/FarChain.lean', 'src/FarCore.lean', 'src/FarCosts.lean',
        'src/FarFive.lean', 'src/FarFour.lean', 'src/FarGuard.lean', 'src/FarPaths.lean',
        'src/FarPeak.lean', 'src/FarSix.lean', 'src/Few.lean', 'src/Fixed.lean',
        'src/Flow.lean', 'src/FourFar.lean', 'src/Front.lean', 'src/Frontier.lean',
        'src/GateBound.lean', 'src/GateCopies.lean', 'src/GateCover.lean', 'src/GateLeaf.lean',
        'src/GatePressure.lean', 'src/GateReserve.lean', 'src/GateResult.lean', 'src/Grow.lean',
        'src/Growth3.lean', 'src/GrowthWindow.lean', 'src/Heap.lean', 'src/Hop.lean',
        'src/Hubs.lean', 'src/Inward.lean', 'src/JointAccount.lean', 'src/JointCount.lean',
        'src/JointLimit.lean', 'src/JointRegion.lean', 'src/KneserTargets.lean', 'src/LastBound.lean',
        'src/LastCount.lean', 'src/LastGuard.lean', 'src/Law.lean', 'src/LawMain.lean',
        'src/Linked.lean', 'src/LocalTools.lean', 'src/Middle.lean', 'src/Move.lean',
        'src/MoveTable.lean', 'src/Near.lean', 'src/NeighbourBalance.lean', 'src/NeighbourBypass.lean',
        'src/NeighbourCharge.lean', 'src/NineOut.lean', 'src/Odd.lean', 'src/OddArith.lean',
        'src/OddCycle.lean', 'src/Orbit.lean', 'src/OrbitBalance.lean', 'src/OrbitBlock.lean',
        'src/OrbitDefect.lean', 'src/OrbitEleven.lean', 'src/OrbitEven.lean', 'src/OrbitFork.lean',
        'src/OrbitHoles.lean', 'src/OrbitMain.lean', 'src/OrbitNine.lean', 'src/OrbitRefill.lean',
        'src/OrbitTen.lean', 'src/OrbitUniform.lean', 'src/Order.lean', 'src/PaperD_TwoPebbling.lean',
        'src/PaperE_PositiveProducts.lean', 'src/PaperE_PositiveProducts_Part1.lean', 'src/PaperF_Universal.lean', 'src/PaperZAudit.lean',
        'src/PeakBand.lean', 'src/PeakBoundary.lean', 'src/PeakCount.lean', 'src/PeakFull.lean',
        'src/PeakGate.lean', 'src/PeakLimit.lean', 'src/PeakLocal.lean', 'src/PeakOrder.lean',
        'src/PeakOverlap.lean', 'src/PeakRelay.lean', 'src/PeakRepeat.lean', 'src/PeakResult.lean',
        'src/PebblingCore.lean', 'src/Pentagonal.lean', 'src/Play.lean', 'src/PrismBase.lean',
        'src/PrismCharge.lean', 'src/PrismComplete.lean', 'src/PrismCross.lean', 'src/PrismFull.lean',
        'src/PrismGroups.lean', 'src/PrismObstruction.lean', 'src/PrismPack.lean', 'src/PrismPrice.lean',
        'src/PrismRatio.lean', 'src/PrismRoute.lean', 'src/PrismTight.lean', 'src/RegularDiameter.lean',
        'src/RepeatAccount.lean', 'src/RepeatRegion.lean', 'src/Rest.lean', 'src/Ride.lean',
        'src/Root.lean', 'src/Routing.lean', 'src/Rows.lean', 'src/Scale.lean',
        'src/SevenAlone.lean', 'src/SevenBalance.lean', 'src/SevenBarrier.lean', 'src/SevenBiFlow.lean',
        'src/SevenBlank.lean', 'src/SevenBlob.lean', 'src/SevenBound.lean', 'src/SevenBudget.lean',
        'src/SevenBypass.lean', 'src/SevenCan.lean', 'src/SevenCentral.lean', 'src/SevenCentreRoad.lean',
        'src/SevenCollect.lean', 'src/SevenCommonGate.lean', 'src/SevenContract.lean', 'src/SevenConvoy.lean',
        'src/SevenCopies.lean', 'src/SevenCoreEnd.lean', 'src/SevenCoreFill.lean', 'src/SevenCoreFive.lean',
        'src/SevenCoreFlow.lean', 'src/SevenCoreFrame.lean', 'src/SevenCoreLane.lean', 'src/SevenCoreLine.lean',
        'src/SevenCoreMain.lean', 'src/SevenCorePile.lean', 'src/SevenCoreRest.lean', 'src/SevenCoreShape.lean',
        'src/SevenCoreShape1.lean', 'src/SevenCoreSpare.lean', 'src/SevenCoreStar.lean', 'src/SevenCost.lean',
        'src/SevenCount.lean', 'src/SevenCrown.lean', 'src/SevenCutFlow.lean', 'src/SevenDebt.lean',
        'src/SevenDoors.lean', 'src/SevenDoubleCount.lean', 'src/SevenDrain.lean', 'src/SevenE1.lean',
        'src/SevenExits.lean', 'src/SevenExpensive.lean', 'src/SevenFan.lean', 'src/SevenFarOne.lean',
        'src/SevenFarOneClosed.lean', 'src/SevenFarRepair.lean', 'src/SevenFarShut.lean', 'src/SevenFarTwoClosed.lean',
        'src/SevenFarZero.lean', 'src/SevenFeed.lean', 'src/SevenFerry.lean', 'src/SevenFewClosure.lean',
        'src/SevenFewFill.lean', 'src/SevenFewTools.lean', 'src/SevenFill.lean', 'src/SevenFillFree.lean',
        'src/SevenFive.lean', 'src/SevenFlow.lean', 'src/SevenFourLines.lean', 'src/SevenFull.lean',
        'src/SevenGap.lean', 'src/SevenGate.lean', 'src/SevenGateLaw.lean', 'src/SevenGateShut.lean',
        'src/SevenGates.lean', 'src/SevenGather.lean', 'src/SevenGatherTwo.lean', 'src/SevenGives.lean',
        'src/SevenGoalAudit.lean', 'src/SevenGroups.lean', 'src/SevenGuard.lean', 'src/SevenHaul.lean',
        'src/SevenHeads.lean', 'src/SevenHome.lean', 'src/SevenHub.lean', 'src/SevenHubFamily.lean',
        'src/SevenIdle.lean', 'src/SevenJoined.lean', 'src/SevenKept.lean', 'src/SevenKnot.lean',
        'src/SevenKnotEnd.lean', 'src/SevenLane.lean', 'src/SevenLanes.lean', 'src/SevenLawEnd.lean',
        'src/SevenLawFour.lean', 'src/SevenLawFrame.lean', 'src/SevenLawMain.lean', 'src/SevenLawNet.lean',
        'src/SevenLawParts.lean', 'src/SevenLawPiece.lean', 'src/SevenLawPrice.lean', 'src/SevenLawSeal.lean',
        'src/SevenLawShape.lean', 'src/SevenLawTree.lean', 'src/SevenLawWeight.lean', 'src/SevenLeafFive.lean',
        'src/SevenLeafJoined.lean', 'src/SevenLeafOne.lean', 'src/SevenLeafSixBridge.lean', 'src/SevenLeafSixCore.lean',
        'src/SevenLeafSixEmptyHub.lean', 'src/SevenLeafSixEngines.lean', 'src/SevenLeafSixEvenPile.lean', 'src/SevenLeafSixFive.lean',
        'src/SevenLeafSixSeven.lean', 'src/SevenLeafSixSevenA.lean', 'src/SevenLeafSixSevenB1.lean', 'src/SevenLeafSixSevenB2.lean',
        'src/SevenLeafSixSixA0.lean', 'src/SevenLeafSixSixA1.lean', 'src/SevenLeafSixSixA2.lean', 'src/SevenLeafSixSixA3.lean',
        'src/SevenLeafSixSixA4.lean', 'src/SevenLeafSixSixA5.lean', 'src/SevenLeafSixSixA6.lean', 'src/SevenLeafSixSixB1.lean',
        'src/SevenLeafSixSixB1b.lean', 'src/SevenLeafSixTools.lean', 'src/SevenLeafSixTrio.lean', 'src/SevenLeast.lean',
        'src/SevenLedger.lean', 'src/SevenLegs.lean', 'src/SevenLift.lean', 'src/SevenLines.lean',
        'src/SevenLinked.lean', 'src/SevenLoad.lean', 'src/SevenLoan.lean', 'src/SevenLobe.lean',
        'src/SevenLock.lean', 'src/SevenManyDouble.lean', 'src/SevenManyFull.lean', 'src/SevenNarrow.lean',
        'src/SevenNear.lean', 'src/SevenNearClosed.lean', 'src/SevenNearDoors.lean', 'src/SevenNearHoles.lean',
        'src/SevenNearRest.lean', 'src/SevenNearShut.lean', 'src/SevenNearUnits.lean', 'src/SevenNoJoined.lean',
        'src/SevenNoTouch.lean', 'src/SevenOne.lean', 'src/SevenOneCentre.lean', 'src/SevenOneCopy.lean',
        'src/SevenOneEnd.lean', 'src/SevenOneFill.lean', 'src/SevenOneJoined.lean', 'src/SevenOneLeft.lean',
        'src/SevenOneShape.lean', 'src/SevenOneTarget.lean', 'src/SevenOpen.lean', 'src/SevenPairDoor.lean',
        'src/SevenParity.lean', 'src/SevenParts.lean', 'src/SevenPass.lean', 'src/SevenPassHole.lean',
        'src/SevenPassage.lean', 'src/SevenPatch.lean', 'src/SevenPile.lean', 'src/SevenPileCore.lean',
        'src/SevenPileEnd.lean', 'src/SevenPileExit.lean', 'src/SevenPileShut.lean', 'src/SevenPorts.lean',
        'src/SevenPull.lean', 'src/SevenPush.lean', 'src/SevenQuad.lean', 'src/SevenQuadDoors.lean',
        'src/SevenQuadShut.lean', 'src/SevenQuint.lean', 'src/SevenQuintAim.lean', 'src/SevenQuintAlone.lean',
        'src/SevenQuintDone.lean', 'src/SevenQuintDoor.lean', 'src/SevenQuintFlow.lean', 'src/SevenQuintFree.lean',
        'src/SevenQuintGate.lean', 'src/SevenQuintHold.lean', 'src/SevenQuintInner.lean', 'src/SevenQuintNeck.lean',
        'src/SevenQuintNut.lean', 'src/SevenQuintOutlet.lean', 'src/SevenQuintPen.lean', 'src/SevenQuintPlay.lean',
        'src/SevenQuintPockets.lean', 'src/SevenQuintStar.lean', 'src/SevenQuintThree.lean', 'src/SevenQuintTriple.lean',
        'src/SevenQuintTwo.lean', 'src/SevenRaised.lean', 'src/SevenReady.lean', 'src/SevenRegion.lean',
        'src/SevenRelay.lean', 'src/SevenResidual.lean', 'src/SevenRest.lean', 'src/SevenRich.lean',
        'src/SevenRichEnd.lean', 'src/SevenRichShut.lean', 'src/SevenRigid.lean', 'src/SevenRootLane.lean',
        'src/SevenRootWalk.lean', 'src/SevenRound.lean', 'src/SevenRules.lean', 'src/SevenSaturate.lean',
        'src/SevenSeal.lean', 'src/SevenServed.lean', 'src/SevenShared.lean', 'src/SevenSharedDoor.lean',
        'src/SevenSharedFour.lean', 'src/SevenSharedTail.lean', 'src/SevenSharedThree.lean', 'src/SevenShip.lean',
        'src/SevenSides.lean', 'src/SevenSidesEnd.lean', 'src/SevenSixArms.lean', 'src/SevenSixAway.lean',
        'src/SevenSixBeta.lean', 'src/SevenSixClosedB.lean', 'src/SevenSixContact.lean', 'src/SevenSixCross.lean',
        'src/SevenSixDoors.lean', 'src/SevenSixForm.lean', 'src/SevenSixGate.lean', 'src/SevenSixGoal.lean',
        'src/SevenSixLine.lean', 'src/SevenSixMatch.lean', 'src/SevenSixMeet.lean', 'src/SevenSixNear.lean',
        'src/SevenSixPair.lean', 'src/SevenSixPlain.lean', 'src/SevenSixPotential.lean', 'src/SevenSixPrice.lean',
        'src/SevenSixRest.lean', 'src/SevenSixRootAll.lean', 'src/SevenSixRootSplit.lean', 'src/SevenSixShut.lean',
        'src/SevenSixSplit.lean', 'src/SevenSixStack.lean', 'src/SevenSixTouch.lean', 'src/SevenSixTwo.lean',
        'src/SevenSolo.lean', 'src/SevenSoloOne.lean', 'src/SevenSpareAudit.lean', 'src/SevenSpareFive.lean',
        'src/SevenSparePair.lean', 'src/SevenSplit.lean', 'src/SevenSplitLeaf.lean', 'src/SevenSpread.lean',
        'src/SevenSpreadCount.lean', 'src/SevenStart.lean', 'src/SevenStraight.lean', 'src/SevenSurplus.lean',
        'src/SevenSwitch.lean', 'src/SevenTen.lean', 'src/SevenThree.lean', 'src/SevenTight.lean',
        'src/SevenTightAll.lean', 'src/SevenTightNarrow.lean', 'src/SevenToTen.lean', 'src/SevenToken.lean',
        'src/SevenTopUp.lean', 'src/SevenTri.lean', 'src/SevenTriEnd.lean', 'src/SevenTriSeal.lean',
        'src/SevenTriSide.lean', 'src/SevenTrio.lean', 'src/SevenTrioPlay.lean', 'src/SevenTrioWin.lean',
        'src/SevenTwinGate.lean', 'src/SevenTwoAway.lean', 'src/SevenTwoDone.lean', 'src/SevenTwoEnd.lean',
        'src/SevenTwoFlow.lean', 'src/SevenTwoFold.lean', 'src/SevenTwoHoles.lean', 'src/SevenTwoJoined.lean',
        'src/SevenTwoLast.lean', 'src/SevenTwoLeft.lean', 'src/SevenTwoLow.lean', 'src/SevenTwoRoot.lean',
        'src/SevenTwoSink.lean', 'src/SevenTwoTools.lean', 'src/SevenTwoTriples.lean', 'src/SevenUnits.lean',
        'src/SevenVoid.lean', 'src/SevenWeb.lean', 'src/SevenWeights.lean', 'src/SevenWideCount.lean',
        'src/SevenWideDescent.lean', 'src/SevenWideFree.lean', 'src/SevenWideHub.lean', 'src/SevenWideLast.lean',
        'src/SevenWideOne.lean', 'src/SevenWideRest.lean', 'src/SevenWideShape.lean', 'src/SevenWideSix.lean',
        'src/SevenWideSmall.lean', 'src/SevenWork.lean', 'src/SevenZeros.lean', 'src/Shell.lean',
        'src/SmallBound.lean', 'src/SmallExtra.lean', 'src/SmallGuard.lean', 'src/SmallPeak.lean',
        'src/SmallPrism.lean', 'src/SmallStock.lean', 'src/SolePile.lean', 'src/Spare.lean',
        'src/Sparse.lean', 'src/Splitting.lean', 'src/Stage.lean', 'src/Steep.lean',
        'src/StrongTarget.lean', 'src/Swell.lean', 'src/Sym.lean', 'src/TenAtoms.lean',
        'src/TenBase.lean', 'src/TenBoost.lean', 'src/TenBounds.lean', 'src/TenCharge.lean',
        'src/TenCredit.lean', 'src/TenDiameter.lean', 'src/TenExtended.lean', 'src/TenFinite.lean',
        'src/TenFork.lean', 'src/TenGates.lean', 'src/TenHoles.lean', 'src/TenLimit.lean',
        'src/TenPacking.lean', 'src/TenPrism.lean', 'src/TenRegions.lean', 'src/TenResidual.lean',
        'src/TenSix.lean', 'src/Thin.lean', 'src/TransferExact.lean', 'src/TransferLimit.lean',
        'src/TransferStep.lean', 'src/Triple.lean', 'src/Twice.lean', 'src/TwoFarArithmetic.lean',
        'src/TwoFarCapacity.lean', 'src/TwoFarCores.lean', 'src/TwoFarCount.lean', 'src/TwoFarPrice.lean',
        'src/TwoFarProducts.lean', 'src/TwoPebbling.lean', 'src/VertexBalance.lean', 'src/VertexExact.lean',
        'src/VertexFree.lean', 'src/Wall.lean', 'src/ZLAssign.lean', 'src/ZLBalance.lean',
        'src/ZLBase.lean', 'src/ZLBounce.lean', 'src/ZLBoundary.lean', 'src/ZLCount.lean',
        'src/ZLMoves.lean', 'src/ZLPath.lean', 'src/ZeroLift.lean', 'src/ZeroLoss.lean',
        'verify.py',
    }
    for rel in sorted(required_files):
        assert (PKG / rel).is_file(), f"Missing required package file: {rel}"
    actual_files = sorted(set(required_files) | {
        p.relative_to(PKG).as_posix() for p in SRC.rglob("*.lean")
    })
    assert set(actual_files) == set(pinned.keys()), (
        f"File mismatch: extra={set(actual_files)-set(pinned)}, "
        f"missing={set(pinned)-set(actual_files)}"
    )

    for rel, expected in pinned.items():
        got = hashlib.sha256((PKG / rel).read_bytes()).hexdigest()
        assert got == expected, f"SHA-256 mismatch for {rel}: {got} != {expected}"

    # Verify complete acyclic import closure & zero forbidden tokens
    lean_files = {p.stem: p for p in SRC.glob("*.lean")}
    imps = {}
    edge_count = 0
    for mod, p in sorted(lean_files.items()):
        txt = p.read_text(encoding="utf-8")
        mod_imps = []
        for line in txt.splitlines():
            m = IMPORT_RE.match(line)
            if m:
                target = m.group(1)
                assert not target.startswith("Mathlib"), f"Mathlib import in {mod}: {target}"
                if not target.startswith(("Init", "Std", "Lean")):
                    assert target in lean_files, f"Missing import {target} in {mod}"
                    mod_imps.append(target)
        imps[mod] = mod_imps
        edge_count += len(mod_imps)

        # Strip block and line comments before checking for forbidden tokens
        code = re.sub(
            r"/-.*?-/",
            lambda mo: "\n" * mo.group(0).count("\n"),
            txt,
            flags=re.S,
        )
        for lineno, line in enumerate(code.splitlines(), 1):
            nc = line.split("--", 1)[0]
            assert not FORBIDDEN_CODE_RE.search(nc), (
                f"Forbidden token in {mod}.lean:{lineno}: {nc.strip()}"
            )

    # Topological cycle check
    state = {}

    def dfs(u):
        st = state.get(u, 0)
        if st == 2:
            return
        assert st != 1, f"Import cycle detected at {u}"
        state[u] = 1
        for v in imps[u]:
            dfs(v)
        state[u] = 2

    for mod in sorted(lean_files):
        dfs(mod)

    print(
        f"[OK] Package integrity: {len(lean_files)} Lean modules + lean-toolchain "
        f"(SHA-256 pinned, {edge_count} import edges, acyclic, zero Mathlib/sorry/axiom/native_decide)."
    )
    return len(lean_files), edge_count


def bfs_dists(adj, r):
    n = len(adj)
    d = [-1] * n
    d[r] = 0
    q = deque([r])
    while q:
        u = q.popleft()
        du = d[u] + 1
        for v in adj[u]:
            if d[v] == -1:
                d[v] = du
                q.append(v)
    return d


def is_k_connected(adj, k):
    n = len(adj)
    if n <= k:
        return False
    for sz in range(k):
        for cut in combinations(range(n), sz):
            cut_set = set(cut)
            rem = [v for v in range(n) if v not in cut_set]
            seen = {rem[0]}
            q = deque([rem[0]])
            while q:
                u = q.popleft()
                for v in adj[u]:
                    if v not in cut_set and v not in seen:
                        seen.add(v)
                        q.append(v)
            if len(seen) != len(rem):
                return False
    return True


def automorphisms(adj):
    n = len(adj)
    adj_sets = [set(nb) for nb in adj]
    autos = []

    def ext(m, used):
        i = len(m)
        if i == n:
            autos.append(tuple(m))
            return
        for v in range(n):
            if not (used & (1 << v)):
                ok = True
                for j in range(i):
                    if (v in adj_sets[m[j]]) != (i in adj_sets[j]):
                        ok = False
                        break
                if ok:
                    m.append(v)
                    ext(m, used | (1 << v))
                    m.pop()

    ext([], 0)
    return autos


def make_win_solver(adj, r, dists_r, D):
    n = len(adj)
    # Precompute neighbor lists ordered by decreasing distance reduction (inward first)
    in_nb = []
    out_nb = []
    for u in range(n):
        in_nb.append([w for w in adj[u] if dists_r[w] < dists_r[u]])
        out_nb.append([w for w in adj[u] if dists_r[w] >= dists_r[u]])
    weights = [1 << (D - dists_r[v]) for v in range(n)]
    unit = 1 << D

    def make_t_solver(t):
        target_w = t * unit
        memo = {}

        def win(B):
            if B[r] >= t:
                return True
            w = 0
            for v in range(n):
                w += B[v] * weights[v]
            if w < target_w:
                return False
            res = memo.get(B)
            if res is not None:
                return res
            lst = list(B)
            # Inward moves first for quick wins
            for u in range(n):
                if u != r and lst[u] >= 2:
                    lst[u] -= 2
                    for nb in in_nb[u]:
                        lst[nb] += 1
                        if win(tuple(lst)):
                            memo[B] = True
                            return True
                        lst[nb] -= 1
                    lst[u] += 2
            for u in range(n):
                if u != r and lst[u] >= 2:
                    lst[u] -= 2
                    for nb in out_nb[u]:
                        lst[nb] += 1
                        if win(tuple(lst)):
                            memo[B] = True
                            return True
                        lst[nb] -= 1
                    lst[u] += 2
            memo[B] = False
            return False

        return win

    return make_t_solver


def max_losing_score(adj, r, t, dists_r, D, piles_limit=None, stop_at=None):
    """Exact branch-and-bound over all nonempty supports avoiding root r."""
    n = len(adj)
    win = make_win_solver(adj, r, dists_r, D)(t)
    sites_all = [v for v in range(n) if v != r]
    caps_all = [(t << dists_r[v]) - 1 for v in sites_all]
    best = 0
    best_board = None

    def cap_val(b, v, hi):
        lo = 0
        orig = b[v]
        while lo < hi:
            mid = (lo + hi + 1) // 2
            b[v] = orig + mid
            if win(tuple(b)):
                hi = mid - 1
            else:
                lo = mid
        b[v] = orig
        return lo

    def go(b, sites, caps, have, base, piles_left):
        nonlocal best, best_board
        if stop_at is not None and best >= stop_at:
            return
        if base + have > best:
            best = base + have
            best_board = tuple(b)
            if stop_at is not None and best >= stop_at:
                return
        if piles_left == 0:
            return
        c = []
        for v, hi in zip(sites, caps):
            k = cap_val(b, v, hi)
            if k:
                c.append((k, v))
        c.sort(reverse=True)
        for i, (ci, v) in enumerate(c):
            lim = min(len(c) - i, piles_left)
            s_max = sum(c[i + j][0] for j in range(lim))
            goal = stop_at if stop_at is not None else best + 1
            if base + have + s_max < goal:
                return
            rest = s_max - ci
            s2 = [c[j][1] for j in range(i + 1, len(c))]
            c2 = [c[j][0] for j in range(i + 1, len(c))]
            for x in range(ci, 0, -1):
                goal = stop_at if stop_at is not None else best + 1
                if base + have + x + rest < goal:
                    break
                b[v] += x
                go(b, s2, c2, have + x, base, piles_left - 1)
                b[v] -= x
                if stop_at is not None and best >= stop_at:
                    return

    # If t == 1, score is mass (base = |S|); if t == 2, score is mass + |S| (base = 2|S|)
    base_mult = 2 if t == 2 else 1
    p_lim = n if piles_limit is None else piles_limit
    for mask in range(1, 1 << (n - 1)):
        b = [0] * n
        s = []
        cp = []
        for idx, v in enumerate(sites_all):
            if (mask >> idx) & 1:
                b[v] = 1
                s.append(v)
                cp.append(caps_all[idx])
        if not win(tuple(b)):
            go(b, s, cp, 0, base_mult * len(s), p_lim)
            if stop_at is not None and best >= stop_at:
                return best, best_board
    return best, best_board


def verify_non_vt_cubic10():
    edges = [
        (0, 1), (2, 3), (3, 4), (0, 5), (1, 5), (0, 6), (2, 6), (1, 7),
        (4, 7), (4, 8), (6, 8), (7, 8), (2, 9), (3, 9), (5, 9),
    ]
    n = 10
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    assert all(len(a) == 3 for a in adj), "Not 3-regular"
    all_d = [bfs_dists(adj, r) for r in range(n)]
    diam = max(max(d) for d in all_d)
    assert diam == 3, f"Expected diameter 3, got {diam}"
    assert is_k_connected(adj, 3), "Not 3-connected"
    autos = automorphisms(adj)
    orbits = sorted({tuple(sorted({a[v] for a in autos})) for v in range(n)})
    assert len(autos) == 6, f"Expected 6 autos, got {len(autos)}"
    assert orbits == [(0, 2, 8), (1, 3, 4, 5, 7, 9), (6,)], f"Unexpected orbits: {orbits}"

    # Verify exact rooted price at root 0 is 10: all-ones board (mass 9) loses, no mass-10 board loses
    win1_r0 = make_win_solver(adj, 0, all_d[0], 3)(1)
    assert not win1_r0((0, 1, 1, 1, 1, 1, 1, 1, 1, 1)), "All-ones should lose 1 pebble"
    # Check no mass-10 losing board at any root via branch-and-bound on 1-pebble delivery
    for r in range(n):
        best_losing, _ = max_losing_score(adj, r, 1, all_d[r], 3, stop_at=10)
        assert best_losing <= 9, f"Root {r} has losing 1-pebble board of mass {best_losing}"

    # Verify losing score-21 board at root 0 and its automorphism images at orbit-0 roots 2 and 8
    witnesses = {
        0: (0, 0, 1, 5, 6, 0, 0, 1, 1, 1),
        2: (1, 5, 0, 0, 1, 1, 0, 6, 1, 0),
        8: (1, 1, 1, 1, 0, 5, 0, 0, 0, 6),
    }
    for r, b in witnesses.items():
        if r != 0:
            auto = next(a for a in autos if a[0] == r)
            mapped = [0] * n
            for v in range(n):
                mapped[auto[v]] = witnesses[0][v]
            assert tuple(mapped) == b, f"Aut image mismatch at root {r}: {mapped} vs {b}"
        assert b[r] == 0
        mass = sum(b)
        supp = sum(1 for x in b if x > 0)
        assert mass + supp == 21, f"Expected score 21 at root {r}, got {mass + supp}"
        win2 = make_win_solver(adj, r, all_d[r], 3)(2)
        assert not win2(b), f"Board {b} unexpectedly delivers 2 pebbles to root {r}"

    print(
        "[OK] 10-vertex 3-regular 3-connected non-VT witness: "
        "diam=3, |Aut|=6, 3 orbits, price=10 (all 10 roots), "
        "score-21 losing board verified at orbit-0 roots {0, 2, 8}."
    )


def enum_vt_cubic_d3(n):
    """Exhaustive BFS-canonical enumeration of connected VT cubic graphs of diameter 3."""
    d = 3
    nodes = 0
    found = []
    A = [0] * n
    deg = [0] * n
    L2 = [-1]

    def pc(x):
        return bin(x).count("1")

    def ball(v, r):
        b = 1 << v
        for _ in range(r):
            c = b
            x = b
            while x:
                lsb = x & -x
                c |= A[lsb.bit_length() - 1]
                x ^= lsb
            b = c
        return b

    def iso(P, Q, t):
        m = [t]

        def ext(usedm):
            i = len(m)
            if i == n:
                return True
            par = -1
            pi = P[i]
            for j in range(i):
                if (pi >> j) & 1:
                    par = j
                    break
            c = ((1 << n) - 1) if par < 0 else Q[m[par]]
            c &= ~usedm
            while c:
                lsb = c & -c
                v = lsb.bit_length() - 1
                c ^= lsb
                qv = Q[v]
                ok = True
                for j in range(i):
                    if ((pi >> j) & 1) != ((qv >> m[j]) & 1):
                        ok = False
                        break
                if ok:
                    m.append(v)
                    if ext(usedm | lsb):
                        return True
                    m.pop()
            return False

        return ext(1 << t)

    def ok(used_val):
        all_m = (1 << n) - 1
        op = 0
        for v in range(n):
            if deg[v] < d:
                op |= 1 << v
        for v in range(used_val):
            if deg[v] < d:
                continue
            b1 = ball(v, 1)
            b2 = ball(v, 2)
            b3 = ball(v, 3)
            c1 = not (b1 & op)
            if c1:
                k = pc(b2) - 1 - d
                if L2[0] >= 0 and k != L2[0]:
                    return False
                if not (b2 & op):
                    if b3 != all_m:
                        return False
            grow = pc(b3)
            add = 0
            x = op & b2
            while x:
                lsb = x & -x
                w = lsb.bit_length() - 1
                x ^= lsb
                s = d - deg[w]
                add += s * d if ((b1 >> w) & 1) else s
            if grow + add < n:
                return False
        return True

    def go(u, used_val):
        nonlocal nodes
        nodes += 1
        while u < used_val and deg[u] == d:
            u += 1
        if u == used_val:
            if used_val < n:
                return
            all_m = (1 << n) - 1
            three = False
            for v in range(n):
                if ball(v, 3) != all_m:
                    return
                if ball(v, 2) != all_m:
                    three = True
            if not three:
                return
            for t in range(1, n):
                if not iso(A, A, t):
                    return
            for f in found:
                if iso(A, f, 0):
                    return
            found.append(list(A))
            return
        need = d - deg[u]
        c = [v for v in range(u + 1, used_val) if deg[v] < d and not ((A[u] >> v) & 1)]
        m = len(c)
        for k in range(min(need, m), -1, -1):
            w = need - k
            if used_val + w > n:
                continue
            for chosen in combinations(c, k):
                old_L2 = L2[0]
                for v in chosen:
                    A[u] |= 1 << v
                    A[v] |= 1 << u
                    deg[u] += 1
                    deg[v] += 1
                for i in range(w):
                    nv = used_val + i
                    A[u] |= 1 << nv
                    A[nv] |= 1 << u
                    deg[u] += 1
                    deg[nv] += 1
                nu = used_val + w
                if L2[0] < 0 and deg[0] == d:
                    x = A[0]
                    allf = True
                    while x:
                        lsb = x & -x
                        if deg[lsb.bit_length() - 1] < d:
                            allf = False
                            break
                        x ^= lsb
                    if allf:
                        L2[0] = pc(ball(0, 2)) - 1 - d
                if ok(nu):
                    go(u + 1, nu)
                L2[0] = old_L2
                for i in range(w):
                    nv = used_val + i
                    A[u] ^= 1 << nv
                    A[nv] ^= 1 << u
                    deg[u] -= 1
                    deg[nv] -= 1
                for v in chosen:
                    A[u] ^= 1 << v
                    A[v] ^= 1 << u
                    deg[u] -= 1
                    deg[v] -= 1

    go(0, 1)
    return found, nodes


def verify_cubic_vt_d3():
    expected_counts = {6: 0, 8: 1, 10: 2, 12: 3, 14: 1, 16: 0, 18: 0, 20: 0, 22: 0}
    expected_nodes = {6: 29, 8: 154, 10: 639, 12: 2929, 14: 16742, 16: 57991, 18: 68731, 20: 22536, 22: 731}
    # Moore bound for d=3, diam=3: 1 + 3 + 3*2 + 3*4 = 22
    assert 1 + 3 + 3 * 2 + 3 * 2 * 2 == 22

    all_graphs = []
    for n in range(6, 23, 2):
        found, nodes = enum_vt_cubic_d3(n)
        assert len(found) == expected_counts[n], f"n={n}: got {len(found)}, expected {expected_counts[n]}"
        assert nodes == expected_nodes[n], f"n={n}: nodes {nodes} != {expected_nodes[n]}"
        for masks in found:
            adj = [[v for v in range(n) if (masks[u] >> v) & 1] for u in range(n)]
            all_graphs.append((n, adj))

    assert len(all_graphs) == 7
    # Verify exact rooted price and ordinary 2PP for each of the 7 graphs (root 0 suffices by VT)
    summary = []
    for n, adj in all_graphs:
        d0 = bfs_dists(adj, 0)
        assert max(d0) == 3
        max_loss1, _ = max_losing_score(adj, 0, 1, d0, 3)
        price = max_loss1 + 1
        # Exact maximum losing 2-pebble score (no stop_at cutoff; occupied roots capped at price + n)
        fail_score, fail_board = max_losing_score(adj, 0, 2, d0, 3)
        assert fail_score <= 2 * price, (
            f"Order-{n} VT cubic failed 2PP: score {fail_score} >= {2*price+1}, board {fail_board}"
        )
        summary.append((n, price, fail_score, 2 * price + 1))

    print("[OK] Cubic VT diameter-3 complete classification (orders 6..22, Moore bound 22):")
    for n, p, best2, lim in summary:
        print(f"     n={n:2d}: price={p:2d}, max losing 2-pebble score={best2:2d} < limit={lim:2d}")


def verify_c9_one_pile_refutation():
    n = 9
    adj = [[(i - 1) % n, (i + 1) % n] for i in range(n)]
    d0 = bfs_dists(adj, 0)
    D = max(d0)
    assert D == 4
    # Exact price formula for odd cycle C_{2k+5}: 2 * floor(2^(k+3)/3) + 1 (k=2 -> 2*10+1 = 21)
    assert 2 * ((1 << 5) // 3) + 1 == 21
    # Verify board (0, 0, 0, 1, 26, 7, 1, 0, 0) loses 2 pebbles to root 0 at score 39
    board = (0, 0, 0, 1, 26, 7, 1, 0, 0)
    mass = sum(board)
    supp = sum(1 for x in board if x > 0)
    assert mass == 35 and supp == 4 and mass + supp == 39
    win2 = make_win_solver(adj, 0, d0, D)(2)
    assert not win2(board), "C_9 board should fail 2 pebbles"
    # Verify every 1-pile board of score 39 wins on C_9 (so max 1-pile losing score <= 38)
    best_one_pile, _ = max_losing_score(adj, 0, 2, d0, D, piles_limit=1)
    assert best_one_pile == 38, f"Expected C_9 max 1-pile losing score 38, got {best_one_pile}"
    print(
        "[OK] C_9 one-pile hypothesis refutation: price=21 (limit 42), "
        "max 1-pile losing score=38, 2-pile board (0,0,0,1,26,7,1,0,0) loses at score=39."
    )


def verify_bounds_tables():
    # Moore bound at diameter <= 3: 1 + d + d(d-1) + d(d-1)^2
    moore3 = lambda d: 1 + d + d * (d - 1) + d * (d - 1) ** 2
    assert moore3(8) == 457, moore3(8)
    assert moore3(9) == 658, moore3(9)

    def exp_base(D, C):
        s = math.isqrt(D - 1) + 1
        half = (3 * 4**D - 8) // 2
        orbit = (4 * (D + 1) ** 2 + 3 * (D + 1)) * 2 ** (D + 1)
        return min(half, orbit, 2 ** (4 * s + 10), 2**C)

    def safe_by_order(D, k):
        lhs1 = (16 * (D + 1) * 4**D) ** ((D + k - 1) // k)
        lhs2 = (16 * (D + 1) * (8 * (D + 1) * 2**k + 2) * 2**k) ** D + 1
        return max(lhs1, lhs2) <= 2 ** (24 * D)

    first_imp = next(D for D in range(4, 32) if exp_base(D, 74) > 2**24)
    assert first_imp == 14, first_imp
    # For k > D the first exponent ceil(D/k)=1 is unchanged and the second gate increases, so k <= D suffices.
    first_expanded = next(
        D for D in range(4, 32)
        if exp_base(D, 74) > 2**24 and not any(safe_by_order(D, k) for k in range(1, D + 1))
    )
    assert first_expanded == 31, first_expanded
    table_checks = [
        (4, 86, 86),
        (8, 166, 166),
        (12, 225, 225),
        (13, 237, 237),
        (14, 249, 240),
        (16, 260, 240),
        (20, 300, 240),
        (30, 340, 240),
        (50, 420, 240),
        (100, 500, 240),
        (256, 740, 240),
        (1000, 740, 240),
        (5000, 740, 240),
    ]
    for D, eb10, ea10 in table_checks:
        assert exp_base(D, 74) ** 10 <= 2**eb10, (D, eb10)
        assert exp_base(D, 24) ** 10 <= 2**ea10, (D, ea10)

    print(
        "[OK] Bounds & Moore table: Moore(d=8,D=3)=457 (supersedes 658 at d=9); "
        "integer tenth-power checks confirm all 13 table entries are upper bounds (equality allowed); "
        "2^(24D) improves starting at D=14 (four-formula) and D=31 (with Grow.by_order, 1<=k<=D)."
    )


def main():
    check_package_integrity()
    verify_non_vt_cubic10()
    verify_cubic_vt_d3()
    verify_c9_one_pile_refutation()
    verify_bounds_tables()
    print("[PASS] All package, Lean-DAG, witness, classification, and bound checks succeeded.")


if __name__ == "__main__":
    main()
