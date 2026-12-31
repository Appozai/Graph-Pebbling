#!/usr/bin/env python3
"""Standalone read-only verifier for Paper J2: Class 0 Kneser Graphs Beyond Diameter Three."""

if not __debug__:
    raise SystemExit("ERROR: verify.py must not be run with python -O (assertions required).")

import hashlib
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path
from time import monotonic

ROOT = Path(__file__).resolve().parent


def check_diam_4_coverage() -> dict[str, int]:
    """Verify diameter <= 4 iff k <= 3s + 1 and full coverage by J2 + J."""
    for s in range(1, 30):
        for k in range(1, 4 * s + 5):
            diam = (k - 1 + s - 1) // s + 1  # ceil((k-1)/s) + 1
            assert (diam <= 4) == (k <= 3 * s + 1), (s, k, diam)
        if s >= 3:
            assert 3 * s + 1 <= 2 * s * (s + 1) + 1
            # Unbounded diameter check at k = 2s(s+1)+1
            k_top = 2 * s * (s + 1) + 1
            diam_top = (k_top - 1 + s - 1) // s + 1
            assert diam_top == 2 * s + 3, (s, k_top, diam_top)
        elif s == 2:
            assert 3 * s + 1 == 7 <= 9
        else:
            assert 3 * s + 1 == 4
    return {"s_max": 29}


def check_layer_route_uniform() -> tuple[int, int]:
    """Exhaustively check destination counts and condition (1) for s=3..20, 2s+2 <= k <= 2s(s+1)+1."""
    t0 = monotonic()
    triples = 0
    for s in range(3, 21):
        k_max = 2 * s * (s + 1) + 1
        for k in range(2 * s + 2, k_max + 1):
            if monotonic() - t0 > 60:
                raise SystemExit("TIMEOUT: uniform check exceeded 60s")
            d = comb(k, s)
            D = comb(2 * s, s)
            assert 2 * D <= d, (s, k, D, d)
            for j in range(s + 1, k):
                b = k - j
                low = (j - 1) // s
                high = (b + s - 1) // s
                if low < high:
                    a = low
                    assert a * s < j <= (a + 1) * s and b > a * s
                    assert a <= s
                    h = 2 * a + 2
                    p = j
                    dest = comb(j, a * s) * comb(k + s - j - 1, (a + 1) * s - j)
                    need = comb((a + 1) * s, s)
                else:
                    a = high
                    assert (a - 1) * s < b <= a * s and j > a * s
                    assert a <= s + 1
                    h = 2 * a + 1
                    p = b + s
                    dest = comb(b, (a - 1) * s) * comb(k - b, a * s - b)
                    need = comb(a * s, s)
                assert dest >= need, (s, k, j, h, dest, need)
                assert 2 * (p - s) <= k, (s, k, j, p)
                assert 2 ** s * comb(p - s, s) <= d, (s, k, j, p)
                lhs = comb(p, s) * (d - comb(p - s, s))
                rhs = (2 ** (h - 2)) * d
                assert lhs >= rhs, (s, k, j, h, lhs, rhs)
                triples += 1
    return triples, 20


def check_s2_two_schedules() -> list[dict[str, object]]:
    """Enumerate ordered links (Q, R) for s=2, k=6..9 and verify both schedules."""
    def subsets(seq, r):
        return [frozenset(t) for t in combinations(sorted(seq), r)]

    results = []
    for k in range(6, 10):
        I = frozenset(range(k + 2))
        gates = subsets(I, 2)
        links = [(q, r) for q in gates for r in gates if not (q & r)]
        d = comb(k, 2)
        assert len(links) == len(gates) * d
        prot = {t: 0 for t in subsets(I, 4)}
        for q, r in links:
            prot[q | r] += 1
        assert set(prot.values()) == {6}
        diam = (k - 1 + 1) // 2 + 1

        row_summary = []
        for j in range(3, k):
            X = frozenset(range(j))
            b = k - j
            level = 3 if b <= 2 else (4 if j <= 4 else 5)
            counts = []
            min_choices = []
            for mode in (0, 1):
                def marked(P, q, r):
                    return q <= P and not (r <= P)

                def use(q, r):
                    if j == 3 and mode == 1:
                        return len(q & X) == 1 and not (r & X)
                    return marked(X if level == 4 else I - X, q, r)

                cnt = 0
                fewest = 10 ** 9
                for q, r in links:
                    if not use(q, r):
                        continue
                    assert not use(r, q)
                    cnt += 1
                    if level == 3:
                        assert not (q & X) and j >= 2
                        continue
                    if level == 4:
                        cands = [P for P in subsets(I, 4) if X <= P and marked(P, q, r)]
                        if mode == 1 and j == 3:
                            cands = [P for P in cands if P == (X | q)]
                        assert (q | r) not in cands
                        elig = len(cands) * comb(j, 2)
                        req_m = 3 if mode == 1 else (12 if k == 6 else 6)
                        assert elig >= req_m, (k, j, mode, elig, req_m)
                    else:
                        cands = [P for P in subsets(I - X, 4) if marked(P, q, r)]
                        elig = len(cands) * comb(j, k - 4)
                        assert elig >= 6, (k, j, mode, elig)
                    fewest = min(fewest, elig)
                counts.append(cnt)
                min_choices.append(fewest if level > 3 else None)
                if j == 3:
                    expected = 3 * (k - 1) * comb(k - 2, 2) if mode == 1 else 3 * d
                    assert cnt == expected, (k, mode, cnt, expected)
            assert 2 * counts[0] + counts[1] >= 3 * d * (2 ** (level - 2)), (k, j, level, counts)
            row_summary.append((j, level, counts, min_choices))
        first = Fraction(d) if k > 6 else Fraction(d, 2)
        weighted_fee = (2 * first + 2 * d) / 3 + 12
        assert weighted_fee <= 2 * d, (k, weighted_fee, 2 * d)
        results.append({
            "k": k, "n": 2 * k + 2, "d": d, "diam": diam,
            "links": len(links), "fee": str(weighted_fee), "cap": 2 * d,
            "rows": len(row_summary),
        })
    return results


def cond_one_holds(s: int, k: int) -> bool:
    d = comb(k, s)
    if d < 2 * comb(2 * s, s):
        return False
    for j in range(s + 1, k):
        b = k - j
        low = (j - 1) // s
        high = (b + s - 1) // s
        if low < high:
            a = low
            h = 2 * a + 2
            p = j
        else:
            a = high
            h = 2 * a + 1
            p = b + s
        if comb(p, s) * (d - comb(p - s, s)) < (2 ** (h - 2)) * d:
            return False
    return True


def compare_with_paper_j() -> list[tuple[int, int, int, int, int]]:
    """Return (s, J_quad, J_binom, J2_uniform, J2_cond1_max) for s=3..12."""
    rows = []
    for s in range(3, 13):
        j_quad = s * s + s - 1
        j_bin = 1
        for k in range(1, 4 * s * s + 50):
            M = max(0, k - s + 1) // 2
            if 4 * comb(M, s) <= comb(M + s, s):
                j_bin = k
            else:
                break
        j2_unif = 2 * s * (s + 1) + 1
        # Verify uniform is strictly wider than J's binomial criterion for s=3..12
        assert j2_unif > j_bin, (s, j2_unif, j_bin)
        j2_num = j2_unif
        for k in range(j2_unif + 1, 2000):
            if cond_one_holds(s, k):
                j2_num = k
            else:
                break
        # Permanent-failure certificate at k_fail = j2_num + 1: binom(p, s) < 2^(h-2) independent of d
        perm_low = {3: 16, 4: 33, 5: 56, 6: 91, 11: 386, 12: 469}
        perm_high = {7: 127, 8: 177, 9: 235, 10: 301}
        k_fail = j2_num + 1
        if s in perm_low:
            j = perm_low[s]
            a = (j - 1) // s
            assert a < ((k_fail - j) + s - 1) // s, (s, k_fail, j)
            p, h = j, 2 * a + 2
        else:
            b = perm_high[s]
            a = (b + s - 1) // s
            assert ((k_fail - b - 1) // s) >= a, (s, k_fail, b)
            p, h = b + s, 2 * a + 1
        assert comb(p, s) < (1 << (h - 2)), (s, k_fail, p, h)
        rows.append((s, j_quad, j_bin, j2_unif, j2_num))
    return rows


def check_odd_graph_barriers() -> dict[str, str]:
    """Verify exact arithmetic thresholds for conditional odd-graph bounds at k >= 128."""
    # Single-source central fee at k = 128: 81 * 512 * (2k + 8) <= 8 * k^3
    for k in range(128, 300):
        assert 81 * 512 * (2 * k + 8) <= 8 * (k ** 3), k
        # Two-pair avoidance expected hits < 1
        lhs = Fraction(2, k) * (Fraction(k, 4) + Fraction(k, 32) + 20) + \
              Fraction(4, k * k) * (Fraction(k * k, 48) + k + 8)
        assert lhs < 1, (k, lhs)
    lhs_128 = Fraction(2, 128) * (Fraction(128, 4) + Fraction(128, 32) + 20) + \
              Fraction(4, 128 * 128) * (Fraction(128 * 128, 48) + 128 + 8)
    # Check pair-charging inequality at k >= 128: k(q-1) > 4H + 2q(q-1) for 48H <= k^2, q = k//8 + 1
    for k in range(128, 300):
        q = k // 8 + 1
        H_max = (k * k) // 48
        assert k * (q - 1) > 4 * H_max + 2 * q * (q - 1), (k, q, H_max)
    # Check gate-selection inequality: (k+1)*(k) > 32*(H_max + k + 1)
    for k in range(128, 300):
        H_max = (k * k) // 48
        assert (k + 1) * k > 32 * (H_max + k + 1), (k, H_max)
    return {"avoid_k128": f"{lhs_128} ({float(lhs_128):.6f} < 1)"}


def check_manifest() -> int:
    manifest = ROOT / "SOURCES.sha256"
    assert manifest.is_file(), f"Missing SOURCES.sha256 in {ROOT}"
    checked = 0
    for line in manifest.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        expected, rel = line.split(None, 1)
        target = ROOT / rel
        assert target.exists(), f"Missing file in manifest: {rel}"
        digest = hashlib.sha256(target.read_bytes()).hexdigest()
        assert digest == expected, f"SHA-256 mismatch for {rel}: {digest} != {expected}"
        checked += 1
    return checked


def main() -> None:
    d4 = check_diam_4_coverage()
    print(f"PASS: diameter <= 4 coverage and unbounded-diameter check (s <= {d4['s_max']})")

    triples, smax = check_layer_route_uniform()
    print(f"PASS: uniform layer-routing condition (1) checked for {triples:,} (s,k,j) triples (3 <= s <= {smax})")

    s2_res = check_s2_two_schedules()
    print("PASS: s=2 two-schedule enumeration (k=6..9):")
    for r in s2_res:
        print(f"  K({r['n']},{r['k']}): diam={r['diam']}, d={r['d']}, links={r['links']}, fee={r['fee']} <= {r['cap']}")

    cmp_rows = compare_with_paper_j()
    print("PASS: pointwise comparison vs Paper J (s, J_quad, J_binom, J2_uniform, J2_cond1_max):")
    for row in cmp_rows:
        print(f"  s={row[0]:2d}: J_quad={row[1]:3d}, J_binom={row[2]:3d}, J2_unif={row[3]:3d}, J2_cond1={row[4]:3d}")

    odd_info = check_odd_graph_barriers()
    print(f"PASS: odd-graph k=128..299 barrier arithmetic; E[hits] at k=128 = {odd_info['avoid_k128']}")

    mcnt = check_manifest()
    if mcnt > 0:
        print(f"PASS: SOURCES.sha256 verified ({mcnt} pinned files)")
    else:
        raise AssertionError("SOURCES.sha256 missing or empty")



def _assert_exact_pin_set():
    import hashlib as _hashlib
    from pathlib import Path as _Path
    _pkg = _Path(__file__).resolve().parent
    _manifest = _pkg / "SOURCES.sha256"
    assert _manifest.is_file(), f"Missing SOURCES.sha256 in {_pkg}"
    _required = {
        'lake-manifest.json',
        'lakefile.toml',
        'lean-toolchain',
        'src/BatchRounding.lean',
        'src/KneserShells.lean',
        'src/LayerRouting.lean',
        'src/OddGraphBarriers.lean',
        'src/PaperJ2Audit.lean',
        'src/ParameterRanges.lean',
        'src/PebblingBasic.lean',
        'verify.py',
    }
    for _rel in sorted(_required):
        assert (_pkg / _rel).is_file(), f"Missing required package file: {_rel}"
    _pinned = {}
    for _raw in _manifest.read_text(encoding="utf-8").splitlines():
        _line = _raw.strip()
        if not _line:
            continue
        _parts = _line.split(None, 1)
        assert len(_parts) == 2, f"Malformed SOURCES.sha256 line: {_line!r}"
        _digest = _parts[0]
        _rel = _parts[1].lstrip("*").removeprefix("./")
        assert len(_digest) == 64 and all(_c in "0123456789abcdef" for _c in _digest), f"Bad digest for {_rel}"
        assert _rel not in _pinned, f"Duplicate pin in SOURCES.sha256: {_rel}"
        _pinned[_rel] = _digest
    _expected = set(_required) | {
        _p.relative_to(_pkg).as_posix()
        for _p in (_pkg / "src").rglob("*.lean")
    }
    assert set(_pinned) == _expected, (
        f"SOURCES.sha256 inventory mismatch: unpinned={sorted(_expected - set(_pinned))}, extra={sorted(set(_pinned) - _expected)}"
    )
    for _rel, _exp in sorted(_pinned.items()):
        _act = _hashlib.sha256((_pkg / _rel).read_bytes()).hexdigest()
        assert _act == _exp, f"SHA-256 mismatch for {_rel}: {_act} != {_exp}"

if __name__ == "__main__":
    _assert_exact_pin_set()
    main()
