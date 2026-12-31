#!/usr/bin/env python3
"""
Standalone exact rational verifier for Paper B21:
"Laplacian Spectra and Effective Resistance on Cartesian Products".

Uses only the Python standard library with exact fractions.Fraction arithmetic
(no floating point, no numpy). Verifies:
  1. Toolchain / manifest pin integrity and Lean source checksums (required).
  2. Kronecker-sum Laplacian identity L_{G □ H} = L_G ⊗ I + I ⊗ L_H,
     vertex/edge counts, and binomial power-trace identities (k <= 5) on concrete products:
     K_2 □ K_2, P_3 □ K_2, C_4 □ K_2, K_3 □ K_2, and C_5 □ K_2.
  3. Exact Moore-Penrose equations (all 4) and two-sided zero-mean projector
     identities for the exact rational Laplacian pseudoinverse L^+ (computed via
     exact Gaussian elimination on the augmented system L + (1/n) J, since
     L^+ = (L + (1/n) J)^{-1} - (1/n) J for every connected graph).
  4. Characteristic-polynomial factorization identity det(xI - L_{G □ H}) =
     prod_{i,j} (x - (mu_i + nu_j)) for the four rational-spectrum products
     (C_5 □ K_2 has irrational factor spectrum and is checked via Kronecker sum and traces).
  5. Zero-mean Poisson existence/uniqueness, dipole potential drop = R_eff,
     Dirichlet and flow energy of the electrical flow = R_eff.
  6. Resistance subadditivity R_{G □ H}((s,u),(t,v)) <= R_G(s,t) + R_H(u,v)
     for ALL vertex pairs, and STRICT horizontal/vertical fiber contractions
     for ALL distinct endpoints on every tested product.
"""

if not __debug__:
    raise SystemExit("verify.py must not be run with optimization (-O); assertions are required.")

import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path


def make_kn(n: int):
    return [(i, j) for i in range(n) for j in range(i + 1, n)]


def make_pn(n: int):
    return [(i, i + 1) for i in range(n - 1)]


def make_cn(n: int):
    return [(i, (i + 1) % n) for i in range(n)]


def cartesian_product(n1: int, e1, n2: int, e2):
    """Return (n, edges) for G □ H with vertex (u, v) indexed as u * n2 + v."""
    edges = []
    for u, u2 in e1:
        for v in range(n2):
            edges.append((u * n2 + v, u2 * n2 + v))
    for u in range(n1):
        for v, v2 in e2:
            edges.append((u * n2 + v, u * n2 + v2))
    return n1 * n2, edges


def laplacian(n: int, edges):
    L = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for u, v in edges:
        assert u != v
        L[u][u] += 1
        L[v][v] += 1
        L[u][v] -= 1
        L[v][u] -= 1
    return L


def mat_mul(A, B):
    m, k, p = len(A), len(A[0]), len(B[0])
    assert k == len(B)
    return [
        [sum(A[i][r] * B[r][j] for r in range(k)) for j in range(p)]
        for i in range(m)
    ]


def mat_vec(A, x):
    return [sum(A[i][j] * x[j] for j in range(len(x))) for i in range(len(A))]


def mat_transpose(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def mat_sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_eq(A, B):
    return len(A) == len(B) and len(A[0]) == len(B[0]) and all(
        A[i][j] == B[i][j] for i in range(len(A)) for j in range(len(A[0]))
    )


def eye(n: int):
    return [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]


def kron(A, B):
    ra, ca = len(A), len(A[0])
    rb, cb = len(B), len(B[0])
    out = [[Fraction(0) for _ in range(ca * cb)] for _ in range(ra * rb)]
    for i in range(ra):
        for j in range(ca):
            aij = A[i][j]
            if aij == 0:
                continue
            for p in range(rb):
                for q in range(cb):
                    out[i * rb + p][j * cb + q] = aij * B[p][q]
    return out


def zero_mean_projector(n: int):
    inv_n = Fraction(1, n)
    return [
        [Fraction(1 if i == j else 0) - inv_n for j in range(n)]
        for i in range(n)
    ]


def mat_inv(A):
    """Exact matrix inverse over Q via Gauss-Jordan elimination."""
    n = len(A)
    aug = [list(A[i]) + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if aug[r][col] != 0:
                pivot = r
                break
        assert pivot is not None, "Matrix is singular"
        aug[col], aug[pivot] = aug[pivot], aug[col]
        piv = aug[col][col]
        aug[col] = [x / piv for x in aug[col]]
        for r in range(n):
            if r == col:
                continue
            factor = aug[r][col]
            if factor != 0:
                aug[r] = [aug[r][j] - factor * aug[col][j] for j in range(2 * n)]
    return [row[n:] for row in aug]


def mat_det(A):
    """Exact determinant over Q via Gaussian elimination."""
    n = len(A)
    M = [list(row) for row in A]
    det = Fraction(1)
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if M[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            return Fraction(0)
        if pivot != col:
            M[col], M[pivot] = M[pivot], M[col]
            det = -det
        piv = M[col][col]
        det *= piv
        for r in range(col + 1, n):
            factor = M[r][col] / piv
            if factor != 0:
                for j in range(col, n):
                    M[r][j] -= factor * M[col][j]
    return det


def laplacian_pseudoinverse(L):
    """For a connected graph Laplacian L, L^+ = (L + (1/n) J)^{-1} - (1/n) J."""
    n = len(L)
    inv_n = Fraction(1, n)
    M = [[L[i][j] + inv_n for j in range(n)] for i in range(n)]
    Minv = mat_inv(M)
    return [[Minv[i][j] - inv_n for j in range(n)] for i in range(n)]


def effective_resistance(Lp, s: int, t: int):
    return Lp[s][s] - 2 * Lp[s][t] + Lp[t][t]


def verify_moore_penrose_and_projector(L, Lp, label: str):
    n = len(L)
    P = zero_mean_projector(n)
    # Four Moore-Penrose equations
    assert mat_eq(mat_mul(mat_mul(L, Lp), L), L), f"{label}: MP1 failed"
    assert mat_eq(mat_mul(mat_mul(Lp, L), Lp), Lp), f"{label}: MP2 failed"
    LLp = mat_mul(L, Lp)
    LpL = mat_mul(Lp, L)
    assert mat_eq(mat_transpose(LLp), LLp), f"{label}: MP3 failed"
    assert mat_eq(mat_transpose(LpL), LpL), f"{label}: MP4 failed"
    # Symmetry and zero row/column sums of L^+
    assert mat_eq(mat_transpose(Lp), Lp), f"{label}: L^+ not symmetric"
    for i in range(n):
        assert sum(Lp[i]) == 0, f"{label}: L^+ row sum nonzero"
    # Two-sided zero-mean projector identity
    assert mat_eq(LLp, P), f"{label}: LL^+ != I - (1/n)J"
    assert mat_eq(LpL, P), f"{label}: L^+L != I - (1/n)J"


def charpoly_coeffs_exact(L):
    """Compute exact rational characteristic polynomial coeffs c_0..c_n (monic) via Lagrange interpolation."""
    n = len(L)
    xs = [Fraction(k) for k in range(n + 1)]
    ys = []
    for x in xs:
        M = [[(x - L[i][j]) if i == j else -L[i][j] for j in range(n)] for i in range(n)]
        ys.append(mat_det(M))
    # Lagrange interpolation to recover monomial coefficients
    coeffs = [Fraction(0) for _ in range(n + 1)]
    for i in range(n + 1):
        basis = [Fraction(1)]
        denom = Fraction(1)
        for j in range(n + 1):
            if i == j:
                continue
            denom *= (xs[i] - xs[j])
            new_basis = [Fraction(0) for _ in range(len(basis) + 1)]
            for k, c in enumerate(basis):
                new_basis[k] -= c * xs[j]
                new_basis[k + 1] += c
            basis = new_basis
        scale = ys[i] / denom
        for k, c in enumerate(basis):
            coeffs[k] += scale * c
    assert coeffs[n] == 1
    return coeffs


def poly_mul(p, q):
    out = [Fraction(0) for _ in range(len(p) + len(q) - 1)]
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def poly_eval(p, x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def verify_power_traces(LG, LH, LGH, max_k: int = 5):
    """Check binomial trace identities: tr((LG ⊗ I + I ⊗ LH)^k) = sum_{r=0}^k C(k,r) tr(LG^r) tr(LH^{k-r})."""
    from math import comb
    nG, nH = len(LG), len(LH)
    powG = [eye(nG)]
    powH = [eye(nH)]
    powGH = [eye(nG * nH)]
    for _ in range(max_k):
        powG.append(mat_mul(powG[-1], LG))
        powH.append(mat_mul(powH[-1], LH))
        powGH.append(mat_mul(powGH[-1], LGH))
    for k in range(1, max_k + 1):
        trGH = sum(powGH[k][i][i] for i in range(nG * nH))
        rhs = sum(
            comb(k, r)
            * sum(powG[r][i][i] for i in range(nG))
            * sum(powH[k - r][j][j] for j in range(nH))
            for r in range(k + 1)
        )
        assert trGH == rhs, f"Power trace mismatch at k={k}: {trGH} != {rhs}"


def flow_energy_of_potential(edges, V):
    # Each undirected edge contributes (V[u] - V[v])^2 once (which equals (1/2) sum ordered pairs).
    return sum((V[u] - V[v]) ** 2 for u, v in edges)


def dirichlet_energy(L, V):
    LV = mat_vec(L, V)
    return sum(V[i] * LV[i] for i in range(len(V)))


def verify_product(name: str, nG: int, eG, nH: int, eH, expected_charpoly_roots=None):
    nGH, eGH = cartesian_product(nG, eG, nH, eH)
    assert nGH == nG * nH
    assert len(eGH) == nH * len(eG) + nG * len(eH)

    LG = laplacian(nG, eG)
    LH = laplacian(nH, eH)
    LGH = laplacian(nGH, eGH)

    # 1. Kronecker-sum Laplacian identity
    Ksum = mat_add(kron(LG, eye(nH)), kron(eye(nG), LH))
    assert mat_eq(LGH, Ksum), f"{name}: Kronecker sum mismatch"

    # 2. Power traces match pairwise eigenvalue sums exactly
    verify_power_traces(LG, LH, LGH, max_k=5)

    # 3. Exact characteristic polynomial factorization (when rational roots provided)
    pGH = charpoly_coeffs_exact(LGH)
    if expected_charpoly_roots is not None:
        rG, rH = expected_charpoly_roots
        assert len(rG) == nG and len(rH) == nH
        prod_poly = [Fraction(1)]
        for mu in rG:
            for nu in rH:
                prod_poly = poly_mul(prod_poly, [-(mu + nu), Fraction(1)])
        assert pGH == prod_poly, f"{name}: charpoly mismatch"
        pG = charpoly_coeffs_exact(LG)
        pH = charpoly_coeffs_exact(LH)
        for mu in rG:
            assert poly_eval(pG, mu) == 0
        for nu in rH:
            assert poly_eval(pH, nu) == 0

    # 4. Exact Moore-Penrose & zero-mean projector on factors and product
    LpG = laplacian_pseudoinverse(LG)
    LpH = laplacian_pseudoinverse(LH)
    LpGH = laplacian_pseudoinverse(LGH)
    verify_moore_penrose_and_projector(LG, LpG, f"{name}:G")
    verify_moore_penrose_and_projector(LH, LpH, f"{name}:H")
    verify_moore_penrose_and_projector(LGH, LpGH, f"{name}:GH")

    # 5. Poisson, Thomson energy, subadditivity, and strict fiber contractions
    max_ratio_horiz = Fraction(0)
    max_ratio_vert = Fraction(0)
    sample_r_g = None
    sample_r_gh_h = None
    for s1 in range(nG):
        for t1 in range(nG):
            rG = effective_resistance(LpG, s1, t1)
            for s2 in range(nH):
                for t2 in range(nH):
                    rH = effective_resistance(LpH, s2, t2)
                    s = s1 * nH + s2
                    t = t1 * nH + t2
                    rGH = effective_resistance(LpGH, s, t)
                    # Subadditivity
                    assert rGH <= rG + rH, f"{name}: subadditivity failed"
                    # Zero-mean dipole Poisson equation + Dirichlet/Thomson energy identity
                    b = [Fraction(1 if i == s else 0) - Fraction(1 if i == t else 0) for i in range(nGH)]
                    phi = mat_vec(LpGH, b)
                    assert sum(phi) == 0, f"{name}: potential not zero-mean"
                    assert mat_vec(LGH, phi) == b, f"{name}: Poisson equation failed"
                    assert phi[s] - phi[t] == rGH, f"{name}: potential drop != R_eff"
                    assert dirichlet_energy(LGH, phi) == rGH, f"{name}: Dirichlet energy != R_eff"
                    assert flow_energy_of_potential(eGH, phi) == rGH, f"{name}: flow energy != R_eff"
                    # Strict horizontal fiber contraction
                    if s2 == t2 and s1 != t1:
                        assert rGH < rG, f"{name}: strict horizontal contraction failed"
                        ratio = rGH / rG
                        if ratio > max_ratio_horiz:
                            max_ratio_horiz = ratio
                        if sample_r_g is None and s1 == 0 and t1 == nG - 1 and s2 == 0:
                            sample_r_g = rG
                            sample_r_gh_h = rGH
                    # Strict vertical fiber contraction
                    if s1 == t1 and s2 != t2:
                        assert rGH < rH, f"{name}: strict vertical contraction failed"
                        ratio = rGH / rH
                        if ratio > max_ratio_vert:
                            max_ratio_vert = ratio

    # 6. Extra check for C_4 □ K_2 = Q_3 antipodal resistance = 5/6
    if name == "C4_x_K2":
        r_antipodal = effective_resistance(LpGH, 0, 2 * 2 + 1)
        assert r_antipodal == Fraction(5, 6), f"Q_3 antipodal R_eff expected 5/6, got {r_antipodal}"

    # 7. Extra check for K_2 □ K_2 = C_4 opposite resistance = 1, adjacent = 3/4
    if name == "K2_x_K2":
        assert effective_resistance(LpGH, 0, 1) == Fraction(3, 4)
        assert effective_resistance(LpGH, 0, 3) == Fraction(1, 1)

    return {
        "name": name,
        "nG": nG,
        "nH": nH,
        "nGH": nGH,
        "eGH": len(eGH),
        "sample_pair": (0, nG - 1),
        "sample_rG": sample_r_g,
        "sample_rGH_horiz": sample_r_gh_h,
        "max_ratio_horiz": max_ratio_horiz,
        "max_ratio_vert": max_ratio_vert,
    }


def verify_manifest_and_pins(pkg_dir: Path):
    tc = (pkg_dir / "lean-toolchain").read_text().strip()
    assert tc == "leanprover/lean4:v4.37.1", f"Unexpected lean-toolchain: {tc}"
    manifest = json.loads((pkg_dir / "lake-manifest.json").read_text())
    mathlib_pkgs = [p for p in manifest.get("packages", []) if p.get("name") == "mathlib"]
    assert len(mathlib_pkgs) == 1, "Expected exactly one mathlib entry in lake-manifest.json"
    assert mathlib_pkgs[0]["rev"] == "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
    assert mathlib_pkgs[0]["inputRev"] == "v4.37.1"
    sha_file = pkg_dir / "SOURCES.sha256"
    checked = 0
    if sha_file.exists():
        for line in sha_file.read_text().splitlines():
            line = line.strip()
            if not line:
                continue
            expected, rel = line.split(None, 1)
            target = pkg_dir / rel.strip()
            assert target.exists(), f"Missing checksummed file: {rel}"
            actual = hashlib.sha256(target.read_bytes()).hexdigest()
            assert actual == expected, f"SHA-256 mismatch for {rel}: {actual} != {expected}"
            checked += 1
    return tc, mathlib_pkgs[0]["rev"], checked


def main() -> int:
    pkg_dir = Path(__file__).resolve().parent
    tc, rev, checked = verify_manifest_and_pins(pkg_dir)
    print(f"[pins] toolchain={tc} mathlib_rev={rev[:12]}... sha256_checked={checked}")

    cases = [
        ("K2_x_K2", 2, make_kn(2), 2, make_kn(2), ([Fraction(0), Fraction(2)], [Fraction(0), Fraction(2)])),
        ("P3_x_K2", 3, make_pn(3), 2, make_kn(2), ([Fraction(0), Fraction(1), Fraction(3)], [Fraction(0), Fraction(2)])),
        ("C4_x_K2", 4, make_cn(4), 2, make_kn(2), ([Fraction(0), Fraction(2), Fraction(2), Fraction(4)], [Fraction(0), Fraction(2)])),
        ("K3_x_K2", 3, make_kn(3), 2, make_kn(2), ([Fraction(0), Fraction(3), Fraction(3)], [Fraction(0), Fraction(2)])),
        ("C5_x_K2", 5, make_cn(5), 2, make_kn(2), None),
    ]

    for name, nG, eG, nH, eH, roots in cases:
        res = verify_product(name, nG, eG, nH, eH, roots)
        print(
            f"[{res['name']}] |V|={res['nGH']} |E|={res['eGH']} "
            f"sample(0,{res['nG']-1}): R_G={res['sample_rG']} -> R_GH={res['sample_rGH_horiz']} "
            f"max(R_GH/R_G)={res['max_ratio_horiz']} max(R_GH/R_H)={res['max_ratio_vert']}"
        )

    print("[verify] ALL EXACT RATIONAL CHECKS PASSED.")
    return 0



def _assert_exact_pin_set():
    import hashlib as _hashlib
    from pathlib import Path as _Path
    _pkg = _Path(__file__).resolve().parent
    _manifest = _pkg / "SOURCES.sha256"
    assert _manifest.is_file(), f"Missing SOURCES.sha256 in {_pkg}"
    _required = {
        'lake-manifest.json', 'lakefile.toml', 'lean-toolchain', 'src/PaperB21/Electrical/CartesianResistance.lean',
        'src/PaperB21/Electrical/EffectiveResistance.lean', 'src/PaperB21/Electrical/FactorProductResistance.lean', 'src/PaperB21/Electrical/StrictFiberContraction.lean', 'src/PaperB21/Electrical/UnitFlows.lean',
        'src/PaperB21/Spectral/CartesianDirichlet.lean', 'src/PaperB21/Spectral/CartesianLaplacian.lean', 'src/PaperB21/Spectral/CartesianProductPoisson.lean', 'src/PaperB21/Spectral/CartesianPseudoInverse.lean',
        'src/PaperB21/Spectral/CartesianPseudoInverseComplete.lean', 'src/PaperB21/Spectral/CartesianSpectrum.lean', 'src/PaperB21/Spectral/CartesianSpectrumComplete.lean', 'src/PaperB21/Spectral/LaplacianEigensystemExists.lean',
        'src/PaperB21/Spectral/LaplacianPseudoInverse.lean', 'src/PaperB21Audit.lean', 'verify.py',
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
    raise SystemExit(main())
