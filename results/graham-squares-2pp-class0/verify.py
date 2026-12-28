"""Independent Python arithmetic, parameter, and packaging checks for Paper H."""

if not __debug__:
    raise SystemExit("ERROR: verify.py uses assert statements; run without python -O.")
import re
from pathlib import Path

BASE = Path(__file__).resolve().parent
SRC = BASE / "lean"


def log(msg: str) -> None:
    print(msg)


# 1. Word-graph parameter & size bounds
log("== 1. Word-graph parameter and size bounds ==")
for L in [4, 5, 6, 16385, 2**21]:
    m = (1 << L) - 1
    h = 4 * m * m
    D = (m + 3) * h
    assert m >= 8 and h >= 256 and D >= 11 * h
    assert 7 + 3 * m + m * (m + 1) <= h
    assert h <= D - 4
    assert 14 + (L - 1) + 1 <= 2 * D
    assert D >= 32
    log(f"  L={L}: exponent bounds PASS (m=2^{L}-1, h=4m^2, D=(m+3)h)")

m4 = (1 << 4) - 1
h4 = 4 * m4 * m4
D4 = (m4 + 3) * h4
lhs4 = 10 * D4 * pow(m4, m4 + 1)
rhs4 = 1 << h4
assert lhs4 < rhs4
n_ub = D4 + 1 + D4 * pow(m4, m4 + 1)
F4 = 1 << D4
K4 = (1 << (D4 - 1)) + (1 << (D4 - 4)) + (1 << h4)
assert 2 * n_ub <= F4
assert 2 * K4 + n_ub <= 2 * F4
assert (1 << h4) <= (1 << (D4 - 4))
assert lhs4 < (1 << lhs4.bit_length()) and lhs4.bit_length() < h4
log(f"  L=4 exact: 10*D*m^(m+1) < 2^h (ratio < 2^-{h4 - lhs4.bit_length()}) PASS")
log("  L=4 exact: 2*n_ub <= F and 2*insidePrice + n_ub <= 2*F PASS")

# 2. Class-0 tower arithmetic (Tower.arithmetic & Wide.fit_step)
log("== 2. Class-0 clique-tower arithmetic ==")
for D in [32, 36, 48, 64, 100, 128]:
    F = 1 << D
    assert 128 * D <= F
    for T in [0, 1, D, F // 16]:
        w = (F - 2 - T) // (D - 1)
        extra = (F - 2 - T) % (D - 1)
        assert w >= 16
        assert (D - 5) * w >= (1 << (D - 1))
        assert 2 + (D - 1) * w + extra + T == F
    w_min = ((1 << (D - 1)) + (D - 5) - 1) // (D - 5)
    for d in range(1, D):
        for p in range(0, 5):
            if d + p < D:
                assert (1 << (d + p)) <= d * w_min
log("  Tower.arithmetic & Wide.fit_step checked for D in {32,36,48,64,100,128}: PASS")

T4_ub = 4 * D4 * pow(m4, m4 + 1)
assert 16 * T4_ub <= F4
w4 = (F4 - 2 - T4_ub) // (D4 - 1)
e4 = (F4 - 2 - T4_ub) % (D4 - 1)
assert w4 >= 16 and (D4 - 5) * w4 >= (1 << (D4 - 1)) and 2 + (D4 - 1) * w4 + e4 + T4_ub == F4
log("  Tower.fits at L=4 (worst-case T): PASS")

# 3. ArmCount layer-sweep identities (exhaustive small grid)
log("== 3. ArmCount layer-sweep identities ==")


def sends(a: int, b: int, x: int) -> int:
    return b + min(x, (x + a) // 2)


for a in range(17):
    for b in range(17):
        for x in range(25):
            assert sends(a, b, x) == b + min(a, x) + (x - min(a, x)) // 2
            if x <= a:
                assert sends(a, b, x) == b + x
            else:
                assert sends(a, b, x) == b + (x + a) // 2
for d in range(10):
    for b in range(8):
        for u in range(8):
            for v in range(8):
                extra_v = v if d == 0 else 0
                assert 2 * b + 2 * u + 4 * v <= (1 << (d + 1)) * (b + u + v) + 2 * extra_v
log("  ArmCount sends/dispatch/debit exhaustive grid: PASS")

# 4. Simultaneous finite-range and LastSites margins
log("== 4. Simultaneous (s,t) and LastSites margins ==")
U = 65536
for N in [1, 2, 5, 10, 100]:
    for R in [0, 1, 17, 1000]:
        L = (1 << 21) + 8 * U * N + R
        for st in [1, N]:
            assert 24 * U * st + (R + 1) <= 3 * L
            assert (R + 1) <= (R + 1) * (1 << (L - 1))
assert 16384 == (1 << 14)
L0 = 16384 + 1
assert L0 == 16385 and (L0 - 16384) * (1 << (L0 - 1)) == (1 << 16384)
log("  TwoPPSquare/ClassZeroSquare simultaneous margins & firstL=16385 bonus: PASS")

# 5. TargetSaving triangular inequality
log("== 5. TargetSaving triangular numbers ==")
tri = 0
for s in range(101):
    assert 2 * tri == s * (s - 1) if s > 0 else tri == 0
    if s > 0:
        assert s <= tri + 1 or s == 1 or s == 2
        assert s - 1 <= tri + 1
    tri += s
log("  TargetSaving.tri identities (0 <= s <= 100): PASS")

# 6. Lean import closure and hygiene
log("== 6. Lean import closure and hygiene ==")
lean_files = sorted(SRC.glob("*.lean"))
assert len(lean_files) == 45, f"Expected 45 .lean files, got {len(lean_files)}"
names = {p.stem for p in lean_files}
assert "TrimmedSupport" not in names, "TrimmedSupport.lean must not be duplicated in Paper H"
assert not list(SRC.glob("*.bak")), ".bak file found in lean/"

bad_pat = re.compile(r"\b(sorry|admit|native_decide|implemented_by|extern)\b|^\s*axiom\b", re.M)
for p in lean_files:
    txt = p.read_text(encoding="utf-8")
    for imp in re.findall(r"^import\s+(\w+)", txt, re.M):
        assert imp in names, f"{p.name} imports missing module {imp}"
    for m in bad_pat.finditer(txt):
        line = txt.splitlines()[txt[:m.start()].count("\n")]
        if p.name == "PaperE_PositiveProducts_Part1.lean" and "zero `sorry`" in line:
            continue
        raise AssertionError(f"Disallowed token {m.group(0)!r} in {p.name}: {line}")

log(f"  All {len(lean_files)} .lean modules closed, TrimmedSupport excluded, zero disallowed tokens: PASS")
log("PASS Paper H independent checks.")
