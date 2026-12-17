#!/usr/bin/env python3
"""
Portable, python3 -O safe certificate & Lean axiom-allowlist verifier.
Zero reliance on Python `assert` statements; all checks raise explicit errors on failure.
"""
import argparse
import math
import re
import sys
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

FORBIDDEN_CODE_KEYWORDS = [
    r"\baxiom\b",
    r"\bconstant\b",
    r"\bopaque\b",
    r"\bunsafe\b",
    r"\bsorry\b",
    r"\badmit\b",
    r"\bnative_decide\b",
    r"\bimplemented_by\b",
    r"\bextern\b",
    r"\bset_option\b",
    r"\bLean\.ofReduceBool\b",
    r"\bLean\.trustCompiler\b",
]

EXPECTED_CORE_48 = [
    "IncidenceSquare.grid48_count",
    "IncidenceSquare.grid48_nodup",
    "IncidenceSquare.gridCells_row_degree",
    "IncidenceSquare.gridCells_col_degree",
    "IncidenceSquare.hyperbola48_identity",
    "IncidenceSquare.strict_obstruction_48",
    "IncidenceSquare.baseline_N_sq_lt_pow127",
    "IncidenceSquare.compact_100_valid",
    "IncidenceSquare.compact_99_fails",
    "IncidenceSquare.uniform_quad_lt_pow_sub1",
    "IncidenceSquare.uniform_nine_sq_lt_pow_add1",
    "IncidenceSquare.half_cover_mask_contains_n",
    "IncidenceSquare.half_cover_mask_nodup",
    "IncidenceSquare.half_cover_mask_in_range",
    "IncidenceSquare.half_cover_mask_half_cover",
    "IncidenceSquare.half_cover_mask_weight_le",
    "IncidenceSquare.IncidenceSystem.rising_edge_R_subset",
    "IncidenceSquare.IncidenceSystem.four_mul_R_le_W",
    "IncidenceSquare.IncidenceSystem.neighbor_of_target_bounds",
    "IncidenceSquare.IncidenceSystem.invariant_step",
    "IncidenceSquare.IncidenceSystem.initConfig_at_origin",
    "IncidenceSquare.IncidenceSystem.initConfig_at_helper",
    "IncidenceSquare.IncidenceSystem.product_unsolvable_of_pile_lt",
    "IncidenceSquare.square48_base_exact_budget_loses",
    "IncidenceSquare.square48_base_plus_one_loses",
    "IncidenceSquare.square48_compact_plus_one_loses",
    "IncidenceSquare.pathPushEnd_eq_div_pow",
    "IncidenceSquare.FactorSystem.j_connected",
    "IncidenceSquare.FactorSystem.fReachable_path_push",
    "IncidenceSquare.FactorSystem.level_project",
    "IncidenceSquare.FactorSystem.factor_internal_solvable",
    "IncidenceSquare.FactorSystem.pole_concentration_s",
    "IncidenceSquare.FactorSystem.pole_concentration_x",
    "IncidenceSquare.FactorSystem.delivery_budget_win",
    "IncidenceSquare.FactorSystem.factor_target_x_solvable",
    "IncidenceSquare.FactorSystem.factor_target_s_solvable",
    "IncidenceSquare.FactorSystem.factor_all_targets_solvable",
    "IncidenceSquare.FactorSystem.factor_lower_bound_s",
    "IncidenceSquare.FactorSystem.general_weighted_incidence_square_disproof",
    "IncidenceSquare.graham_disproved_on_J48_square",
    "IncidenceSquare.dyadic_gridCount_bound",
    "IncidenceSquare.hyperbola_le_gridCells",
    "IncidenceSquare.gridCount_gap_all_ge_48",
    "IncidenceSquare.gridCount_gap_unbounded",
    "IncidenceSquare.uniform_family_disproof_all_ge_48",
    "IncidenceSquare.unbounded_additive_gap_square_disproof",
    "IncidenceSquare.allMasks48_exact_length",
    "IncidenceSquare.graham_disproved_on_J48_compact",
]

EXPECTED_EXTRA_14 = [
    "IncidenceSquare.IncidenceSystem.jEdge_ne",
    "IncidenceSquare.IncidenceSystem.sqEdge_ne",
    "IncidenceSquare.FactorSystem.jEdge_symm",
    "IncidenceSquare.FactorSystem.allVerts_complete",
    "IncidenceSquare.FactorSystem.allVerts_nodup",
    "IncidenceSquare.FactorSystem.allVerts_length",
    "IncidenceSquare.FactorSystem.allSqVerts_complete",
    "IncidenceSquare.FactorSystem.allSqVerts_nodup",
    "IncidenceSquare.FactorSystem.sqMass_initConfig",
    "IncidenceSquare.FactorSystem.fSolvable_mono",
    "IncidenceSquare.allMasks48_nodup",
    "IncidenceSquare.allMasks48_complete",
    "IncidenceSquare.allMasks48_length_le",
    "IncidenceSquare.baseline_N_lt_pow54",
]

EXPECTED_BRIDGE_5 = [
    "SemanticBridge.sqEdge_symm",
    "SemanticBridge.sq_connected",
    "SemanticBridge.allSqVerts_length",
    "SemanticBridge.factor_ge_mass_solvable",
    "SemanticBridge.compact_all_lt_100_fail",
]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(f"VERIFICATION FAILED: {msg}")


def strip_lean_comments(src: str) -> str:
    """Remove Lean 4 line comments (--) and nested block comments (/- ... -/)."""
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            elif ch == '"':
                in_str = False
                i += 1
            else:
                i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
        elif ch == "/" and nxt == "-":
            depth += 1
            i += 2
        else:
            out.append(ch)
            i += 1
    require(depth == 0, "Unclosed block comment in Lean source")
    return "".join(out)


def scan_lean_source(path: Path, allow_imports: bool) -> None:
    src = path.read_text(encoding="utf-8")
    code = strip_lean_comments(src)
    patterns = list(FORBIDDEN_CODE_KEYWORDS)
    if not allow_imports:
        patterns.append(r"^\s*import\b")
    for pat in patterns:
        m = re.search(pat, code, flags=re.MULTILINE)
        require(m is None, f"Forbidden construct matching {pat!r} in {path.name}")


def parse_axiom_log(text: str, expected_names: list, allow_check_lines: bool = False) -> dict:
    """Strict multiline parser for Lean 4 `#print axioms` output."""
    text = text.replace("\r\n", "\n")
    for bad in ("warning:", "error:", "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"):
        require(bad not in text, f"Forbidden token {bad!r} found in Lean output")

    found = {}
    lines = text.splitlines()
    i = 0
    while i < len(lines):
        line = lines[i]
        if not line.strip():
            i += 1
            continue
        if line.startswith("'"):
            buf = line
            # Accumulate wrapped lines for `[...]` axiom lists
            if "depends on axioms:" in buf and "]" not in buf:
                while "]" not in buf and i + 1 < len(lines):
                    i += 1
                    buf += " " + lines[i].strip()
            m_none = re.fullmatch(r"'([^']+)' does not depend on any axioms", buf.strip())
            m_some = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", buf.strip())
            require(m_none is not None or m_some is not None, f"Unparseable axiom report: {buf!r}")
            if m_none:
                name = m_none.group(1)
                axs = set()
            else:
                name = m_some.group(1)
                raw = [x.strip() for x in m_some.group(2).split(",") if x.strip()]
                axs = set(raw)
            disallowed = axs - ALLOWED_AXIOMS
            require(not disallowed, f"Disallowed axioms {sorted(disallowed)} on {name}")
            require(name not in found, f"Duplicate axiom report for {name}")
            found[name] = sorted(axs)
            i += 1
        elif allow_check_lines:
            # `#check` lines in CheckAxioms.lean
            i += 1
        else:
            raise ValueError(f"VERIFICATION FAILED: Unexpected non-axiom output line: {line!r}")

    expected_set = set(expected_names)
    found_set = set(found.keys())
    missing = sorted(expected_set - found_set)
    extra = sorted(found_set - expected_set)
    require(not missing, f"Missing expected axiom reports ({len(missing)}): {missing[:5]}")
    require(not extra, f"Unexpected extra axiom reports ({len(extra)}): {extra[:5]}")
    return found


def verify_numerics() -> None:
    # 1. Exact F(48) and z_49 via grouped binomial convolution
    weights = [48 // i for i in range(1, 48)]
    require(len(weights) == 47, "Expected 47 items in {1..47}")
    mult = {}
    for w in weights:
        mult[w] = mult.get(w, 0) + 1
    poly = [0] * 49
    poly[0] = 1
    for w, m in sorted(mult.items()):
        nxt = [0] * 49
        for k in range(m + 1):
            c = math.comb(m, k)
            shift = k * w
            if shift > 48:
                break
            for s in range(49 - shift):
                nxt[s + shift] += poly[s] * c
        poly = nxt
    F_binom = sum(poly)
    z49_binom = poly[48]

    # 2. Independent 3-chunk brute-force meet-in-the-middle (16 + 16 + 15 = 47 items)
    def chunk_hist(arr):
        h = [0] * 49
        m = len(arr)
        for mask in range(1 << m):
            s = 0
            for j in range(m):
                if (mask >> j) & 1:
                    s += arr[j]
                    if s > 48:
                        break
            if s <= 48:
                h[s] += 1
        return h

    h1 = chunk_hist(weights[:16])
    h2 = chunk_hist(weights[16:32])
    h3 = chunk_hist(weights[32:])
    h12 = [0] * 49
    for a in range(49):
        if h1[a]:
            for b in range(49 - a):
                h12[a + b] += h1[a] * h2[b]
    F_mitm = 0
    z49_mitm = 0
    for s in range(49):
        for c in range(49 - s):
            F_mitm += h12[s] * h3[c]
            if s + c == 48:
                z49_mitm += h12[s] * h3[c]

    require(F_binom == F_mitm == 5894679808950, f"F(48) mismatch: {F_binom} vs {F_mitm}")
    require(z49_binom == z49_mitm == 623214762660, f"z_49 mismatch: {z49_binom} vs {z49_mitm}")

    # 3. Exact orders, exact 30-digit squares, and full 3 <= L <= 100 check
    N128 = 2 + 127 * (48 + F_binom)
    N100 = 2 + 99 * (48 + F_binom)
    N99 = 2 + 98 * (48 + F_binom)
    require(N128 == 748624335742748, "N_128 mismatch")
    require(N100 == 583573301090804, "N_100 mismatch")
    require(N99 == 577678621281806, "N_99 mismatch")
    require(N100 ** 2 == 340557797746018181056253366416, "N_100^2 mismatch")
    require(2 ** 99 == 633825300114114700748351602688, "2^99 mismatch")
    require(N99 ** 2 == 333712589486048244018466621636, "N_99^2 mismatch")
    require(2 ** 98 == 316912650057057350374175801344, "2^98 mismatch")
    require(N100 ** 2 < 2 ** 99, "L=100 must satisfy N^2 < 2^(L-1)")
    for L in range(3, 100):
        NL = 2 + (L - 1) * (48 + F_binom)
        require(NL ** 2 >= 2 ** (L - 1), f"Unexpected pass at L={L}")

    # 4. Exact divisor sums for 1 <= n <= 1200 and Table 1 check
    table1 = {
        47: (188, 192, -4),
        48: (198, 196, 2),
        49: (201, 200, 1),
        50: (207, 204, 3),
        53: (219, 216, 3),
        60: (261, 244, 17),
        100: (482, 404, 78),
        200: (1098, 804, 294),
        256: (1466, 1028, 438),
        512: (3280, 2052, 1228),
        1000: (7069, 4004, 3065),
        1200: (8712, 4804, 3908),
    }
    min_gap = None
    min_n = None
    for n in range(47, 1201):
        m_n = sum(n // i for i in range(1, n + 1))
        cap = 4 * (n + 1)
        gap = m_n - cap
        if n >= 48:
            require(gap >= 1, f"Non-positive gap at n={n}: {gap}")
            if min_gap is None or gap < min_gap:
                min_gap, min_n = gap, n
        if n in table1:
            require((m_n, cap, gap) == table1[n], f"Table 1 mismatch at n={n}: {(m_n, cap, gap)}")
    require(min_gap == 1 and min_n == 49, f"Expected min gap 1 at n=49, got {min_gap} at {min_n}")


def run_negative_controls() -> None:
    """Confirm strict failure propagation on corrupted axiom reports."""
    good_log = "\n".join(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" for name in EXPECTED_BRIDGE_5)
    parse_axiom_log(good_log, EXPECTED_BRIDGE_5)

    bad_cases = [
        ("sorryAx", good_log.replace("Quot.sound", "sorryAx")),
        ("Lean.trustCompiler", good_log.replace("Quot.sound", "Lean.trustCompiler")),
        ("custom axiom", good_log.replace("Quot.sound", "MyEvilAxiom")),
        ("missing theorem", "\n".join(good_log.splitlines()[:-1])),
        ("unparsed stray line", good_log + "\nsome unexpected noise"),
    ]
    for label, sample in bad_cases:
        failed = False
        try:
            parse_axiom_log(sample, EXPECTED_BRIDGE_5)
        except ValueError:
            failed = True
        require(failed, f"Negative control {label!r} was NOT rejected!")


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify numerical certificates and Lean axiom logs.")
    ap.add_argument("--src-dir", type=Path, default=Path(__file__).resolve().parent)
    ap.add_argument("--core-log", type=Path, help="Elaboration stdout log of IncidenceSquare.lean")
    ap.add_argument("--check-log", type=Path, help="Stdout log of CheckAxioms.lean")
    ap.add_argument("--bridge-log", type=Path, help="Stdout log of SemanticBridge.lean")
    ap.add_argument("--test-negative-controls", action="store_true")
    args = ap.parse_args()

    verify_numerics()
    print("[PASS] Independent numerical certificates (F=5,894,679,808,950; z_49=623,214,762,660; exact N_100^2, N_99^2; 3<=L<=99 fail; 48<=n<=1200 & Table 1)")

    core_lean = args.src_dir / "IncidenceSquare.lean"
    bridge_lean = args.src_dir / "SemanticBridge.lean"
    scan_lean_source(core_lean, allow_imports=False)
    scan_lean_source(bridge_lean, allow_imports=True)
    print("[PASS] Static forbidden-keyword scan (zero imports in IncidenceSquare.lean; zero sorry/axiom/native_decide/trustCompiler)")

    if args.core_log:
        parse_axiom_log(args.core_log.read_text(encoding="utf-8"), EXPECTED_CORE_48, allow_check_lines=False)
        print(f"[PASS] Core Lean elaboration axiom allowlist ({len(EXPECTED_CORE_48)}/48 exact declarations <= {{propext, Classical.choice, Quot.sound}})")
    if args.check_log:
        parse_axiom_log(args.check_log.read_text(encoding="utf-8"), EXPECTED_CORE_48 + EXPECTED_EXTRA_14, allow_check_lines=True)
        print(f"[PASS] CheckAxioms allowlist ({len(EXPECTED_CORE_48) + len(EXPECTED_EXTRA_14)}/62 exact declarations <= {{propext, Classical.choice, Quot.sound}})")
    if args.bridge_log:
        parse_axiom_log(args.bridge_log.read_text(encoding="utf-8"), EXPECTED_BRIDGE_5, allow_check_lines=False)
        print(f"[PASS] SemanticBridge allowlist ({len(EXPECTED_BRIDGE_5)}/5 exact declarations <= {{propext, Classical.choice, Quot.sound}})")

    if args.test_negative_controls:
        run_negative_controls()
        print("[PASS] Negative-control fault-injection suite (5/5 corrupted logs rejected)")

    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(str(exc), file=sys.stderr)
        sys.exit(1)
