"""Optional reproduction of the dual search for odd-torus certificates.

Requires the optional third-party LP solver package ``highspy`` (HiGHS).
The standalone certificate checker ``verify.py`` uses only the Python standard
library and requires no LP solver.

By default each invocation enforces a 118-second total wall-time budget
(configurable via ``--time-limit``) across the entire profile-processing loop
(model construction, existing-certificate validation, and HiGHS LP search). Any
already-present certificate file is strictly validated against the requested
``(k, h, q)`` integer model (rejecting empty, malformed, non-file, or
model-invalid certificates); every newly generated certificate is validated
before writing; and the script exits with a nonzero status whenever any target
fails validation or remains UNKNOWN (node-capped, time-capped, or solver
failure).
"""
from __future__ import annotations

import argparse
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

from torus import Form, Model, profiles


def _is_strict_int(x: object) -> bool:
    return type(x) is int


def validate_certificate_node(
    model: Model,
    node: object,
    rows: list[Form],
    avail: dict[int, list[list[Form]]],
) -> None:
    """Strictly validate a certificate proof-tree node against ``model``."""
    if not isinstance(node, list):
        raise ValueError(f"Node must be list, got {type(node).__name__}")
    if len(node) == 2:
        d, terms = node
        if not _is_strict_int(d) or d < 0:
            raise ValueError(f"Invalid leaf denominator d={d!r}")
        if not isinstance(terms, list):
            raise ValueError("Leaf terms must be a list")
        mix: dict[int, int] = {}
        if d > 0:
            for idx, coeff in model.obj.items():
                mix[idx] = mix.get(idx, 0) - d * coeff
            mix[-1] = mix.get(-1, 0) + d * model.limit
        n_rows = len(rows)
        seen_idx: set[int] = set()
        for entry in terms:
            if not isinstance(entry, list) or len(entry) != 2:
                raise ValueError(f"Invalid term entry {entry!r}")
            r_idx, weight = entry
            if not _is_strict_int(r_idx) or not _is_strict_int(weight):
                raise ValueError(f"Non-integer term entry {entry!r}")
            if not (0 <= r_idx < n_rows):
                raise ValueError(f"Row index {r_idx} out of range [0, {n_rows})")
            if weight < 0:
                raise ValueError(f"Negative weight {weight} at row {r_idx}")
            if r_idx in seen_idx:
                raise ValueError(f"Duplicate row index {r_idx} in leaf")
            seen_idx.add(r_idx)
            if weight == 0:
                continue
            for idx, coeff in rows[r_idx].items():
                nv = mix.get(idx, 0) + weight * coeff
                if nv:
                    mix[idx] = nv
                elif idx in mix:
                    del mix[idx]
        if mix.get(-1, 0) <= 0:
            raise ValueError(f"Leaf constant term not strictly positive: {mix.get(-1, 0)}")
        for idx, coeff in mix.items():
            if idx >= 0 and coeff < 0:
                raise ValueError(f"Leaf variable {idx} has negative coeff {coeff}")
        return

    if len(node) == 3:
        tag, children, marker = node
        if not _is_strict_int(marker) or marker != 0:
            raise ValueError(f"Invalid branch marker {marker!r}")
        if not isinstance(children, list):
            raise ValueError("Branch children must be a list")
        if _is_strict_int(tag):
            if tag not in avail:
                raise ValueError(f"Invalid or reused group tag {tag}")
            group = avail[tag]
            if len(children) != len(group):
                raise ValueError(
                    f"Group {tag} branch count mismatch: expected {len(group)}, got {len(children)}"
                )
            rest = {k: v for k, v in avail.items() if k != tag}
            for sub_rows, child in zip(group, children):
                validate_certificate_node(model, child, rows + sub_rows, rest)
            return
        if isinstance(tag, list) and len(tag) == 2:
            var_idx, t = tag
            if not _is_strict_int(var_idx) or not _is_strict_int(t):
                raise ValueError(f"Invalid integer split tag {tag!r}")
            if not (0 <= var_idx < model.n):
                raise ValueError(f"Split variable index {var_idx} out of range [0, {model.n})")
            if len(children) != 2:
                raise ValueError(f"Integer split must have 2 children, got {len(children)}")
            z = Form({var_idx: 1})
            validate_certificate_node(model, children[0], rows + [z - t], avail)
            validate_certificate_node(model, children[1], rows + [t + 1 - z], avail)
            return
        raise ValueError(f"Invalid branch tag {tag!r}")

    raise ValueError(f"Invalid node length {len(node)}")


def validate_certificate(model: Model, data: object) -> None:
    validate_certificate_node(model, data, list(model.base), dict(enumerate(model.groups)))


def _load_highspy():
    try:
        import highspy as hp
    except ImportError as exc:
        raise SystemExit(
            "ERROR: discover.py requires the optional 'highspy' package "
            "(e.g. `pip install highspy`). Note that verify.py needs no LP solver."
        ) from exc
    return hp


def search(model: Model, budget: int, deadline: float):
    hp = _load_highspy()
    h = hp.Highs()
    h.silent()
    h.setOptionValue("threads", 1)
    h.setOptionValue("presolve", "off")
    for i in range(model.n):
        h.addCol(model.obj.get(i, 0), 0, hp.kHighsInf, 0, [], [])
    h.setMaximize()

    def add(rows):
        for r in rows:
            col = [j for j in r if j >= 0]
            h.addRow(-hp.kHighsInf, -r.get(-1, 0), len(col), col, [r[j] for j in col])

    add(model.base)
    stats = [0, 0, 0]

    def branch(rows, avail, dep):
        stats[0] += 1
        stats[1] = max(stats[1], dep)
        rem = deadline - time.monotonic()
        if stats[0] > budget or rem <= 0:
            raise ValueError(("time_limit" if rem <= 0 else "cap", stats))
        h.setOptionValue("time_limit", max(1e-3, rem))
        h.run()
        if time.monotonic() > deadline:
            raise ValueError(("time_limit", stats))
        status = h.getModelStatus()
        if status == hp.HighsModelStatus.kTimeLimit:
            raise ValueError(("time_limit", stats))
        if status == hp.HighsModelStatus.kInfeasible:
            flag, ok, dual = h.getDualRay()
            assert ok
            dual = [-d for d in dual]
            fac = 0
        elif status == hp.HighsModelStatus.kOptimal:
            dual = h.getSolution().row_dual
            fac = 1
        else:
            raise ValueError(status)
        if not fac or h.getObjectiveValue() < model.limit - 1e-7:
            ds = [
                (i, Fraction(float(v)).limit_denominator(1000000))
                for i, v in enumerate(dual)
                if v > 1e-9
            ]
            den = math.lcm(*(v.denominator for _, v in ds))
            proof = [[i, int(den * v)] for i, v in ds]
            mix = sum((v * rows[i] for i, v in proof), Form()) - fac * den * (
                model.obj - model.limit
            )
            if mix.get(-1, 0) > 0 and min(mix.values()) >= 0:
                stats[2] += 1
                return [fac * den, proof]
            if not fac:
                raise ValueError(("ray", mix))
        val = h.getSolution().col_value + [1]

        def score(item):
            a, group = item
            violations = [
                max(
                    sum(v * val[i] for i, v in r.items())
                    / max([1] + [abs(v) for i, v in r.items() if i >= 0])
                    for r in sub
                )
                for sub in group
            ]
            return min(violations) / (len(group) - 1) ** 0.8

        best = max(avail.items(), key=score, default=None)
        if best is not None and score(best) > 1e-7:
            i, group = best
            rest = {j: g for j, g in avail.items() if j != i}
            tag = i
        else:
            f = max(range(model.n), key=lambda a: abs(val[a] - round(val[a])))
            if abs(val[f] - round(val[f])) < 1e-7:
                raise ValueError(
                    (
                        "survivor",
                        stats,
                        [[round(val[next(iter(z))]) for z in row] for row in model.x],
                    )
                )
            t = math.floor(val[f])
            z = Form({f: 1})
            group = [[z - t], [t + 1 - z]]
            tag = [f, t]
            rest = avail
        children = []
        for sub in group:
            add(sub)
            children.append(branch(rows + sub, rest, dep + 1))
            h.deleteRows(len(sub), list(range(len(rows), len(rows) + len(sub))))
        return [tag, children, 0]

    return branch(model.base, dict(enumerate(model.groups)), 0), stats


def _positive_int(raw: str) -> int:
    try:
        value = int(raw)
    except ValueError as exc:
        raise argparse.ArgumentTypeError(f"Expected integer, got {raw!r}") from exc
    if value <= 0:
        raise argparse.ArgumentTypeError(f"Expected positive integer, got {value}")
    return value


def _positive_float(raw: str) -> float:
    try:
        value = float(raw)
    except ValueError as exc:
        raise argparse.ArgumentTypeError(f"Expected finite positive number, got {raw!r}") from exc
    if not math.isfinite(value) or value <= 0:
        raise argparse.ArgumentTypeError(f"Expected finite positive duration, got {raw!r}")
    return value


def main(argv: list[str] | None = None) -> int:
    default_out = Path(__file__).resolve().parent / "generated_certs"
    parser = argparse.ArgumentParser(
        description=(
            "Optional HiGHS dual branch-and-bound generator for the 37 odd-torus "
            "integer Farkas certificates (requires `highspy`)."
        )
    )
    parser.add_argument(
        "budget",
        type=_positive_int,
        help="Maximum branch-and-bound node budget per profile",
    )
    parser.add_argument(
        "out_dir",
        nargs="?",
        type=Path,
        default=None,
        help=(
            "Output directory for generated JSON certificates "
            f"(default: {default_out.name} inside the script directory)"
        ),
    )
    parser.add_argument(
        "--time-limit",
        type=_positive_float,
        default=118.0,
        help="Total finite wall-time limit in seconds across all profiles (default: 118.0)",
    )
    args = parser.parse_args(argv)
    _load_highspy()

    out_dir = args.out_dir.resolve() if args.out_dir is not None else default_out
    if out_dir.exists() and not out_dir.is_dir():
        print(f"ERROR: output path exists and is not a directory: {out_dir}", file=sys.stderr)
        return 1
    out_dir.mkdir(parents=True, exist_ok=True)
    deadline = time.monotonic() + args.time_limit

    unknown = 0
    invalid = 0
    for k, h in [(3, 4), (4, 4), (2, 4), (2, 3), (3, 3)]:
        for ix, q in enumerate(profiles(k)):
            if time.monotonic() > deadline:
                print(f"UNKNOWN {k} {h} {ix} {q} time_limit", flush=True)
                unknown += 1
                continue
            f = out_dir / f"proof{k}{h}-{ix}.json"
            model = Model(k, h, q)
            if time.monotonic() > deadline:
                print(f"UNKNOWN {k} {h} {ix} {q} time_limit", flush=True)
                unknown += 1
                continue
            if f.exists() or f.is_symlink():
                if not f.is_file():
                    print(
                        f"INVALID {k} {h} {ix} {q} non_file_target ({f})",
                        file=sys.stderr,
                        flush=True,
                    )
                    invalid += 1
                    continue
                try:
                    existing = json.loads(f.read_text(encoding="utf-8"))
                    validate_certificate(model, existing)
                except (OSError, UnicodeDecodeError, json.JSONDecodeError, ValueError) as exc:
                    print(
                        f"INVALID {k} {h} {ix} {q} existing_cert_failed ({exc})",
                        file=sys.stderr,
                        flush=True,
                    )
                    invalid += 1
                    continue
                if time.monotonic() > deadline:
                    print(f"UNKNOWN {k} {h} {ix} {q} time_limit", flush=True)
                    unknown += 1
                    continue
                print(f"VALID_EXISTING {k} {h} {ix} {q}", flush=True)
                continue

            try:
                proof, stats = search(model, args.budget, deadline)
                validate_certificate(model, proof)
                if time.monotonic() > deadline:
                    raise ValueError(("time_limit", stats))
                f.write_text(json.dumps(proof, separators=(",", ":")), encoding="utf-8")
                if time.monotonic() > deadline:
                    f.unlink(missing_ok=True)
                    raise ValueError(("time_limit", stats))
                print(k, h, ix, q, stats, flush=True)
            except ValueError as e:
                print("UNKNOWN", k, h, ix, q, e, flush=True)
                unknown += 1

    if invalid > 0 or unknown > 0:
        print(
            f"ERROR: {invalid} invalid existing target(s) and {unknown} UNKNOWN certificate(s) "
            f"(budget={args.budget}, time_limit={args.time_limit}s).",
            file=sys.stderr,
            flush=True,
        )
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
