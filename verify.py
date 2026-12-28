"""Build all 21 papers' Core Lean 4.34.1 sources and replay them from scratch."""
from __future__ import annotations

import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
IMPORT_RE = re.compile(r"^(?:public\s+)?import\s+([A-Za-z_][A-Za-z0-9_]*)", re.M)

V1_PAPERS = list("ABCDEFG")
V1_SLUGS = {
    "graham-bipartite-squares",
    "incidence-squares",
    "growth",
    "two-pebbling",
    "positive-products",
    "two-targets",
    "odd-graph",
}
V1_CHECK_SCOPE = {
    "CheckBridges": "core",
    "CheckAll": "A",
    "CheckAllA": "A",
    "CheckAllB": "B",
    "CheckAxioms": "B",
    "CheckAllC": "C",
    "CheckAllD": "D",
    "CheckAllE": "E",
    "CheckAllF": "F",
    "CheckAllG": "G",
}

WAVE1_PAPERS = {
    "V": {
        "slug": "target-counterexample",
        "audits": ["Audit", "ExactOrder"],
        "replays": ["Audit", "ExactOrder"],
        "mem_mb": 1536,
    },
    "J": {
        "slug": "kneser-class-zero",
        "audits": ["PaperJAudit"],
        "replays": ["PaperJAudit"],
        "mem_mb": 1536,
    },
    "K": {
        "slug": "diameter-three-growth",
        "audits": ["PaperKAudit"],
        "replays": ["PaperKAudit"],
        "mem_mb": 1536,
    },
    "H": {
        "slug": "graham-squares-2pp-class0",
        "audits": ["PaperHAudit"],
        "replays": ["PaperHAudit"],
        "mem_mb": 2048,
    },
    "X": {
        "slug": "eventual-linearity-products",
        "audits": ["PaperXAudit"],
        "replays": ["PaperXAudit"],
        "mem_mb": 1536,
    },
    "I": {
        "slug": "strong-product-pebbling",
        "audits": ["PaperIAudit"],
        "replays": ["PaperIAudit"],
        "mem_mb": 1536,
    },
    "W": {
        "slug": "rooted-prisms-ecc3",
        "audits": ["SevenGoalAudit", "SevenReadback", "CheckExtra"],
        "replays": ["SevenGoalAudit", "SevenReadback", "ZeroLoss"],
        "mem_mb": 4096,
    },
}

WAVE2_PAPERS = {
    "L": {
        "slug": "positive-target-pebbling",
        "audits": ["PaperLAudit"],
        "replays": ["PaperLAudit"],
        "mem_mb": 1536,
    },
    "M": {
        "slug": "layered-graphs-zero-loss",
        "audits": ["PaperMAudit"],
        "replays": ["PaperMAudit"],
        "mem_mb": 1536,
    },
    "O": {
        "slug": "quantitative-product-bounds",
        "audits": ["PaperOAudit"],
        "replays": ["PaperOAudit"],
        "mem_mb": 1536,
    },
    "Q": {
        "slug": "integral-vertex-cuts",
        "audits": ["PaperQCoreAudit", "PaperQExtAudit"],
        "replays": ["PaperQCoreAudit", "PaperQExtAudit"],
        "mem_mb": 1536,
    },
    "N": {
        "slug": "positive-surplus-products",
        "audits": ["PaperNAudit", "PaperNExtAudit"],
        "replays": ["PaperNAudit", "PaperNExtAudit"],
        "mem_mb": 1536,
    },
    "P": {
        "slug": "higher-order-odd-pebbling",
        "audits": ["PaperPAudit"],
        "replays": ["PaperPAudit"],
        "mem_mb": 1536,
    },
    "R": {
        "slug": "weak-covers-rerooting",
        "audits": ["PaperRAudit"],
        "replays": ["PaperRAudit"],
        "mem_mb": 1536,
    },
}

ISOLATED_PAPERS = {**WAVE1_PAPERS, **WAVE2_PAPERS}
ALL_PAPERS = V1_PAPERS + list(WAVE1_PAPERS) + list(WAVE2_PAPERS)

W_EXTRA_CHECK = """import ZeroLoss
import SmallPrism
import PrismComplete

#print axioms Prepub.Zero.zero_loss
#print axioms Prepub.SmallPrice.receiver
#print axioms Prepub.SmallPrice.prism
#print axioms Prepub.Last.prism
#print axioms Prepub.Last.two_price
#print axioms Prepub.Last.four_odd
"""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise SystemExit(message)


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def parse_reports(output: str) -> list[tuple[str, set[str]]]:
    entries: list[str] = []
    for ln in output.splitlines():
        if (
            ln.startswith(" ")
            and entries
            and "depends on axioms: [" in entries[-1]
            and not entries[-1].endswith("]")
        ):
            entries[-1] = entries[-1] + " " + ln.strip()
        elif "depends on axioms:" in ln or "does not depend on any axioms" in ln:
            entries.append(ln.strip())
    out: list[tuple[str, set[str]]] = []
    for line in entries:
        m = re.fullmatch(
            r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
            line,
        )
        require(m is not None, f"Could not parse axiom line: {line}")
        axs = {a.strip() for a in (m.group(2) or "").split(",") if a.strip()}
        out.append((m.group(1), axs))
    return out


def valid_strict(output: str) -> bool:
    return not re.search(
        r"\b(warning:|error:|sorryAx|ofReduceBool|trustCompiler)", output
    ) and all(ax <= ALLOWED for _, ax in parse_reports(output))


def resolve_toolchain(cli_bin: str | None) -> tuple[Path, Path]:
    candidates: list[Path] = []
    if cli_bin:
        candidates.append(Path(cli_bin).expanduser())
    if os.environ.get("LEAN_BIN"):
        candidates.append(Path(os.environ["LEAN_BIN"]).expanduser())
    candidates.append(
        Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.34.1" / "bin"
    )
    try:
        prefix_out = subprocess.check_output(
            ["lean", "--print-prefix"], cwd=ROOT, text=True, timeout=60,
            stderr=subprocess.DEVNULL,
        ).strip()
        if prefix_out:
            candidates.append(Path(prefix_out) / "bin")
    except (OSError, subprocess.SubprocessError):
        pass
    found = shutil.which("lean")
    if found:
        candidates.append(Path(found).resolve().parent)

    for bdir in candidates:
        try:
            lean_bin = bdir / "lean"
            checker_bin = bdir / "leanchecker"
            if lean_bin.is_file() and checker_bin.is_file():
                bdir = bdir.resolve()
                sysroot = bdir.parent
                if not (sysroot / "lib" / "lean").is_dir():
                    pref = subprocess.check_output(
                        [str(bdir / "lean"), "--print-prefix"],
                        cwd=ROOT,
                        text=True,
                        timeout=60,
                    ).strip()
                    sysroot = Path(pref).resolve()
                return bdir, sysroot
        except (PermissionError, OSError, subprocess.SubprocessError):
            continue
    raise SystemExit(
        "ERROR: Could not locate Lean 4.34.1 (`lean` and `leanchecker`). "
        "Pass --lean-bin /path/to/bin or set LEAN_BIN."
    )


def make_env(bin_dir: Path, sysroot: Path, tmp: Path) -> dict[str, str]:
    return dict(
        os.environ,
        PATH=str(bin_dir) + os.pathsep + os.environ.get("PATH", ""),
        LEAN_SYSROOT=str(sysroot),
        LEAN_PATH=str(tmp) + os.pathsep + str(sysroot / "lib" / "lean"),
        LEAN_NUM_THREADS="1",
        TMPDIR=str(tmp),
    )


def verify_v1_collection(
    paper: str | None,
    pins: dict[Path, str],
    bin_dir: Path,
    sysroot: Path,
    expected: dict[tuple[str, str], list[tuple[str, set[str]]]],
    work_root: Path | None,
) -> tuple[int, int, set[str]]:
    """Verify Papers A-G and core/ in their original shared-closure mode."""
    v1_files = []
    for path in sorted(pins):
        if path.suffix != ".lean":
            continue
        rel = path.relative_to(ROOT).parts
        if rel[0] == "core" or (rel[0] == "results" and rel[1] in V1_SLUGS):
            v1_files.append(path)
    sources = {f.stem: f for f in v1_files}
    require(len(sources) == 46 and len(v1_files) == 46, "Missing or duplicate A-G module")

    order: list[str] = []

    def add(module: str) -> None:
        if module in order:
            return
        require(module in sources, f"[A-G] Missing imported module: {module}")
        for dep in re.findall(r"^import\s+(\w+)", sources[module].read_text(encoding="utf-8"), re.M):
            add(dep)
        order.append(module)

    if paper is not None:
        extra = {"A": ["CheckAll"], "B": ["CheckAxioms"]}
        for key in ["CheckAll" + paper] + extra.get(paper, []):
            add(key)
    else:
        for key in sorted(sources):
            add(key)

    lean_exe = str(bin_dir / "lean")
    checker_exe = str(bin_dir / "leanchecker")
    if work_root is not None:
        work_root = work_root.resolve()
        work_root.mkdir(parents=True, exist_ok=True)

    tag = paper if paper is not None else "A-G"
    with tempfile.TemporaryDirectory(
        prefix=f"lean-{tag}-", dir=str(work_root) if work_root else None
    ) as tmp_str:
        tmp = Path(tmp_str).resolve()
        env = make_env(bin_dir, sysroot, tmp)
        flags = [lean_exe, "-j1", "-M1536"]

        def run_cmd(cmd: list[str]) -> subprocess.CompletedProcess[str]:
            proc = subprocess.run(
                cmd,
                cwd=tmp,
                env=env,
                timeout=600,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
            )
            if proc.returncode != 0 or not valid_strict(proc.stdout):
                raise SystemExit(
                    f"[{tag}] Check failed or diagnostic detected in {' '.join(cmd)}:\n"
                    f"{proc.stdout[-3000:]}"
                )
            return proc

        report_count = 0
        names: set[str] = set()
        for module in order:
            src = sources[module]
            dst = tmp / src.name
            shutil.copyfile(src, dst)
            require(digest(dst) == pins[src], f"[{tag}] Copy mismatch: {src.name}")
            out = run_cmd(flags + ["-o", f"{module}.olean", src.name]).stdout
            if module in V1_CHECK_SCOPE:
                scope = V1_CHECK_SCOPE[module]
                checked = parse_reports(out)
                exp = expected.get((scope, module))
                require(exp is not None, f"[{tag}] Missing expected-axioms for {module}")
                require(
                    checked == exp,
                    f"[{tag}] Unexpected declaration or axiom set in {module}",
                )
                require(
                    len(checked)
                    == len(re.findall(r"^#print axioms ", src.read_text(encoding="utf-8"), re.M)),
                    f"[{tag}] Missing report in {module}",
                )
                names.update(decl for decl, _ in checked)
                report_count += len(checked)

        if paper is None:
            require(report_count == 321, f"[A-G] Incomplete checks: {report_count}/321")

        (tmp / "Release.lean").write_text(
            "".join(f"import {m}\n" for m in order), encoding="utf-8"
        )
        run_cmd(flags + ["-o", "Release.olean", "Release.lean"])
        replay = run_cmd([checker_exe, "--fresh", "-v", "Release"])
        require(
            "replaying Release with --fresh" in replay.stdout,
            f"[{tag}] Missing fresh replay",
        )
        print(
            f"[{tag}] PASS: {len(order)} modules compiled, "
            f"{report_count} axiom checks, 1 fresh replay (Release).",
            flush=True,
        )
        return len(order), report_count, names


def verify_isolated_paper(
    paper: str,
    bin_dir: Path,
    sysroot: Path,
    expected: dict[tuple[str, str], list[tuple[str, set[str]]]],
    jobs: int,
    work_root: Path | None,
) -> tuple[int, int, set[str]]:
    """Verify one Wave 1 or Wave 2 paper in its own isolated temp directory."""
    cfg = ISOLATED_PAPERS[paper]
    lean_dir = ROOT / "results" / cfg["slug"] / "lean"
    sources = {f.stem: f for f in sorted(lean_dir.glob("*.lean"))}
    require(bool(sources), f"No .lean files found in {lean_dir}")

    needed_roots = [m for m in cfg["audits"] + cfg["replays"] if m in sources]
    if paper == "W":
        needed_roots.extend(["ZeroLoss", "SmallPrism", "PrismComplete"])
    needed: set[str] = set()

    def visit(mod: str) -> None:
        if mod in needed:
            return
        require(mod in sources, f"[{paper}] Missing imported module: {mod}")
        needed.add(mod)
        for dep in IMPORT_RE.findall(sources[mod].read_text(encoding="utf-8")):
            visit(dep)

    for root_mod in needed_roots:
        visit(root_mod)

    deps = {
        m: IMPORT_RE.findall(sources[m].read_text(encoding="utf-8")) for m in needed
    }
    rev_deps: dict[str, list[str]] = {m: [] for m in needed}
    for m, ds in deps.items():
        for d in ds:
            rev_deps[d].append(m)
    indeg = {m: len(ds) for m, ds in deps.items()}
    ready = sorted(m for m, deg in indeg.items() if deg == 0)

    lean_exe = str(bin_dir / "lean")
    checker_exe = str(bin_dir / "leanchecker")
    mem_mb = cfg["mem_mb"]

    if work_root is not None:
        work_root = work_root.resolve()
        work_root.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(
        prefix=f"lean-{paper}-", dir=str(work_root) if work_root else None
    ) as tmp_str:
        tmp = Path(tmp_str).resolve()
        env = make_env(bin_dir, sysroot, tmp)

        def compile_one(mod: str, src_path: Path) -> tuple[str, str]:
            cmd = [
                lean_exe,
                "-j1",
                f"-M{mem_mb}",
                "-R",
                str(src_path.parent),
                "-o",
                str(tmp / f"{mod}.olean"),
                str(src_path),
            ]
            proc = subprocess.run(
                cmd,
                cwd=tmp,
                env=env,
                timeout=300,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
            )
            bad = re.search(
                r"\b(error:|sorryAx|ofReduceBool|trustCompiler)|uses 'sorry'",
                proc.stdout,
            )
            if proc.returncode != 0 or bad:
                raise SystemExit(f"[{paper}] Failed {mod}:\n{proc.stdout[-3000:]}")
            if mod in cfg["audits"] and "warning:" in proc.stdout:
                raise SystemExit(
                    f"[{paper}] Unexpected warning in audit module {mod}:\n{proc.stdout}"
                )
            return mod, proc.stdout

        logs: dict[str, str] = {}
        done = 0
        workers = max(1, jobs) if (paper == "W" or paper in WAVE2_PAPERS) else 1
        with ThreadPoolExecutor(max_workers=workers) as pool:
            inflight = {}
            while ready or inflight:
                while ready and len(inflight) < workers:
                    m = ready.pop(0)
                    inflight[pool.submit(compile_one, m, sources[m])] = m
                if not inflight:
                    break
                for fut in as_completed(list(inflight)):
                    inflight.pop(fut)
                    mod, out = fut.result()
                    logs[mod] = out
                    done += 1
                    for nxt in rev_deps[mod]:
                        indeg[nxt] -= 1
                        if indeg[nxt] == 0:
                            ready.append(nxt)
                    ready.sort()
                    break
        require(done == len(needed), f"[{paper}] Compiled {done}/{len(needed)} modules")

        if paper == "W":
            extra_src = tmp / "CheckExtra.lean"
            extra_src.write_text(W_EXTRA_CHECK, encoding="utf-8")
            _, extra_out = compile_one("CheckExtra", extra_src)
            logs["CheckExtra"] = extra_out

        report_count = 0
        names: set[str] = set()
        for audit_mod in cfg["audits"]:
            checked = parse_reports(logs[audit_mod])
            for decl, axs in checked:
                require(
                    axs <= ALLOWED,
                    f"[{paper}] Disallowed axioms {axs - ALLOWED} on {decl}",
                )
            exp = expected.get((paper, audit_mod))
            require(exp is not None, f"[{paper}] Missing expected-axioms for {audit_mod}")
            require(
                checked == exp,
                f"[{paper}] Axiom mismatch in {audit_mod}: got {len(checked)}, expected {len(exp)}",
            )
            report_count += len(checked)
            names.update(decl for decl, _ in checked)

        for target in cfg["replays"]:
            proc = subprocess.run(
                [checker_exe, "--fresh", "-v", target],
                cwd=tmp,
                env=env,
                timeout=900,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
            )
            require(
                proc.returncode == 0
                and f"replaying {target} with --fresh" in proc.stdout
                and not re.search(
                    r"\b(error:|sorryAx|ofReduceBool|trustCompiler)", proc.stdout
                ),
                f"[{paper}] Fresh replay failed for {target}:\n{proc.stdout[-2000:]}",
            )

        print(
            f"[{paper}] PASS: {len(needed)} modules compiled, "
            f"{report_count} axiom checks, {len(cfg['replays'])} fresh replay(s).",
            flush=True,
        )
        return len(needed), report_count, names


def run_fault_test(bin_dir: Path, sysroot: Path, work_root: Path | None) -> None:
    lean_exe = str(bin_dir / "lean")
    if work_root is not None:
        work_root = work_root.resolve()
        work_root.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(
        prefix="lean-fault-", dir=str(work_root) if work_root else None
    ) as tmp_str:
        tmp = Path(tmp_str).resolve()
        env = make_env(bin_dir, sysroot, tmp)
        (tmp / "Wrong.lean").write_text(
            "example : (1 : Nat) = 2 := (rfl : (1 : Nat) = 1)\n", encoding="utf-8"
        )
        wrong = subprocess.run(
            [lean_exe, "-j1", "-M1536", "Wrong.lean"],
            cwd=tmp,
            env=env,
            timeout=60,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        require(
            wrong.returncode != 0 and "type mismatch" in wrong.stdout.lower(),
            "Negative control (type mismatch) was not rejected",
        )
        (tmp / "Admitted.lean").write_text(
            "theorem admitted : False := by sorry\n#print axioms admitted\n",
            encoding="utf-8",
        )
        bad = subprocess.run(
            [lean_exe, "-j1", "-M1536", "Admitted.lean"],
            cwd=tmp,
            env=env,
            timeout=60,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        require(
            "sorryAx" in bad.stdout and not valid_strict(bad.stdout),
            "Negative control (admitted proof) did not trigger sorryAx",
        )
        print("Both negative controls rejected.", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument(
        "--paper",
        choices=ALL_PAPERS,
        help="Check one paper (A-G, V, J, K, H, X, I, W, L, M, O, Q, N, P, or R)",
    )
    group.add_argument(
        "--wave",
        choices=["0", "1", "2"],
        help="Check one release group: 0 (Papers A-G), 1 (Wave 1), or 2 (Wave 2)",
    )
    parser.add_argument(
        "--with-fault-test",
        action="store_true",
        help="Also test rejection of two invalid proofs",
    )
    parser.add_argument(
        "--lean-bin",
        default=None,
        help="Directory containing pinned Lean 4.34.1 `lean` and `leanchecker`",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=2,
        help="Parallel compile workers for Paper W and Wave 2 papers (default: 2)",
    )
    parser.add_argument(
        "--work-dir",
        type=Path,
        default=None,
        help="Optional parent directory for temporary build directories",
    )
    args = parser.parse_args()

    # 1. Verify SOURCES.sha256 covers the exact Lean source inventory + lean-toolchain
    pins: dict[Path, str] = {}
    for line in (ROOT / "SOURCES.sha256").read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        sha, rel = line.split("  ", 1)
        pins[ROOT / rel] = sha
    actual_lean = set(ROOT.rglob("*.lean"))
    expected_lean = set((ROOT / "core").rglob("*.lean")) | set(
        (ROOT / "results").rglob("*.lean")
    )
    require(actual_lean == expected_lean, "Unexpected .lean file outside core/ or results/")
    require(
        set(pins) == actual_lean | {ROOT / "lean-toolchain"} and len(pins) == 1421,
        "Source set changed relative to SOURCES.sha256",
    )
    for path, sha in pins.items():
        require(digest(path) == sha, f"Changed source: {path.relative_to(ROOT)}")

    # 2. Load expected-axioms.tsv (4-column unified format)
    expected: dict[tuple[str, str], list[tuple[str, set[str]]]] = defaultdict(list)
    for row in (ROOT / "expected-axioms.tsv").read_text(encoding="utf-8").splitlines():
        if not row.strip():
            continue
        scope, module, decl, entries = row.split("\t")
        axs = {a.strip() for a in entries.split(",") if a.strip()}
        expected[(scope, module)].append((decl, axs))
    require(
        len(expected) == 29 and sum(map(len, expected.values())) == 1151,
        "Incomplete expected-axioms.tsv",
    )

    bin_dir, sysroot = resolve_toolchain(args.lean_bin)
    ver = subprocess.run(
        [str(bin_dir / "lean"), "--version"],
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        check=True,
    ).stdout.strip()
    require("version 4.34.1," in ver, f"Expected Lean 4.34.1, got: {ver}")
    print(f"Using {ver}", flush=True)

    work_root = args.work_dir.resolve() if args.work_dir is not None else None
    tot_mods = 0
    tot_reports = 0
    all_names: set[str] = set()
    paper_count = 0

    if args.paper:
        paper_count = 1
        if args.paper in V1_PAPERS:
            mods, reps, names = verify_v1_collection(
                args.paper, pins, bin_dir, sysroot, expected, work_root
            )
        else:
            mods, reps, names = verify_isolated_paper(
                args.paper, bin_dir, sysroot, expected, args.jobs, work_root
            )
        tot_mods += mods
        tot_reports += reps
        all_names.update(names)
    else:
        run_v1 = args.wave in (None, "0")
        iso_list: list[str] = []
        if args.wave in (None, "1"):
            iso_list.extend(WAVE1_PAPERS)
        if args.wave in (None, "2"):
            iso_list.extend(WAVE2_PAPERS)

        if run_v1:
            mods, reps, names = verify_v1_collection(
                None, pins, bin_dir, sysroot, expected, work_root
            )
            tot_mods += mods
            tot_reports += reps
            all_names.update(names)
            paper_count += len(V1_PAPERS)
        for p in iso_list:
            mods, reps, names = verify_isolated_paper(
                p, bin_dir, sysroot, expected, args.jobs, work_root
            )
            tot_mods += mods
            tot_reports += reps
            all_names.update(names)
            paper_count += 1
        if args.wave is None:
            require(tot_reports == 1151, f"Incomplete full axiom check: {tot_reports}/1151")

    if args.with_fault_test:
        run_fault_test(bin_dir, sysroot, work_root)

    print(
        f"PASS {paper_count} paper(s), {tot_mods} compiled modules, "
        f"{tot_reports} axiom reports, {len(all_names)} distinct names, fresh kernel replay.",
        flush=True,
    )


if __name__ == "__main__":
    main()
