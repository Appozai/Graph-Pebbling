"""Build all 48 review manuscripts in isolation, using pdflatex and BibTeX."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

BASE = Path(__file__).resolve().parent

V1_PAPERS = {
    "A": "graham-bipartite-squares/paper",
    "B": "incidence-squares",
    "C": "growth",
    "D": "two-pebbling",
    "E": "positive-products",
    "F": "two-targets",
    "G": "odd-graph",
}
WAVE1_PAPERS = {
    "V": "target-counterexample",
    "J": "kneser-class-zero",
    "K": "diameter-three-growth",
    "H": "graham-squares-2pp-class0",
    "X": "eventual-linearity-products",
    "I": "strong-product-pebbling",
    "W": "rooted-prisms-ecc3",
}
WAVE2_PAPERS = {
    "L": "positive-target-pebbling",
    "M": "layered-graphs-zero-loss",
    "O": "quantitative-product-bounds",
    "Q": "integral-vertex-cuts",
    "N": "positive-surplus-products",
    "P": "higher-order-odd-pebbling",
    "R": "weak-covers-rerooting",
}
WAVE3_PAPERS = {
    "L2": "two-source-flux-separations",
    "J2": "kneser-beyond-diam3",
    "X2": "weighted-eventual-linearity",
    "T": "firing-component-packing",
    "Y": "combinatorial-pebbling-characterizations",
    "R2": "safe-cloning-weak-covers",
    "M2": "local-neighborhood-zero-loss",
}
WAVE4_PAPERS = {
    "Q2": "tree-attachments-polymatroids",
    "N2": "restricted-schedules-cylinders-tori",
    "T2": "restricted-class0-products",
    "R3": "twin-class-stabilization",
    "B21": "laplacian-spectra-products",
    "S": "non-2pp-product-bounds",
    "Z": "vertex-transitive-two-pebbling",
}
WAVE5_PAPERS = {
    "D2": "exact-multi-target-stages",
    "Y2": "biclique-block-trees",
    "L3": "source-elimination-pebbling",
    "R4": "geodesic-rigidity-powers",
    "T3": "fan-capacities-certificates",
    "C2": "joint-mass-support-spectra",
    "U": "proof-strategy-barriers",
}
WAVE6_PAPERS = {
    "L4": "priced-pebbling-helpers",
    "X3": "counting-losing-configurations",
    "D3": "series-parallel-demand-curves",
    "R5": "tree-capacities-weight-limits",
    "Y3": "schedules-linear-independence",
    "P2": "seventh-order-odd-pebbling",
}
WAVE_GROUPS = {
    "0": V1_PAPERS,
    "1": WAVE1_PAPERS,
    "2": WAVE2_PAPERS,
    "3": WAVE3_PAPERS,
    "4": WAVE4_PAPERS,
    "5": WAVE5_PAPERS,
    "6": WAVE6_PAPERS,
}
PAPERS = {
    **V1_PAPERS,
    **WAVE1_PAPERS,
    **WAVE2_PAPERS,
    **WAVE3_PAPERS,
    **WAVE4_PAPERS,
    **WAVE5_PAPERS,
    **WAVE6_PAPERS,
}


def compile_paper(label: str, name: str, write: bool, work_root: Path | None) -> None:
    source = BASE / "results" / name
    if work_root:
        work_root.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(
        prefix=f"paper-{label}-", dir=str(work_root) if work_root else None
    ) as work_str:
        work = Path(work_str)
        for item in [source / "main.tex", *sorted(source.glob("*.bib"))]:
            shutil.copyfile(item, work / item.name)
        env = dict(
            os.environ,
            SOURCE_DATE_EPOCH="1704067200",
            FORCE_SOURCE_DATE="1",
            TZ="UTC",
            TMPDIR=str(work),
            TEXMFVAR=str(work / ".texvar"),
            TEXMFCONFIG=str(work / ".texcfg"),
            XDG_CACHE_HOME=str(work / ".cache"),
        )
        latex = [
            "pdflatex",
            "-no-shell-escape",
            "-interaction=nonstopmode",
            "-halt-on-error",
            "-file-line-error",
            "main.tex",
        ]
        commands = [latex]
        if list(work.glob("*.bib")):
            commands.extend([["bibtex", "main"], latex])
        commands.append(latex)
        for cmd in commands:
            p = subprocess.run(
                cmd,
                cwd=work,
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                errors="replace",
            )
            if p.returncode or (cmd[0] == "bibtex" and "Warning--" in p.stdout):
                raise SystemExit(f"{label} failed\n{p.stdout[-2500:]}")
        log = (work / "main.log").read_text(errors="replace")
        if label in V1_PAPERS:
            issue_re = r"^.*(?:Overfull|LaTeX Warning:|Package \w+ Warning:|undefined (?:references|citations)).*$"
        elif label in WAVE1_PAPERS or label in WAVE2_PAPERS:
            issue_re = r"^.*(?:Overfull|Underfull|Missing character|LaTeX Warning:|Package \w+ Warning:|undefined (?:references|citations)).*$"
        else:
            issue_re = r"^.*(?:Overfull|Missing character|LaTeX Warning:|Package \w+ Warning:|undefined (?:references|citations)).*$"
        issues = re.findall(issue_re, log, re.M)
        # TikZ loads epstopdf even though these manuscripts use no EPS input.
        issues = [
            w
            for w in issues
            if w != "Package epstopdf Warning: Shell escape feature is not enabled."
        ]
        # Frozen Waves 3-6 sources allow sub-1pt Overfull \hbox (Paper S has a 0.73pt box under TeX Live 2026).
        if label not in V1_PAPERS and label not in WAVE1_PAPERS and label not in WAVE2_PAPERS:
            filtered = []
            for w in issues:
                m = re.search(r"Overfull \\hbox \(([0-9.]+)pt too wide\)", w)
                if m and float(m.group(1)) < 1.0:
                    continue
                filtered.append(w)
            issues = filtered
        if issues:
            raise SystemExit(f"{label} needs inspection\n" + "\n".join(issues))
        if write:
            shutil.copyfile(work / "main.pdf", source / "main.pdf")
        pages = re.search(r"Output written on main\.pdf \((\d+) page", log)
        print(label, pages.group(1) if pages else "?", "pages", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--paper", choices=list(PAPERS), help="default: all 48")
    group.add_argument(
        "--wave",
        choices=list(WAVE_GROUPS),
        help="build one release group: 0 (A-G), 1, 2, 3, 4, 5, or 6",
    )
    parser.add_argument(
        "--write",
        action="store_true",
        help="replace included PDFs after each successful build",
    )
    parser.add_argument(
        "--work-dir",
        type=Path,
        default=None,
        help="optional parent directory for temporary TeX build directories",
    )
    args = parser.parse_args()
    if args.paper:
        selected = {args.paper: PAPERS[args.paper]}
    elif args.wave:
        selected = WAVE_GROUPS[args.wave]
    else:
        selected = PAPERS
    for key, folder in selected.items():
        compile_paper(key, folder, args.write, args.work_dir)
