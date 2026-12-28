"""Build all 21 review manuscripts in isolation, using pdflatex and BibTeX."""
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
PAPERS = {**V1_PAPERS, **WAVE1_PAPERS, **WAVE2_PAPERS}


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
        else:
            issue_re = r"^.*(?:Overfull|Underfull|Missing character|LaTeX Warning:|Package \w+ Warning:|undefined (?:references|citations)).*$"
        issues = re.findall(issue_re, log, re.M)
        # TikZ loads epstopdf even though these manuscripts use no EPS input.
        issues = [
            w
            for w in issues
            if w != "Package epstopdf Warning: Shell escape feature is not enabled."
        ]
        if issues:
            raise SystemExit(f"{label} needs inspection\n" + "\n".join(issues))
        if write:
            shutil.copyfile(work / "main.pdf", source / "main.pdf")
        pages = re.search(r"Output written on main\.pdf \((\d+) page", log)
        print(label, pages.group(1) if pages else "?", "pages", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--paper", choices=list(PAPERS), help="default: all 21")
    group.add_argument(
        "--wave",
        choices=["0", "1", "2"],
        help="build one release group: 0 (Papers A-G), 1 (Wave 1), or 2 (Wave 2)",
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
    elif args.wave == "0":
        selected = V1_PAPERS
    elif args.wave == "1":
        selected = WAVE1_PAPERS
    elif args.wave == "2":
        selected = WAVE2_PAPERS
    else:
        selected = PAPERS
    for key, folder in selected.items():
        compile_paper(key, folder, args.write, args.work_dir)
