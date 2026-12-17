"""Build the seven review manuscripts in isolation, using pdflatex and BibTeX."""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile
import re

BASE = Path(__file__).resolve().parent
PAPERS = dict(zip("ABCDEFG", (
    'graham-bipartite-squares/paper', 'incidence-squares', 'growth',
    'two-pebbling', 'positive-products', 'two-targets', 'odd-graph')))


def compile_paper(label, name, write):
    source = BASE/'results'/name
    with tempfile.TemporaryDirectory(prefix="paper-"+label+"-") as work:
        work = Path(work)
        for item in [source/'main.tex',*source.glob('*.bib')]:
            shutil.copyfile(item, work/item.name)
        latex = ['pdflatex', '-no-shell-escape', '-interaction=nonstopmode',
                 '-halt-on-error', 'main.tex']
        commands = [latex]
        if list(work.glob('*.bib')):
            commands.extend([['bibtex','main'],latex])
        commands.append(latex)
        for cmd in commands:
            p = subprocess.run(cmd, cwd=work, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, text=True, errors='replace')
            if p.returncode or (cmd[0]=='bibtex' and 'Warning--' in p.stdout):
                raise SystemExit(label+' failed\n'+p.stdout[-2500:])
        log = (work/'main.log').read_text(errors='replace')
        issues = re.findall(r'^.*(?:Overfull|LaTeX Warning:|Package \w+ Warning:|undefined (?:references|citations)).*$',log,re.M)
        # TikZ loads epstopdf even though these manuscripts use no EPS input.
        issues = [w for w in issues if w != 'Package epstopdf Warning: Shell escape feature is not enabled.']
        if issues:
            raise SystemExit(label+' needs inspection\n'+'\n'.join(issues))
        if write:
            shutil.copyfile(work/'main.pdf',source/'main.pdf')
        print(label, re.search(r'Output written on main.pdf \((\d+) page',log).group(1),'pages',flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--paper', choices=PAPERS, help='default: all seven')
    parser.add_argument('--write',action='store_true', help='replace included PDFs after each successful build')
    args = parser.parse_args()
    for key, folder in PAPERS.items():
        if not args.paper or key==args.paper:
            compile_paper(key,folder,args.write)
