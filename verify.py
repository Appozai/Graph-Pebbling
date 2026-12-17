"""Build the seven papers' Lean sources and replay their imports from scratch."""
from collections import defaultdict
from pathlib import Path
import argparse
import hashlib
import os
import re
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--paper', choices=list('ABCDEFG'), help='Check one paper including its dependencies')
parser.add_argument('--with-fault-test', action='store_true', help='Also test rejection of two invalid proofs')
args = parser.parse_args()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}

def require(condition, message):
    if not condition:
        raise SystemExit(message)

def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

def reports(output):
    pattern = r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
    return [(name, {a.strip() for a in ax.split(',') if a.strip()})
            for name, ax in re.findall(pattern, output, re.M)]

def valid(output):
    return not re.search(r'\b(warning:|error:|sorryAx|ofReduceBool|trustCompiler)', output) and all(
        ax <= allowed for _, ax in reports(output))

def run(cmd, negative=False):
    print(Path(cmd[0]).name, *cmd[1:], flush=True)
    proc = subprocess.run(cmd, cwd=tmp, env=env, timeout=600, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True)
    if not negative:
        print(proc.stdout, end='', flush=True)
        require(proc.returncode == 0 and valid(proc.stdout), 'Check failed or diagnostic detected')
    return proc

pins = {}
for line in (root/'SOURCES.sha256').read_text().splitlines():
    sha, name = line.split('  ', 1)
    pins[root/name] = sha
require(set(pins) == set(root.rglob('*.lean')) | {root/'lean-toolchain'}, 'Source set changed')
sources = {f.stem: f for f in pins if f.suffix == '.lean'}
require(len(sources) == 46 and len(pins) == 47, 'Missing or duplicate module')
for f, sha in pins.items():
    require(digest(f) == sha, 'Changed source ' + f.name)
expected = defaultdict(list)
for row in (root/'expected-axioms.tsv').read_text().splitlines():
    module, name, entries = row.split('\t')
    expected[module].append((name, set(filter(None, entries.split(',')))))
require(len(expected) == 10 and sum(map(len, expected.values())) == 321, 'Incomplete axiom list')
order = []
def add(module):
    if module in order:
        return
    for dep in re.findall(r'^import\s+(\w+)', sources[module].read_text(), re.M):
        add(dep)
    order.append(module)
if args.paper:
    extra = {'A':['CheckAll'], 'B':['CheckAxioms']}
    for key in ['CheckAll'+args.paper]+extra.get(args.paper, []):
        add(key)
else:
    for key in sorted(sources):
        add(key)
prefix = Path(subprocess.check_output(['lean','--print-prefix'], cwd=root, text=True, timeout=60).strip())
with tempfile.TemporaryDirectory() as temp:
    tmp = Path(temp)
    env = dict(os.environ, LEAN_SYSROOT=str(prefix), LEAN_NUM_THREADS='1',
               LEAN_PATH=os.pathsep.join([temp, str(prefix/'lib/lean')]))
    lean = str(prefix/'bin/lean')
    require('version 4.34.1,' in run([lean, '--version']).stdout, 'Use Lean 4.34.1')
    flags = [lean, '-j1', '-M1536']
    count = 0
    names = set()
    for module in order:
        f = sources[module]
        shutil.copyfile(f, tmp/f.name)
        require(digest(tmp/f.name) == pins[f], 'Copy mismatch')
        out = run(flags + ['-o', module+'.olean', f.name]).stdout
        if module in expected:
            checked = reports(out)
            require(checked == expected[module], 'Unexpected declaration or axiom set in '+module)
            require(len(checked) == len(re.findall('^#print axioms ',f.read_text(),re.M)), 'Missing report')
            names.update(name for name, _ in checked)
            count += len(checked)
    if not args.paper:
        require(count == 321, 'Incomplete checks')
    (tmp/'Release.lean').write_text(''.join('import '+m+'\n' for m in order))
    run(flags + ['-o','Release.olean','Release.lean'])
    replay = run([str(prefix/'bin/leanchecker'), '--fresh','-v','Release'])
    require('replaying Release with --fresh' in replay.stdout, 'Missing fresh replay')
    if args.with_fault_test:
        (tmp/'Wrong.lean').write_text('import Release\nexample : (1 : Nat) = 2 := (rfl : (1 : Nat) = 1)\n')
        wrong = run(flags+['Wrong.lean'],True)
        require(wrong.returncode and 'type mismatch' in wrong.stdout.lower(), 'Wrong type test failed')
        (tmp/'Admitted.lean').write_text('theorem admitted : False := by sorry\n#print axioms admitted\n')
        bad = run(flags+['Admitted.lean'],True)
        require('sorryAx' in bad.stdout and not valid(bad.stdout), 'Admission test failed')
        print('Both negative controls rejected.')
    print('PASS',len(order),'modules,',count,'axiom reports,',len(names),'distinct names, fresh replay.')
