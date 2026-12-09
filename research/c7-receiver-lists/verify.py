"""Replay the receiver-list calculations and optionally check the Lean proof from source."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
SOURCE = HERE / 'disjoint-boxes'
SLUG = 'itp-shannon-capacity-c7'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
FLAGS = ['-DElab.async=false', '-j1', '-M12288']


def sha(data):
    return hashlib.sha256(data).hexdigest()


def run_lean(project, root, executable):
    if (project / 'lean-toolchain').read_text().strip() != 'leanprover/lean4:v4.33.1':
        raise ValueError('The replay requires the pinned Lean 4.33.1 project')
    lean = executable or subprocess.check_output(['elan', 'which', 'lean'], cwd=project, text=True).strip()
    packages = [project, *sorted((project / '.lake/packages').iterdir())]
    libraries = [p / '.lake/build/lib/lean' for p in packages]
    source = (SOURCE / 'ReceiverLists.lean').read_bytes()
    header, body = source.split(b'\n', 1)
    if header != b'import ErasureOrthogonal':
        raise ValueError('Unexpected research source header')
    upstream = (root / 'proofs' / (SLUG+'.R2.H1.R1.H1.lean')).read_bytes()
    support = (SOURCE / 'ErasureOrthogonal.lean').read_bytes()
    combined = support+b'\n'+body
    sources = [
        ('OMAStatements/S_itp_shannon_capacity_c7', 'statements/'+SLUG+'.lean'),
        ('OMAReductions/R_itp_shannon_capacity_c7_R2', 'reductions/'+SLUG+'.R2.lean'),
        ('OMAReductions/R_itp_shannon_capacity_c7_R2_H1_R1', 'reductions/'+SLUG+'.R2.H1.R1.lean'),
    ]
    with tempfile.TemporaryDirectory(prefix='c7-receiver-replay-') as temp:
        stage = Path(temp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p) for p in [stage, *libraries] if p.is_dir()))
        def check(args):
            result = subprocess.run([lean, *FLAGS, *args], cwd=stage, env=env, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode:
                raise RuntimeError(result.stdout[-8000:])
            return result.stdout
        for module, path in sources:
            destination = stage / (module+'.lean')
            destination.parent.mkdir(exist_ok=True)
            destination.write_bytes((root / path).read_bytes())
            check(['-o', module+'.olean', module+'.lean'])
        (stage / 'UpstreamCheck.lean').write_bytes(upstream+b'\n#print axioms OMA.solution\n')
        upstream_log = check(['UpstreamCheck.lean'])
        (stage / 'ErasureOrthogonal.lean').write_bytes(support)
        check(['-o', 'ErasureOrthogonal.olean', 'ErasureOrthogonal.lean'])
        (stage / 'ReceiverLists.lean').write_bytes(source)
        log = check(['ReceiverLists.lean'])
    audits = {name: sorted(filter(None, (a.strip() for a in axioms.split(','))))
              for name, axioms in re.findall(r"'SevenCycle\.ReceiverLists\.(\w+)' depends on axioms:\s*\[([^\]]*)\]", log)}
    expected = set(re.findall(rb'^#print axioms (\w+)$', source, re.M))
    if {k.encode() for k in audits} != expected or any(set(items)-ALLOWED for items in audits.values()):
        raise ValueError('The Lean axiom audit did not match the source')
    accepted = re.search(r"'OMA\.solution' depends on axioms:\s*\[([^\]]*)\]", upstream_log)
    if accepted is None or set(a.strip() for a in accepted.group(1).split(','))-ALLOWED:
        raise ValueError('Unexpected upstream proof axiom audit')
    return dict(toolchain='leanprover/lean4:v4.33.1', flags=FLAGS, source_sha256=sha(source),
                upstream_proof_sha256=sha(upstream), upstream_axioms=sorted(a.strip() for a in accepted.group(1).split(',')),
                support_sha256=sha(support), combined_development_sha256=sha(combined), axioms=audits,
                upstream_sources={name: sha((root / name).read_bytes()) for _, name in sources})


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--mathlib-project', type=Path, help='Prepared formal-conjectures checkout with its compiled Mathlib')
    parser.add_argument('--repo', type=Path, default=HERE.parents[1], help='Left to Solve source checkout')
    parser.add_argument('--lean', help='Lean 4.33.1 executable, defaulting to the project toolchain')
    args = parser.parse_args()
    raw = subprocess.check_output([sys.executable, '-I', str(SOURCE / 'receiver_lists.py')])
    if raw != (SOURCE / 'receiver-lists-replay.json').read_bytes():
        raise ValueError('Exact arithmetic or one of the finite encoders differs from the saved replay')
    report = dict(exact_replay_sha256=sha(raw))
    if args.mathlib_project:
        report['lean'] = run_lean(args.mathlib_project.resolve(), args.repo.resolve(), args.lean)
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
