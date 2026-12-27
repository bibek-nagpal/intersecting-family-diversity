#!/usr/bin/env python3
"""Re-run the computations behind the theorem (4k <= n < 6000) from scratch and check that every n is covered.

usage: python3 verify.py [--second] [--sample] [--jobs N] [--out DIR]

default    code/recursion.cpp and code/check_cert.py
--second   the separate implementation in second-check/ (needs gmpy2)
--sample   about 60 values of n from 30 to 5999 instead of all (a quick test, not a proof)

n = 8..15 need no computation (k = 2, 3 are treated in the paper). Exit status 0 only if nothing failed and no n is
missing. Decisions use the exit status and the output of the programs that are run here, never the shipped logs.
"""
import argparse
import glob
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

ap = argparse.ArgumentParser()
ap.add_argument('--second', action='store_true')
ap.add_argument('--sample', action='store_true')
ap.add_argument('--jobs', type=int, default=os.cpu_count())
ap.add_argument('--out', default='verify-output')
args = ap.parse_args()
root = os.path.dirname(os.path.abspath(__file__))
out = os.path.abspath(args.out)
os.makedirs(out, exist_ok=True)


def compile_(src, exe, *flags):
    exe = os.path.join(out, exe)
    subprocess.run(['g++', '-O2', '-march=native', '-ffp-contract=off', *flags, '-o', exe, os.path.join(root, src)], check=True)
    return exe


def attempt(cmd, n):
    """Run one program; True only for exit status 0 together with the expected PROVED line."""
    r = subprocess.run([str(x) for x in cmd], capture_output=True, text=True, cwd=out)
    line = r.stdout.strip().split('\n')[-1]
    ok = r.returncode == 0 and re.match(r'%d %d PROVED\b' % (n, n // 4), line) is not None
    if r.returncode not in (0, 1):
        line = '%d %d ERROR status %d %s' % (n, n // 4, r.returncode, r.stderr.strip())
    return ok, line


# certificates first: they settle small n and supply density bounds for a few others
checker = 'second-check/cert_ref.py' if args.second else 'code/check_cert.py'
files = sorted(glob.glob(os.path.join(root, 'certificates', '*.json')))
certified, bounds, failures, log = set(), {}, [], []


def check(f):
    return f, subprocess.run([sys.executable, os.path.join(root, checker), f], capture_output=True, text=True, cwd=out)


with ThreadPoolExecutor(args.jobs) as pool:
    for f, r in pool.map(check, files):
        line = r.stdout.strip()
        log.append(line)
        m = re.match(r'(\d+) (\d+) (certificate valid|INFEASIBLE \(valid\)|BOUNDS)(.*)', line)
        if r.returncode or not m:
            failures.append(os.path.basename(f) + ' ' + line + r.stderr)
        elif m[3] == 'BOUNDS':
            bounds[int(m[1])] = m[4].replace('None', '').split()
        elif int(m[2]) == int(m[1]) // 4:
            certified.add(int(m[1]))
open(os.path.join(out, 'certificates.txt'), 'w').write('\n'.join(log) + '\n')

if args.second:
    v1 = compile_('second-check/recursion_v1.cpp', 'recursion_v1', '-frounding-math')
    v2 = compile_('second-check/recursion_v2.cpp', 'recursion_v2', '-frounding-math')

    def ladder(n):
        a, b = [v1, n, n, 1, 0], [v2, n, n, 1]
        if n >= 300:
            return [a + [12], a + [40, 0, '1e-4'], b + [0, 40], b + [1, 40, 1, '2e-4']]
        return [b + [0, 40], b + [1, 40], b + [1, 40, 1, '2e-4'], b + [1, 120, 1, '5e-5']]
else:
    rec = compile_('code/recursion.cpp', 'recursion')

    def ladder(n):
        mode, cells = (0, (300, 1000)) if n < 300 else (1, (120, 500))
        return [[rec, n, n // 4, c, mode] + bounds.get(n, []) for c in cells]


def prove(n):
    for cmd in ladder(n):
        ok, line = attempt(cmd, n)
        if ok or 'ERROR' in line:
            break
    return n, ok, line + ' | ' + ' '.join(str(x) for x in cmd[1:])


todo = [n for n in range(30, 6000) if not args.sample or n in bounds or n % 101 == 0 or n in (30, 299, 300, 5999)]
proved, log = set(), []
with ThreadPoolExecutor(args.jobs) as pool:
    for i, (n, ok, line) in enumerate(pool.map(prove, todo)):
        log.append(line)
        if ok:
            proved.add(n)
        if 'ERROR' in line:
            failures.append(line)
        if i % 500 == 499:
            print('...', i + 1, 'values of n done', flush=True)
open(os.path.join(out, 'recursion.txt'), 'w').write('\n'.join(log) + '\n')

need = set(range(16, 30)) | set(todo)
missing = sorted(need - proved - certified)
print('certificate files checked: %d' % len(files))
print('proved by the recursion: %d of %d' % (len(proved), len(todo)))
print('resting on certificates alone:', sorted(need & certified - proved))
print('failures:', failures)
print('n without a proof:', missing)
print('RESULT:', ('SAMPLE PASSED' if args.sample else 'ALL n FROM 16 TO 5999 VERIFIED') if not (missing or failures) else 'FAILED')
sys.exit(1 if missing or failures else 0)
