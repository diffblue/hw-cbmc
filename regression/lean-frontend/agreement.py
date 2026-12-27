#!/usr/bin/env python3
"""Compare the Lean front end (--lean-frontend) with the Verilog front end.

For each test of the given regression directories (default:
regression/verilog-* and regression/ebmc) with a .v or .sv file, the design
is synthesized with the Lean front end (--show-rtl), and, for up to
--signals signals of the top-level module (registers and outputs first;
no inputs, no array elements), the properties
`TOP.s == 0` and `TOP.s != 1` are checked by BMC with both front ends,
with the front-end options of the test (include directories, defines, the
standard, the top module). The verdicts are compared.

With --assertions, the assertions in the source are checked instead, with
both front ends, and the result lines (name, description, verdict) are
compared.

Usage: agreement.py [--ebmc PATH] [--bound N] [--signals N] [--jobs N]
                    [--assertions] [--verbose] [DIR...]

Requires ebmc built with LEAN_FRONTEND=1.
"""

import argparse
import concurrent.futures
import glob
import json
import os
import re
import shlex
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '..', '..'))

# options of the front end, with the number of arguments they take
FRONT_END_OPTIONS = {
    '-I': 1, '--incdir': 1, '-D': 1, '--define': 1, '--top': 1,
    '--module': 1, '--systemverilog': 0, '--1800-2023': 0, '--1800-2017': 0,
    '--1800-2012': 0, '--1800-2009': 0, '--1800-2005': 0, '--1364-2005': 0,
    '--1364-2001': 0, '--1364-2001-noconfig': 0, '--1364-1995': 0,
    '--ignore-initial': 0, '--initial-zero': 0,
}


def front_end_args(args):
    result = []
    i = 0
    while i < len(args):
        a = args[i]
        if a in FRONT_END_OPTIONS:
            n = FRONT_END_OPTIONS[a]
            result += args[i:i + 1 + n]
            i += 1 + n
        elif a.startswith('+incdir+') or a.startswith('+define+') or \
                (a.startswith('-I') and len(a) > 2) or \
                (a.startswith('-D') and len(a) > 2):
            result.append(a)
            i += 1
        else:
            i += 1
    return result


def tests(dirs):
    """the designs of the tests, each with its options once"""
    seen = set()
    for d in dirs:
        for desc in sorted(glob.glob(os.path.join(d, '**', '*.desc'),
                                     recursive=True)):
            with open(desc, encoding='utf-8', errors='replace') as f:
                lines = f.read().split('\n')
            if len(lines) < 3 or not lines[0].startswith('CORE'):
                continue
            src = lines[1].strip()
            if not (src.endswith('.v') or src.endswith('.sv')):
                continue
            try:
                args = shlex.split(lines[2])
            except ValueError:
                continue
            fe = front_end_args(args)
            key = (os.path.dirname(desc), src, tuple(fe))
            if key in seen:
                continue
            seen.add(key)
            yield desc, os.path.dirname(desc), src, fe


def run(cmd, cwd, timeout):
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True,
                           timeout=timeout, errors='replace')
        return p.returncode, p.stdout + p.stderr
    except subprocess.TimeoutExpired:
        return None, ''


def verdict(code, out):
    if code is None:
        return 'TIMEOUT'
    m = re.search(r'^\[command-line assertion\] .*: (PROVED up to bound \d+|'
                  r'PROVED|REFUTED.*)$', out, re.M)
    return m.group(1) if m else 'ERROR(%s)' % code


RESULT_LINE = re.compile(
    r'^\[(.+?)\] (.*): (PROVED up to bound \d+|PROVED|REFUTED.*|ASSUMED|'
    r'INCONCLUSIVE|UNSUPPORTED.*|FAILURE.*|UNKNOWN|ERROR)$', re.M)


def result_lines(out):
    """name -> (description, verdict)"""
    start = out.find('** Results:')
    if start < 0:
        return None
    return {m.group(1): (m.group(2), m.group(3))
            for m in RESULT_LINE.finditer(out[start:])}


def check_assertions(test, opts):
    desc, cwd, src, fe = test
    results = []
    outs = []
    for lean in [[], ['--lean-frontend']]:
        code, out = run([opts.ebmc, src] + fe + lean +
                        ['--bound', str(opts.bound)], cwd, opts.timeout)
        if code is None:
            return desc, 'timeout', []
        outs.append(result_lines(out))
    builtin, lean = outs
    if lean is None:
        return desc, 'lean-rejected' if builtin is not None else 'both-error', []
    if builtin is None:
        return desc, 'builtin-error', []
    for name in list(builtin) + [n for n in lean if n not in builtin]:
        results.append((name, builtin.get(name), lean.get(name)))
    return desc, 'checked', results


def check(test, opts):
    if opts.assertions:
        return check_assertions(test, opts)
    desc, cwd, src, fe = test
    code, out = run([opts.ebmc, src] + fe + ['--lean-frontend', '--show-rtl'],
                    cwd, opts.timeout)
    start = out.find('\n{')
    if code != 0 or start < 0:
        return desc, 'lean-rejected', []
    try:
        netlist = json.JSONDecoder().raw_decode(out[start + 1:])[0]
    except ValueError:
        return desc, 'lean-rejected', []
    top = netlist['design']
    regs = {d['signal'] for d in netlist['drivers'] if d['kind'] == 'dff'}
    # registers and outputs first, then the other signals
    first, rest = [], []
    for i, s in enumerate(netlist['signals']):
        if s['dir'] == 'input' or s['width'] > 32 or \
                re.search(r'[\[\]$\\]', s['name']):
            continue
        if i in regs or s['dir'] == 'output':
            first.append(s['name'])
        else:
            rest.append(s['name'])
    names = (first + rest)[:opts.signals]
    if not names:
        return desc, 'no-signals', []
    results = []
    for n in names:
        for prop in ['%s.%s == 0' % (top, n), '%s.%s != 1' % (top, n)]:
            vs = []
            for lean in [[], ['--lean-frontend']]:
                code, out = run([opts.ebmc, src] + fe + lean +
                                ['--bound', str(opts.bound), '-p', prop],
                                cwd, opts.timeout)
                vs.append(verdict(code, out))
            results.append((prop, vs[0], vs[1]))
    return desc, 'checked', results


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--ebmc', default=os.path.join(ROOT, 'src', 'ebmc', 'ebmc'))
    ap.add_argument('--bound', type=int, default=3)
    ap.add_argument('--signals', type=int, default=3)
    ap.add_argument('--timeout', type=int, default=60)
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--assertions', action='store_true')
    ap.add_argument('--verbose', action='store_true')
    ap.add_argument('dirs', nargs='*', default=[
        os.path.join(ROOT, 'regression', 'verilog-preprocessing'),
        os.path.join(ROOT, 'regression', 'verilog-elaboration'),
        os.path.join(ROOT, 'regression', 'verilog-rtl'),
        os.path.join(ROOT, 'regression', 'verilog-fv'),
        os.path.join(ROOT, 'regression', 'ebmc')])
    opts = ap.parse_args()
    opts.ebmc = os.path.abspath(opts.ebmc)

    if opts.assertions:
        return main_assertions(opts)

    counts = {}
    props = {'same': 0, 'different': 0, 'builtin-error': 0, 'timeout': 0}
    different = []
    with concurrent.futures.ThreadPoolExecutor(opts.jobs) as ex:
        for desc, status, results in ex.map(lambda t: check(t, opts),
                                            list(tests(opts.dirs))):
            counts[status] = counts.get(status, 0) + 1
            for prop, b, l in results:
                if 'TIMEOUT' in (b, l):
                    props['timeout'] += 1
                elif b.startswith('ERROR'):
                    props['builtin-error'] += 1
                elif b == l:
                    props['same'] += 1
                else:
                    props['different'] += 1
                    different.append((desc, prop, b, l))
                if opts.verbose:
                    print('%s: %s: builtin %s, lean %s' % (desc, prop, b, l))

    print('tests:', ', '.join('%s %d' % kv for kv in sorted(counts.items())))
    print('properties:', ', '.join('%s %d' % kv for kv in props.items()))
    for desc, prop, b, l in different:
        print('DIFFERENT %s: %s: builtin %s, lean %s' % (desc, prop, b, l))
    return 1 if different else 0


def main_assertions(opts):
    counts = {}
    props = {'same': 0, 'different-verdict': 0, 'different-description': 0,
             'builtin-only': 0, 'lean-only': 0}
    different = []
    with concurrent.futures.ThreadPoolExecutor(opts.jobs) as ex:
        for desc, status, results in ex.map(lambda t: check(t, opts),
                                            list(tests(opts.dirs))):
            counts[status] = counts.get(status, 0) + 1
            for name, b, l in results:
                if l is None:
                    kind = 'builtin-only'
                elif b is None:
                    kind = 'lean-only'
                elif b[1] != l[1]:
                    kind = 'different-verdict'
                elif b[0] != l[0]:
                    kind = 'different-description'
                else:
                    kind = 'same'
                props[kind] += 1
                if kind != 'same':
                    different.append((kind, desc, name, b, l))
                if opts.verbose:
                    print('%s: %s: builtin %s, lean %s' % (desc, name, b, l))

    print('tests:', ', '.join('%s %d' % kv for kv in sorted(counts.items())))
    print('properties:', ', '.join('%s %d' % kv for kv in props.items()))
    for kind, desc, name, b, l in different:
        print('%s %s: [%s]: builtin %s, lean %s' %
              (kind.upper(), desc, name, b, l))
    return 1 if different else 0


if __name__ == '__main__':
    sys.exit(main())
