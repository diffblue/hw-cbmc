#!/usr/bin/env python3
"""Compare automaton sizes and translation times with Spot's ltl2tgba.

Usage: sizecmp.py FORMULAS.ltl [--opts "-B -C"] [--jobs N] [--timeout S] [--csv OUT]

For each formula (one per line) both translators are run with the given
options; the number of states and edges is read from the HOA output.
Prints geometric-mean ratios (ours / Spot) over the formulas both
translated, the share where ours is no larger, timing totals, and the
largest differences.
"""

import argparse
import csv
import math
import os
import resource
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
def spot_bin():
    """Spot's tools: $SPOT_BIN, else the directory of ltlcross (only Spot has it)."""
    d = os.environ.get("SPOT_BIN") or (
        shutil.which("ltlcross") and os.path.dirname(os.path.abspath(shutil.which("ltlcross"))))
    if not d:
        sys.exit("Spot not found: set SPOT_BIN or put ltlcross on PATH")
    return d


SPOT_BIN = spot_bin()
OURS = os.environ.get("OURS", os.path.join(HERE, "..", ".lake", "build", "bin", "lean-ltl2tgba"))
ENV = dict(os.environ, LD_LIBRARY_PATH=os.path.join(SPOT_BIN, "..", "lib"))


# Address-space limit per translator process (GiB), so that a blow-up fails
# instead of exhausting the host's memory.
MEM_GIB = float(os.environ.get("SIZECMP_MEM_GIB", "8"))


def limit_memory():
    n = int(MEM_GIB * 2**30)
    resource.setrlimit(resource.RLIMIT_AS, (n, n))


def size(cmd, timeout):
    t0 = time.time()
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, env=ENV, timeout=timeout,
                           preexec_fn=limit_memory)
    except subprocess.TimeoutExpired:
        return None, None, timeout
    dt = time.time() - t0
    if p.returncode != 0:
        return None, None, dt
    states = edges = 0
    for line in p.stdout.splitlines():
        if line.startswith("States:"):
            states = int(line.split()[1])
        elif line.startswith("["):
            edges += 1
    return states, edges, dt


def run(args, f):
    opts = args.opts.split()
    s = size([os.path.join(SPOT_BIN, "ltl2tgba"), *opts, "-f", f], args.timeout)
    o = size([OURS, *opts, "-f", f], args.timeout)
    return f, s, o


def gmean(xs):
    return math.exp(sum(math.log(x) for x in xs) / len(xs)) if xs else float("nan")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("file")
    ap.add_argument("--opts", default="")
    ap.add_argument("--jobs", type=int, default=16)
    ap.add_argument("--timeout", type=float, default=60)
    ap.add_argument("--csv")
    ap.add_argument("--top", type=int, default=5)
    args = ap.parse_args()
    formulas = [l.strip() for l in open(args.file) if l.strip()]
    with ThreadPoolExecutor(args.jobs) as ex:
        res = list(ex.map(lambda f: run(args, f), formulas))
    if args.csv:
        with open(args.csv, "w", newline="") as fh:
            w = csv.writer(fh)
            w.writerow(["formula", "spot_states", "spot_edges", "spot_time",
                        "ours_states", "ours_edges", "ours_time"])
            for f, s, o in res:
                w.writerow([f, *s, *o])
    both = [(f, s, o) for f, s, o in res if s[0] and o[0]]
    fails = [f for f, s, o in res if s[0] and not o[0]]
    rs = [o[0] / s[0] for _, s, o in both]
    re_ = [max(o[1], 1) / max(s[1], 1) for _, s, o in both]
    rt = [max(o[2], 1e-3) / max(s[2], 1e-3) for _, s, o in both]
    print(f"formulas {len(formulas)}, both translated {len(both)}, ours failed/timed out {len(fails)}")
    print(f"states: geomean ours/spot {gmean(rs):.2f}, ours <= spot {sum(r <= 1 for r in rs)},"
          f" ours < spot {sum(r < 1 for r in rs)}")
    print(f"edges:  geomean ours/spot {gmean(re_):.2f}")
    print(f"time:   geomean ours/spot {gmean(rt):.2f}, total spot {sum(s[2] for _, s, _ in both):.1f}s,"
          f" ours {sum(o[2] for _, _, o in both):.1f}s")
    worst = sorted(both, key=lambda x: x[2][0] - x[1][0], reverse=True)[:args.top]
    for f, s, o in worst:
        print(f"  {s[0]:5} -> {o[0]:5}  {f}")


if __name__ == "__main__":
    main()
