#!/usr/bin/env python3
"""Attribute the size gap to Spot features: for each formula where ours is
larger, rerun Spot with one feature disabled and see whether Spot then
needs at least as many states as ours.

Usage: attrib.py FORMULAS OURS_BIN "OPTS" [jobs]
"""
import os, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
def spot_bin():
    """Spot's tools: $SPOT_BIN, else the directory of ltlcross (only Spot has it)."""
    d = os.environ.get("SPOT_BIN") or (
        shutil.which("ltlcross") and os.path.dirname(os.path.abspath(shutil.which("ltlcross"))))
    if not d:
        sys.exit("Spot not found: set SPOT_BIN or put ltlcross on PATH")
    return d


SB = spot_bin()
ENV = dict(os.environ, LD_LIBRARY_PATH=os.path.join(SB, "..", "lib"))
VARIANTS = {
    "default": [],
    "no-wdba": ["-x", "wdba-minimize=0"],
    "no-simul": ["-x", "simul=0"],
    "no-ba-simul": ["-x", "ba-simul=0"],
    "no-ltl-split": ["-x", "ltl-split=0"],
    "no-gf-guar": ["-x", "gf-guarantee=0"],
    "no-degen-lskip": ["-x", "degen-lskip=0"],
    "no-degen-lcache": ["-x", "degen-lcache=0"],
    "no-relabel-bool": ["-x", "relabel-bool=0"],
    "no-branch-post": ["-x", "branch-post=0"],
    "no-trans-prune": ["-x", "simul-trans-pruning=0"],
    "no-degen-remscc": ["-x", "degen-remscc=0"],
    "no-tls-impl": ["-x", "tls-impl=0"],
    "low": ["--low"],
    "no-simplify": ["--low", "-x", "tls-impl=0"],
}
def states(cmd):
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, env=ENV, timeout=60)
    except subprocess.TimeoutExpired:
        return None
    for l in p.stdout.splitlines():
        if l.startswith("States:"):
            return int(l.split()[1])
    return None
def one(args):
    f, ours, opts = args
    o = states([ours, *opts, "-f", f])
    r = {k: states([f"{SB}/ltl2tgba", *opts, *v, "-f", f]) for k, v in VARIANTS.items()}
    return f, o, r
def main():
    fs = [l.strip() for l in open(sys.argv[1]) if l.strip()]
    ours, opts = sys.argv[2], sys.argv[3].split()
    jobs = int(sys.argv[4]) if len(sys.argv) > 4 else 12
    with ThreadPoolExecutor(jobs) as ex:
        res = list(ex.map(one, [(f, ours, opts) for f in fs]))
    expl = {k: [0, 0] for k in VARIANTS}
    gap = 0
    for f, o, r in res:
        if o is None or r["default"] is None or o <= r["default"]:
            continue
        g = o - r["default"]; gap += g
        for k, s in r.items():
            if k != "default" and s is not None and s >= o:
                expl[k][0] += 1; expl[k][1] += g
    n = sum(1 for f, o, r in res if o and r["default"] and o > r["default"])
    print(f"{n} formulas larger than Spot, {gap} excess states; a feature 'explains' a formula"
          " if Spot without it is no smaller than ours")
    for k, (c, g) in sorted(expl.items(), key=lambda kv: -kv[1][1]):
        if k != "default":
            print(f"  {k:16} explains {c:4} formulas, {g:6} states")
    out = sys.argv[1] + ".attrib.tsv"
    with open(out, "w") as fh:
        fh.write("formula\tours\t" + "\t".join(VARIANTS) + "\n")
        for f, o, r in res:
            fh.write(f"{f}\t{o}\t" + "\t".join(str(r[k]) for k in VARIANTS) + "\n")
    print("per-formula:", out)
main()
