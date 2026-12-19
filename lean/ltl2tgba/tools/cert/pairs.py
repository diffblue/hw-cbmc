#!/usr/bin/env python3
"""pairs.py FORMULAS OUTDIR [--opts "-B"]: for each formula where ours has
more states than Spot, write OUTDIR/<n>/{formula,ours.hoa,spot.hoa,sizes}."""
import argparse, os, re, resource, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

def spot_bin():
    """Spot's tools: $SPOT_BIN, else the directory of ltlcross (only Spot has it)."""
    d = os.environ.get("SPOT_BIN") or (
        shutil.which("ltlcross") and os.path.dirname(os.path.abspath(shutil.which("ltlcross"))))
    if not d:
        sys.exit("Spot not found: set SPOT_BIN or put ltlcross on PATH")
    return d


SPOT = spot_bin()
ENV = dict(os.environ, LD_LIBRARY_PATH=SPOT + "/../lib")


def lim():
    resource.setrlimit(resource.RLIMIT_AS, (8 << 30, 8 << 30))


def run(cmd):
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, env=ENV, timeout=20, preexec_fn=lim)
        return p.stdout if p.returncode == 0 else None
    except subprocess.TimeoutExpired:
        return None


def states(h):
    return int(re.search(r'^States: (\d+)', h, re.M).group(1))


ap = argparse.ArgumentParser()
ap.add_argument("file"); ap.add_argument("out"); ap.add_argument("--opts", default="-B")
ap.add_argument("--ours", default=os.environ.get(
    "OURS", os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../.lake/build/bin/lean-ltl2tgba")))
a = ap.parse_args()
fs = [l.strip() for l in open(a.file) if l.strip()]
opts = a.opts.split()


def one(i):
    f = fs[i]
    o = run([a.ours, *opts, "-f", f]); s = run([SPOT + "/ltl2tgba", *opts, "-f", f])
    if not o or not s: return None
    so, ss = states(o), states(s)
    if so > ss:
        d = os.path.join(a.out, str(i + 1)); os.makedirs(d, exist_ok=True)
        open(d + "/formula", "w").write(f + "\n"); open(d + "/ours.hoa", "w").write(o)
        open(d + "/spot.hoa", "w").write(s); open(d + "/sizes", "w").write(f"{so} {ss}\n")
        return (so, ss)
    return "ok"


with ThreadPoolExecutor(8) as ex:
    r = list(ex.map(one, range(len(fs))))
print(f"formulas {len(fs)}, translated {sum(1 for x in r if x)}, ours larger {sum(1 for x in r if isinstance(x, tuple))}")
