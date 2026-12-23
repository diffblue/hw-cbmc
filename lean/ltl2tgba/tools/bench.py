#!/usr/bin/env python3
"""Benchmark several ltl2tgba binaries against Spot on one corpus.

Usage:
  bench.py CORPUS.ltl --opts "-B -C" --out DIR name=/path/to/ltl2tgba ...

The corpora are those of tools/corpus.sh.  Each run of a translator is
limited to BENCH_MEM_GIB GiB of address space (default 4).

Spot results are cached in DIR/spot-<corpus>-<opts>.csv.  For every binary
DIR/<name>-<corpus>-<opts>.csv holds per-formula states, edges, wall time,
peak RSS (KiB) and exit code.  The summary compares each binary with Spot
(geometric mean of states and edges over formulas both translated) and with
the FIRST binary given (time geomean, totals, failures, formulas whose
state count differs).
"""

import argparse
import csv
import math
import os
import resource
import shutil
import signal
import subprocess
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor

def spot_bin():
    """Spot's tools: $SPOT_BIN, else the directory of ltlcross (only Spot has it)."""
    d = os.environ.get("SPOT_BIN") or (
        shutil.which("ltlcross") and os.path.dirname(os.path.abspath(shutil.which("ltlcross"))))
    if not d:
        sys.exit("Spot not found: set SPOT_BIN or put ltlcross on PATH")
    return d


SPOT_BIN = spot_bin()
ENV = dict(os.environ, LD_LIBRARY_PATH=os.path.join(SPOT_BIN, "..", "lib"))
MEM_GIB = float(os.environ.get("BENCH_MEM_GIB", "4"))


def limit_memory():
    n = int(MEM_GIB * 2**30)
    resource.setrlimit(resource.RLIMIT_AS, (n, n))
    os.setsid()


def run_timed(cmd, timeout):
    """Run cmd with a timeout; return size, wall time and peak RSS (KiB)."""
    t0 = time.time()
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                         env=ENV, preexec_fn=limit_memory, text=True)
    killed = []

    def kill():
        killed.append(True)
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    timer = threading.Timer(timeout, kill)
    timer.start()
    out = p.stdout.read()
    _, status, ru = os.wait4(p.pid, 0)
    timer.cancel()
    p.returncode = os.waitstatus_to_exitcode(status)
    dt = time.time() - t0
    rss = str(ru.ru_maxrss)
    if killed:
        return dict(states="", edges="", time=f"{timeout:.3f}", rss=rss, rc="timeout")
    states = edges = 0
    for line in out.splitlines():
        if line.startswith("States:"):
            states = int(line.split()[1])
        elif line.startswith("["):
            edges += 1
    if p.returncode != 0:
        return dict(states="", edges="", time=f"{dt:.3f}", rss=rss, rc=str(p.returncode))
    return dict(states=states, edges=edges, time=f"{dt:.3f}", rss=rss, rc="0")


FIELDS = ["formula", "states", "edges", "time", "rss", "rc"]


def run_all(binary, formulas, opts, timeout, jobs, path):
    def go(f):
        r = run_timed([binary, *opts, "-f", f], timeout)
        r["formula"] = f
        return r
    with ThreadPoolExecutor(jobs) as ex:
        res = list(ex.map(go, formulas))
    with open(path, "w", newline="") as fh:
        w = csv.DictWriter(fh, FIELDS)
        w.writeheader()
        w.writerows(res)
    return res


def load(path):
    with open(path) as fh:
        return list(csv.DictReader(fh))


def gmean(xs):
    return math.exp(sum(math.log(x) for x in xs) / len(xs)) if xs else float("nan")


def ok(r):
    return r["rc"] == "0" and r["states"] != ""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("corpus")
    ap.add_argument("bins", nargs="+", help="name=path; the first is the reference")
    ap.add_argument("--opts", default="")
    ap.add_argument("--out", required=True)
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--timeout", type=float, default=30)
    ap.add_argument("--reuse", action="store_true",
                    help="reuse existing per-binary CSVs instead of rerunning")
    args = ap.parse_args()
    os.makedirs(args.out, exist_ok=True)
    opts = args.opts.split()
    tag = os.path.splitext(os.path.basename(args.corpus))[0] + "-" + (
        "".join(o.strip("-") for o in opts) or "tgba")
    formulas = [l.strip() for l in open(args.corpus) if l.strip()]
    spot_csv = os.path.join(args.out, f"spot-{tag}.csv")
    if os.path.exists(spot_csv):
        spot = load(spot_csv)
    else:
        spot = run_all(os.path.join(SPOT_BIN, "ltl2tgba"), formulas, opts,
                       args.timeout, args.jobs, spot_csv)
    results = {}
    for nb in args.bins:
        name, path = nb.split("=", 1)
        p = os.path.join(args.out, f"{name}-{tag}.csv")
        if args.reuse and os.path.exists(p):
            results[name] = load(p)
        else:
            results[name] = run_all(path, formulas, opts, args.timeout, args.jobs, p)
    ref = list(results)[0]
    print(f"corpus {args.corpus} ({len(formulas)} formulas), opts '{args.opts}',"
          f" timeout {args.timeout}s")
    print(f"{'binary':>14} {'ok':>5} {'fail':>5} {'st/Spot':>8} {'ed/Spot':>8}"
          f" {'states':>8} {'t/ref':>6} {'tot s':>8} {'maxRSS MiB':>10}"
          f" {'smaller':>7} {'larger':>6}")
    for name, rs in results.items():
        rr = results[ref]
        both = [i for i in range(len(formulas)) if ok(spot[i]) and ok(rs[i])]
        st = [int(rs[i]["states"]) / int(spot[i]["states"]) for i in both]
        ed = [max(int(rs[i]["edges"]), 1) / max(int(spot[i]["edges"]), 1) for i in both]
        fails = sum(1 for i in range(len(formulas)) if ok(spot[i]) and not ok(rs[i]))
        common = [i for i in range(len(formulas)) if ok(rr[i]) and ok(rs[i])]
        tr = [max(float(rs[i]["time"]), 1e-3) / max(float(rr[i]["time"]), 1e-3)
              for i in common]
        tot = sum(float(rs[i]["time"]) for i in range(len(formulas)))
        rss = max([int(r["rss"]) for r in rs if r["rss"]] or [0]) / 1024
        smaller = sum(1 for i in common if int(rs[i]["states"]) < int(rr[i]["states"]))
        larger = sum(1 for i in common if int(rs[i]["states"]) > int(rr[i]["states"]))
        tstates = sum(int(rs[i]["states"]) for i in both)
        print(f"{name:>14} {len([r for r in rs if ok(r)]):>5} {fails:>5} {gmean(st):>8.3f}"
              f" {gmean(ed):>8.3f} {tstates:>8} {gmean(tr):>6.3f} {tot:>8.1f} {rss:>10.0f}"
              f" {smaller:>7} {larger:>6}")
    print("(st/Spot, ed/Spot, states: over formulas Spot and this binary both"
          " translated; t/ref, smaller, larger: versus the first binary on formulas"
          " both translated; tot s includes timeouts)")


if __name__ == "__main__":
    main()
