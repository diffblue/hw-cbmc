#!/usr/bin/env python3
"""Cross-checks the EBMC engines on TLA+ specifications against NuSMV.

Usage:
  scripts/tla-nusmv-check.py gen --seed S --count K [--liveness] [--jobs N]
  scripts/tla-nusmv-check.py files spec.tla[:spec.cfg] ...

For each specification and each of its properties, the lowered
transition system is written in SMV (ebmc --smv-word-level --property P)
and checked with NuSMV.  NuSMV's verdict is compared with ebmc's
--bound B (with --buechi for liveness), --k-induction and --ic3.
NuSMV checks invariants and LTL with BDDs and its own LTL tableau, so it
is independent of the ebmc engines and of Spot, which ebmc --buechi
uses.

Comparison rules: NuSMV "true" agrees with PROVED and with PROVED up to
a bound; NuSMV "false" agrees with REFUTED and is inconclusive against
PROVED up to a bound.

Environment: NUSMV (default ~/bin/NuSMV, then NuSMV on the PATH).
"""

import argparse
import concurrent.futures
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import importlib.util

spec = importlib.util.spec_from_file_location(
    "crosscheck", os.path.join(HERE, "tla-crosscheck.py"))
cc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cc)


def nusmv_binary():
    for c in [os.environ.get("NUSMV"), os.path.expanduser("~/bin/NuSMV"),
              shutil.which("NuSMV")]:
        if c and os.path.exists(c):
            return c
    sys.exit("NuSMV not found; set NUSMV")


def properties(spec, cfg):
    code, out = cc.run([cc.EBMC, spec, "--tla-config", cfg,
                        "--show-properties"], 60)
    if code != 0:
        return None
    return [l.split(":")[0] for l in out.splitlines()
            if re.match(r"^\S+: ", l) and not l.startswith("EBMC")]


def nusmv(spec, cfg, prop, timeout, binary):
    with tempfile.TemporaryDirectory() as d:
        smv = os.path.join(d, "m.smv")
        code, out = cc.run([cc.EBMC, spec, "--tla-config", cfg,
                            "--smv-word-level", "--property", prop,
                            "--outfile", smv], 60)
        if code != 0 or not os.path.exists(smv):
            return "EXPORT-ERROR"
        code, out = cc.run([binary, "-dynamic", smv], timeout)
        if code is None:
            return "TIMEOUT"
        r = re.findall(r"^-- specification .* is (true|false)$", out, re.M)
        if len(r) != 1:
            m = re.search(r"(?i)error.*", out)
            return "ERROR " + (m.group(0)[:80] if m else "")
        return r[0]


def compare(n, e):
    if n not in ("true", "false") or e is None:
        return "n/a"
    if e in ("PROVED",) or e.startswith("PROVED up to"):
        if n == "true":
            return "agree"
        return "inconclusive" if e.startswith("PROVED up to") else "DISAGREE"
    if e == "REFUTED":
        return "agree" if n == "false" else "DISAGREE"
    return "n/a"


def check(model, args, binary):
    spec, cfg = model
    props = properties(spec, cfg)
    if props is None:
        return [(spec, "-", "-", "REJECT", "", "n/a")]
    liveness = cc.has_properties(cfg)
    results = {}
    for engine in ("bmc", "k-induction", "ic3"):
        if liveness and engine != "bmc":
            continue
        _, res, _ = cc.ebmc(spec, cfg, engine, args.bound, args.timeout, liveness)
        results[engine] = res
    rows = []
    for p in props:
        n = nusmv(spec, cfg, p, args.timeout, binary)
        for engine, res in results.items():
            e = res.get(p)
            rows.append((os.path.basename(spec), p, engine, n, e or "-",
                         compare(n, e or "")))
    return rows


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["gen", "files"])
    ap.add_argument("files", nargs="*")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--count", type=int, default=50)
    ap.add_argument("--liveness", action="store_true")
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--bound", type=int, default=10)
    ap.add_argument("--timeout", type=int, default=120)
    ap.add_argument("--gen-dir", default="/tmp/tla-gen-nusmv")
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    binary = nusmv_binary()

    if args.mode == "gen":
        cmd = [sys.executable, os.path.join(cc.ROOT, "tools", "tla-gen",
                                            "tla_gen.py"),
               "--seed", str(args.seed), "--count", str(args.count),
               "--out", args.gen_dir]
        if args.liveness:
            cmd.append("--liveness")
        subprocess.run(cmd, check=True)
        models = [(os.path.join(args.gen_dir, "Gen%d.tla" % s),
                   os.path.join(args.gen_dir, "Gen%d.cfg" % s))
                  for s in range(args.seed, args.seed + args.count)]
    else:
        models = []
        for f in args.files:
            s, _, c = f.partition(":")
            models.append((s, c or s[:-4] + ".cfg"))

    rows = []
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as ex:
        for r in ex.map(lambda m: check(m, args, binary), models):
            for row in r:
                print("\t".join(row), flush=True)
            rows += r
    if args.out:
        with open(args.out, "w") as f:
            for row in rows:
                f.write("\t".join(row) + "\n")
    print()
    print("summary per engine (agree / DISAGREE / inconclusive / n/a):")
    for engine in ("bmc", "k-induction", "ic3"):
        rs = [r for r in rows if r[2] == engine]
        c = {k: sum(1 for r in rs if r[5] == k)
             for k in ("agree", "DISAGREE", "inconclusive", "n/a")}
        print("  %-12s %3d / %3d / %3d / %3d" % (
            engine, c["agree"], c["DISAGREE"], c["inconclusive"], c["n/a"]))


if __name__ == "__main__":
    main()
