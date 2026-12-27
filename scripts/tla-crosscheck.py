#!/usr/bin/env python3
"""Cross-checks the EBMC TLA+ front-end against TLC.

Usage:
  scripts/tla-crosscheck.py corpus [--jobs N] [--out results.tsv]
  scripts/tla-crosscheck.py gen --seed S --count K [--liveness] [--jobs N]
  scripts/tla-crosscheck.py files spec.tla[:spec.cfg] ...

For each model, TLC (scripts/tlc-run.sh) and ebmc with --bound B,
--k-induction and --ic3 are run.  The ebmc results are combined per
engine into one verdict:

  ERROR       well_defined is REFUTED (a TLC evaluation error), or
              ebmc rejected the model (exit code 1 or 2: REJECT)
  REFUTED     some invariant, deadlock or property is REFUTED
  PROVED      everything PROVED by an unbounded engine
  BOUNDED     everything PROVED up to the bound (BMC)
  UNKNOWN     an engine could not decide, or within_limits is REFUTED
              (the specification is beyond the limits of the
              translation, which is not a TLC error)

The verdicts are compared with TLC's using these rules:

  - REFUTED in ebmc means a counterexample (a lasso for liveness); it
    agrees with TLC's REFUTED, and contradicts TLC's PROVED.
  - BOUNDED agrees with TLC's PROVED, and is inconclusive against TLC's
    REFUTED (the violation may be deeper than the bound).
  - PROVED contradicts TLC's REFUTED.
  - ERROR agrees with TLC's ERROR, and with TLC's REFUTED of an
    invariant that ebmc also checks: a value outside the domain that a
    type invariant gives a variable is an evaluation error in ebmc.
  - REJECT and UNKNOWN are not counted as agreement or disagreement.
  - TLC timeouts are not counted.

Prints one line per model and engine, and a summary.  Liveness
properties are checked with --buechi (BMC only; k-induction and IC3 do
not support them).
"""

import argparse
import concurrent.futures
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
EBMC = os.path.join(ROOT, "src", "ebmc", "ebmc")
TLC = os.path.join(HERE, "tlc-run.sh")
CORPUS = os.path.join(ROOT, "regression", "tla", "corpus")

ENV = dict(os.environ)
ENV["LD_LIBRARY_PATH"] = os.path.expanduser("~/bin") + ":" + ENV.get(
    "LD_LIBRARY_PATH", "")
ENV["PATH"] = os.path.expanduser("~/bin") + ":" + ENV.get("PATH", "")


def unlimited_stack():
    # ebmc --buechi recurses deeply on large automaton labels
    # (regression/tla/engines/buechi_label_stack1.desc)
    import resource
    try:
        resource.setrlimit(resource.RLIMIT_STACK,
                           (resource.RLIM_INFINITY, resource.RLIM_INFINITY))
    except (ValueError, OSError):
        pass


def run(cmd, timeout):
    try:
        p = subprocess.run(cmd, capture_output=True, text=True,
                           timeout=timeout, env=ENV,
                           preexec_fn=unlimited_stack)
        return p.returncode, p.stdout + p.stderr
    except subprocess.TimeoutExpired as e:
        out = (e.stdout or b"")
        if isinstance(out, bytes):
            out = out.decode(errors="replace")
        return None, out


def tlc(spec, cfg, timeout):
    code, out = run([TLC, "--timeout", str(timeout), spec, cfg], timeout + 30)
    line = out.strip().splitlines()[-1] if out.strip() else "ERROR"
    if line.startswith("ERROR timeout"):
        return "TIMEOUT", line
    return line.split()[0], line


def has_properties(cfg):
    with open(cfg, errors="replace") as f:
        return re.search(r"\bPROPERT(Y|IES)\b", f.read()) is not None


def parse_results(out):
    results = {}
    for m in re.finditer(r"^\[(\S+)\] .*?: (PROVED up to bound \d+|PROVED|"
                         r"REFUTED|INCONCLUSIVE|UNKNOWN|UNSUPPORTED.*|"
                         r"FAILURE.*|ERROR.*)$", out, re.M):
        results[m.group(1)] = m.group(2)
    return results


def ebmc(spec, cfg, engine, bound, timeout, liveness):
    args = [EBMC, spec, "--tla-config", cfg]
    if engine == "bmc":
        args += ["--bound", str(bound)]
        if liveness:
            args += ["--buechi"]
    elif engine == "k-induction":
        args += ["--k-induction", "--bound", str(bound)]
    elif engine == "ic3":
        args += ["--ic3"]
    code, out = run(args, timeout)
    if code is None:
        return "TIMEOUT", {}, ""
    if code in (1, 2) or code < 0 or code > 10:
        err = [l for l in out.splitlines() if "error" in l]
        return ("CRASH" if code < 0 or code > 10 else "REJECT"), {}, (
            err[-1] if err else "exit %d" % code)
    res = parse_results(out)
    if engine == "ic3":
        # the IC3 engine checks one property; run the others one by one
        for name, status in list(res.items()):
            if status == "UNKNOWN":
                c2, o2 = run(args + ["--property", name], timeout)
                if c2 is not None:
                    r2 = parse_results(o2)
                    if name in r2:
                        res[name] = r2[name]
    return combine(res), res, ""


def combine(res):
    if not res:
        return "UNKNOWN"
    if res.get("well_defined") == "REFUTED":
        return "ERROR"
    if res.get("within_limits") == "REFUTED":
        return "UNKNOWN"
    if any(s == "REFUTED" for s in res.values()):
        return "REFUTED"
    if all(s == "PROVED" for s in res.values()):
        return "PROVED"
    if all(s == "PROVED" or s.startswith("PROVED up to bound")
           for s in res.values()):
        return "BOUNDED"
    return "UNKNOWN"


def compare(t, e):
    if t in ("TIMEOUT",) or e in ("REJECT", "UNKNOWN", "TIMEOUT"):
        return "n/a"
    if e == "CRASH":
        return "DISAGREE"
    if t == "PROVED":
        return "agree" if e in ("PROVED", "BOUNDED") else "DISAGREE"
    if t == "REFUTED":
        if e == "REFUTED":
            return "agree"
        if e == "BOUNDED":
            return "inconclusive"
        return "DISAGREE"
    if t == "ERROR":
        return "agree" if e == "ERROR" else "DISAGREE"
    return "n/a"


def check(model, args):
    spec, cfg = model
    t, tline = tlc(spec, cfg, args.tlc_timeout)
    liveness = has_properties(cfg)
    rows = []
    for engine in args.engines.split(","):
        if liveness and engine != "bmc":
            continue
        e, res, err = ebmc(spec, cfg, engine, args.bound, args.timeout, liveness)
        detail = err or " ".join("%s=%s" % (k, v.split()[0])
                                 for k, v in sorted(res.items()))
        verdict = compare(t, e)
        # A value outside a variable's domain from the type invariant is
        # an evaluation error in ebmc; TLC reports the invariant instead.
        if (verdict == "DISAGREE" and t == "REFUTED" and e == "ERROR" and
                tline.startswith("REFUTED invariant:") and
                res.get(tline.split(":", 1)[1]) is not None):
            verdict = "agree"
            detail = "(domain) " + detail
        rows.append((os.path.relpath(cfg, ROOT), engine, t, e,
                     verdict, tline, detail))
    return rows


def corpus_models():
    tsv = os.path.join(CORPUS, "models.tsv")
    if not os.path.exists(tsv):
        subprocess.run([sys.executable, os.path.join(CORPUS, "classify.py"),
                        "--tsv", tsv], stdout=subprocess.DEVNULL, check=True)
    models = []
    with open(tsv) as f:
        for line in f:
            mod, cfg, result, inside, _ = (line.rstrip("\n").split("\t") + [""])[:5]
            if inside == "yes":
                models.append((os.path.join(CORPUS, "examples", mod),
                               os.path.join(CORPUS, "examples", cfg)))
    return models


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["corpus", "gen", "files"])
    ap.add_argument("files", nargs="*")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--count", type=int, default=100)
    ap.add_argument("--liveness", action="store_true")
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--bound", type=int, default=10)
    ap.add_argument("--timeout", type=int, default=120)
    ap.add_argument("--tlc-timeout", type=int, default=300)
    ap.add_argument("--engines", default="bmc,k-induction,ic3")
    ap.add_argument("--out", default=None)
    ap.add_argument("--gen-dir", default="/tmp/tla-gen")
    args = ap.parse_args()

    if args.mode == "corpus":
        models = corpus_models()
    elif args.mode == "gen":
        cmd = [sys.executable, os.path.join(ROOT, "tools", "tla-gen", "tla_gen.py"),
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
            spec, _, cfg = f.partition(":")
            models.append((spec, cfg or spec[:-4] + ".cfg"))

    rows = []
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as ex:
        for r in ex.map(lambda m: check(m, args), models):
            for row in r:
                print("\t".join(row), flush=True)
            rows += r

    if args.out:
        with open(args.out, "w") as f:
            for row in rows:
                f.write("\t".join(row) + "\n")

    print()
    print("summary per engine (agree / DISAGREE / inconclusive / n/a):")
    for engine in args.engines.split(","):
        rs = [r for r in rows if r[1] == engine]
        c = {k: sum(1 for r in rs if r[4] == k)
             for k in ("agree", "DISAGREE", "inconclusive", "n/a")}
        print("  %-12s %3d / %3d / %3d / %3d" % (
            engine, c["agree"], c["DISAGREE"], c["inconclusive"], c["n/a"]))


if __name__ == "__main__":
    main()
