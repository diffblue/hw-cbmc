#!/usr/bin/env python3
"""Spot comparison table (as in the PR description) from the CSVs that
bench.py wrote to DIR for the corpora rand-ltl, rand-psl and genltl2 and the
modes TGBA and -B -C.

Usage: spottable.py DIR NAME...  (the binary names given to bench.py)
"""
import csv, math, os, sys
if len(sys.argv) < 3:
    sys.exit(__doc__)
d = sys.argv[1]
names = sys.argv[2:]
sets = [("random LTL (1000)", "rand-ltl"), ("random PSL (932)", "rand-psl"),
        ("genltl families (624)", "genltl2")]
def ok(r): return r["rc"] == "0" and r["states"] != ""
def gm(xs): return math.exp(sum(map(math.log, xs)) / len(xs))
print("| set | options | binary | states | edges | ours <= Spot | ours < Spot | failed | Spot failed | time ours / Spot |")
print("|---|---|---|---:|---:|---:|---:|---:|---:|---|")
for label, c in sets:
    for mode, mlabel in (("tgba", "TGBA"), ("BC", "`-B -C`")):
        sp = list(csv.DictReader(open(f"{d}/spot-{c}-{mode}.csv")))
        for n in names:
            rs = list(csv.DictReader(open(f"{d}/{n}-{c}-{mode}.csv")))
            both = [i for i in range(len(sp)) if ok(sp[i]) and ok(rs[i])]
            st = [int(rs[i]["states"]) / int(sp[i]["states"]) for i in both]
            ed = [max(int(rs[i]["edges"]), 1) / max(int(sp[i]["edges"]), 1) for i in both]
            le = sum(1 for x in st if x <= 1); lt = sum(1 for x in st if x < 1)
            fail = sum(1 for i in range(len(sp)) if ok(sp[i]) and not ok(rs[i]))
            sfail = sum(1 for i in range(len(sp)) if ok(rs[i]) and not ok(sp[i]))
            to = sum(float(rs[i]["time"]) for i in both); ts = sum(float(sp[i]["time"]) for i in both)
            print(f"| {label} | {mlabel} | {n} | {gm(st):.2f} | {gm(ed):.2f} | {le} | {lt} | {fail} | {sfail} | {to:.0f} s / {ts:.0f} s |")
