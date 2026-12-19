#!/usr/bin/env python3
"""Differential fuzzing of the formula parser against Spot's ltlfilt.

For each generated or mutated input string:
  * Spot (`ltlfilt -f`) and ours (`ltl2tgba -q -f`) must agree on
    acceptance; an input we reject as "unsupported" (PSL/SERE, ...) that
    Spot accepts is counted separately;
  * when both accept, the formula we print in the HOA `name:` line must be
    equivalent, according to Spot, to Spot's parse of the input.

With --sere, formulas also contain SEREs (`{r}`, `{r}<>-> f`,
`{r}[]-> f`, `!{r}`) built from Spot's SERE operators, including every
spelling of the bounded and unbounded star and fusion-star.

Usage: parsefuzz.py [-n COUNT] [--seed S] [--jobs J] [--out DIR] [--sere]
"""

import argparse
import os
import random
import shutil
import subprocess
import sys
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

APS = ["a", "b", "c", "p0", "p_1", "x.y", "aUb", "e", "true1", "xorb", "F1", "G0x",
       "Va", "Ua", "Mz", "q", '"a b"', '"F x"', '"q\\"t"']
UN = {"not": ["!", "~", "¬", "! "], "F": ["F", "<>", "◇", "F "], "G": ["G", "[]", "□", "G "],
      "X": ["X", "()", "○", "X "], "XS": ["X[!]", "Ⓧ"]}
BIN = {"and": ["&", "&&", "/\\", "∧", "*", " & "], "or": ["|", "||", "\\/", "+", "∨", " | "],
       "xor": ["^", "xor", " xor ", "⊕"], "implies": ["->", "=>", "-->", "→", " -> "],
       "equiv": ["<->", "<=>", "<-->", "↔", " <-> "], "U": ["U", " U "], "R": ["R", "V", " R "],
       "W": ["W", " W "], "M": ["M", " M "]}
CONST = ["1", "0", "true", "false", "TRUE", "False"]
NOISE = list("()[]!&|^<>-=~ :;,.$*+01XFGURWM\"/") + [" ", "  ", "/*c*/", "X[", "F[", "G[", "{", "}"]


def ws(r):
    return r.choice(["", " ", "", " ", "\t", "  "])


SERE_APS = ["a", "b", "c", "!a", "1", "0", "a & b", "a | !c"]
SERE_BIN = [";", ":", "|", "&&", "&", " ; ", " : ", "##1", "##0", "##[1:2]", "##[*]"]
SERE_SEP = ["..", ":", ",", " to "]
SERE_HI = ["", "$", "inf"]


def rep(r):
    """A star, plus, fusion-star or fusion-plus suffix."""
    n = r.randint(0, 3)
    m = n + r.randint(0, 2)
    sep = r.choice(SERE_SEP)
    k = r.random()
    if k < 0.15:
        return r.choice(["[*]", "[+]", "[*" + str(n) + "]"])
    if k < 0.25:
        return f"[*{n}{sep}{r.choice([str(m)] + SERE_HI)}]"
    if k < 0.45:
        return r.choice(["[:*]", "[:+]"])
    if k < 0.65:
        return f"[:*{n}{sep}{r.choice(SERE_HI)}]"
    if k < 0.75:
        return r.choice([f"[:*{sep}]", f"[:*{sep}{m}]", f"[:*{n}]"])
    return f"[:*{n}{sep}{m}]"


def gen_sere(r, depth):
    if depth == 0 or r.random() < 0.25:
        b = r.choice(SERE_APS)
        return b if len(b) <= 2 else "(" + b + ")"
    k = r.random()
    if k < 0.35:
        sub = gen_sere(r, depth - 1)
        if r.random() < 0.6:
            sub = "{" + sub + "}"
        return sub + rep(r)
    if k < 0.42:
        return "first_match(" + gen_sere(r, depth - 1) + ")"
    a = gen_sere(r, depth - 1)
    b = gen_sere(r, depth - 1)
    if r.random() < 0.5:
        a = "{" + a + "}"
    if r.random() < 0.5:
        b = "{" + b + "}"
    return a + r.choice(SERE_BIN) + b


def gen(r, depth, sere=False):
    if sere and r.random() < 0.3:
        s = "{" + gen_sere(r, r.randint(1, 4)) + "}"
        k = r.random()
        if k < 0.35:
            return s
        if k < 0.5:
            return "!" + s
        op = r.choice(["<>->", "[]->", "<>=>", "[]=>"])
        return s + op + "(" + gen(r, max(depth - 1, 0)) + ")"
    if depth == 0 or r.random() < 0.25:
        if r.random() < 0.15:
            return r.choice(CONST)
        ap = r.choice(APS)
        if r.random() < 0.1 and not ap.startswith('"'):
            ap += r.choice(["=0", "=1"])
        return ap
    k = r.random()
    if k < 0.3:
        op = r.choice(list(UN))
        sub = gen(r, depth - 1, sere)
        if r.random() < 0.5:
            sub = "(" + sub + ")"
        return r.choice(UN[op]) + ws(r) + sub
    if k < 0.4:
        sub = "(" + gen(r, depth - 1, sere) + ")"
        kind = r.choice(["X", "F", "G"])
        n = r.randint(0, 4)
        m = r.randint(0, 4)
        strong = r.choice(["", "!"])
        if kind == "X":
            br = r.choice([f"[{n}]", f"[{n}{strong}]", "[!]", "[]"])
        else:
            sep = r.choice([":", "..", ",", " to "])
            hi = r.choice([str(m), "$", "inf", ""])
            br = r.choice([f"[{n}{sep}{hi}{strong}]", f"[{n}]", "[]"])
        return kind + ws(r) + br + ws(r) + sub
    op = r.choice(list(BIN))
    a = gen(r, depth - 1, sere)
    b = gen(r, depth - 1, sere)
    if r.random() < 0.6:
        a = "(" + a + ")"
    if r.random() < 0.6:
        b = "(" + b + ")"
    return a + ws(r) + r.choice(BIN[op]) + ws(r) + b


def mutate(r, s):
    s = list(s)
    for _ in range(r.randint(1, 3)):
        k = r.random()
        pos = r.randint(0, len(s))
        if k < 0.4 and s:
            del s[min(pos, len(s) - 1)]
        elif k < 0.8:
            s.insert(pos, r.choice(NOISE))
        elif s:
            i = r.randint(0, len(s) - 1)
            j = r.randint(i, min(len(s), i + 4))
            s[pos:pos] = s[i:j]
    return "".join(s)


def run(cmd):
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, env=ENV, timeout=60)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return -1, "", "timeout"


def check(s):
    sc, sout, _ = run([os.path.join(SPOT_BIN, "ltlfilt"), "-f", s])
    oc, oout, oerr = run([OURS, "-q", "-f", s])
    spot_ok = sc == 0 and sout.strip() != ""
    ours_ok = oc == 0
    if spot_ok != ours_ok:
        if spot_ok and "unsupported" in oerr:
            return "unsupported", s
        return "accept-mismatch", f"{s}\n  spot exit {sc}: {sout.strip()}\n  ours exit {oc}: {oerr.strip()}"
    if not spot_ok:
        return "both-reject", s
    hc, hout, _ = run([OURS, "-f", s])
    name = None
    for line in hout.splitlines():
        if line.startswith("name: "):
            name = line[len('name: "'):-1].replace('\\"', '"').replace("\\\\", "\\")
            break
    if name is None:
        return "no-name", s
    eout = run([os.path.join(SPOT_BIN, "ltlfilt"), "-f", name, "--equivalent-to",
                sout.strip()])[1]
    if eout.strip() == "":
        return "tree-mismatch", f"{s}\n  spot: {sout.strip()}\n  ours: {name}"
    return "agree", s


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("-n", type=int, default=2000)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--jobs", type=int, default=16)
    ap.add_argument("--out", default="parsefuzz-out")
    ap.add_argument("--sere", action="store_true")
    args = ap.parse_args()
    r = random.Random(args.seed)
    inputs = []
    for _ in range(args.n):
        s = gen(r, r.randint(1, 5), args.sere)
        if r.random() < 0.4:
            s = mutate(r, s)
        inputs.append(s)
    os.makedirs(args.out, exist_ok=True)
    counts = {}
    bad = []
    with ThreadPoolExecutor(args.jobs) as ex:
        for kind, detail in ex.map(check, inputs):
            counts[kind] = counts.get(kind, 0) + 1
            if kind in ("accept-mismatch", "tree-mismatch", "no-name"):
                bad.append(f"[{kind}] {detail}")
    with open(os.path.join(args.out, "bad.txt"), "w") as f:
        f.write("\n".join(bad) + ("\n" if bad else ""))
    for k in sorted(counts):
        print(f"{k}: {counts[k]}")
    print(f"details: {os.path.join(args.out, 'bad.txt')}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
