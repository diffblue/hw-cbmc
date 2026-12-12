#!/usr/bin/env python3
"""gen_lean.py DATADIR OUTDIR: for each pair with certificates in both
directions, write OUTDIR/P<n>.lean proving L(ours) = L(spot) with
checkEquiv_sound.  Labels become ordered decision trees over the union of
the two AP lists (sorted by name)."""
import itertools, json, os, sys
from simcert import parse_hoa

D, OUT = sys.argv[1], sys.argv[2]
os.makedirs(OUT, exist_ok=True)


def tree(f, aps, v, i):
    if i == len(aps):
        return ".tt" if f(v) else ".ff"
    v0 = dict(v); v0[aps[i]] = False
    v1 = dict(v); v1[aps[i]] = True
    lo, hi = tree(f, aps, v0, i + 1), tree(f, aps, v1, i + 1)
    return lo if lo == hi else f"(Bdd.node {i} {lo} {hi})"


def gaut(name, A, aps):
    es = []
    for q in range(A.n):
        es.append("[" + ", ".join(f"⟨{d}, {tree(f, aps, {}, 0)}, {sorted(m)}⟩"
                                  for (f, d, m) in A.edges[q]) + "]")
    sb = "true" if any(A.smarks) else "false"
    return (f"def {name} : GAut where\n  start := {A.start}\n  edges := #[\n    "
            + ",\n    ".join(es) + "]\n"
            f"  stateMarks := #[{', '.join(str(sorted(m)) for m in A.smarks)}]\n"
            f"  numSets := {A.nsets}\n  stateBased := {sb}\n")


def cert(name, C):
    C = sorted((p, q, tuple(o), r) for p, q, o, r in C)
    return (f"def {name} : InclCert := [\n  "
            + ",\n  ".join(f"⟨{p}, {q}, {list(o)}, {r}⟩" for p, q, o, r in C) + "]\n")


n_ok = 0
for n in sorted((x for x in os.listdir(D) if x.isdigit()), key=int):
    p = f"{D}/{n}/cert.json"
    if not os.path.exists(p): continue
    c = json.load(open(p))
    if not c.get("cert_o_le_s") or not c.get("cert_s_le_o"): continue
    ot, st = open(f"{D}/{n}/ours.hoa").read(), open(f"{D}/{n}/spot.hoa").read()
    if "Acceptance: 0" in ot or "Acceptance: 0" in st: continue
    O, S = parse_hoa(ot), parse_hoa(st)
    aps = sorted(set(O.aps) | set(S.aps))
    f = open(f"{D}/{n}/formula").read().strip()
    src = ("import Ltl2tgba.Proof.Cert\n\nopen Ltl2tgba\n\nset_option maxRecDepth 100000\n\n"
           f"/-! Pair {n}: `{f}`, ours {O.n} states, Spot {S.n} states.\n"
           f"Propositions: {aps}. -/\n\nnamespace P{n}\n\n"
           + gaut("ours", O, aps) + "\n" + gaut("spot", S, aps) + "\n"
           + cert("c1", c["cert_o_le_s"]) + "\n" + cert("c2", c["cert_s_le_o"]) + "\n"
           "theorem equiv : ∀ w, ours.Accepts w ↔ spot.Accepts w :=\n"
           "  checkEquiv_sound ours spot c1 c2 (by decide +kernel)\n\n"
           f"end P{n}\n")
    open(f"{OUT}/P{n}.lean", "w").write(src)
    n_ok += 1
print("files", n_ok)
