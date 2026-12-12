#!/usr/bin/env python3
"""gen_delay.py DATADIR OUTDIR: for each pair certified within the delays
of DATADIR/delay.json in both directions, write OUTDIR/P<n>.lean proving
L(ours) = L(spot) with checkEquivProof_sound.  A direction of delay 0 is a
plain fair-simulation certificate (falling back to a delay-0 certificate
if simcert finds none); a direction of delay d > 0 is a chain
A <= A' (identity plain certificate on the refinement of A by B's letter
classes) and A' <= B (delay-d certificate).  Labels are ordered decision
trees over the union of the two AP lists (sorted by name)."""
import json, os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from simcert import parse_hoa
import dcert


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


def incl_cert(name, C):
    C = sorted((p, q, tuple(sorted(o)), r) for (p, q, o), r in C.items())
    return (f"def {name} : InclCert := [\n  "
            + ",\n  ".join(f"⟨{p}, {q}, {list(o)}, {r}⟩" for p, q, o, r in C) + "]\n")


def delay_cert(name, C):
    C = sorted((p, b, q, tuple(sorted(o)), r) for (p, b, q, o), r in C.items())
    fmt = lambda b: "[" + ", ".join(f"({s}, {k})" for s, k in b) + "]"
    return (f"def {name} : DelayCert := [\n  "
            + ",\n  ".join(f"⟨{p}, {fmt(b)}, {q}, {list(o)}, {r}⟩" for p, b, q, o, r in C)
            + "]\n")


def direction(tag, X, Y, d, aps, xname):
    """Lean definitions and the InclProof term for L(X) <= L(Y)."""
    if d == 0:
        c = dcert.plain(X, Y)
        if c is not None:
            return incl_cert(f"c{tag}", c), f".plain c{tag}", f"plain, {len(c)} entries"
        c = dcert.solve(X, Y, 0, aps)
        if not isinstance(c, dict): return None
        return delay_cert(f"c{tag}", c), f".delay 0 c{tag}", f"delay 0, {len(c)} entries"
    R = dcert.refine(X, Y, aps)
    c = dcert.solve(R, Y, d, aps)
    if not isinstance(c, dict): return None
    ident = {(p, p, frozenset()): 0 for p in range(X.n)}
    src = (gaut(f"{xname}R", R, aps) + "\n" + incl_cert(f"id{tag}", ident) + "\n"
           + delay_cert(f"c{tag}", c))
    nR = sum(len(e) for e in R.edges)
    return (src, f".trans {xname}R (.plain id{tag}) (.delay {d} c{tag})",
            f"delay {d}, refined edges {nR}, {len(c)} entries")


if __name__ == '__main__':
    D, OUT = sys.argv[1], sys.argv[2]
    os.makedirs(OUT, exist_ok=True)
    delays = json.load(open(D + '/delay.json'))
    todo = sorted((n for n, v in delays.items() if isinstance(v, list) and None not in v), key=int)
    summary = {}
    for n in todo:
        d1, d2 = delays[n]
        ot, st = open(f"{D}/{n}/ours.hoa").read(), open(f"{D}/{n}/spot.hoa").read()
        if "Acceptance: 0" in ot or "Acceptance: 0" in st:
            summary[n] = 'skip: Acceptance: 0'; continue
        O, S = parse_hoa(ot), parse_hoa(st)
        aps = sorted(set(O.aps) | set(S.aps))
        t = time.time()
        r1 = direction(1, O, S, d1, aps, "ours")
        r2 = direction(2, S, O, d2, aps, "spot")
        if r1 is None or r2 is None:
            summary[n] = f'no certificate: {r1 is None}, {r2 is None}'; print(n, summary[n]); continue
        f = open(f"{D}/{n}/formula").read().strip()
        src = ("import Ltl2tgba.Proof.DelayCert\n\nopen Ltl2tgba\n\nset_option maxRecDepth 100000\n\n"
               f"/-! Pair {n}: `{f}`, ours {O.n} states, Spot {S.n} states.\n"
               f"Propositions: {aps}.\nours <= Spot: {r1[2]}; Spot <= ours: {r2[2]}. -/\n\n"
               f"namespace P{n}\n\n"
               + gaut("ours", O, aps) + "\n" + gaut("spot", S, aps) + "\n"
               + r1[0] + "\n" + r2[0] + "\n"
               f"def p1 : InclProof := {r1[1]}\n\ndef p2 : InclProof := {r2[1]}\n\n"
               "theorem equiv : ∀ w, ours.Accepts w ↔ spot.Accepts w :=\n"
               "  checkEquivProof_sound ours spot p1 p2 (by decide +kernel)\n\n"
               f"end P{n}\n")
        open(f"{OUT}/P{n}.lean", "w").write(src)
        summary[n] = f'{r1[2]} | {r2[2]} | {time.time() - t:.1f}s'
        print(n, summary[n], flush=True)
    json.dump(summary, open(OUT + '/gen-summary.json', 'w'), indent=1)
    print('files', sum(1 for v in summary.values() if '|' in v), 'of', len(todo))
