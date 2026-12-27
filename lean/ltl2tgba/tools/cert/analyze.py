#!/usr/bin/env python3
"""analyze.py DATADIR: for each pair, the kind of certificate in each
direction (direct / delayed / none) and the shape of the correspondence.
Writes DATADIR/<n>/cert.json and prints a summary."""
import json, os, sys, multiprocessing as mp
from simcert import parse_hoa, Game

D = sys.argv[1]


def kind(X, Y):
    c = Game(X, Y, True).solve()
    if c is not None: return 'direct', c
    c = Game(X, Y, False).solve()
    if c is not None: return 'fair', c
    return 'none', None


def work(n):
    d = f"{D}/{n}"
    O = parse_hoa(open(d + "/ours.hoa").read()); S = parse_hoa(open(d + "/spot.hoa").read())
    if len(set(O.aps) | set(S.aps)) > 7: return n, {"skip": "aps"}
    k1, c1 = kind(O, S)   # ours <= spot
    k2, c2 = kind(S, O)   # spot <= ours
    r = {"ours": O.n, "spot": S.n, "o_le_s": k1, "s_le_o": k2}
    if c1 and c2:
        # correspondence: pairs (p, s) related both ways with O empty
        f = {(p, q) for (p, q, o) in c1 if not o}
        g = {(q, p) for (q, p, o) in c2 if not o}
        both = f & g
        r["equiv_pairs"] = sorted(both)
        r["ours_matched"] = len({p for p, _ in both})
        r["spot_matched"] = len({s for _, s in both})
    def enc(c):
        return None if c is None else [[p, q, sorted(o), rk] for (p, q, o), rk in c.items()]
    json.dump({**r, "cert_o_le_s": enc(c1), "cert_s_le_o": enc(c2)}, open(d + "/cert.json", "w"))
    return n, r


if __name__ == "__main__":
    ns = sorted((x for x in os.listdir(D) if x.isdigit()), key=int)
    res = {}
    with mp.Pool(8) as pool:
        its = {n: pool.apply_async(work, (n,)) for n in ns}
        for n, it in its.items():
            try:
                res[n] = it.get(timeout=120)[1]
            except mp.TimeoutError:
                res[n] = {"skip": "timeout"}
    json.dump(res, open(D + "/summary.json", "w"), indent=1)
    import collections
    c = collections.Counter((r.get("o_le_s"), r.get("s_le_o")) if "skip" not in r else ("skip", r["skip"]) for r in res.values())
    for k, v in c.most_common(): print(v, k)
