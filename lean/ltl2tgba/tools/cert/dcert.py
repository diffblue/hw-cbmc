#!/usr/bin/env python3
"""Bounded-delay certificates in the format of Lean's `checkDelay`
(lean/ltl2tgba/Ltl2tgba/Impl/DelayCert.lean).

The Lean game is edge-based: a buffered step of A is (state, edge index),
and B, when it answers the oldest step, sees the edges of the later
buffered steps but not their letters.  To lose nothing against the
letter game of delaygame.py, A's edges are first refined by the letter
classes ("atoms") that B's labels do not separate; the refinement A' is
shown to contain L(A) by the identity plain certificate.

refine(A, B)          -> A' (same states, refined edges)
solve(A, B, d)        -> {(p, buf, q, O): rank} or None
plain(A, B)           -> simcert fair certificate or None
"""
import itertools, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/..')
from simcert import parse_hoa, Game, Aut


def all_letters(aps):
    return [dict(zip(aps, bits)) for bits in itertools.product([False, True], repeat=len(aps))]


def refine(A, B, aps):
    L = all_letters(aps)
    flat = [f for q in range(B.n) for (f, _, _) in B.edges[q]]
    sig = lambda v: tuple(f(v) for f in flat)
    atoms = sorted({sig(v) for v in L})
    R = Aut()
    R.n, R.start, R.aps, R.nsets, R.smarks = A.n, A.start, aps, A.nsets, A.smarks
    R.edges = [[] for _ in range(A.n)]
    for p in range(A.n):
        for (f, dst, m) in A.edges[p]:
            for a in atoms:
                g = (lambda f, a: lambda v: f(v) and sig(v) == a)(f, a)
                if any(g(v) for v in L):
                    R.edges[p].append((g, dst, m))
    return R


def plain(A, B):
    return Game(A, B, False).solve()


def solve(A, B, d, aps, limit=2_000_000):
    """The game of checkDelay; None if B does not win from the start."""
    L = all_letters(aps)
    # letters of each A edge, B answers per letter
    elet = [[[i for i, v in enumerate(L) if f(v)] for (f, _, _) in A.edges[p]] for p in range(A.n)]
    ans = [[[(dst, m | B.smarks[q]) for (f, dst, m) in B.edges[q] if f(v)] for v in L]
           for q in range(B.n)]

    def moves(node):
        """Per A move: ('wait', succ) or ('ans', M0, [[succ per answer] per letter])."""
        p, buf, q, O = node
        for k, (f, dst, m) in enumerate(A.edges[p]):
            b2 = buf + ((p, k),)
            if len(b2) <= d:
                yield ('wait', (dst, b2, q, O))
                continue
            (s0, k0), rest = b2[0], b2[1:]
            M0 = A.edges[s0][k0][2] | A.smarks[s0]
            per = []
            for li in elet[s0][k0]:
                per.append([(dst, rest, q2, frozenset((O | M0) - Mq)) for (q2, Mq) in ans[q][li]])
            yield ('ans', M0, per)

    def succs(node):
        for mv in moves(node):
            if mv[0] == 'wait':
                yield mv[1]
            else:
                for opts in mv[2]:
                    yield from opts

    start = (A.start, (), B.start, frozenset())
    nodes, todo = {start}, [start]
    while todo:
        n = todo.pop()
        for m in succs(n):
            if m not in nodes:
                nodes.add(m); todo.append(m)
                if len(nodes) > limit: return 'limit'
    TOP = len(nodes) + 1
    r = {n: 0 for n in nodes}

    def need_wait(n, m):
        if r[m] >= TOP: return TOP
        return r[m] if n[3] else 0

    def need_ans(n, M0, m):
        if r[m] >= TOP: return TOP
        if not n[3] or not m[3]: return 0
        return r[m] + 1 if M0 else r[m]

    def value(n):
        v = 0
        for mv in moves(n):
            if mv[0] == 'wait':
                v = max(v, need_wait(n, mv[1]))
            else:
                for opts in mv[2]:
                    v = max(v, min((need_ans(n, mv[1], m) for m in opts), default=TOP))
            if v >= TOP: return TOP
        return v

    changed = True
    while changed:
        changed = False
        for n in nodes:
            if r[n] >= TOP: continue
            v = value(n)
            if v > r[n]:
                r[n] = min(v, TOP); changed = True
    if r[start] >= TOP: return None
    keep, todo = {start}, [start]
    while todo:
        n = todo.pop()
        for mv in moves(n):
            if mv[0] == 'wait':
                cand = [mv[1]] if need_wait(n, mv[1]) <= r[n] else []
            else:
                cand = [m for opts in mv[2] for m in opts if need_ans(n, mv[1], m) <= r[n]]
            for m in cand:
                if m not in keep:
                    keep.add(m); todo.append(m)
    return {n: r[n] for n in keep}
