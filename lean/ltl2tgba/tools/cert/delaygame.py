#!/usr/bin/env python3
"""Bounded-delay simulation game: Duplicator lags d steps behind Spoiler,
and Spoiler's moves are binding.  Node (p, buf, q, O): p is Spoiler's
current state, buf the last <= d Spoiler steps not yet answered (letter,
Spoiler's marks), q Duplicator's state, O the owed sets.  A round:
Spoiler takes one step; if the buffer then holds more than d steps,
Duplicator answers the oldest one.  Rank rule as in the Lean checker,
applied to Duplicator's answers (Spoiler marked = marks of the answered
step); Spoiler-only rounds need r' <= r.  Sound for L(A) <= L(B).

delaygame.py DATADIR D: for pairs where some direction had no plain
certificate, the least delay d <= D that certifies each direction."""
import collections, json, sys, multiprocessing as mp
from simcert import parse_hoa, Game


class DGame:
    def __init__(self, A, B, d):
        g = Game(A, B, False)
        self.A, self.B, self.d, self.moves, self.ans = A, B, d, g.moves, g.ans

    def options(self, node):
        """Per Spoiler move: list of (successor, kind) with kind in
        {'spoiler', 'marked', 'unmarked'}."""
        p, buf, q, O = node
        for (l, dst, Mp) in self.moves[p]:
            b2 = buf + ((l, Mp),)
            if len(b2) <= self.d:
                yield [((dst, b2, q, O), 'spoiler')]
                continue
            (l0, M0), rest = b2[0], b2[1:]
            yield [((dst, rest, q2, frozenset((O | M0) - Mq)), 'marked' if M0 else 'unmarked')
                   for (q2, Mq) in self.ans[q][l0]]

    def solve(self):
        start = (self.A.start, (), self.B.start, frozenset())
        nodes, todo = {start}, [start]
        while todo:
            n = todo.pop()
            for opts in self.options(n):
                for (m, _) in opts:
                    if m not in nodes: nodes.add(m); todo.append(m)
        TOP = len(nodes) + 1
        r = {n: 0 for n in nodes}

        def need(n, m, kind):
            if r[m] >= TOP: return TOP
            if kind == 'spoiler': return r[m]
            if not n[3] or not m[3]: return 0
            return r[m] + 1 if kind == 'marked' else r[m]

        changed = True
        while changed:
            changed = False
            for n in nodes:
                if r[n] >= TOP: continue
                v = 0
                for opts in self.options(n):
                    v = max(v, min((need(n, m, k) for (m, k) in opts), default=TOP))
                    if v >= TOP: break
                if v > r[n]: r[n] = min(v, TOP); changed = True
        return r[start] < TOP, len(nodes)


def work(d, K):
    O = parse_hoa(open(d + '/ours.hoa').read()); S = parse_hoa(open(d + '/spot.hoa').read())
    if len(set(O.aps) | set(S.aps)) > 5 or O.n > 25: return 'skip'
    res = []
    for X, Y in [(O, S), (S, O)]:
        kk = None
        for k in range(0, K + 1):
            ok, _ = DGame(X, Y, k).solve()
            if ok: kk = k; break
        res.append(kk)
    return tuple(res)


if __name__ == '__main__':
    D, K = sys.argv[1], int(sys.argv[2])
    S = json.load(open(D + '/summary.json'))
    todo = [n for n, r in S.items() if 'skip' not in r and 'none' in (r['o_le_s'], r['s_le_o'])]
    out = {}
    with mp.Pool(8) as pool:
        its = {n: pool.apply_async(work, (f'{D}/{n}', K)) for n in todo}
        for n, it in its.items():
            try: out[n] = it.get(timeout=120)
            except mp.TimeoutError: out[n] = 'timeout'
            print(n, out[n], flush=True)
    json.dump(out, open(D + '/delay.json', 'w'))
    c = collections.Counter(str(v) for v in out.values())
    print('pairs without a plain certificate:', len(todo))
    print('(least delay for ours<=spot, spot<=ours; None = not within D)')
    for k, v in c.most_common(): print(v, k)
