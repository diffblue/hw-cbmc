#!/usr/bin/env python3
"""Simulation certificates between two omega-automata given in HOA.

For L(A) <= L(B) we solve the delayed-simulation game on triples
(p, q, O): p in A, q in B, O the acceptance sets B still owes.  Spoiler
moves A along an edge on a letter, Duplicator answers with a B edge on the
same letter; O' = (O | Mp) - Mq.  Duplicator wins if O is empty infinitely
often.  The direct game is the special case where O must stay empty.

The winning region with attractor layers as ranks is exactly the
certificate that Lean's `checkIncl` expects.
"""
import itertools, re, sys


class Aut:
    def __init__(self):
        self.n = 0; self.start = 0; self.aps = []; self.nsets = 0
        self.smarks = []; self.edges = []  # edges[q] = [(labelfn, dst, marks)]
        self.labels = []  # textual labels, same shape as edges


def parse_label(s, aps):
    toks = re.findall(r'\d+|[tf!&|()]', s)
    pos = [0]

    def peek():
        return toks[pos[0]] if pos[0] < len(toks) else None

    def eat():
        pos[0] += 1; return toks[pos[0] - 1]

    def atom():
        t = eat()
        if t == '!':
            f = atom(); return lambda v: not f(v)
        if t == '(':
            f = disj(); eat(); return f
        if t == 't': return lambda v: True
        if t == 'f': return lambda v: False
        name = aps[int(t)]
        return lambda v: v[name]

    def conj():
        fs = [atom()]
        while peek() == '&':
            eat(); fs.append(atom())
        return lambda v: all(f(v) for f in fs)

    def disj():
        fs = [conj()]
        while peek() == '|':
            eat(); fs.append(conj())
        return lambda v: any(f(v) for f in fs)

    return disj()


def parse_hoa(text):
    A = Aut()
    head, body = text.split('--BODY--', 1)
    body = body.split('--END--', 1)[0]
    for l in head.splitlines():
        if l.startswith('States:'): A.n = int(l.split()[1])
        elif l.startswith('Start:'): A.start = int(l.split()[1])
        elif l.startswith('AP:'): A.aps = re.findall(r'"([^"]*)"', l)
        elif l.startswith('Acceptance:'): A.nsets = int(l.split()[1])
    A.smarks = [frozenset() for _ in range(A.n)]
    A.edges = [[] for _ in range(A.n)]
    A.labels = [[] for _ in range(A.n)]
    cur = None
    for l in body.splitlines():
        l = l.strip()
        if not l: continue
        if l.startswith('State:'):
            m = re.match(r'State:\s*(\d+)(?:\s*"[^"]*")?\s*(\{[^}]*\})?', l)
            cur = int(m.group(1))
            if m.group(2): A.smarks[cur] = frozenset(int(x) for x in m.group(2)[1:-1].split())
        else:
            m = re.match(r'\[([^\]]*)\]\s*(\d+)\s*(\{[^}]*\})?', l)
            marks = frozenset(int(x) for x in m.group(3)[1:-1].split()) if m.group(3) else frozenset()
            A.edges[cur].append((parse_label(m.group(1), A.aps), int(m.group(2)), marks))
            A.labels[cur].append(m.group(1))
    if A.nsets == 0:  # all runs accepting: model as one set on every state
        A.nsets = 1; A.smarks = [frozenset([0])] * A.n
    return A


def letters(aps):
    for bits in itertools.product([False, True], repeat=len(aps)):
        yield dict(zip(aps, bits))


class Game:
    """Duplicator answers per (spoiler edge, letter)."""

    def __init__(self, A, B, direct, delayed=False):
        self.A, self.B, self.direct, self.delayed = A, B, direct, delayed
        aps = sorted(set(A.aps) | set(B.aps))
        L = list(letters(aps))
        # moves[p] = list of (letter index, dst, Mp); answers[q][letter] = [(dst, Mq)]
        self.moves = [[(k, d, m | A.smarks[p]) for (f, d, m) in A.edges[p] for k, v in enumerate(L) if f(v)]
                      for p in range(A.n)]
        self.ans = [[[(d, m | B.smarks[q]) for (f, d, m) in B.edges[q] if f(v)] for v in L] for q in range(B.n)]

    def succ_options(self, node):
        p, q, O = node
        for (k, d, Mp) in self.moves[p]:
            opts = []
            for (d2, Mq) in self.ans[q][k]:
                O2 = frozenset((O | Mp) - Mq)
                if self.direct and O2: continue
                opts.append((d, d2, O2))
            yield opts

    def opts_full(self, node):
        """Per spoiler move: Mp and the list of duplicator answers."""
        p, q, O = node
        for (k, d, Mp) in self.moves[p]:
            opts = []
            for (d2, Mq) in self.ans[q][k]:
                O2 = frozenset((O | Mp) - Mq)
                if self.direct and O2: continue
                opts.append((d, d2, O2))
            yield Mp, opts

    def solve(self, start=None):
        """Progress measure for: on every suffix with O nonempty forever,
        Spoiler's marks stop.  Returns {node: rank} restricted to nodes
        reachable from the start along good answers, or None."""
        start = start or (self.A.start, self.B.start, frozenset())
        nodes, todo = {start}, [start]
        while todo:
            n = todo.pop()
            for _, opts in self.opts_full(n):
                for m in opts:
                    if m not in nodes: nodes.add(m); todo.append(m)
        TOP = len(nodes) + 1
        r = {n: 0 for n in nodes}

        def need(n, Mp, m):
            if r[m] >= TOP: return TOP
            if not n[2] or not m[2]: return 0
            if self.delayed: return r[m] + 1
            return r[m] + 1 if Mp else r[m]

        changed = True
        while changed:
            changed = False
            for n in nodes:
                if r[n] >= TOP: continue
                v = 0
                for Mp, opts in self.opts_full(n):
                    best = min((need(n, Mp, m) for m in opts), default=TOP)
                    v = max(v, best)
                    if v >= TOP: break
                if v > r[n]:
                    r[n] = min(v, TOP); changed = True
        if r[start] >= TOP: return None
        keep, todo = {start}, [start]
        while todo:
            n = todo.pop()
            for Mp, opts in self.opts_full(n):
                for m in opts:
                    if r[m] < TOP and need(n, Mp, m) <= r[n] and m not in keep:
                        keep.add(m); todo.append(m)
        return {n: r[n] for n in keep}

    def succ_options(self, node):
        for _, opts in self.opts_full(node):
            yield opts


def incl(A, B):
    """'direct', 'delayed' or None, and the certificate."""
    c = Game(A, B, True).solve()
    if c is not None: return 'direct', c
    c = Game(A, B, False).solve()
    if c is not None: return 'fair', c
    return None, None


if __name__ == '__main__':
    A = parse_hoa(open(sys.argv[1]).read()); B = parse_hoa(open(sys.argv[2]).read())
    for X, Y, nm in [(A, B, 'A<=B'), (B, A, 'B<=A')]:
        k, c = incl(X, Y)
        print(nm, k, None if c is None else len(c))
