#!/usr/bin/env python3
"""Generates random, well-formed TLA+ specifications in the finite subset
of doc/tla-subset.md, together with a TLC configuration.

Usage: tla_gen.py --seed N [--out DIR] [--liveness] [--count K]

Writes DIR/GenN.tla and DIR/GenN.cfg (for K specs, seeds N..N+K-1).
The same seed always gives the same specification.

The specifications use Booleans, integer ranges, model values, sets of
model values, functions over a set of model values, and records, with
IF, CASE, LET, \\E, \\A, CHOOSE over integers, EXCEPT, UNCHANGED and
stuttering.  Integer arithmetic stays within the declared ranges (using
% and IF), so that TLC evaluation errors are rare; the type invariant
TypeOK is always checked.
"""

import argparse
import os
import random


class Gen:
    def __init__(self, rnd, liveness):
        self.r = rnd
        self.liveness = liveness
        self.k = rnd.randint(1, 3)            # integers are in 0..K
        self.nproc = rnd.randint(1, 3)
        self.procs = ["p%d" % i for i in range(1, self.nproc + 1)]
        self.vars = {}                        # name -> type
        n = rnd.randint(1, 4)
        types = ["bool", "int", "proc", "set", "fun", "rec"]
        for i in range(n):
            self.vars["v%d" % i] = rnd.choice(types)
        self.depth = 0

    # --- expressions -------------------------------------------------

    def pick_var(self, t):
        c = [v for v, vt in self.vars.items() if vt == t]
        return self.r.choice(c) if c else None

    def int_expr(self, d, env):
        r = self.r
        opts = ["const", "const"]
        if self.pick_var("int"):
            opts += ["var", "var"]
        if [x for x, t in env if t == "int"]:
            opts += ["bound"]
        if d > 0:
            opts += ["plus", "minus", "if", "card"]
            if self.pick_var("fun"):
                opts += ["app"]
            if self.pick_var("rec"):
                opts += ["field"]
            opts += ["choose"]
        o = r.choice(opts)
        k = self.k
        if o == "const":
            return str(r.randint(0, k))
        if o == "var":
            return self.pick_var("int")
        if o == "bound":
            return r.choice([x for x, t in env if t == "int"])
        if o == "plus":
            return "((%s + %s) %% %d)" % (self.int_expr(d - 1, env),
                                          self.int_expr(d - 1, env), k + 1)
        if o == "minus":
            a, b = self.int_expr(d - 1, env), self.int_expr(d - 1, env)
            return "(IF %s >= %s THEN %s - %s ELSE 0)" % (a, b, a, b)
        if o == "if":
            return "(IF %s THEN %s ELSE %s)" % (self.bool_expr(d - 1, env),
                                               self.int_expr(d - 1, env),
                                               self.int_expr(d - 1, env))
        if o == "card":
            return "(Cardinality(%s) %% %d)" % (self.set_expr(d - 1, env), k + 1)
        if o == "app":
            return "%s[%s]" % (self.pick_var("fun"), self.proc_expr(d - 1, env))
        if o == "field":
            return "%s.a" % self.pick_var("rec")
        if o == "choose":
            x = "i%d" % len(env)
            return "(CHOOSE %s \\in 0..%d : %s \\/ %s = %d)" % (
                x, k, self.bool_expr(d - 1, env + [(x, "int")]), x, k)
        raise AssertionError(o)

    def proc_expr(self, d, env):
        r = self.r
        opts = ["const"]
        if self.pick_var("proc"):
            opts.append("var")
        if [x for x, t in env if t == "proc"]:
            opts += ["bound", "bound"]
        if d > 0:
            opts.append("if")
        o = r.choice(opts)
        if o == "const":
            return r.choice(self.procs)
        if o == "var":
            return self.pick_var("proc")
        if o == "bound":
            return r.choice([x for x, t in env if t == "proc"])
        return "(IF %s THEN %s ELSE %s)" % (self.bool_expr(d - 1, env),
                                           self.proc_expr(d - 1, env),
                                           self.proc_expr(d - 1, env))

    def set_expr(self, d, env):
        r = self.r
        opts = ["empty", "single", "all"]
        if self.pick_var("set"):
            opts += ["var", "var"]
        if d > 0:
            opts += ["cup", "cap", "minus", "filter"]
        o = r.choice(opts)
        if o == "empty":
            return "{}"
        if o == "single":
            return "{%s}" % self.proc_expr(d - 1 if d > 0 else 0, env)
        if o == "all":
            return "Proc"
        if o == "var":
            return self.pick_var("set")
        if o in ("cup", "cap", "minus"):
            op = {"cup": "\\cup", "cap": "\\cap", "minus": "\\"}[o]
            return "(%s %s %s)" % (self.set_expr(d - 1, env), op,
                                   self.set_expr(d - 1, env))
        x = "q%d" % len(env)
        return "{%s \\in %s : %s}" % (x, self.set_expr(d - 1, env),
                                      self.bool_expr(d - 1, env + [(x, "proc")]))

    def fun_expr(self, d, env):
        r = self.r
        opts = ["const"]
        if self.pick_var("fun"):
            opts += ["var", "except"]
        o = r.choice(opts)
        if o == "const" or d <= 0:
            x = "q%d" % len(env)
            return "[%s \\in Proc |-> %s]" % (
                x, self.int_expr(max(d - 1, 0), env + [(x, "proc")]))
        if o == "var":
            return self.pick_var("fun")
        return "[%s EXCEPT ![%s] = (@ + %s) %% %d]" % (
            self.pick_var("fun"), self.proc_expr(d - 1, env),
            self.int_expr(d - 1, env), self.k + 1)

    def rec_expr(self, d, env):
        r = self.r
        v = self.pick_var("rec")
        if v and d > 0 and r.random() < 0.5:
            return "[%s EXCEPT !.b = %s]" % (v, self.bool_expr(d - 1, env))
        return "[a |-> %s, b |-> %s]" % (self.int_expr(max(d - 1, 0), env),
                                         self.bool_expr(max(d - 1, 0), env))

    def expr(self, t, d, env):
        return {"bool": self.bool_expr, "int": self.int_expr,
                "proc": self.proc_expr, "set": self.set_expr,
                "fun": self.fun_expr, "rec": self.rec_expr}[t](d, env)

    def bool_expr(self, d, env):
        r = self.r
        opts = ["const"]
        if self.pick_var("bool"):
            opts += ["var", "var"]
        if d > 0:
            opts += ["cmp", "cmp", "eq", "not", "and", "or", "in",
                     "subset", "exists", "forall", "implies", "let"]
            if self.pick_var("rec"):
                opts.append("recb")
        o = r.choice(opts)
        if o == "const":
            return r.choice(["TRUE", "FALSE"])
        if o == "var":
            return self.pick_var("bool")
        if o == "recb":
            return "%s.b" % self.pick_var("rec")
        if o == "cmp":
            return "(%s %s %s)" % (self.int_expr(d - 1, env),
                                   r.choice(["<", "<=", ">", ">=", "=", "#"]),
                                   self.int_expr(d - 1, env))
        if o == "eq":
            t = r.choice(sorted(set(self.vars.values())) or ["int", "bool", "proc", "set"])
            return "(%s = %s)" % (self.expr(t, d - 1, env), self.expr(t, d - 1, env))
        if o == "not":
            return "~(%s)" % self.bool_expr(d - 1, env)
        if o in ("and", "or", "implies"):
            op = {"and": "/\\", "or": "\\/", "implies": "=>"}[o]
            return "(%s %s %s)" % (self.bool_expr(d - 1, env), op,
                                   self.bool_expr(d - 1, env))
        if o == "in":
            return "(%s \\in %s)" % (self.proc_expr(d - 1, env),
                                     self.set_expr(d - 1, env))
        if o == "subset":
            return "(%s \\subseteq %s)" % (self.set_expr(d - 1, env),
                                           self.set_expr(d - 1, env))
        if o in ("exists", "forall"):
            x = "q%d" % len(env)
            q = "\\E" if o == "exists" else "\\A"
            return "(%s %s \\in %s : %s)" % (
                q, x, self.set_expr(d - 1, env),
                self.bool_expr(d - 1, env + [(x, "proc")]))
        if o == "let":
            x = "L%d" % len(env)
            return "(LET %s == %s IN %s)" % (
                x, self.int_expr(d - 1, env), self.bool_expr(d - 1, env + [(x, "int")]))
        raise AssertionError(o)

    # --- the specification ----------------------------------------------

    def type_set(self, t):
        return {"bool": "BOOLEAN", "int": "0..%d" % self.k, "proc": "Proc",
                "set": "SUBSET Proc", "fun": "[Proc -> 0..%d]" % self.k,
                "rec": "[a : 0..%d, b : BOOLEAN]" % self.k}[t]

    def action(self, i):
        r = self.r
        names = list(self.vars)
        assigned = r.sample(names, r.randint(1, len(names)))
        lines = []
        param = r.random() < 0.4
        env = [("self", "proc")] if param else []
        lines.append("/\\ %s" % self.bool_expr(2, env))
        for v in names:
            if v in assigned:
                if r.random() < 0.25 and self.vars[v] in ("bool", "int", "proc"):
                    lines.append("/\\ %s' \\in %s" % (v, self.type_set(self.vars[v])))
                else:
                    lines.append("/\\ %s' = %s" % (v, self.expr(self.vars[v], 2, env)))
        unchanged = [v for v in names if v not in assigned]
        if unchanged:
            lines.append("/\\ UNCHANGED <<%s>>" % ", ".join(unchanged))
        head = "A%d(self)" % i if param else "A%d" % i
        body = ("\n" + " " * (len(head) + 4)).join(lines)
        return head, "%s == %s" % (head, body), param

    def spec(self, name):
        r = self.r
        names = list(self.vars)
        out = ["---- MODULE %s ----" % name,
               "EXTENDS Naturals, FiniteSets",
               "CONSTANTS Proc, %s" % ", ".join(self.procs),
               "VARIABLES %s" % ", ".join(names),
               "vars == <<%s>>" % ", ".join(names),
               ""]
        out.append("TypeOK == " + "\n          ".join(
            "/\\ %s \\in %s" % (v, self.type_set(t)) for v, t in self.vars.items()))
        out.append("")
        init = []
        saved = self.vars
        self.vars = {}  # Init must not read the variables
        for v, t in saved.items():
            if r.random() < 0.3:
                init.append("/\\ %s \\in %s" % (v, self.type_set(t)))
            else:
                init.append("/\\ %s = %s" % (v, self.expr(t, 1, [])))
        self.vars = saved
        out.append("Init == " + "\n        ".join(init))
        out.append("")
        acts = []
        for i in range(r.randint(1, 4)):
            head, text, param = self.action(i)
            out.append(text)
            out.append("")
            acts.append((head, param))
        disj = []
        for head, param in acts:
            disj.append("(\\E self \\in Proc : %s)" % head if param else head)
        out.append("Next == " + "\n        ".join("\\/ " + d for d in disj))
        out.append("")
        fair = ""
        if self.liveness:
            fair = " /\\ WF_vars(Next)"
            if r.random() < 0.5:
                fair += " /\\ SF_vars(%s)" % (
                    "\\E self \\in Proc : " + acts[0][0] if acts[0][1] else acts[0][0])
        out.append("Spec == Init /\\ [][Next]_vars%s" % fair)
        out.append("")
        ninv = r.randint(1, 2)
        invs = []
        for i in range(ninv):
            out.append("Inv%d == %s" % (i, self.bool_expr(3, [])))
            invs.append("Inv%d" % i)
        props = []
        if self.liveness:
            p, q = self.bool_expr(2, []), self.bool_expr(2, [])
            out.append("Live0 == []<>(%s)" % p)
            out.append("Live1 == (%s) ~> (%s)" % (p, q))
            out.append("Live2 == <>[](%s)" % q)
            props = ["Live0", "Live1", "Live2"]
        out.append("====")
        cfg = ["CONSTANTS"] + ["  %s = %s" % (p, p) for p in self.procs] + [
               "  Proc = {%s}" % ", ".join(self.procs),
               "SPECIFICATION Spec",
               "INVARIANTS TypeOK %s" % " ".join(invs)]
        if props:
            cfg.append("PROPERTIES %s" % " ".join(props))
        if r.random() < 0.5:
            cfg.append("CHECK_DEADLOCK FALSE")
        return "\n".join(out) + "\n", "\n".join(cfg) + "\n"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, required=True)
    ap.add_argument("--count", type=int, default=1)
    ap.add_argument("--out", default=".")
    ap.add_argument("--liveness", action="store_true")
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    for seed in range(a.seed, a.seed + a.count):
        g = Gen(random.Random(seed), a.liveness)
        name = "Gen%d" % seed
        tla, cfg = g.spec(name)
        with open(os.path.join(a.out, name + ".tla"), "w") as f:
            f.write(tla)
        with open(os.path.join(a.out, name + ".cfg"), "w") as f:
            f.write(cfg)


if __name__ == "__main__":
    main()
