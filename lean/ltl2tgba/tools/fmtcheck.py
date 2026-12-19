#!/usr/bin/env python3
"""Differential test of --name=FORMAT and -o/--output=FORMAT against Spot.

Usage: fmtcheck.py WORKDIR CORPUS.ltl...

Environment: OURS (our ltl2tgba), SPOT_BIN (directory with Spot's ltl2tgba
and autfilt), LD_LIBRARY_PATH for Spot; EXTRA, options (split at spaces)
added to every ltl2tgba run of both tools, e.g. EXTRA=-D.

Checks, each reported as a count of cases and of failures:

* exact: on formulas whose `name:` line is the same in both tools (Spot
  normalises formulas, we do not), the expanded names, stdout structure,
  stderr and exit status equal Spot's, for FORMAT strings that do not
  depend on the automaton (%f %F %L %l %m %< %> %% literal text, quotes,
  undeclared escapes, errors), with -f, -F files and standard input;
* oracle: for escapes that depend on the automaton (%s %e %t %a %c %d %n
  %p %g %u %x with brackets), our names equal `autfilt --stats=FORMAT`
  run by Spot on our own HOA output, on all formulas, for TGBA, -B -C, -b,
  -S, -C;
* hoa: `%h`/`%[1.1]h` equal our own single-line output (without the name
  line inside --name), and the -H options leave everything but the name
  line unchanged;
* output: -o file names, which automata each file receives, truncation,
  `>>` appending to existing files, `-`, more than 10 files with revisits,
  -q, and errors (unwritable paths, bad FORMAT, an error after some output)
  equal Spot's on agreeing formulas; file contents equal our stdout; file
  names with automaton escapes equal the autfilt oracle.
"""

import os
import re
import resource
import shutil
import subprocess
import sys

OURS = os.environ["OURS"]
SPOT_BIN = os.environ["SPOT_BIN"]
SPOT = os.path.join(SPOT_BIN, "ltl2tgba")
AUTFILT = os.path.join(SPOT_BIN, "autfilt")

EXTRA = os.environ.get("EXTRA", "").split()

FAILS = []
COUNTS = {}


def limit():
    resource.setrlimit(resource.RLIMIT_AS, (8 << 30, 8 << 30))


def run(prog, args, cwd, stdin=None):
    p = subprocess.run([prog] + args + EXTRA, cwd=cwd, input=stdin, capture_output=True,
                       timeout=300, preexec_fn=limit)
    err = re.sub(rb"^\S*ltl2tgba:", b"ltl2tgba:", p.stderr, flags=re.M)
    return p.returncode, p.stdout, err


def record(kind, ok, what):
    c = COUNTS.setdefault(kind, [0, 0])
    c[0] += 1
    if not ok:
        c[1] += 1
        if len(FAILS) < 200:
            FAILS.append(f"[{kind}] {what}")


NAME_RE = re.compile(rb'name: "((?:[^"\\]|\\.)*)"')


def names(out):
    return NAME_RE.findall(out)


def blocks(out):
    """HOA blocks of an output, each with its terminating newline."""
    res, cur = [], b""
    for line in out.splitlines(keepends=True):
        cur += line
        if line.rstrip(b"\n").endswith(b"--END--"):
            res.append(cur)
            cur = b""
    if cur:
        res.append(cur)
    return res


def tree(d):
    """Files under d with their contents."""
    res = {}
    for root, _, files in os.walk(d):
        for f in files:
            p = os.path.join(root, f)
            with open(p, "rb") as h:
                res[os.path.relpath(p, d)] = h.read()
    return res


def skeleton(content):
    """What identifies the automata in a file: names and block count, and
    any text that is not HOA (pre-existing content)."""
    bl = blocks(content)
    return [names(b)[0] if names(b) else b[:40] for b in bl]


# Formats -----------------------------------------------------------------

EXACT_FORMATS = [
    "%f", "%F", "%L", "%l", "%m", "%<", "%>", "%%", "x%", "", "lit text",
    "%F:%L:%l %f", "[%l] %f (%F)", '"%f"', '"a%f"b"c"', '"unclosed %f',
    "%Q", "%[ab]Q", "%A%C%D%E%G%H%M%N%P%T%U%W%X", "%b%i%j%k%o%q%v%y%z",
    "%[x]f", "%[]l", "%[", "%[ab", "a%[b]", "%%f%%%l", "%f%f", "é%fé",
    "%[q]s", "%[]e", "%[ra]t", "%[z]u", "%[es]u", "%[1]x", "%[q]c",
    "%[iq]c", "%[i]c", "%[I]c", "%[q]g", "%[z]h",
]

AUT_FORMATS = [
    "%s", "%e", "%t", "%[r]s", "%[a]s", "%[u]s", "%[a]e", "%[u]e", "%[a]t",
    "%[u]t", "%a", "%c", "%S", "%d", "%n", "%p", "%g", "%u", "%[e]u",
    "%[s]u", "%[]u", "%x", "%[]x", "%[n]x", "%[d]x", "%[c]x", "%[p]x",
    "%[s]x", "%[pd;]x", "%[ ,]x", "%[n|]x",
    "%[]g", "%[0]g", "%[a]g", "%[b]g", "%[d]g", "%[g]g", "%[l]g",
    "%[m]g", "%[p]g", "%[o]g", "%[s]g", "%[ab]g",
    "%[a]c", "%[r]c", "%[R]c", "%[A]c", "%[v]c", "%[V]c", "%[c]c",
    "%[C]c", "%[t]c", "%[T]c", "%[w]c", "%[W]c", "%[iw]c", "%[IW]c",
    "%[a,v]c", "%[a w]c", "%[aC]c", "%[r iw]c",
    "%s/%e/%t %a %c %d %n %p %g %u %x",
    '"%[d]x"', "%[]S",
]

MODES = [[], ["-B", "-C"], ["-b"], ["-S"], ["-C"]]


def main():
    work = sys.argv[1]
    corpora = sys.argv[2:]
    os.makedirs(work, exist_ok=True)
    allf = []
    for c in corpora:
        with open(c) as h:
            allf += [l.strip() for l in h if l.strip()]
    allf += ['a U "b c"', 'G"x\\"y"', "a01 & a1 & a001 & a10 & a9 & a0 & a00",
             "x12 | x2 | x1.5 | x1.10 | x_3 | X0", "1", "0", "a", "!a", "Fa",
             "GFa & GFb", "a U (b R c)", "G(a -> Fb)", "{a;b[*]}[]-> c"]

    # agreeing formulas
    src = os.path.join(work, "all.ltl")
    with open(src, "w") as h:
        h.write("\n".join(allf) + "\n")
    def by_line(prog):
        _, out, _ = run(prog, ["-F", src, "-Hl", "--name=%L %f"], work)
        return dict(n.split(b" ", 1) for n in names(out))
    sn, on = by_line(SPOT), by_line(OURS)
    both_ok = [i for i in range(len(allf)) if str(i + 1).encode() in sn and str(i + 1).encode() in on]
    agree = [allf[i] for i in both_ok if sn[str(i + 1).encode()] == on[str(i + 1).encode()]]
    allf = [allf[i] for i in both_ok]
    with open(src, "w") as h:
        h.write("\n".join(allf) + "\n")
    print(flush=True); print(f"{len(allf)} formulas translated by both, {len(agree)} with the same name in both tools", flush=True)
    agree = agree[:150]

    # multi-line input files, with empty lines
    f1 = os.path.join(work, "in1.ltl")
    f2 = os.path.join(work, "in2.ltl")
    with open(f1, "w") as h:
        h.write("\n".join(agree[:20]) + "\n\n" + "\n".join(agree[20:30]) + "\n")
    with open(f2, "w") as h:
        h.write("\n\n" + "\n\n".join(agree[30:45]) + "\n")
    srcsets = [
        ("f", sum((["-f", f] for f in agree[45:70]), [])),
        ("F", ["-F", "in1.ltl", "-F", "in2.ltl"]),
        ("stdin", ["-F", "-"]),
    ]
    stdin_text = ("\n".join(agree[70:90]) + "\n").encode()

    # exact ------------------------------------------------------------
    for fmt in EXACT_FORMATS:
        for sname, args in srcsets:
            for hopt in [[], ["-H1.1"], ["-Hl"], ["-H1.1l"], ["-q"]]:
                a = args + hopt + ["--name=" + fmt]
                inp = stdin_text if sname == "stdin" else None
                rs = run(SPOT, a, work, inp)
                ro = run(OURS, a, work, inp)
                ok = rs[0] == ro[0] and rs[2] == ro[2] and names(rs[1]) == names(ro[1]) \
                    and len(blocks(rs[1])) == len(blocks(ro[1]))
                record("exact", ok, f"{a!r}: spot={rs[0]} {names(rs[1])[:3]} {rs[2][:200]!r}"
                       f" ours={ro[0]} {names(ro[1])[:3]} {ro[2][:200]!r}")

    # oracle -----------------------------------------------------------
    for mode in MODES:
        _, hoa, _ = run(OURS, ["-F", "all.ltl"] + mode, work)
        n = len(blocks(hoa))
        for fmt in AUT_FORMATS:
            # in autfilt %S is the input's state count; ltl2tgba's %S is %c
            r = subprocess.run([AUTFILT, "--stats=" + fmt.replace("S", "c")], input=hoa, capture_output=True,
                               timeout=300, preexec_fn=limit)
            expect = [l.replace(b"\\", b"\\\\").replace(b'"', b'\\"')
                      for l in r.stdout.split(b"\n")[:-1]]
            ro = run(OURS, ["-F", "all.ltl", "--name=" + fmt] + mode, work)
            got = names(ro[1])
            ok = r.returncode == 0 and ro[0] == 0 and got == expect and len(got) == n
            bad = [(i, e, g) for i, (e, g) in enumerate(zip(expect, got)) if e != g][:3]
            record("oracle", ok, f"{mode} {fmt!r}: autfilt={r.returncode} ours={ro[0]}"
                   f" n={n}/{len(expect)}/{len(got)} first diffs {bad} {r.stderr[:200]!r}")

    # hoa --------------------------------------------------------------
    for mode in MODES:
        _, base, _ = run(OURS, ["-F", "all.ltl", "-Hl"] + mode, work)
        strip = [re.sub(rb' name: "(?:[^"\\]|\\.)*"', b"", l) for l in base.split(b"\n")[:-1]]
        _, h, _ = run(OURS, ["-F", "all.ltl", "--name=%h"] + mode, work)
        got = [re.sub(rb'\\(.)', rb'\1', x) for x in names(h)]
        record("hoa", got == strip, f"{mode} --name=%h")
        d = os.path.join(work, "hoa-o")
        shutil.rmtree(d, ignore_errors=True)
        os.makedirs(d)
        _, _, _ = run(OURS, ["-F", "all.ltl", "-o", "hoa-o/%l", "--name=N%l"] + mode, work)
        t = tree(d)
        ok = len(t) == len(strip)
        for i, line in enumerate(base.split(b"\n")[:-1]):
            ok = ok and t.get(str(i)) is not None
        record("hoa", ok, f"{mode} -o %l files")
        for hopt in [["-H1.1"], ["-Hl"], ["-H1.1l"], ["-Hs"], ["-H1"]]:
            _, plain, _ = run(OURS, ["-F", "all.ltl"] + hopt + mode, work)
            _, named, _ = run(OURS, ["-F", "all.ltl", "--name=[%l]"] + hopt + mode, work)
            norm = lambda o: re.sub(rb'name: "(?:[^"\\]|\\.)*"', b"name: N", o)
            ok = norm(plain) == norm(named) and \
                names(named) == [f"[{i}]".encode() for i in range(len(blocks(plain)))]
            record("hoa", ok, f"{mode} {hopt} --name")
        # %h inside -o file names is unusual but legal: compare with -H1.1l
        d = os.path.join(work, "hoa-h")
        shutil.rmtree(d, ignore_errors=True)
        os.makedirs(d)
        # a single file whose name embeds the automaton: use the first formula
        _, _, e = run(OURS, ["-f", "a", "-o", "hoa-h/%[1.1]h", "--name=%f"] + mode, work)
        _, one, _ = run(OURS, ["-f", "a", "-H1.1l"] + mode, work)
        record("hoa", list(tree(d).keys()) == [one.rstrip(b"\n").decode()],
               f"{mode} -o %[1.1]h {list(tree(d).keys())} {e!r}")

    # output -----------------------------------------------------------
    def both(args, setup=None, inp=None):
        res = []
        for prog in (SPOT, OURS):
            d = os.path.join(work, "out-" + ("s" if prog == SPOT else "o"))
            shutil.rmtree(d, ignore_errors=True)
            os.makedirs(d)
            shutil.copy(f1, d)
            shutil.copy(f2, d)
            if setup:
                setup(d)
            r = run(prog, args, d, inp)
            res.append((r, tree(d)))
        return res

    def prefill(d):
        for n in ["app.hoa", "trunc.hoa"]:
            with open(os.path.join(d, n), "w") as h:
                h.write("previous content\n")
        os.makedirs(os.path.join(d, "sub"))
        os.makedirs(os.path.join(d, "dir"))
        os.makedirs(os.path.join(d, "e", "0"))
        with open(os.path.join(d, "ro.hoa"), "w") as h:
            h.write("x\n")
        os.chmod(os.path.join(d, "ro.hoa"), 0o444)

    big = sum((["-F", "in1.ltl"] for _ in range(3)), [])
    out_cases = [
        ["-o", "all.hoa"], ["-o", "o-%l.hoa"], ["-o", "sub/%l"], ["-o", "%F-%L.hoa"],
        ["-o", "trunc.hoa"], ["-o", ">>app.hoa"], ["-o", ">>new.hoa"], ["-o", "-"],
        ["-o", ">>-"], ["-o", '"q%l"'], ["-o", "p%%x"], ["-o", "x%Q"],
        ["-o", "m-%m", "--name=N%l"], ["-o", "%L"], ["-o", "%l", "-q"],
        ["-o", "all.hoa", "-q"], ["--output=all.hoa", "-H1.1l"], ["-o", "all.hoa", "-Hl"],
        ["-o", "/nonexistent/dir/x"], ["-o", "dir"], ["-o", ""], ["-o", "%[ab"],
        ["-o", "ro.hoa"], ["-o", "e/%l/x"], ["-o", ">>"], ["-o", "%[q]s"],
        ["-o", "a.hoa", "--name=%[ab"], ["--out", "all.hoa"], ["-o", "%["],
    ]
    for case in out_cases:
        for sname, args in srcsets[:2]:
            a = args + case
            (rs, ts), (ro, to) = both(a, prefill)
            ok = rs[0] == ro[0] and rs[2] == ro[2] and names(rs[1]) == names(ro[1]) \
                and sorted(ts) == sorted(to) \
                and all(skeleton(ts[k]) == skeleton(to[k]) for k in ts if k in to)
            record("output", ok, f"{a!r}: spot={rs[0]} {rs[2][:200]!r} files={sorted(ts)[:5]}"
                   f" ours={ro[0]} {ro[2][:200]!r} files={sorted(to)[:5]}"
                   f" diff={[k for k in ts if k in to and skeleton(ts[k]) != skeleton(to[k])][:3]}")
    # more than 10 files, revisited: Spot closes and reopens for appending
    for case in [["-o", "%L"], ["-o", "%L", "--name=%F%L"], ["-o", ">>%L"]]:
        a = big + case
        (rs, ts), (ro, to) = both(a)
        ok = rs[0] == ro[0] and sorted(ts) == sorted(to) and \
            all(skeleton(ts[k]) == skeleton(to[k]) for k in ts if k in to)
        record("output", ok, f"{a!r} spot={rs[0]} ours={ro[0]}")
    # file contents are our stdout
    for mode in MODES:
        for case in [["-o", "all.hoa"], ["-o", "%l.hoa"]]:
            d = os.path.join(work, "cont")
            shutil.rmtree(d, ignore_errors=True)
            os.makedirs(d)
            shutil.copy(src, d)
            _, plain, _ = run(OURS, ["-F", "all.ltl", "--name=%f %l"] + mode, d)
            r = run(OURS, ["-F", "all.ltl", "--name=%f %l"] + mode + case, d)
            t = tree(d)
            if case[1] == "all.hoa":
                ok = t.get("all.hoa") == plain and r[1] == b""
            else:
                bl = blocks(plain)
                ok = r[1] == b"" and all(t.get(f"{i}.hoa") == b for i, b in enumerate(bl))
            record("output", ok, f"{mode} {case} contents")
    # automaton escapes in file names
    for mode in MODES:
        _, hoa, _ = run(OURS, ["-F", "all.ltl"] + mode, work)
        fmt = "%s_%e_%a_%d_%x_%l"
        r = subprocess.run([AUTFILT, "--stats=" + fmt], input=hoa, capture_output=True,
                           timeout=300, preexec_fn=limit)
        expect = r.stdout.decode().split("\n")[:-1]
        d = os.path.join(work, "autnames")
        shutil.rmtree(d, ignore_errors=True)
        os.makedirs(d)
        shutil.copy(src, d)
        run(OURS, ["-F", "all.ltl", "-o", fmt, "--name=%l"] + mode, d)
        t = tree(d)
        ok = all(names(t.get(e, b"")) == [e.split("_")[-1].encode()] for e in expect)
        record("output", ok, f"{mode} -o {fmt}")

    for k, (n, f) in COUNTS.items():
        print(f"{k}: {n} cases, {f} failures")
    for f in FAILS:
        print(f)
    sys.exit(1 if any(f for _, f in COUNTS.values()) else 0)


if __name__ == "__main__":
    main()
