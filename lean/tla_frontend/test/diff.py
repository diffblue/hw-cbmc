#!/usr/bin/env python3
"""Differential test of the Lean TLA+ front-end (tlafe) against the C++ one.

For every input file it compares, byte for byte,

  tokens    tlafe --tokens [--expression] F   with  cpp/tokdump [--expression] F
  parse     tlafe --show-parse-locations F    with  cpp/parsedump F
  show      tlafe --show-parse F              with  ebmc --show-parse F
            (ebmc's error is compared as its message and exit code)
  check     tlafe --check F                   with  cpp/scopedump F

Usage:
  test/diff.py [--jobs N] [--modes tokens,parse,show,check] [--show N]
               [FILE | DIR | @LIST]...

Without arguments, the inputs are test/inputs/** and the .tla files of
regression/tla.  A directory stands for its .tla files (recursively), @LIST
for the files named in LIST, one per line.  Prerequisites: `make -C src`
(for ebmc), `make -C lean/tla_frontend/test/cpp`, `lake build` in
lean/tla_frontend.  Exit code 0 if there are no differences.
"""

import argparse
import concurrent.futures
import os
import resource
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PROJECT = os.path.dirname(HERE)
REPO = os.path.dirname(os.path.dirname(PROJECT))
TLAFE = os.path.join(PROJECT, ".lake", "build", "bin", "tlafe")
CPP = os.path.join(HERE, "cpp")
EBMC = os.path.join(REPO, "src", "ebmc", "ebmc")


def limits():
    # 4 GiB of address space and 60 s of CPU time per child
    resource.setrlimit(resource.RLIMIT_AS, (4 << 30, 4 << 30))
    resource.setrlimit(resource.RLIMIT_CPU, (60, 60))


def run(cmd):
    try:
        p = subprocess.run(cmd, capture_output=True, preexec_fn=limits,
                           timeout=120)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return "timeout", b"", b""


def ebmc_show_parse(f):
    rc, out, err = run([EBMC, f, "--show-parse"])
    out = b"".join(l for l in out.splitlines(keepends=True)
                   if not l.startswith(b"EBMC version"))
    if rc == 0:
        return out
    # the error line, without the version banner
    lines = [l for l in (out + err).splitlines() if b"error:" in l]
    return (lines[0] if lines else out + err) + b"\n" + str(rc).encode()


def tlafe_show_parse(f):
    rc, out, _ = run([TLAFE, "--show-parse", f])
    if rc == 0:
        return out
    return out.rstrip(b"\n") + b"\n" + str(rc).encode()


def compare(mode, f):
    if mode == "tokens":
        pairs = [(run([TLAFE, "--tokens", f])[1],
                  run([os.path.join(CPP, "tokdump"), f])[1]),
                 (run([TLAFE, "--tokens", "--expression", f])[1],
                  run([os.path.join(CPP, "tokdump"), "--expression", f])[1])]
    elif mode == "parse":
        pairs = [(run([TLAFE, "--show-parse-locations", f])[1],
                  run([os.path.join(CPP, "parsedump"), f])[1])]
    elif mode == "show":
        pairs = [(tlafe_show_parse(f), ebmc_show_parse(f))]
    else:
        pairs = [(run([TLAFE, "--check", f])[1],
                  run([os.path.join(CPP, "scopedump"), f])[1])]
    for lean, cpp in pairs:
        if lean != cpp:
            return False, lean, cpp
    return True, None, None


def inputs(args):
    if not args:
        args = [os.path.join(HERE, "inputs"),
                os.path.join(REPO, "regression", "tla")]
    files = []
    for a in args:
        if a.startswith("@"):
            files += [l.strip() for l in open(a[1:]) if l.strip()]
        elif os.path.isdir(a):
            for d, _, fs in os.walk(a):
                files += [os.path.join(d, x) for x in fs if x.endswith(".tla")]
        else:
            files.append(a)
    return sorted(set(files))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--modes", default="tokens,parse,show,check")
    ap.add_argument("--show", type=int, default=3)
    ap.add_argument("files", nargs="*")
    a = ap.parse_args()
    files = inputs(a.files)
    status = 0
    for mode in a.modes.split(","):
        with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
            results = list(ex.map(lambda f: (f, compare(mode, f)), files))
        bad = [(f, r) for f, r in results if not r[0]]
        print(f"{mode}: {len(files)} files, {len(bad)} differences")
        for f, (_, lean, cpp) in bad[:a.show]:
            print(f"  {f}\n    lean: {lean[:300]!r}\n    c++:  {cpp[:300]!r}")
        if bad:
            status = 1
    return status


if __name__ == "__main__":
    sys.exit(main())
