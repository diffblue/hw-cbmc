#!/usr/bin/env python3
"""Writes random byte strings built from scanner-relevant fragments to
test/random/ (for scanner_diff.py --set random)."""
import os
import random
import sys

FRAGS = [b"---- MODULE M ----\n", b"----", b"---", b"====", b"=====", b"==",
         b"(*", b"*)", b"(", b"*", b"\\*", b"@type:", b";", b" ", b"\t", b"\n",
         b"\r", b"\f", b"\x0b", b"\"", b"\\", b"\\n", b"\\q", b"\\\"", b"<1>",
         b"<*>", b"<+>", b"<2>a.", b"<", b">", b"0", b"12", b"1.5", b"1.",
         b"3x", b"\\b", b"\\o", b"\\h", b"\\b101", b"\\o78", b"\\hFf", b"\\land",
         b"\\o1", b"\\foo9", b"WF_", b"SF_vars", b"WF_IF", b"x", b"IF", b"_", b"_a",
         b"MODULE", b"\xe2\x88\xa7", b"\xe2\x84\x95", b"\xc2\xac", b"\xc3\xa9",
         b"\xe2\x80", b"\xf0\x9f\x98\x80", b"\xff", b"\x80", b"\xc0\x80",
         b"\xed\xa0\x80", b"\xf4\x8f\xbf\xbf", b"\x00", b"`", b"=<", b"/=",
         b"|->", b"::=", b"(\\X)", b"(+)", b"..", b"...", b"-+->", b"-", b"#",
         b"##", b"{", b"}", b"[", b"]", b"'", b"!", b"@", b"~", b"^", b"^+"]

def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 5000
    d = os.path.join(os.path.dirname(os.path.abspath(__file__)), "random")
    os.makedirs(d, exist_ok=True)
    rnd = random.Random(2659)
    for i in range(n):
        k = rnd.randint(1, 40)
        data = b"".join(rnd.choice(FRAGS) for _ in range(k))
        if rnd.random() < 0.5:
            data = b"---- MODULE M ----\n" + data
        with open(os.path.join(d, "r%05d.tla" % i), "wb") as f:
            f.write(data)

if __name__ == "__main__":
    main()
