#!/usr/bin/env python3
"""Derive the ground truth of the calibration set C for a node without an
open cell library; fit.py then fits the node's cost table on it, as for a
measured library.

- Area is interpolated geometrically in the node size between the two
  measured libraries that bracket the node:
      a(x) = a1^(1-t) * a2^t,  t = log(n1/x) / log(n1/n2).
  For 5nm and 3nm, which only predictive libraries bracket, it is the
  asap7 area times TSMC's published density figures.
- Delays and energies are those of an anchor library times published
  scaling factors: DeepScaleTool's from nangate45, TSMC's from asap7.
- Leakage is unknown (leakage per um2 differs by orders of magnitude
  between libraries) and written as zero, which fastppa reports as
  unknown.

See PROCESS_NODES.md for the sources and RESULTS.md for the check of
both methods against measured libraries.

Usage: derive.py <dir with gt_C_<platform>.tsv> <node> <out.tsv>
"""

import math
import sys

# DeepScaleTool (Sarangi and Baas, ISCAS 2021), spreadsheet of 03/02/2021:
# area, delay and energy relative to the tool's reference node.
DEEPSCALETOOL = {
    "130nm": (8.3, 1.96, 2.52),
    "90nm": (3.94, 1.31, 1.51),
    "65nm": (2.04, 1.0, 1.0),
    "45nm": (1.0, 0.81, 0.63),
    "28nm": (0.35, 0.67, 0.37),
    "14nm": (0.08, 0.60, 0.19),
    "7nm": (0.011, 0.53, 0.11),
}

# TSMC N7 -> N5: 1.8x logic density, +15% speed, -30% power;
# N5 -> N3: 1.6x logic density, +10-15% speed, -25-30% power.
TSMC_FROM_7NM = {
    "5nm": (1 / 1.8, 1 / 1.15, 0.70),
    "3nm": (1 / 1.8 / 1.6, 1 / 1.15 / 1.125, 0.70 * 0.725),
}

# measured libraries that bracket a node, with their node sizes in nm
BRACKETS = {
    "90nm": (("sky130hd", 130), ("nangate45", 45)),
    "65nm": (("sky130hd", 130), ("nangate45", 45)),
    "28nm": (("nangate45", 45), ("asap7", 7)),
    "14nm": (("nangate45", 45), ("asap7", 7)),
}


def factors(node):
    """(anchor, area, delay, energy factors) from the anchor to node."""
    if node in TSMC_FROM_7NM:
        return ("asap7",) + TSMC_FROM_7NM[node]
    a, d, e = DEEPSCALETOOL[node]
    a0, d0, e0 = DEEPSCALETOOL["45nm"]
    return ("nangate45", a / a0, d / d0, e / e0)


def load(gt_dir, platform):
    rows = {}
    for line in open(f"{gt_dir}/gt_C_{platform}.tsv"):
        r = line.rstrip("\n").split("\t")
        if r[1] == "ok":
            rows[r[0]] = r
    return rows


def main():
    gt_dir, node, out_file = sys.argv[1:4]
    anchor, fa, fd, fe = factors(node)
    base = load(gt_dir, anchor)
    if node in BRACKETS:
        (p1, n1), (p2, n2) = BRACKETS[node]
        g1, g2 = load(gt_dir, p1), load(gt_dir, p2)
        t = math.log(n1 / float(node[:-2])) / math.log(n1 / n2)

        def area(name):
            a1, a2 = float(g1[name][2]), float(g2[name][2])
            return a1 ** (1 - t) * a2 ** t
        names = sorted(set(base) & set(g1) & set(g2))
    else:
        def area(name):
            return float(base[name][2]) * fa
        names = sorted(base)

    with open(out_file, "w") as out:
        for name in names:
            r = list(base[name])
            r[2] = f"{area(name):.6g}"
            r[3] = f"{float(r[3]) * fd:.6g}"
            r[6] = f"{float(r[6]) * fe:.6g}"
            r[7] = f"{float(r[7]) * fe:.6g}"
            r[8] = "0"
            out.write("\t".join(r) + "\n")


if __name__ == "__main__":
    main()
