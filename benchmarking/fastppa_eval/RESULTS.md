# Results

Protocol: `PROTOCOL.md`. Raw data: `results/` (ground truth in `gt/`,
estimates in `est/`, full reports with every excluded design in
`reports/`).

- Models: `pr1927` is the estimator of PR #1927 (at d81cdd01); `graph` is
  the word-level estimator and `netlist` is `fastppa --netlist`, both at
  44d1ca8a, the commit at which they were frozen before the first run on
  E3.
- Ground truth G1: Yosys 0.68 + ABC and OpenSTA from
  `openroad/orfs@sha256:13f2e9da79b0`, with the libraries of
  `platforms.sh`. Energies are per cycle of a 50 ns clock: clock energy
  with constant inputs, data energy per unit of input toggle rate.
- The clock energies of the tables for E3, E1 and the other cell
  libraries below were measured with the inputs at activity 0 and duty
  0.5, where OpenSTA gives NanGate45's flip-flops half of their clock-pin
  energy: it weighs each state-dependent power table by the product of
  the duties of the pins in its condition, as if Q and QN were
  independent. `gt_flow.sh` now takes the clock energy from runs in which
  every register holds 0, and holds 1 (`hold_power.tcl`), and the tables
  are refitted. With the current model, the clock energy on E1 has a bias
  of 1.06 and a median error of 1.01x with NanGate45 (before: 0.74 and
  1.43x). Area, delay, data energy and leakage are not affected.
- The error of an estimate is max(r, 1/r), r = estimate / truth.
  "bias" is the geometric mean of r; "w2" is the share of designs with an
  error of at most 2x.

## E3 (held out; NanGate45)

93 LogikBench designs; 58 are handled by all three models and the
ground-truth flow.

| Quantity | Model | bias | median error | p90 error | w2 | Spearman |
|---|---|---|---|---|---|---|
| Area | pr1927 | 3.54 | 3.21x | 6.21x | 19% | 0.95 |
| | graph | 2.28 | 2.25x | 2.87x | 38% | 0.97 |
| | netlist | 0.51 | 1.60x | 6.44x | 60% | 0.94 |
| Delay | pr1927 | 0.98 | 1.61x | 2.66x | 74% | 0.84 |
| | graph | 0.94 | 1.27x | 2.39x | 84% | 0.87 |
| | netlist | 0.23 | 4.01x | 9.01x | 3% | 0.84 |
| Clock energy (31 designs with registers) | pr1927 | 40.4 | 35.7x | | 0% | 0.89 |
| | graph | 0.80 | 1.53x | | 97% | 0.99 |
| Data energy | pr1927 | 238 | 204x | | 0% | 0.88 |
| | graph | 1.25 | 1.77x | | 62% | 0.92 |
| Leakage | pr1927 | 16.3 | 15.5x | | 0% | 0.95 |
| | graph | 2.40 | 2.35x | | 33% | 0.97 |

Against LogikBench's published results (G2) on 54 of these designs, graph
has a median area error of 1.96x and a median delay error (1/fmax) of
1.26x; pr1927 2.90x and 1.67x.

By group, the graph area bias is 2.70 (epfl, 16 designs), 2.10 (iscas85,
11), 1.89 (iscas89, 28) and 7.35 (koios, 3).

## E1 (NanGate45; in sample for the rules of 6e0f3857)

157 designs, 130 compared. The rules for aligned selects, shifts by
multiples and conditional writes were found by looking at E1 results.

| Quantity | Model | bias | median error | w2 | Spearman |
|---|---|---|---|---|---|
| Area | pr1927 | 2.96 | 2.50x | 43% | 0.82 |
| | graph | 1.74 | 1.41x | 72% | 0.95 |
| | netlist | 1.06 | 1.34x | 84% | 0.92 |
| Delay | pr1927 | 1.32 | 1.78x | 55% | 0.75 |
| | graph | 0.89 | 1.66x | 66% | 0.77 |
| | netlist | 0.28 | 2.54x | 36% | 0.59 |
| Clock energy (57 designs) | graph | 0.75 | 1.42x | 98% | 0.99 |
| Data energy | graph | 1.55 | 1.76x | 61% | 0.90 |
| Leakage | graph | 1.75 | 1.41x | 72% | 0.95 |

## E1 with the other cell libraries (graph)

Each library's table was fitted on that library's calibration designs
only.

| Library | Area median / w2 | Delay median / w2 | Clock energy median | Data energy median | Leakage median |
|---|---|---|---|---|---|
| gf180 | 1.35x / 72% | 1.57x / 66% | 1.01x | 1.84x | 1.39x |
| sky130 | 1.44x / 68% | 1.78x / 56% | 1.11x | 1.86x | 1.55x |
| ihp-sg13g2 | 1.40x / 72% | 1.68x / 65% | 1.11x | 1.86x | 1.50x |
| nangate45 | 1.41x / 72% | 1.66x / 66% | 1.42x | 1.76x | 1.41x |
| asap7 | 1.43x / 68% | 1.80x / 58% | 1.07x | 1.67x | 1.47x |
| gt2n | 1.44x / 69% | 1.72x / 60% | 1.00x | 1.65x | 1.80x |

## Derived tables

A derivation can be checked by deriving a table for a library that is
measured, without using that library, and comparing the estimates with
synthesis to that library. On E1 (graph), bias (geometric mean of
estimate / synthesis):

| Target | Derived from | Area, interpolated | Area, DeepScaleTool | Delay, DeepScaleTool | Delay, interpolated | Clock energy | Data energy |
|---|---|---|---|---|---|---|---|
| nangate45 | sky130 (and asap7 for interpolation) | 2.06 | 1.10 | 1.71 | 2.13 | 1.55 | 1.15 |
| asap7 | nangate45 (and gt2n for interpolation) | 2.34 | 0.22 | 0.98 | 0.66 | 1.04 | 1.27 |
| nangate45, measured table | | 1.72 | | 0.92 | | 1.06 | 1.50 |
| asap7, measured table | | 1.78 | | 1.06 | | 1.05 | 1.46 |

Relative to the measured tables, interpolated areas are 1.20x and 1.31x,
while areas scaled with DeepScaleTool are 0.64x and 0.12x; delays scaled
with DeepScaleTool are 1.86x and 0.93x, interpolated delays 2.32x and
0.63x. `derive.py` therefore interpolates areas, and scales delays and
energies (clock energy within 1.5x, data energy within 1.3x). Leakage
scaled like area was off by factors of 6 (asap7) to 10^5 (sky130, from
nangate45), and is left unknown.

## E2 (regression/fastppa; in sample for pr1927)

26 of 28 designs (two synthesize to no cells).

| Quantity | Model | median error | w2 |
|---|---|---|---|
| Area | pr1927 | 1.32x | 88% |
| | graph | 1.34x | 85% |
| | netlist | 1.31x | 96% |
| Delay | pr1927 | 1.22x | 92% |
| | graph | 1.16x | 81% |
| Data energy | pr1927 | 76.3x | 0% |
| | graph | 1.41x | 77% |

## `--netlist` after E3 (in sample; NanGate45)

`--netlist` was changed after it had been run on E1 and E3, so these
results are in sample. They are over the designs that `--netlist` and the
ground-truth flow handle: 60 of E3 and 138 of E1.

- before: the model above, at f4a46365;
- instance inputs: the inputs of instantiated modules stand for what they
  are connected to (the ISCAS89 flip-flops are instances);
- delay fit: the delay per level of AND gates is the geometric mean of
  delay / levels on C, without division and remainder (15.2 ps instead of
  5.5 ps for NanGate45);
- vector connections: inputs of instances of several bits, and inputs
  connected to constants, are connected as well (38 of the 278 designs
  of the manifest change).

| Set | Quantity | Version | bias | median error | p90 error | w2 | Spearman |
|---|---|---|---|---|---|---|---|
| E3 | Area | before | 0.53 | 1.60x | 6.39x | 62% | 0.94 |
| | | instance inputs | 0.94 | 1.23x | 1.72x | 95% | 0.98 |
| | | vector connections | 0.93 | 1.23x | 1.67x | 95% | 0.98 |
| E1 | Area | before | 1.04 | 1.34x | 3.06x | 84% | 0.92 |
| | | instance inputs | 1.25 | 1.33x | 2.26x | 87% | 0.96 |
| | | vector connections | 1.22 | 1.33x | 2.20x | 88% | 0.96 |
| E3 | Delay | before | 0.23 | 4.06x | 12.35x | 3% | 0.85 |
| | | instance inputs | 0.26 | 3.60x | 10.43x | 3% | 0.84 |
| | | delay fit | 0.62 | 1.46x | 4.11x | 75% | 0.88 |
| | | vector connections | 0.61 | 1.46x | 4.57x | 75% | 0.88 |
| E1 | Delay | before | 0.27 | 2.60x | 17.73x | 36% | 0.58 |
| | | instance inputs | 0.32 | 2.46x | 11.34x | 38% | 0.67 |
| | | delay fit | 0.81 | 1.68x | 7.36x | 62% | 0.65 |
| | | vector connections | 0.74 | 1.67x | 7.53x | 63% | 0.60 |

Balancing the AIG before measuring its depth (trees of AND gates and of
XOR gates, with a delay per level refitted on C) was tried as well. It
fits C better (median error 1.43x instead of 1.71x), and improves delay
on E3 (median 1.27x, 82% within 2x), but makes it worse on E1 (median
1.94x, 52% within 2x), which has more arithmetic: after balancing, the
fitted delay per level is that of logic rather than of carry chains.
It is not included.

## Rocket core (PrimeTime, post-route, NanGate45)

From `benchmarking/rocket_core/compare_primetime.py`:

| Quantity | PrimeTime | graph | ratio |
|---|---|---|---|
| Cell area | 42,015 µm² | 49,951 µm² | 1.19 |
| Critical path | 2.989 ns | 3.774 ns | 1.26 |

PrimeTime reports 151.4 mW with SAIF activity at an unknown clock
frequency, so power is not compared.
