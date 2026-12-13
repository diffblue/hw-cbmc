# IC3 SAT Backend Benchmark on HWMCC 2017

This report compares the `ictminisat`, `minisat2`, and `cadical` SAT
backends for `ebmc --ic3` on the full HWMCC 2017 single-track suite.

## Setup

- Suite: `HWMCC 2017 single track`
- Compiler: `clang++`
- Build cache: `ccache`
- Timeout: `60` seconds per benchmark/backend
- Parallel jobs: `8`
- Host: `Apple M2 Max, 12 cores, 64 GiB RAM, macOS 26.5.1`
- Build command: `make -C src -j10 CXX='ccache clang++' MINISAT2=$PWD/lib/cbmc/minisat-2.2.1 CADICAL=$PWD/lib/cbmc/cadical`
- Benchmark command: `BENCH_DIR=/tmp/hwmcc17 JOBS=8 benchmarking/compare_new_ic3_sat_solvers.sh 60`
- Expected labels: `benchmarking/hwmcc17_single_expected.csv`
- Raw results: `benchmarking/hwmcc17_single_new_ic3_sat_backends.csv`

## Key Findings

- `ictminisat` had the best known-label coverage at `117/166` correct solves (`minisat2`: `109`, `cadical`: `98`).
- `ictminisat` had the best PAR-2 score at `38.91` seconds. On the `106` cases solved correctly by both MiniSAT-based backends, `ictminisat` vs `minisat2` yielded a `1.26x` geomean speedup for `ictminisat`.
- Unique correct solves: `ictminisat`: `10`, `minisat2`: `0`, `cadical`: `1`.
- Only `ictminisat` restricts SAT decisions to latch and input variables; the other two backends branch on all variables. The comparison therefore measures the solver and this restriction together.
- `cadical` solved `-19` known-label cases versus `ictminisat`; its unique correct solve(s): `irstdme6`.
- Wrong decisive results observed: `0`.

## Recommendation

- Keep SAT-backend selection user-visible via `--ic3-sat-solver`.
- Based on HWMCC 2017 alone, `ictminisat` is the strongest default on solved-count grounds, and `ictminisat` is best on PAR-2.

## Corpus Summary

| total | expected proved | expected refuted | expected unknown |
| --- | --- | --- | --- |
| 300 | 111 | 55 | 134 |

## Overall Outcome Counts

| backend | proved | refuted | timeout | error | missing |
| --- | --- | --- | --- | --- | --- |
| ictminisat | 86 | 32 | 182 | 0 | 0 |
| minisat2 | 82 | 28 | 190 | 0 | 0 |
| cadical | 70 | 29 | 201 | 0 | 0 |

## Known-Label Accuracy

| backend | correct decisive | wrong decisive | unsolved known | known solved rate |
| --- | --- | --- | --- | --- |
| ictminisat | 117 | 0 | 49 | 70.5% |
| minisat2 | 109 | 0 | 57 | 65.7% |
| cadical | 98 | 0 | 68 | 59.0% |

## Unknown-Label Behavior

| backend | decisive on unknown | timeout unknown | error unknown |
| --- | --- | --- | --- |
| ictminisat | 1 | 133 | 0 |
| minisat2 | 1 | 133 | 0 |
| cadical | 1 | 133 | 0 |

## Runtime Summary

Correct decisive runtimes use the CSV's centisecond timing. PAR scores are
computed on the 166 known-label benchmarks with penalties
of `120` seconds for PAR-2 and
`600` seconds for PAR-10.

| backend | median s | geomean s | mean s | PAR-2 | PAR-10 |
| --- | --- | --- | --- | --- | --- |
| ictminisat | 0.15 | 0.32 | 4.95 | 38.91 | 180.60 |
| minisat2 | 0.15 | 0.27 | 2.88 | 43.10 | 207.92 |
| cadical | 0.18 | 0.28 | 3.11 | 50.99 | 247.62 |

## Unique Correct Solves

| backend | unique correct solves |
| --- | --- |
| ictminisat | 10 |
| minisat2 | 0 |
| cadical | 1 |

## Pairwise Shared Correct Solves

Geomean speedup is reported for the left backend over the right backend;
values above `1.00` favor the left backend.

| pair | shared correct | left wins | right wins | ties | geomean speedup |
| --- | --- | --- | --- | --- | --- |
| ictminisat vs minisat2 | 106 | 60 | 15 | 31 | 1.26 |
| ictminisat vs cadical | 94 | 68 | 3 | 23 | 1.94 |
| minisat2 vs cadical | 96 | 58 | 11 | 27 | 1.51 |

## Notable Benchmarks

| benchmark | expected | fastest backend | fastest time (s) | results | note |
| --- | --- | --- | --- | --- | --- |
| eijks444 | proved | ictminisat | 3.66 | ictminisat: proved@3.66s; minisat2: timeout@-s; cadical: timeout@-s | unique correct solve by ictminisat |
| 6s380b511 | refuted | ictminisat | 3.79 | ictminisat: refuted@3.79s; minisat2: timeout@-s; cadical: timeout@-s | unique correct solve by ictminisat |
| pdtswvtma6x4p1 | proved | ictminisat | 15.81 | ictminisat: proved@15.81s; minisat2: timeout@-s; cadical: timeout@-s | unique correct solve by ictminisat |
| intel056 | proved | ictminisat | 25.84 | ictminisat: proved@25.84s; minisat2: timeout@-s; cadical: timeout@-s | unique correct solve by ictminisat |
| nusmvtcasp3 | proved | ictminisat | 31.66 | ictminisat: proved@31.66s; minisat2: timeout@-s; cadical: timeout@-s | unique correct solve by ictminisat |
| beemadd4b1 | refuted | ictminisat | 39.88 | ictminisat: refuted@39.88s; minisat2: timeout@-s; cadical: timeout@-s | unique correct solve by ictminisat |
| 6s403rb1342 | proved | ictminisat | 40.47 | ictminisat: proved@40.47s; minisat2: timeout@-s; cadical: timeout@-s | unique correct solve by ictminisat |
| intel061 | proved | ictminisat | 40.69 | ictminisat: proved@40.69s; minisat2: timeout@-s; cadical: timeout@-s | unique correct solve by ictminisat |
| intel026 | proved | ictminisat | 46.05 | ictminisat: proved@46.05s; minisat2: timeout@-s; cadical: timeout@-s | unique correct solve by ictminisat |
| csmacdp2 | refuted | ictminisat | 49.58 | ictminisat: refuted@49.58s; minisat2: timeout@-s; cadical: timeout@-s | unique correct solve by ictminisat |
| irstdme6 | refuted | cadical | 22.18 | ictminisat: timeout@-s; minisat2: timeout@-s; cadical: refuted@22.18s | unique correct solve by cadical |
| 6s515rb1 | proved | ictminisat | 0.12 | ictminisat: proved@0.12s; minisat2: proved@0.27s; cadical: proved@3.75s | ictminisat faster than cadical by 31.25x |
| pj2016 | proved | ictminisat | 1.27 | ictminisat: proved@1.27s; minisat2: proved@2.34s; cadical: proved@28.51s | ictminisat faster than cadical by 22.45x |
| 6s276rb342 | proved | ictminisat | 1.90 | ictminisat: proved@1.90s; minisat2: proved@3.78s; cadical: proved@41.63s | ictminisat faster than cadical by 21.91x |
| texaspimainp01 | proved | ictminisat | 0.16 | ictminisat: proved@0.16s; minisat2: proved@0.32s; cadical: proved@2.78s | ictminisat faster than cadical by 17.38x |

## Sanity Checks

| backend | blank decisive seconds | nonblank nonsolved seconds |
| --- | --- | --- |
| ictminisat | 0 | 0 |
| minisat2 | 0 | 0 |
| cadical | 0 | 0 |
