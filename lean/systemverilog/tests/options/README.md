# Command-line option tests

`tests/run.sh` runs `svtype` on `top.sv` with include directories,
macro definitions and parameter overrides, and checks the resulting
declarations. `inc/w.svh` is found through `-I`/`+incdir+` and defines `W`
unless `-D W=...` was given.
`nodefault.sv` is a top-level module whose parameter has no default
value: it is accepted with `-P N=6` and rejected without it (6.20.2).
