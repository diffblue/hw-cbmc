// 1800-2023 22.5.1: a macro must not expand into itself, indirectly
`define A `B
`define B `A
`A
