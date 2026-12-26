// A text macro with an empty list of formal arguments. The grammar in
// IEEE 1800-2023 22.5.1 requires at least one formal argument, but
// empty lists are commonly accepted by other tools and used in practice.
`define H() y data
`define G( ) z data
`define S () x
`define ONE(a) [a]
`H()
`H( )
`G()
`S
`ONE()
`ONE(`H())
