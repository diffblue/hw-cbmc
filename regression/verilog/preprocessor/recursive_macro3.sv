// recursion via the argument of another macro
`define F(a) a
`define G(y) `F(`G(y))
`G(x)
