// A use of a macro in an actual argument of the same macro is
// not recursive, as the argument is not part of the macro's text.
`define F(x) (x)
`define G(y) `F(y)
`define H(y) `F(y+1)
// the same macro twice
`F(1) `F(2)
// in an argument of the same macro
`F(`F(3))
// forwarded via another macro
`G(`G(4))
`H(`H(5))
