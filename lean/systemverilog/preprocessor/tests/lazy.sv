// Actual arguments and defaults are expanded only when they are
// substituted into the macro text (22.5.1), so an argument whose formal is
// not used is never expanded.
`define H(a) x
`define G(a=`NOPE) y
`define K(a, b) a
module lazy;
  wire `H(`NOPE);
  wire `G();
  wire `K(k, `NOPE);
// pasting: an argument is expanded before it is pasted (both EBMC and
// this preprocessor), so `P(`A) gives foo_x, not `A_x
`define A foo
`define A_x bar
`define P(a) a``_x
  wire `P(`A);
// a macro usage in an argument is not a recursive use (22.5.1)
`define TOP(a,b) a + b
  wire t = `TOP( `TOP(b,1), `TOP(42,a) );
// an argument used twice is expanded once; both copies are the same
`define TWICE(a) a a
`define CNT `__LINE__
  wire `TWICE(`CNT);
endmodule
