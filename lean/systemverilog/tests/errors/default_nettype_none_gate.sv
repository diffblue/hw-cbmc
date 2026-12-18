// with `default_nettype none, an undeclared terminal of a gate is an
// error, not an implicit net (6.10, 22.8)
`default_nettype none
module m(input logic a, output wire y);
  and g(y, typo, a);
endmodule
