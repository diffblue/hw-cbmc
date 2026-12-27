// `default_nettype none: no implicit net for the left-hand side of a
// continuous assignment (6.10, 22.8)
`default_nettype none
module m(input wire a);
  assign z = a;
endmodule
