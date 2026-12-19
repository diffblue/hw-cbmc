// `default_nettype none: no implicit net for a port connection (6.10,
// 22.8)
`default_nettype none
module sub(input wire a, output wire b);
  assign b = a;
endmodule
module m;
  wire x;
  sub s(.a(x), .b(q));
endmodule
