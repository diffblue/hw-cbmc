`default_nettype wire

module sub(output wire o);
  // o is not driven
endmodule

`default_nettype tri1

module m1(output wire y);
  // imp is an implicit net (1800-2017 6.10) of the default net type,
  // tri1 (1800-2017 22.8), and has no driver
  sub u(.o(imp));
  assign y = imp;
endmodule

`default_nettype tri0

module main(input clk, input a);
  wire y1;
  m1 u1(.y(y1));
  // imp0 is an implicit net of type tri0 without a driver
  sub u2(.o(imp0));

  // undriven tri0 and tri1 nets read their pull value (1800-2017 6.6.5)
  p0: assert property (@(posedge clk) y1 == 1'b1);
  p1: assert property (@(posedge clk) imp0 == 1'b0);
  p2: assert property (@(posedge clk) a == 1'b1);
endmodule

`default_nettype wire
