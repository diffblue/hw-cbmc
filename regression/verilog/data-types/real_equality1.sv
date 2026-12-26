module main(input clk, input in);
  // Equality of reals is not equality of the bits, e.g., for -0.0.
  real z;
  always_comb z = in ? -0.0 : 0.0;
  shortreal s;
  always_comb s = z;

  p0: assert property (@(posedge clk) z == 0.0);
  p1: assert property (@(posedge clk) -z == z && !(-z != z));
  p2: assert property (@(posedge clk) s == 0.0);
  p3: assert property (@(posedge clk) 0.0 == -0.0);
  // An assignment retains the sign.
  p4: assert property (@(posedge clk) ($realtobits(z) == 0) == !in);
endmodule
