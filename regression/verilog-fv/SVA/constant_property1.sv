module main(input clk, input a);

  parameter P = 3;

  // constant and true
  initial assert (1);
  initial p0: assert (P == 3 && 4'd10 > 9);
  p1: assert property (@(posedge clk) 1);
  p2: assert property (@(posedge clk) disable iff (a) P == 3);

  // constant, but not a tautology
  p3: assert property (@(posedge clk) P == 4);

  // not constant
  reg q = 1;
  always @(posedge clk) q <= q;
  p4: assert property (@(posedge clk) q);
  p5: assert property (@(posedge clk) a);

endmodule
