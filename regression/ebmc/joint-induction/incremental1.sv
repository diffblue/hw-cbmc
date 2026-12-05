module main(input clk);
  reg [3:0] c = 0;

  always @(posedge clk) c <= (c == 4) ? 0 : c + 1;

  // All true, but none is 1-inductive. Each counterexample to induction
  // violates exactly one of them, so the step takes 8 iterations.
  p8: assert property (@(posedge clk) c != 8);
  p9: assert property (@(posedge clk) c != 9);
  p10: assert property (@(posedge clk) c != 10);
  p11: assert property (@(posedge clk) c != 11);
  p12: assert property (@(posedge clk) c != 12);
  p13: assert property (@(posedge clk) c != 13);
  p14: assert property (@(posedge clk) c != 14);
  p15: assert property (@(posedge clk) c != 15);
endmodule
