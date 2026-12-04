module main(input clk, input i);
  reg r = 0;

  always @(posedge clk) r <= i;

  // supported assumption: the step must use it
  a1: assume property (@(posedge clk) i == 0);
  p1: assert property (@(posedge clk) r == 0);
endmodule
