module main(input clk, input i);
  reg r = 0;

  always @(posedge clk) r <= i;

  // unsupported by joint induction
  a1: assume property (@(posedge clk) i |=> !i);
  p1: assert property (@(posedge clk) r == 0);
endmodule
