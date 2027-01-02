module main(input clk, input a);

  reg b = 0;

  always @(posedge clk) b <= a;

  // b is the previous value of the input a, hence a && !b
  // cannot hold forever
  p0: assert property (s_eventually !(a && !b));

endmodule
