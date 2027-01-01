module main(input clk, input rst);

  reg x;
  initial x = 0;

  always_ff @(posedge clk)
    if(rst)
      x <= 0;
    else
      x <= 1;

  // once out of reset, the design is never reset again
  p0: assert property (@(posedge clk) !(x && rst));

endmodule
