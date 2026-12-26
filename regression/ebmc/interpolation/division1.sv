module main(input clk);

  reg [3:0] x = 0;

  always @(posedge clk)
    x <= x + 1;

  // x is at most 15, hence x / 3 is at most 5
  p1: assert property (x / 3 < 6);

endmodule
