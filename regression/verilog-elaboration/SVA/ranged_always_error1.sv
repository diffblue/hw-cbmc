module main(input clk, input [7:0] y);

  localparam N = 2;

  // 1800-2017 16.12.11: the bounds must not be negative
  p0: assert property (@(posedge clk) always [N-3:2] y);

endmodule
