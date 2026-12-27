module main(input clk, input [7:0] y);

  localparam N = 2;

  // 1800-2017 16.9.2: the number must not be negative
  p0: assert property (@(posedge clk) y[*N-3]);

endmodule
