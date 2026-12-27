module main(input clk, input [7:0] y);

  localparam N = 2;

  // 1800-2017 16.9.2: the upper bound must not be below the lower bound
  p0: assert property (@(posedge clk) y[*N+1:N]);

endmodule
