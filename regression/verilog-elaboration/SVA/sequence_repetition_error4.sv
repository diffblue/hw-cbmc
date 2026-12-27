module main(input clk, input [7:0] y);

  localparam logic [3:0] N = 4'b001x;

  // 1800-2017 16.9.2: the bounds must be integers
  p0: assert property (@(posedge clk) y[->1:N]);

endmodule
