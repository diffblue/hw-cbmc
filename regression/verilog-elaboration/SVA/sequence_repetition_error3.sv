module main(input clk, input [7:0] y);

  localparam N = 2;

  // 1800-2017 16.9.2: the bounds must be constant
  p0: assert property (@(posedge clk) y[*1:y]);

endmodule
