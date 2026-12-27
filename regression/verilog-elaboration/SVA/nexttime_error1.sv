module main(input clk, input [7:0] y);

  localparam N = 2;

  // 1800-2017 16.12.10: the index must not be negative
  p0: assert property (@(posedge clk) nexttime[N-3] y);

endmodule
