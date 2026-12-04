module main(input clk);

  reg [3:0] r;

  initial r = 0;

  // r stays 0
  always @(posedge clk) r <= {r[2:0], 1'b0};

endmodule
