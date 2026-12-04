module main(input clk, input i);

  reg [3:0] r;

  initial r = 0;

  // the input reaches r[2] after three clock cycles
  always @(posedge clk) r <= {r[2:0], i};

endmodule
