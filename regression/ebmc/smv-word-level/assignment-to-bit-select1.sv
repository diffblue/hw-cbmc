module main(input clk, input i, input d);

  reg [0:0] v;

  // i == 0 writes the bit; i == 1 is out of range
  always @(posedge clk)
    v[i] <= d;

endmodule
