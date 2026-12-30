module main(input clk, input [1:0] a);

  // The bits of element 0 of an unpacked array of nets are assigned one
  // by one, and element 1 reads element 0 as a whole.
  wire [1:0] w[1:0];

  assign w[0][0] = a[0];
  assign w[0][1] = a[1];
  assign w[1][0] = |w[0];

  reg r = 0;

  always @(posedge clk) r <= w[1][0];

  // fails after one cycle with a != 0
  p0: assert property (r == 0);

endmodule
