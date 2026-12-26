module main(input [0:0][0:0] a);

  wire [0:0][0:0] b = a[0];

  p0: assert property (a == b);

endmodule
