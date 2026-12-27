module main(input [7:0] t, output [7:0] out);

  // w[1] depends on a single bit of w[0], through negy
  wire [7:0] w[0:1];
  assign w[0] = t;
  wire negy = w[0][7];
  assign w[1] = negy ? w[0] + 1 : w[0] - 1;
  assign out = w[1];

  p0: assert property (out == (t[7] ? t + 8'd1 : t - 8'd1));

  // fails: the branches swapped
  n0: assert property (out == (t[7] ? t - 8'd1 : t + 8'd1));

endmodule
