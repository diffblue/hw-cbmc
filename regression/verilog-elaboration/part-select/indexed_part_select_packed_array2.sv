module main(input [4:0][7:0] a, input [1:0] i);

  // An indexed part-select of a packed array selects elements, and its
  // base need not be constant (1800-2017 7.4.6, 11.5.1).
  wire [1:0][7:0] w = a[i +: 2];
  p0: assert final (w[0] == a[i] && w[1] == a[i + 1]);

  wire [1:0][7:0] v = a[i + 1 -: 2];
  p1: assert final (v == w);

endmodule
