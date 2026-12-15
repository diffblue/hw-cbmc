module main(input [3:0] a, input [3:0] b);

  // An unpacked array with a descending range: element w[0] is stored
  // last. A select with a constant index has a constant internal index.
  wire [3:0] w [1:0];

  assign w[0] = ~a;
  assign w[1] = ~b;

  p0: assert final (w[0] == ~a && w[1] == ~b);

endmodule
