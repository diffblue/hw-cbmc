module main(input signed [7:0] a, b);

  // Slices of a wire, defined by sums, differences and negations of
  // signed operands that are wider than the slice. The netlist converter
  // pushes the typecast to the narrower type of the slice into the
  // operation.
  wire [11:0] out;
  assign out[3:0] = a + b;
  assign out[7:4] = a - b;
  assign out[11:8] = -a;

  // the same, from the low bits of the operands
  p0: assert final (out[3:0] == a[3:0] + b[3:0]);
  p1: assert final (out[7:4] == a[3:0] - b[3:0]);
  p2: assert final (out[11:8] == -a[3:0]);

  // these do not hold
  n0: assert final (out[3:0] == a[3:0] - b[3:0]);
  n1: assert final (out[11:8] == a[3:0]);

endmodule
