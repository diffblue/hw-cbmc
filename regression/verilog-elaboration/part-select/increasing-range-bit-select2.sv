module main(input [0:3] a, input s);

  // An increasing range: a[0] is the most significant bit.
  // The index is a one-bit variable.
  wire y = a[s];

  logic [0:3] v;

  always_comb begin
    v = 4'b0000;
    v[s] = 1'b1;
  end

  p0: assert final (y == (s ? a[1] : a[0]));
  p1: assert final (v == (s ? 4'b0100 : 4'b1000));

endmodule
