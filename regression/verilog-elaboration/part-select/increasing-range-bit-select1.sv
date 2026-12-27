module main(input [0:3] a);

  // An increasing range: a[0] is the most significant bit.
  wire x, y;

  // The index is a genvar.
  genvar g;
  for (g = 0; g < 1; g = g + 1) begin : b
    assign x = a[g];
  end

  // The index is a one-bit parameter.
  localparam [0:0] c = 0;
  assign y = a[c];

  p0: assert final (x == a[0]);
  p1: assert final (y == a[0]);

endmodule
