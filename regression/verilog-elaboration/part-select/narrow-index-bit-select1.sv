module main(input [7:4] a, input [1:0] s);

  // Every value of the index s lies outside of the range [7:4].
  wire y = a[s];

  logic [7:4] v;

  always_comb begin
    v = 4'b0000;
    v[s] = 1'b1;
  end

  // A read with an index outside of the range yields x (1800-2017 11.5.1).
  p0: assert final (s != 0 || y == a[4]);

  // A write with an index outside of the range does nothing.
  p1: assert final (v == 4'b0000);

endmodule
