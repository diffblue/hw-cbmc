module main(input [3:0] a, input signed [1:0] s);

  // The negative values of the index s lie outside of the range [3:0].
  wire y = a[s];

  logic [3:0] v;

  always_comb begin
    v = 4'b0000;
    v[s] = 1'b1;
  end

  // A read with an index outside of the range yields x (1800-2017 11.5.1).
  p0: assert final (s != -2 || y == a[2]);

  // A write with an index outside of the range does nothing.
  p1: assert final (s >= 0 || v == 4'b0000);

  // in range
  p2: assert final (s != 1 || (y == a[1] && v == 4'b0010));

endmodule
