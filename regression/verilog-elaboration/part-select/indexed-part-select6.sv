module main(input [8:0] i);

  logic [7:0] v;

  always_comb begin
    v = 8'b0;
    v[i +: 2] = 2'b11;
  end

  // A write with an index outside of the range does nothing; the
  // index has more bits than the vector.
  p0: assert final (i < 8 || v == 8'b0);

endmodule
