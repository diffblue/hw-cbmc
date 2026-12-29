module main;

  // The type of a select is two-valued, and hence there is no value for a
  // bit that is x.
  localparam [7:0] P = 8'bxxxx0101;

  p0: assert final (P[4] == 0);

endmodule
