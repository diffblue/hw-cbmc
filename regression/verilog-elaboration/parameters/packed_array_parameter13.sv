module main;

  // An assignment pattern with x/z (1800-2017 10.9.1) as the value of a
  // packed array parameter; see packed_array_parameter11.
  localparam logic [1:0][3:0] P = '{4'hx, 4'h1};

  p1: assert final (P === 8'hx1);

endmodule
