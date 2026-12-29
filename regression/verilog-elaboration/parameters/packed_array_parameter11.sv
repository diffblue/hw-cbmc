module main;

  // The elements of a packed array are modelled with two values; a value
  // with x/z would lose these.
  parameter logic [1:0][3:0] P = 8'hx1;

  p1: assert final (P === 8'hx1);

endmodule
