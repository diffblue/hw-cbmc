module main;

  typedef logic [1:0][1:0] t_t;

  // nested and typed assignment patterns with x/z (1800-2017 10.9.1)
  localparam logic [1:0][1:0][1:0] P =
    '{t_t'{2'bx0, 2'b01}, t_t'{2'b11, 2'b10}};

  p1: assert final (P === 8'bx0011110);

endmodule
