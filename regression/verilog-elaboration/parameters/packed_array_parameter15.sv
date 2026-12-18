module main;

  // x/z that does not reach the value is fine
  localparam logic [1:0][3:0] P =
    '{(4'hx === 4'hx) ? 4'h2 : 4'hx, 4'h1};
  localparam logic [1:0][3:0] Q = '{0: 4'h1, default: 4'h2};

  p1: assert final (P == 8'h21);
  p2: assert final (Q == 8'h21);
  p3: assert final (P == Q + 1);

endmodule
