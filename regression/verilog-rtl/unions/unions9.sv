module main;

  typedef struct packed {
    logic [3:0] hi;
    logic [3:0] lo;
  } pair_t;

  typedef union {
    logic [3:0] n;
    logic [15:0] w;
  } u_t;

  typedef union {
    logic b;
    pair_t p;
  } ub_t;

  u_t u;
  ub_t ux;

  always_comb u = '{ n: 4'b1x0z };
  always_comb ux = '{ b: 1'bx };

  // the bval of the constructor operand must not leak into the upper bits
  p0: assert final (u.w[15:4] == 0);
  p1: assert final (ux.p.lo[1] == 0);

  // aval of 4'b1x0z is 4'b1001, bval is 4'b0101
  n0: assert final (u.w[7:4] == 4'b0101 && u.w[15:8] == 0);

endmodule
