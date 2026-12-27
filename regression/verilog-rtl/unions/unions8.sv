module main(input [3:0] y);

  // An unpacked union whose widest member is a packed struct, which
  // is declared after a narrower member. The first member of a packed
  // struct is the most significant one (1800-2017 7.2.1).
  typedef struct packed { logic [3:0] hi; logic [3:0] lo; } pair_t;
  typedef union { logic [3:0] n; pair_t p; } us_t;

  us_t a, b, c, d;

  // union constructors
  always_comb a = '{ n: y };
  always_comb b = '{ p: '{ hi: 4'b1010, lo: y } };

  // member writes
  always_comb c.n = y;
  always_comb d.p = '{ hi: 4'b1010, lo: y };

  // Expected to pass.
  p0: assert final (a.n == y);
  p1: assert final (a.p.lo == y);
  p2: assert final (b.n == y);
  p3: assert final (b.p.lo == y);
  p4: assert final (b.p.hi == 4'b1010);
  p5: assert final (c.n == y);
  p6: assert final (c.p.lo == y);
  p7: assert final (d.n == y);
  p8: assert final (d.p == {4'b1010, y});

  // Expected to fail.
  n0: assert final (a.n == 0);
  n1: assert final (d.p.lo == 0);

endmodule
