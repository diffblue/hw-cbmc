module main(input logic [7:0] x);

  // All members of a packed union share the bits of the union, starting
  // from the LSB (1800-2023 7.3.1). The first member of a packed struct
  // holds the most significant bits (1800-2023 7.2.1).
  typedef struct packed { logic [3:0] hi; logic [3:0] lo; } pair_t;

  // the struct is the first member
  typedef union packed { pair_t p; logic [7:0] v; } struct_first_t;

  // the vector is the first member
  typedef union packed { logic [7:0] v; pair_t p; } vector_first_t;

  wire struct_first_t a = '{ v: x ^ 8'hff };
  wire struct_first_t b = '{ p: '{ hi: x[3:0], lo: x[7:4] } };
  wire vector_first_t c = '{ v: x ^ 8'hff };
  wire vector_first_t d = '{ p: '{ hi: x[3:0], lo: x[7:4] } };

  p0: assert property (a.v == (x ^ 8'hff));
  p1: assert property (a.p.hi == ~x[7:4] && a.p.lo == ~x[3:0]);
  p2: assert property (a[7:4] == ~x[7:4] && a == (x ^ 8'hff));
  p3: assert property (b.v == {x[3:0], x[7:4]});
  p4: assert property (b.p.hi == x[3:0] && b.p.lo == x[7:4]);
  p5: assert property (b == {x[3:0], x[7:4]});
  p6: assert property (c.v == (x ^ 8'hff));
  p7: assert property (c.p.hi == ~x[7:4] && c.p.lo == ~x[3:0]);
  p8: assert property (c == (x ^ 8'hff));
  p9: assert property (d.v == {x[3:0], x[7:4]});
  p10: assert property (d.p.hi == x[3:0] && d == {x[3:0], x[7:4]});

  // a constant
  wire struct_first_t e = '{ v: 8'h12 };
  p11: assert property (e.p.hi == 1 && e.p.lo == 2);

endmodule
