module main(input clk, input [3:0] a, input [7:0] b, input [7:0] c);

  // Reads of one member of a packed union after a write to another member
  // or to the whole union. The packed struct is the first member of the
  // union, and v[0] is the most significant element of the packed array
  // (1800-2017 7.2.1, 7.3.1, 7.4.1). The union is an element of an
  // unpacked array that is a member of an unpacked struct.
  typedef struct packed { logic [3:0] hi, lo; } s_t;
  typedef union packed { s_t s; logic [7:0] w; logic [0:1][3:0] v; } u_t;
  typedef struct { u_t p [0:1]; } t_t;
  t_t m0, m1, m2, m3;
  u_t x;
  logic [3:0] r0, r1, r2;
  logic [7:0] r3;

  always_comb begin
    // the whole element, then the vector
    m0.p[1] = b;
    r0 = m0.p[1].s.hi;
    m0.p[1].w = c;
    r1 = m0.p[1].s.hi;

    // the whole element, then an element of the packed array
    m1.p[1] = b;
    m1.p[1].v[1] = a;
    r2 = m1.p[1].s.lo;

    // the whole element, from a union, then an element of the packed array
    x.w = c;
    m2.p[1] = x;
    m2.p[1].v[0] = a;
    r3 = m2.p[1].w;

    // the packed array, then a member of the struct
    m3.p[1].v = b;
    m3.p[1].s.lo = a;
  end

  p0: assert property (@(posedge clk) r0 == b[7:4]);
  p1: assert property (@(posedge clk) r1 == c[7:4]);
  p2: assert property (@(posedge clk) m0.p[1].s.lo == c[3:0]);
  p3: assert property (@(posedge clk) r2 == a);
  p4: assert property (@(posedge clk) m1.p[1].w == {b[7:4], a});
  p5: assert property (@(posedge clk) r3 == {a, c[3:0]});
  p6: assert property (@(posedge clk) m2.p[1].s.hi == a);
  p7: assert property (@(posedge clk) m3.p[1].w == {b[7:4], a});
  p8: assert property (@(posedge clk) m3.p[1].v[0] == b[7:4]);
  p9: assert property (@(posedge clk) m3.p[1].s.hi == a);

endmodule
