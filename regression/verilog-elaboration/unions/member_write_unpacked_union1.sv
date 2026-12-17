module main(input clk, input [3:0] a, input [7:0] b);

  // Writes to members of unpacked unions (1800-2017 7.3) whose first
  // member is as wide as the union. The unions are a member of an
  // unpacked struct (m0), and elements of an unpacked array that is a
  // member of an unpacked struct (m1, m2, m3).
  typedef struct packed { logic [3:0] hi, lo; } s_t;
  typedef struct { logic [3:0] hi, lo; } t_t;
  typedef union { logic [7:0] w; s_t s; t_t t; logic [3:0] n; } u_t;
  typedef struct { u_t u; logic z; } m0_t;
  typedef struct { u_t p [0:1]; } m_t;
  m0_t m0;
  m_t m1, m2, m3, m4;

  always_comb begin
    // a member of a packed struct
    m0.z = 0;
    m0.u.w = b;
    m0.u.s.hi = a;

    // a member of an unpacked struct
    m1.p[1].w = b;
    m1.p[1].t.hi = a;

    // a member that is narrower than the union
    m2.p[1].w = b;
    m2.p[1].n = a;

    // all of these
    m3.p[1].w = b;
    m3.p[1].n = a;
    m3.p[1].s.hi = ~a;
    m3.p[1].t.lo[0] = b[0];

    // a narrow member, with x
    m4.p[1].w = b;
    m4.p[1].n = 4'b10x1;
  end

  // the first member of a struct is the most significant
  p0: assert property (@(posedge clk) m0.u.s.hi == a);
  p1: assert property (@(posedge clk) m0.u.w == {a, b[3:0]});
  p2: assert property (@(posedge clk) m1.p[1].t.hi == a);
  p3: assert property (@(posedge clk) m1.p[1].w == {a, b[3:0]});
  p4: assert property (@(posedge clk) m1.p[1].s.lo == b[3:0]);

  // the narrow member is the low bits of the union
  p5: assert property (@(posedge clk) m2.p[1].n == a);
  p6: assert property (@(posedge clk) m2.p[1].w == {b[7:4], a});

  p7: assert property (@(posedge clk) m3.p[1].w == {~a, a[3:1], b[0]});
  p8: assert property (@(posedge clk) m3.p[1].n == {a[3:1], b[0]});

  p9: assert property (@(posedge clk) m4.p[1].w[7:4] == b[7:4]);
  p10: assert property (@(posedge clk) m4.p[1].w[3] == 1 && m4.p[1].w[0] == 1);
  p11: assert property (@(posedge clk) m2.p[1].w == b);

endmodule
