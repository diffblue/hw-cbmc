module main(input clk, input [3:0] a, input [11:0] b);

  // A packed struct in a packed union in a packed struct in a packed
  // union, which is an element of an unpacked array in an unpacked struct
  // that is an element of an unpacked array in an unpacked struct
  // (1800-2017 7.2, 7.3.1, 7.4).
  typedef struct packed { logic [3:0] hi, lo; } s_t;
  typedef union packed { logic [7:0] w; s_t s; } u_t;
  typedef struct packed { logic [3:0] tag; u_t u; } t_t;
  typedef union packed { logic [11:0] raw; t_t t; } v_t;
  typedef struct { v_t p [0:1]; } inner_t;
  typedef struct { inner_t q [0:1]; } outer_t;
  outer_t m;

  always_comb begin
    m.q[1].p[0] = b;
    m.q[1].p[0].t.u.s.hi = a;
  end

  // t.u.s.hi is bits [7:4] of the outer union
  p0: assert property (@(posedge clk) m.q[1].p[0].t.u.s.hi == a);
  p1: assert property (@(posedge clk)
    m.q[1].p[0].raw == {b[11:8], a, b[3:0]});
  p2: assert property (@(posedge clk) m.q[1].p[0].t.u.w == {a, b[3:0]});
  p3: assert property (@(posedge clk) m.q[1].p[0].t.tag == b[11:8]);
  p4: assert property (@(posedge clk) m.q[1].p[0].raw[3:0] == a);

endmodule
