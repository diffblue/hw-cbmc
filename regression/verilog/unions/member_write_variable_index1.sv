module main(
  input clk,
  input [3:0] a,
  input [7:0] b,
  input [7:0] c,
  input i);

  // A write to a member of a packed union that is an element of an
  // unpacked array, with a variable index (1800-2017 7.3.1, 7.4). The
  // array is a member of an unpacked struct (m.p), or a variable (q).
  typedef struct packed { logic [3:0] hi, lo; } s_t;
  typedef union packed { logic [7:0] w; s_t s; } u_t;
  typedef struct { u_t p [0:1]; logic z; } t_t;
  t_t m;
  u_t q [0:1];

  always_comb begin
    m.z = 0;
    m.p[0] = b;
    m.p[1] = c;
    m.p[i].s.hi = a;
    q[0] = b;
    q[1] = c;
    q[i].s.hi = a;
  end

  // s.hi is bits [7:4] of the union
  p0: assert property (@(posedge clk) m.p[i].s.hi == a);
  p1: assert property (@(posedge clk)
    m.p[i].w == {a, i ? c[3:0] : b[3:0]});
  p2: assert property (@(posedge clk) m.p[!i].w == (i ? b : c));
  p3: assert property (@(posedge clk) q[i].s.hi == a);
  p4: assert property (@(posedge clk) q[i].w == {a, i ? c[3:0] : b[3:0]});
  p5: assert property (@(posedge clk) q[!i].w == (i ? b : c));
  // s.lo is not written
  p6: assert property (@(posedge clk) m.p[i].s.lo == a);

endmodule
