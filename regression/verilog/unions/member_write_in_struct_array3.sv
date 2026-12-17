module main(input clk, input [7:0] a, input [7:0] b);

  // A chain of writes to the member hi, to a bit of it, and to a bit of
  // the other view of a packed union that is an element of an unpacked
  // array that is a member of an unpacked struct (1800-2017 7.2, 7.3.1,
  // 7.4).
  typedef struct packed { logic [3:0] hi, lo; } s_t;
  typedef union packed { logic [7:0] w; s_t s; } u_t;
  typedef struct { u_t p [0:2]; logic z; } t_t;
  t_t m;

  always_comb begin
    m.z = 0;
    m.p[0] = 0;
    m.p[2] = 0;
    m.p[1].w = b;
    m.p[1].s.hi = a[7:4];
    m.p[1].w[5] = a[1];
    m.p[1].s.hi[2] = a[2];
  end

  // all writes are to bits [7:4]
  p0: assert property (@(posedge clk) m.p[1].w[3:0] == b[3:0]);
  p1: assert property (@(posedge clk)
    m.p[1].w[7:4] == {a[7], a[2], a[1], a[4]});
  p2: assert property (@(posedge clk) m.p[1].w[7:4] == b[7:4]);

endmodule
