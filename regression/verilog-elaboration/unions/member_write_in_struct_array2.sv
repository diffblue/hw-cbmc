module main(input clk, input [7:0] a);

  // A part-select of one view of a packed union after writes to the
  // members of the other view, in an element of an unpacked array that is
  // a member of an unpacked struct (1800-2017 7.3.1, 7.4, 11.5.1).
  typedef struct packed { logic [3:0] hi, lo; } s_t;
  typedef union packed { logic [7:0] w; s_t s; } u_t;
  typedef struct { u_t p [0:3]; logic z; } t_t;
  t_t m;
  logic [3:0] r;

  always_comb begin
    m.z = 0;
    m.p[0] = 0;
    m.p[1] = 0;
    m.p[2] = 0;
    m.p[3] = 0;
    m.p[2].s.hi = a[7:4];
    m.p[2].s.lo = a[3:0];
    r = m.p[2].w[7:4];
  end

  // w[7:4] is s.hi and w[3:0] is s.lo
  p0: assert property (@(posedge clk) r == a[7:4]);
  p1: assert property (@(posedge clk) m.p[2].w[3:0] == a[3:0]);
  p2: assert property (@(posedge clk) r == a[3:0]);

endmodule
