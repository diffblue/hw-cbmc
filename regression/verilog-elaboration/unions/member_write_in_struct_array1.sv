module main(input clk, input [3:0] a);

  // A packed union that is an element of an unpacked array that is a
  // member of an unpacked struct (1800-2017 7.2, 7.3.1, 7.4).
  typedef struct packed { logic [3:0] hi, lo; } s_t;
  typedef union packed { logic [7:0] w; s_t s; } u_t;
  typedef struct { u_t p [0:1]; logic z; } t_t;
  t_t m;

  always_comb begin
    m.z = 0;
    m.p[0] = 0;
    m.p[1] = 0;
    m.p[1].s.hi = a;
  end

  // s.hi is bits [7:4] of the union
  p0: assert property (@(posedge clk) m.p[1].s.hi == a);
  p1: assert property (@(posedge clk) m.p[1].w == {a, 4'b0000});
  p2: assert property (@(posedge clk) m.p[1].s.lo == 4'b0000);
  p3: assert property (@(posedge clk) m.p[1].s.lo == a);

endmodule
