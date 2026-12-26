module main(input clk, input [3:0] a);

  // Writes of values with x and z to members of a packed union that is
  // an element of an unpacked array that is a member of an unpacked
  // struct (1800-2017 6.3.1, 7.3.1, 7.4).
  typedef struct packed { logic [3:0] hi, lo; } s_t;
  typedef union packed { logic [7:0] w; s_t s; } u_t;
  typedef struct { u_t p [0:1]; logic z; } t_t;
  t_t m;

  always_comb begin
    m.z = 0;
    m.p[0] = 0;
    m.p[1] = 0;
    m.p[1].s.hi = 4'bxz01;
    m.p[0].w = 8'b1010xxxx;
    m.p[0].s.lo = a;
  end

  // the bits that are neither x nor z
  p0: assert property (@(posedge clk) m.p[0].s.lo == a);
  p1: assert property (@(posedge clk) m.p[0].s.hi == 4'b1010);
  p2: assert property (@(posedge clk) m.p[0].w == {4'b1010, a});
  p3: assert property (@(posedge clk) m.p[1].s.lo == 0);
  p4: assert property (@(posedge clk) m.p[1].w[5:4] == 2'b01);
  p5: assert property (@(posedge clk) m.p[0].s.lo == 0);

endmodule
