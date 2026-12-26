module main(input clk, input [7:0] b);

  // Writes of x and z to a single-bit member of an unpacked union that is
  // a member of an unpacked struct (m0), or an element of an unpacked
  // array in an unpacked struct (m1). The members are modelled
  // two-valued: x is stored as 0 and z as 1, as for a vector member.
  typedef union { logic [7:0] w; logic c; } u_t;
  typedef struct { u_t u; logic z; } m0_t;
  typedef struct { u_t p [0:1]; } m1_t;
  m0_t m0x, m0z;
  m1_t m1x, m1z;

  always_comb begin
    m0x.z = 0;
    m0x.u.w = b;
    m0x.u.c = 1'bx;
    m0z.z = 0;
    m0z.u.w = b;
    m0z.u.c = 1'bz;
    m1x.p[1].w = b;
    m1x.p[1].c = 1'bx;
    m1z.p[1].w = b;
    m1z.p[1].c = 1'bz;
  end

  p0: assert property (@(posedge clk) m0x.u.c == 0);
  p1: assert property (@(posedge clk) m0z.u.c == 1);
  p2: assert property (@(posedge clk) m1x.p[1].c == 0);
  p3: assert property (@(posedge clk) m1z.p[1].c == 1);

  // the other bits of the union keep their value
  p4: assert property (@(posedge clk) m0x.u.w == {b[7:1], 1'b0});
  p5: assert property (@(posedge clk) m0z.u.w == {b[7:1], 1'b1});
  p6: assert property (@(posedge clk) m1x.p[1].w == {b[7:1], 1'b0});
  p7: assert property (@(posedge clk) m1z.p[1].w == {b[7:1], 1'b1});

  // fails
  p8: assert property (@(posedge clk) m0x.u.w == b);

endmodule
