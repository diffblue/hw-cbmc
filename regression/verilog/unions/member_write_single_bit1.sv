module main(input clk, input c, input [1:0] i);

  // Writes to single-bit members of packed unions that are elements of an
  // unpacked array that is a member of an unpacked struct, or of an
  // unpacked array with a variable index (1800-2017 7.3.1).
  typedef union packed { logic x; bit y; } b_t;
  typedef struct { b_t p [0:1]; logic z; } n_t;
  n_t n;
  b_t q [0:3];

  always_comb begin
    n.z = 0;
    n.p[0].x = !c;
    n.p[1].y = c;
    q[0] = 0;
    q[1] = 0;
    q[2] = 0;
    q[3] = 0;
    q[i].y = 1;
  end

  p0: assert property (@(posedge clk) n.p[0].y == !c && n.p[1].x == c);
  p1: assert property (@(posedge clk) q[i].x == 1);

  // fails
  n0: assert property (@(posedge clk) n.p[1].x == !c);

endmodule
