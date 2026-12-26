module main(input clk, input [3:0] a, input [7:0] b);

  // Two unpacked structs in an unpacked union that share a common initial
  // sequence, the member tag (1800-2017 7.3).
  typedef struct { logic [3:0] tag; logic [7:0] x; } s1_t;
  typedef struct { logic [3:0] tag; logic [1:0] y; } s2_t;
  typedef union { s1_t s1; s2_t s2; } u_t;
  u_t u;

  always_comb u.s1 = '{a, b};

  // the common initial part may be read through either member
  p0: assert property (@(posedge clk) u.s2.tag == a);
  p1: assert property (@(posedge clk) u.s1.tag == a);
  p2: assert property (@(posedge clk) u.s1.x == 0);

endmodule
