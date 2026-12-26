module main(input clk);

  // --initial-zero: reals are 0.0, unions take the value of their
  // first member, and enums that of their base type (1800-2017 Table 7-1)
  real r;
  shortreal sr;
  typedef union { int i; bit [63:0] w; } u_t;
  u_t u;
  typedef enum bit [3:0] { A = 3, B = 0 } e_t;
  e_t e;

  initial p1: assert property (r == 0.0);
  initial p2: assert property (sr == 0.0);
  initial p3: assert property (u.w == 0);
  initial p4: assert property (e == B);

endmodule
