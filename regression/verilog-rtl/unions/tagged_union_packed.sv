// The tag of a packed tagged union (7.3.2) is not synthesized
module main(input [7:0] a, output [7:0] b);
  typedef union tagged packed { bit [7:0] A; bit [7:0] B; } u_t;
  u_t u;
  always_comb u.B = a;
  assign b = u.B;
endmodule
