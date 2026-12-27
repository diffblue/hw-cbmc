// Two type parameter values that are different structures with the same
// name (typedefs of two modules, with members of typedefs of a parameter):
// the specializations of `leaf` with them are different (6.22.1, 23.10).
module leaf #(parameter type T = logic) (input T d, output T q);
  assign q = d;
endmodule
module mid #(parameter type T = logic) (input T d, output T q);
  leaf #(.T(T)) u (.d, .q);
endmodule
module a #(parameter int unsigned W = 1) (input [2*W-1:0] i, output [2*W-1:0] o);
  typedef logic [W-1:0] w_t;
  typedef struct packed { w_t x; w_t y; } s_t;
  s_t p, q;
  assign p = i;
  assign o = q;
  mid #(.T(s_t)) m (.d(p), .q(q));
endmodule
module top;
  logic [3:0] o2;
  logic [5:0] o3;
  a #(.W(2)) a2 (.i(4'b1001), .o(o2));
  a #(.W(3)) a3 (.i(6'b101110), .o(o3));
  initial #1 $display("%b %b %0d %0d", o2, o3, $bits(a2.m.u.d), $bits(a3.m.u.d));
endmodule
