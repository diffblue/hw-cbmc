// Port connections whose types are compatible with the port types
// (23.3.2.3, 23.3.2.4, 23.3.3, 6.22): packed and integral types are
// converted, unpacked arrays have the same number of elements and
// equivalent element types, `ref` ports and implicit connections have
// equivalent types; checked with slang.
typedef struct packed { logic [3:0] a; logic [3:0] b; } ps_t;
typedef struct { int a; } us_t;
typedef enum logic [1:0] { A, B } e_t;

module arr_out #(parameter int N = 2) (output logic [7:0] o [N]);
  for (genvar i = 0; i < N; i++) assign o[i] = 8'(i);
endmodule

module conv(output real r, output int i, output ps_t p, output e_t e,
            inout wire [7:0] w, ref ps_t q);
  assign r = 1.5;
  assign i = 2;
  assign p = '0;
  assign e = B;
endmodule

module unp(output us_t s, output int o [0:2], inout wire [7:0] w [2],
           ref logic [7:0] r [2]);
  assign s = '{a: 1};
  assign o = '{1, 2, 3};
endmodule

module impl(input logic clk, input wire [7:0] a, output logic [7:0] b,
            inout wire [7:0] c);
  always_ff @(posedge clk) b <= a;
endmodule

module nonansi(.a({x, y}), b);
  output [3:0] x;
  output [3:0] y;
  input b;
  assign x = 0;
  assign y = 0;
endmodule

class base_c; endclass
class derived_c extends base_c; endclass
module cls(output derived_c h);
  initial h = new;
endmodule

module top(inout wire [7:0] c);
  // a range with another direction and offset, and the specialization's
  // number of elements
  logic [7:0] x2 [3:2];
  logic [7:0] x3 [0:2];
  logic [7:0] x4 [2][2];
  arr_out a1(.o(x2));
  arr_out #(.N(3)) a2(x3);
  arr_out a3(.o(x4[1]));
  // integral and real types are converted
  int r; real i; logic [7:0] p; logic [1:0] e; wire [7:0] w; ps_t q;
  conv c1(.r(r), .i(i), .p(p), .e(e), .w, .q);
  us_t s; int o [2:0]; wire [7:0] wu [2]; logic [7:0] ru [1:2];
  unp u1(.s, .o, .w(wu), .r(ru));
  logic clk; wire [7:0] a; logic [7:0] b;
  impl i1(.*);
  wire [7:0] n;
  nonansi n1(n, 1'b0);
  base_c h;
  cls k1(.h(h));
endmodule
