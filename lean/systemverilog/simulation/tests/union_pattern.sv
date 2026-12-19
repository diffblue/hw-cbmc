// Assignment patterns (10.9.2) of packed unions: the members share the
// bits from the LSB (7.3.1), so the member set last by the pattern gives
// the value.  Before, the members were concatenated as for a structure.
typedef struct packed { logic [3:0] hi; logic [3:0] lo; } pair_t;
typedef union packed { pair_t p; logic [7:0] v; byte unsigned b; } u_t;
typedef struct packed { logic f; u_t u; logic [2:0] g; } s_t;
typedef union soft packed { logic [7:0] w; logic [3:0] n; } su_t;
typedef union packed { logic [6:0] field1; logic [6:0] field2; } u7_t;
module top;
  parameter u_t P = '{ p: '{ hi: 4'ha, lo: 4'h5 } };
  localparam s_t Q = '{ f: 1, u: '{ v: 8'h3c }, g: 3'd5 };
  localparam u7_t R = '{ field1: 3 };
  logic [7:0] x;
  u_t o1, o2, o3, o5;
  s_t o7;
  su_t o8;
  wire u7_t a = '{ field1: 3 };
  wire u7_t e = '{ field2: 9, field1: 4 };
  assign o1 = '{ p: '{ x[3:0], x[7:4] } };
  assign o2 = '{ default: x };
  assign o3 = '{ x, ~x, 8'h0f };
  always_comb o5 = '{ v: x ^ 8'hff };
  always_comb o7 = '{ f: x[0], u: '{ b: x }, g: x[3:1] };
  // a soft union: the narrower member n overrides the low bits of w
  assign o8 = '{ w: x, n: 4'h0 };
  initial begin
    x = 8'h12;
    #1 $display("%h %h %h %h %h %h %h %h", o1, o2, o3, o5, o7, o8, a, e);
    $display("%h %h %h %h", P, Q, R, R.field2);
    x = 8'hc7;
    #1 $display("%h %h %h %h %h %h %h %h", o1, o2, o3, o5, o7, o8, a, e);
  end
endmodule
