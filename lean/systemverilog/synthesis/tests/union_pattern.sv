// Assignment patterns (10.9.2) of packed unions: the members share the
// bits from the LSB (7.3.1), so the member set last by the pattern gives
// the value (before, the members were concatenated: an internal error).
typedef struct packed { logic [3:0] hi; logic [3:0] lo; } pair_t;
typedef union packed { pair_t p; logic [7:0] v; byte unsigned b; } u_t;
typedef struct packed { logic f; u_t u; logic [2:0] g; } s_t;
typedef union soft packed { logic [7:0] w; logic [3:0] n; } su_t;
typedef union packed { logic [6:0] field1; logic [6:0] field2; } u7_t;
module union_pattern(input logic [7:0] x, output u_t o1, o2, o3, o4, o5,
                     output s_t o6, o7, output su_t o8, output u7_t o9);
  parameter u_t P = '{ p: '{ hi: 4'ha, lo: 4'h5 } };
  localparam s_t Q = '{ f: 1, u: '{ v: 8'h3c }, g: 3'd5 };
  assign o1 = '{ p: '{ x[3:0], x[7:4] } };
  assign o2 = '{ default: x };
  assign o3 = '{ x, ~x, 8'h0f };
  assign o4 = P;
  always_comb o5 = '{ v: x ^ 8'hff };
  assign o6 = Q;
  always_comb o7 = '{ f: x[0], u: '{ b: x }, g: x[3:1] };
  // a soft union: the narrower member n overrides the low bits of w
  assign o8 = '{ w: x, n: 4'h0 };
  assign o9 = '{ field2: 9, field1: x[6:0] };
endmodule
