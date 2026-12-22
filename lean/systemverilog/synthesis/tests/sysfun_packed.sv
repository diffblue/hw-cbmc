// The array query functions (20.7) on a packed array of packed structures
// (the structure is one more packed dimension, [7:0], 7.2.1), $bits of a
// type (20.6.2), $countones of an aggregate (20.9), and casts and
// $signed/$unsigned (6.24.1, 20.5) in contexts wider than the operand
// (11.6.1, 11.8.2).
typedef struct packed { logic [2:0] x; logic [4:0] y; } ps_t;
module sysfun_packed(input logic [7:0] a, input logic signed [3:0] s,
    output logic [7:0] o1, o2, o3, o4, o5, o6, o7, o8, output logic c1, c2);
  ps_t [1:0] pa;
  assign pa = {a, ~a};
  assign o1 = $bits(ps_t);          // 8
  assign o2 = $size(pa);            // 2
  assign o3 = $dimensions(pa);      // 2
  assign o4 = $left(pa, 2);         // 7
  assign o5 = 8'($countones(pa));   // 8
  assign o6 = signed'(s);           // sign extended
  assign o7 = $unsigned(s) >> 1;    // zero extended, then shifted
  assign o8 = $high(pa[0]);         // 7
  assign c1 = $signed(s) < 0;       // signed comparison
  assign c2 = $unsigned(s) < 0;     // unsigned comparison: 0
endmodule
