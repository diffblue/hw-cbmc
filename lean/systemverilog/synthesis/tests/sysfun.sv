// System functions in synthesizable code: $clog2 (20.8.1), $bits (20.6.2),
// $signed and $unsigned (20.5), $countones, $onehot, $onehot0 and
// $isunknown (20.9), and the array query functions (20.7) on packed and
// unpacked dimensions.
module sysfun #(parameter int N = 13)
  (input logic [7:0] a, input logic signed [3:0] s,
   output logic [7:0] cl, output logic [7:0] bt, output logic [7:0] se,
   output logic [7:0] us, output logic [3:0] co, output logic oh, oh0, unk,
   output logic [7:0] q0, q1, q2, q3, q4, q5, q6, q7, q8, q9);
  logic [5:2] p [7:0][0:2];
  assign cl = 8'($clog2(N)) + 8'($clog2(1)) + 8'($clog2(256));  // 4 + 0 + 8
  assign bt = 8'($bits(p)) + 8'($bits(a[3:0]));                 // 96 + 4
  assign se = $signed(s);       // sign extended to 8 bits
  assign us = $unsigned(s);     // zero extended
  assign co = $countones(a);
  assign oh = $onehot(a);
  assign oh0 = $onehot0(a);
  assign unk = $isunknown(a);   // 0 in a 2-state netlist
  assign q0 = $dimensions(p);   // 3
  assign q1 = $size(p);         // 8
  assign q2 = $left(p, 2);      // 0
  assign q3 = $right(p, 2);     // 2
  assign q4 = $high(p, 3);      // 5
  assign q5 = $low(p, 3);       // 2
  assign q6 = $increment(p, 1); // 1 ([7:0])
  assign q7 = $increment(p, 2); // -1 ([0:2])
  assign q8 = $unpacked_dimensions(p); // 2
  assign q9 = $size(a);         // 8
endmodule
