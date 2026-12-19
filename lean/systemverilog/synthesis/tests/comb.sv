// Combinational operators (11.4) at their annotated widths and signedness.
module comb(input logic [7:0] a, b, input logic signed [7:0] sa, sb,
            input logic [2:0] s, input logic c,
            output logic [8:0] sum, output logic [7:0] diff, prod,
            output logic signed [7:0] sshr, output logic [7:0] shl, shr,
            output logic lt, slt, eq, red_and, red_or, red_xor,
            output logic [15:0] cat, output logic [7:0] sel, output logic [3:0] part,
            output logic [7:0] dv, md, output logic [9:0] ext);
  assign sum = a + b;            // 9-bit context: carry kept
  assign diff = a - b;
  assign prod = a * b;
  assign sshr = sa >>> s;
  assign shl = a << s;
  assign shr = a >> b;
  assign lt = a < b;
  assign slt = sa < sb;
  assign eq = a == b;
  assign red_and = &a;
  assign red_or = |a;
  assign red_xor = ^a;
  assign cat = {a[3:0], {2{b[1:0]}}, 4'h5};
  assign sel = c ? a : ~b;
  assign part = a[s +: 4];
  assign dv = a / b;
  assign md = a % b;
  assign ext = sa;               // sign extension of a signed operand
endmodule
