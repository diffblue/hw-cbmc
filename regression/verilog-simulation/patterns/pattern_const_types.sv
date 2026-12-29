// Constant patterns are compared at the common type of the pattern and the
// matched value, as in a plain case statement (12.5, 12.6); a conditional
// expression with an unknown predicate combines its branches (11.4.11).
module top;
  typedef struct packed { bit signed [7:0] a; bit signed [7:0] b; } ps;
  typedef struct { byte a; bit [7:0] b; } us;
  byte b = -1;
  bit signed [7:0] s = -1;
  bit [7:0] w = 8'hff;
  logic [7:0] lx = 'x;
  int i = -1;
  ps p = '{-1, -1};
  us u = '{-1, 8'hff};
  real re = 3.0;
  logic a = 1'bx;
  bit t = 1, f = 0;
  bit [3:0] v = 3;
  bit [3:0] n = 9;

  initial begin
    // negative constants
    $display("byte %b %b", b == -1, b matches -1 ? 1'b1 : 1'b0);
    case (s) matches
      -1: $display("case -1");
      default: $display("wrong");
    endcase
    if (b matches 255) $display("wrong"); else $display("255 is not -1");
    if (i matches 4'sb1111) $display("narrow signed pattern");
    else $display("wrong");
    // an unsigned operand makes the comparison unsigned, as in `case`
    if (w matches -1) $display("wrong"); else $display("unsigned value");
    if (w matches 4'shf) $display("wrong"); else $display("zero-extended");
    if (b matches 32'hffff_ffff) $display("wrong");
    else $display("unsigned pattern");
    // fill literals take the width of the value
    if (w matches '1) $display("fill 1"); else $display("wrong");
    if (lx matches 'x) $display("fill x"); else $display("wrong");
    // members of structures
    if (p matches '{-1, -1}) $display("packed"); else $display("wrong");
    if (p matches '{b: -1, a: .*}) $display("named"); else $display("wrong");
    if (p matches '{'1, -2}) $display("wrong"); else $display("no match");
    if (u matches '{-1, '1}) $display("unpacked"); else $display("wrong");
    if (u matches '{-1, 4'shf}) $display("wrong");
    else $display("member zero-extended");
    if (re matches 3) $display("real"); else $display("wrong");
    // unknown predicates
    $display("c1: %b", a ? 4'b1100 : 4'b1010);
    $display("c2: %b", a &&& t ? 4'b1100 : 4'b1010);
    $display("c3: %b", t &&& a ? 4'b1100 : 4'b1010);
    $display("c4: %b", a &&& f ? 4'b1100 : 4'b1010);
    $display("c5: %b", v matches .n &&& a ? 4'b1100 : 4'b1010);
    $display("c6: %b", a &&& v matches .n ? n : 4'b0001);
    $display("c7: %b", a &&& v matches 4 ? 4'b1100 : 4'b1010);
    if (t &&& a) $display("wrong"); else $display("if x is false");
    case (v) matches
      .m &&& a: $display("wrong");
      default: $display("filter x is false");
    endcase
    // the pattern identifiers are not visible in the false branch
    $display("c8: %0d", v matches .n &&& n == 4 ? n : n);
    $display("c9: %b", v matches .n &&& a ? n : n);
  end
endmodule
