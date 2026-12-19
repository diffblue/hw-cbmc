// Backslash-newline in macro text (22.5.1): replaced by a newline in the
// expansion; tokens after a multi-line expansion keep their source line
`define TWO a \
b
`define THREE(x) x \
  + x \
  + x
module continuation;
  wire w = `TWO; wire v = `__LINE__;
  wire u = `THREE(1) + `__LINE__;
  wire t = `__LINE__;
// multi-line expansions on consecutive lines and twice on one line
`TWO
`TWO `TWO `__LINE__
`__LINE__
// in a string literal, the backslash and the newline are omitted
`define STR "ab\
cd"
  initial $display(`STR, `__LINE__);
// a `" region becomes a string literal: the same
`define QSTR(x) `"x\
-x`"
  initial $display(`QSTR(y), `__LINE__);
// in a `""" region, only the backslash is omitted
`define TSTR(x) `"""x\
x`"""
  initial $display(`TSTR(z), `__LINE__);
// a backslash-newline after an escaped identifier continues the text
`define ESC \esc\
 q
  wire `ESC;
// a // comment that ends with a backslash continues the text
`define CMT first // comment \
  second
  wire `CMT;
// empty continuation lines
`define GAP \
\
  g
  wire `GAP = `__LINE__;
endmodule
