// Line numbers after string literals that are continued on the next line
// (1800-2017 5.9): in code, in a macro argument, and in macro text. The
// message of $info has the line number of the parser (1800-2017 20.10),
// and `__LINE__ is the line number of the preprocessor.
`define m(a, b) a
module main;
  initial $info("%0d", `__LINE__);
  initial $display("a \
b");
  initial $info("%0d", `__LINE__);
  initial $display(`m("c \
d,e", 1));
  initial $info("%0d", `__LINE__);
`define s "g \
h"
  initial $display(`s);
  initial $info("%0d", `__LINE__);
endmodule
