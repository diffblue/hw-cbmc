// a macro inside <...>
`define NAME include_file
`include <`NAME.vh>

module main;
  initial $display("line %0d", `__LINE__);
endmodule
