// The file name of `include is given by a text macro
// (1800-2017 22.5.1).
`define NAME(which) `"include_via_define1_``which``.svh`"
`define A `NAME(a)
`define INC(F) `include F

module main;
  // with an argument, and nested
  `include `A // comment
  `INC(`NAME(b))
  initial $display("line", `__LINE__);
endmodule
