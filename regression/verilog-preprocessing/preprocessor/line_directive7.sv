// macros in the arguments of `line are expanded
`define NUMBER 100
`define NAME(which) `"which.v`"
`define ARGUMENTS(n) n``0 `NAME(two) 0

module main;
`line `NUMBER `NAME(one) 0
  initial $display("%0d %s", `__LINE__, `__FILE__);
`line `ARGUMENTS(20) // comment
  initial $display("%0d %s", `__LINE__, `__FILE__);
`line `__LINE__ `__FILE__ 0
  initial $display("%0d %s", `__LINE__, `__FILE__);
endmodule
