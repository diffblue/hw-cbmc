// `line sets the line number and file name of the following line
// (1800-2017 22.12), which affects `__LINE__ and `__FILE__ (22.13).
// The message of $info has the file name and line number of the parser
// (1800-2017 20.10).
module main;
  initial $info("%0d %s", `__LINE__, `__FILE__);
`line 100 "orig.v" 0
  initial $info("%0d %s", `__LINE__, `__FILE__);
endmodule
