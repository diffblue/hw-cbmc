// `line sets the line number and file name of the following line
// (1800-2017 22.12), which affects `__LINE__ and `__FILE__ (22.13)
module main;
  logic l1 = 0;
`line 100 "orig.v" 0
  logic l2 = 0;
  p0: assert final (`__LINE__ == 101);
  p1: assert final (`__FILE__ == "orig.v");
  assign l1 = 1, l2 = 1;
endmodule
