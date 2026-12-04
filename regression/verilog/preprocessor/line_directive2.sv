// `line and `include (1800-2017 22.12, 22.13): include files are found
// in the directory of the file, irrespective of the file name given
// by `line, and `line in an include file applies to that file only.
// `line in an inactive branch has no effect.
module main;
`line 10 "elsewhere/orig.v" 0
`include "line_directive2.vh"
  p2: assert final (`__LINE__ == 11);
  p3: assert final (`__FILE__ == "elsewhere/orig.v");
`ifdef NOT_DEFINED
`line 50 "inactive.v" 0
`endif
  p4: assert final (`__LINE__ == 16);
endmodule
