// --show-parse of the optional ranges of the LTL operators (16.12.11,
// 16.12.13); checked by tests/run.sh against sva_ranges.expected
module sva_ranges(input logic clk, a, b);
  p1: assert property (@(posedge clk) a |-> s_eventually [1:3] b);
  p2: assert property (@(posedge clk) a |-> always [2:$] b);
  p3: assert property (@(posedge clk) a |=> eventually [0:2] b);
  p4: assert property (@(posedge clk) always b);
  p5: assert property (@(posedge clk) a |-> s_always [1:1] b);
endmodule
