module main(input clk, input rst, input a, input b);
  reg q;
  always @(posedge clk) q <= rst ? 1'b0 : a;
  // the disable condition around a temporal operator
  p1: assert property (@(posedge clk) disable iff (rst) a |=> q);
  p2: assert property (@(posedge clk) disable iff (1'b0) a |=> q);
  p3: assert property (@(posedge clk) disable iff (rst) q |-> s_eventually !q);
  p4: assert property (@(posedge clk) disable iff (rst) a |-> nexttime (q until !a));
  a1: assume property (@(posedge clk) disable iff (rst) a |=> !a);
endmodule
