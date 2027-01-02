module main(input clk, input rst, input a, input b);
  reg q = 0;
  always @(posedge clk) q <= rst ? 1'b0 : q | a;  // falls only on rst
  c1: cover property (@(posedge clk) a ##[1:$] q);
  c2: cover property (@(posedge clk) q ##[1:$] !q);
  c3: cover sequence (@(posedge clk) disable iff (rst) !q ##[2:$] q);
  c4: cover sequence (@(posedge clk) disable iff (rst) q ##[0:$] !q);
  c5: cover property (@(posedge clk) a[->2] ##1 q);
  c6: cover sequence (@(posedge clk) disable iff (rst) q[*2:$] ##1 !q);
  c7: cover property (@(posedge clk) a[=2] ##1 b);
  c8: cover sequence (@(posedge clk) disable iff (rst) q ##1 !q[*1:$] ##1 q);
endmodule
