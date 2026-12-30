module main(input clk, input i, input [3:0] j);
  wire one = 1;
  wire [3:0] c, d;
  assign c[1:0] = 2;
  assign c[3:2] = {one, 1'b0};
  // not constant
  assign d[1:0] = 2;
  assign d[3:2] = j[3:2];

  sequence s(local input logic v); (i == v)[*2]; endsequence
  sequence t(local input logic [3:0] v); ##[1:2] v == 10; endsequence

  m1: assume property (@(posedge clk) s(one));
  p1: assert property (@(posedge clk) i);
  p2: assert property (@(posedge clk) t(c));
  p3: assert property (@(posedge clk) t(d));
endmodule
