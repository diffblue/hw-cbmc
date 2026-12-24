// Latch inference for a latch that only assigns a constant.
module main(input clk, input en);
  reg [3:0] q;
  always @(en)
    if(en) q = 0;
  p0: assert property (@(posedge clk) en |-> q == 0);
  p1: assert property (@(posedge clk) ##1 !en |-> q == $past(q));
endmodule
