// Latch inference for a latch that assigns a constant on some path.
module main(input clk, input en, input r, input [3:0] d);
  reg [3:0] q;
  always @(en or r or d)
    if(r) q = 0; else if(en) q = d;
  p0: assert property (@(posedge clk) r |-> q == 0);
  p1: assert property (@(posedge clk) !r && en |-> q == d);
  p2: assert property (@(posedge clk) ##1 (!r && !en) |-> q == $past(q));
  n0: assert property (@(posedge clk) q == 0);
endmodule
