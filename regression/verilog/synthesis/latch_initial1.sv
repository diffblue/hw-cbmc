// The initial value of a latch is its value before the latch is enabled.
module main(input clk, input en, input [3:0] d);
  reg [3:0] q = 3;
  always @(en or d) if(en) q = d;
  initial p0: assert property (@(posedge clk) !en |-> q == 3);
  initial n0: assert property (@(posedge clk) q == 3);
endmodule
