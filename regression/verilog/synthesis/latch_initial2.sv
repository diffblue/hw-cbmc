module main(input clk, input en, input [3:0] d);
  reg [3:0] q;
  always @(en or d) if(en) q = d;
  initial p0: assert property (@(posedge clk) !en |-> q == 0);
  initial n0: assert property (@(posedge clk) q == 0);
endmodule
