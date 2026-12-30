// Parts of the variable q0 are assigned with a variable index, and the
// latch holds the value of the other parts.
module main(input clk, input e0, input [1:0] s, input b);
  logic [3:0] q0;
  always @(e0 or s or b) if(e0) begin q0[s] = b; q0[2] = s[0]; end
  p1: assert property (@(posedge clk) q0[1:0] != 1);
endmodule
