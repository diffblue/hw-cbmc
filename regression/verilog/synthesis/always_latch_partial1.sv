// A latch for one bit of q, and combinational logic for the others.
module main(input clk, input e, input b, input [1:0] c);
  logic [2:0] q;
  always_latch if(e) q[0] = b;
  always_comb q[2:1] = c;
  p0: assert property (@(posedge clk) q[2:1] == c);
  n0: assert property (@(posedge clk) q[2:1] != 0);
endmodule
