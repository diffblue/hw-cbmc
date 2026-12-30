// The latches read each other, which closes a combinational cycle
// when both are enabled.
module main(input clk, input e1, input e2);
  reg [1:0] q;
  always_latch if(e1) q[0] = ~q[1];
  always_latch if(e2) q[1] = q[0];
  n0: assert property (@(posedge clk) !(e1 && e2));
endmodule
