// Two slices of one variable, latched in separate processes. A process
// reads the current value of a slice that another process assigns.
module main(input clk, input en, input d);
  reg [1:0] q;
  always_latch if(en) q[0] = d;
  always_latch if(en) q[1] = q[0];
  p0: assert property (@(posedge clk) en |-> q[1] == q[0]);
  p1: assert property (@(posedge clk) en |-> q[0] == d);
  p2: assert property (@(posedge clk) ##1 !en |-> q == $past(q));
  n0: assert property (@(posedge clk) q[1] == q[0]);
endmodule
