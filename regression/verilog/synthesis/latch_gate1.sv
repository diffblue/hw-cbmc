// A gate drives a bit that the latch does not assign. The bit is
// not held, and does not constrain the inputs of the gate.
module main(input clk, input en, input d, input a, input b);
  logic [1:0] q;
  and g(q[0], a, b);
  always @(en or d) if(en) q[1] = d;
  n0: assert property (@(posedge clk) ##1 a && b |-> $past(a && b));
  p0: assert property (@(posedge clk) q[0] == (a && b));
endmodule
