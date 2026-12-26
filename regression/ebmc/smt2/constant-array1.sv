// A constant array must not reach a QF_AUFBV solver as a quantifier.
module main(input bit clk, input logic [1:0] i);
  supply0 [7:0] m [0:3];
  p0: assert property (@(posedge clk) m[i] == 8'h00);
endmodule
