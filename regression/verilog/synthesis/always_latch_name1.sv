// The auxiliary variable that holds the previous value of a latch must
// not clash with a variable of the design, e.g. an escaped identifier.
module main(input clk, input en, input [3:0] d);
  reg [3:0] q;
  wire [3:0] \q::previous = 4'd5;
  always_latch if(en) q = d;
  p0: assert property (@(posedge clk) en |-> q == d);
  p1: assert property (@(posedge clk) \q::previous == 4'd5);
endmodule
