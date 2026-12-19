// The assertions in the source are carried over by the Lean front end.
module main(input clk);
  reg [3:0] x;
  initial x = 0;
  always @(posedge clk) x <= x + 1;
  p0: assert property (@(posedge clk) x != 5);
endmodule
