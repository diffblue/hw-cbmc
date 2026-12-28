// An assertion that the Lean front end cannot carry over is reported and
// ignored; the others are checked.
module main(input clk, input a);
  reg [3:0] x;
  initial x = 0;
  always @(posedge clk) x <= x + 1;
  p0: assert property (@(posedge clk) $past(x, 1, a, @(posedge clk)) != 4);
  p1: assert property (@(posedge clk) x != 4);
endmodule
