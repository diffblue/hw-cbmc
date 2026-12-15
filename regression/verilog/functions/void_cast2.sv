// A function that assigns its return value to its name, cast to void
// in an always block (1800-2017 13.4.1)
module main(input clk);
  reg [7:0] count;
  initial count = 0;
  function [7:0] bump(input [7:0] delta);
    count = count + delta;
    bump = count;
  endfunction
  always @(posedge clk)
    void'(bump(2));
  p0: assert property (@(posedge clk) count[0] == 0);
  p1: assert property (@(posedge clk) count != 4);
endmodule
