// The variable reads its own value, but holds it on no path: this is not
// a latch. The self-reference must not constrain the input a.
module main(input clk, input [7:0] a);
  reg [7:0] x;
  always @(a)
    x = x ^ a;
  n0: assert property (@(posedge clk) a == 0);
endmodule
