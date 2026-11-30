// The repetition range [*0:0] denotes the empty match, like [*0].
module main(input clk);

  reg [1:0] x = 0;

  // 0, 1, 2, 3, 3, 3, ...
  always @(posedge clk)
    if(x != 3)
      x <= x + 1;

  // 1800-2017 16.9.2: (seq ##1 empty) is (seq ##0 1'b1), hence
  // both properties are x == 0 ##1 x == 1, which fails at cycle 1.
  p0: assert property (x == 0 ##1 (x == 7)[*0:0] ##1 x == 1);
  p1: assert property (x == 0 ##1 (x == 7)[*0] ##1 x == 1);

endmodule
