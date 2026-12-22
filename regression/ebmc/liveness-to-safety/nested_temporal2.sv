module main(input clk);

  reg [3:0] c = 0;

  always @(posedge clk)
    c <= c + 1;

  // The operand of 'always' is not a state predicate.
  p0: assert property (s_eventually always s_eventually c == 2);

  // supported
  p1: assert property (s_eventually c == 3);

endmodule
