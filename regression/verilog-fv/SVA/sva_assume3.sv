module main(input clk);

  reg [3:0] c = 0;

  always @(posedge clk)
    if(c != 15)
      c <= c + 1;

  // No infinite path satisfies this assumption, as c reaches 8.
  a0: assume property (c < 8);

  // Hence this holds on every path that satisfies the assumption.
  initial p0: assert property (c == 1);

endmodule
