// count up from 0 to 2

module main(input clk);

  reg [1:0] counter;

  initial counter = 0;

  always @(posedge clk)
    if(counter != 2)
      counter <= counter + 1;

  // Outside of an initial block, this is "always s_eventually always p",
  // which is equivalent to "s_eventually always p".

  // expected to pass
  p0: assert property (@(posedge clk) s_eventually always counter == 2);

  // expected to fail
  p1: assert property (@(posedge clk) s_eventually always counter != 2);

endmodule
