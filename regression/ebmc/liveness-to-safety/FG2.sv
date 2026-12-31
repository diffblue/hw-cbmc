module main(input clk);

  reg [3:0] counter;

  initial counter = 0;

  // saturates at 10
  always @(posedge clk)
    if(counter != 10)
      counter <= counter + 1;

  // Not wrapped into 'always', i.e., F G p.
  // expected to pass
  initial p0: assert property (s_eventually always counter == 10);

  // expected to fail
  initial p1: assert property (s_eventually always counter == 9);

endmodule
