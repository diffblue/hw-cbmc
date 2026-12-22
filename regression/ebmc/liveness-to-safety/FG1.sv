module main(input clk);

  reg [3:0] counter;

  initial counter = 0;

  // saturates at 10
  always @(posedge clk)
    if(counter != 10)
      counter <= counter + 1;

  // expected to pass
  p0: assert property (s_eventually always counter == 10);

  // expected to fail
  p1: assert property (s_eventually always counter == 9);

endmodule
