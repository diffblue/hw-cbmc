module main(input clk, input enable);

  reg [2:0] counter = 0;

  always @(posedge clk)
    if(enable)
      counter <= counter + 1;

  // refuted: three steps with enable
  p0: assert property (counter != 3);

endmodule
