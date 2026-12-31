module main(input clk);

  // counts up to 10, and stays there
  reg [3:0] counter = 0;

  always @(posedge clk)
    if(counter < 10)
      counter <= counter + 1;

endmodule
