module main(input clk, input rst);

  reg [3:0] counter;

  always @(posedge clk)
    if(rst)
      counter <= 0;
    else
      counter <= counter + 1;

  assert property (@(posedge clk) counter != 15);

endmodule
