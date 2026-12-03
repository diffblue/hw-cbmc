module main(input clk, input rst_n, input [1:0] mode);

  // the reset is a wire defined from inputs
  wire rst = !rst_n && mode != 3;

  reg [3:0] counter;

  always @(posedge clk)
    if(rst)
      counter <= 0;
    else
      counter <= counter + 1;

  initial assert property (@(posedge clk) ##1 counter == 0);
  initial assert property (@(posedge clk) ##3 counter == 2);
  assert property (@(posedge clk) counter != 3);

endmodule
