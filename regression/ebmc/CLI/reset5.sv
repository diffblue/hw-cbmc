module top(input clk, input [7:0] reset_value);

  reg [7:0] counter;

  always @(posedge clk)
    if(reset_value != 0)
      counter <= 0;
    else
      counter <= counter + 1;

  // The reset condition is the 8-bit input reset_value, cast to Boolean:
  // it is nonzero in the initial state, and zero afterwards.
  initial assert property (@(posedge clk) reset_value != 0);
  initial assert property (@(posedge clk) ##1 reset_value == 0);
  initial assert property (@(posedge clk) ##1 counter == 0);
  initial assert property (@(posedge clk) ##2 counter == 1);

endmodule
