module main(input clk, input enable);

  // As pending_throughout2.sv, for an assumption.  It fails when x is 5.
  reg [7:0] x = 0;

  always_ff @(posedge clk)
    if(enable)
      x <= x + 1;

  initial a0: assume property (@(posedge clk)
    x < 5 throughout x == 20 [->1]);

  p0: assert property (@(posedge clk) x < 5);
  p1: assert property (@(posedge clk) x < 4);

endmodule
