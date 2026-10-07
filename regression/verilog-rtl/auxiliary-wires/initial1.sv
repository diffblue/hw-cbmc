module main(input clk);

  reg [7:0] x, y;

  // The read of x yields the value before the initial state.
  initial begin
    y = x;
    for(int i = 0; i < 40; i++)
      y = y + 1;
    x = y;
  end

  always @(posedge clk)
    x <= x;

  p0: assert property (@(posedge clk) x == 0);
  p1: assert property (@(posedge clk) x == y);

endmodule
