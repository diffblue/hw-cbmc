// do-while statement in a procedural (always) block, 1800-2017 12.7.5.
// The body runs before the condition is evaluated; here it runs
// three times, so x becomes 3.
module main(input clk);
  reg [7:0] x;
  always @(posedge clk) begin
    x = 0;
    do x = x + 1; while (x < 3);
  end
  p0: assert property (@(posedge clk) ##1 x == 3);
endmodule
