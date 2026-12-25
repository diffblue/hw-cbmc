// A repeat statement whose count is unknown or high impedance does
// not execute its body (1800-2017 12.7.2).
module main(input clk);
  reg [7:0] x, y, z;

  always_comb begin
    x = 0;
    y = 0;
    z = 0;
    repeat(2'b1x)
      x = x + 1;
    repeat(2'bz1)
      y = y + 1;
    repeat(2'b10)
      z = z + 1;
  end

  p0: assert property (@(posedge clk) x == 0);
  p1: assert property (@(posedge clk) y == 0);

  // the loop with the known count is executed
  p2: assert property (@(posedge clk) z == 2);
endmodule
