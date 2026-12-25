// A repeat statement with a zero or negative count does not execute
// its body (1800-2017 12.7.2).
module main(input clk);
  reg [7:0] w, x, y, z;
  reg signed [7:0] m;

  always_comb begin
    w = 0;
    x = 0;
    y = 0;
    z = 0;
    m = -2;
    repeat(0)
      w = w + 1;
    repeat(-2)
      x = x + 1;
    // a negative count given by a signed variable
    repeat(m)
      y = y + 1;
    repeat(2)
      z = z + 1;
  end

  p0: assert property (@(posedge clk) w == 0);
  p1: assert property (@(posedge clk) x == 0);
  p2: assert property (@(posedge clk) y == 0);

  // the loop with the positive count is executed
  p3: assert property (@(posedge clk) z == 2);
endmodule
