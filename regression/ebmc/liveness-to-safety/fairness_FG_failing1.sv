module main(input clk, input act);

  reg x, y;

  initial x = 0;
  initial y = 0;

  always @(posedge clk) begin
    x <= x;
    y <= !y;
  end

  // Two fairness assumptions that cannot be observed
  // in the same cycle.
  assume property (always s_eventually act);
  assume property (always s_eventually !act);

  // expected to fail: x is stuck at 0
  p0: assert property (s_eventually always x);

  // expected to fail: y alternates
  p1: assert property (s_eventually always !y);

endmodule
