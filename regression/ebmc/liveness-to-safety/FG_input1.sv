module main(input clk, input i);

  reg r;

  initial r = 0;

  always @(posedge clk)
    r <= 1;

  // expected to pass
  p0: assert property (s_eventually always (r || i));

  // expected to fail: i may be 0 infinitely often
  p1: assert property (s_eventually always (r && i));

  // expected to fail: i may be 1 infinitely often
  p2: assert property (s_eventually always !i);

endmodule
