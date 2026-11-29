module main(input clk);

  reg [3:0] c = 0;

  always @(posedge clk)
    c <= c + 1;

  // 1800-2017 F.5.3.1: an attempt of a cover with disable iff is disabled,
  // and hence not covered, if the disable condition holds at some tick
  // before the property is decided.  Q = c==0 ##1 c==1 ##1 c==2 is
  // decided at t=2; c==1 holds at t=1.  Expected not to be covered.
  c0: cover property (disable iff (c == 1) (c == 0 ##1 c == 1 ##1 c == 2));

  // c==3 holds only after Q is decided.  Expected to be covered.
  c1: cover property (disable iff (c == 3) (c == 0 ##1 c == 1 ##1 c == 2));

  // The same for cover sequence.  Expected not to be covered.
  c2: cover sequence (@(posedge clk) disable iff (c == 1) (c == 0 ##1 c == 1 ##1 c == 2));

endmodule
