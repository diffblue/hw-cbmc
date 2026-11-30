module main(input clk, input a, input b);

  reg x = 0;

  always @(posedge clk)
    x <= a;

  always @(posedge clk) assume property (a);
  always @(posedge clk) assume property (!b);

  // 1800-2017 16.12.2, F.3.4.3.1: a sequence without strong or weak is
  // weak in assert property, irrespective of its position in the
  // property.  Since a is always true, a ##[1:$] b can always still
  // match, so weak(a ##[1:$] b) holds on every infinite trace, and its
  // negation fails.  p0 and p1 are expected to fail; p2 is expected to
  // pass, since b never holds.
  p0: assert property (not (a ##[1:$] b));
  p1: assert property (not weak(a ##[1:$] b));
  p2: assert property (not strong(a ##[1:$] b));

  // In cover property, the sequence is strong.  not strong(a ##[1:$] b)
  // holds on every trace, hence is covered.
  c0: cover property (not (a ##[1:$] b));

endmodule
