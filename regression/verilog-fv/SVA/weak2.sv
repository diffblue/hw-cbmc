module main(input clk, input a);

  reg x = 0;

  always @(posedge clk)
    x <= a;

  // weak(s) fails only if some finite prefix of the trace witnesses that
  // s cannot match (1800-2017 16.12.2).  ##[1:$] x can always still match
  // in a later cycle, so weak(##[1:$] x) holds on every trace, and so does
  // the disjunction.  The s_eventually disjunct makes the back-end search
  // for lasso-shaped counterexamples.  Expected to pass.
  p0: assert property ((s_eventually x) or weak(##[1:$] x));

  // A sequence used as a property is weak by default; expected to pass.
  p1: assert property ((s_eventually x) or (##[1:$] x));

  // The strong form requires x at some later tick, and fails on the
  // lasso in which a and hence x stay 0.
  p2: assert property ((s_eventually x) or strong(##[1:$] x));

endmodule
