module main(input clk, input a);

  reg x = 0;

  always @(posedge clk)
    x <= a;

  // strong(##[1:$] x) holds iff x holds at some later tick (1800-2017
  // 16.12.2); s_eventually x (16.12.13) differs only by also admitting
  // the current tick.  Both are liveness properties, refuted by a lasso
  // in which a and hence x stay 0.
  p0: assert property (strong(##[1:$] x));
  p1: assert property (s_eventually x);

  // Likewise strong(x[*1:$] ##1 !x) under an implication is refuted by a
  // lasso in which a and hence x stay 1.
  p2: assert property (x |-> strong(x[*1:$] ##1 !x));
  p3: assert property (x |-> s_eventually !x);

endmodule
