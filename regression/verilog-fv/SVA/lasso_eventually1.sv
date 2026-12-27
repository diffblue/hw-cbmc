// Liveness properties whose counterexamples are lasso-shaped traces in
// which the failing attempt starts strictly inside the loop, not at the
// loop head.
module main(input clk);

  reg [1:0] c = 0;

  always @(posedge clk)
    c <= c + 1;

  wire a = (c == 2); // fires at timeframes 2, 6, ..., inside any state loop
  wire b = 1'b0;     // never fires

  // Both properties are false.  The minimal counterexample is the lasso
  // with five states (bound 4) that follows the state loop once:
  // c = 0, 1, 2, 3, 0.
  //
  // p1: the attempt of s_eventually starts at timeframe 2, which lies
  // strictly inside the loop of that lasso.
  p1: assert property (@(posedge clk) (s_nexttime (s_nexttime (s_eventually b))));

  // p2: the antecedent fires at timeframe 2, and hence the attempt of
  // s_eventually starts at timeframe 3, again strictly inside the loop.
  p2: assert property (@(posedge clk) (a |-> s_nexttime (s_eventually b)));

endmodule
