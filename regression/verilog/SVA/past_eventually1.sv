// Liveness properties whose fulfilment depends on $past values
// that only occur on the second traversal of the state loop.
module main(input clk);

  reg [1:0] c = 0;

  always @(posedge clk)
    c <= c + 1;

  // The predicate fires at timeframes 6, 10, ...: c==2 and, four
  // timeframes earlier, c was 2 as well.  It never fires during the
  // first traversal of the state loop (timeframes 0..3), since $past
  // yields its default value there.  The property is hence true.
  // The loop-closing encodings compare state variables and inputs only
  // and do not account for the $past history, and hence report a
  // spurious lasso-shaped counterexample.
  p1: assert property (@(posedge clk) s_eventually ($past(c, 4) == 2 && c == 2));

endmodule
