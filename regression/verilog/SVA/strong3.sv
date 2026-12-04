module main(input clk);

  // x counts up to 3 and then stays at 3; y toggles forever
  reg [3:0] x;
  reg y;

  initial begin x = 0; y = 0; end

  always @(posedge clk) begin
    if(x != 3) x <= x + 1;
    y <= !y;
  end

  // https://github.com/diffblue/hw-cbmc/issues/2309
  // The strong sequence never matches; the counterexample is an
  // infinite path, i.e., a lasso.
  p0: assert property (x == 1 |-> strong(##[1:$] x == 10));

  // The weak variant can run forever without matching, which passes.
  p1: assert property (x == 1 |-> weak(##[1:$] x == 10));

  // Same as p0, but spelled out as a liveness property.
  p2: assert property (x == 1 |-> s_eventually x == 10);

  // The match wraps around the loop of the lasso.
  p3: assert property (strong(##[1:$] (y ##1 !y ##1 y)));

  // y is 1 infinitely often.
  p4: assert property (strong(y[->3]));

  // x==1 holds once only.
  p5: assert property (strong((x == 1)[->2]));

  // consecutive repetition on the loop
  p6: assert property (strong(##[1:$] (x == 3)[*5]));

  // x is never 2 after x==3
  p7: assert property (strong(##[1:$] (x == 3)[*5] ##1 x == 2));

  // a weak sequence that never completes conjoined with liveness
  p8: assert property (weak(##[1:$] x == 10) and s_eventually x == 3);

  // The negation of a weak sequence that runs forever fails;
  // the negation of a strong sequence that never matches holds.
  p9: assert property (not weak(##[1:$] x == 10));
  p10: assert property (not strong(##[1:$] x == 10));

endmodule
