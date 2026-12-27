// At the end of simulation (here: no more events), the pending attempts
// of strong properties fail and those of weak ones do not (16.12.15).
// A sequence used as a property is weak in an assert (16.12.2).
module m;
  logic clk = 0, a = 0, b = 0;
  // ticks at 5, 15, ..., 75; then no more events
  initial repeat (16) #5 clk = !clk;
  // a = 1 is sampled at the ticks at 65 and 75, b is never 1
  initial #60 a = 1;
  sev:     assert property (@(posedge clk) a |-> s_eventually b);
  wev:     assert property (@(posedge clk) a |-> eventually [0:5] b);
  sev2:    assert property (@(posedge clk) a |-> s_eventually [0:5] b);
  s_seq:   assert property (@(posedge clk) a |-> strong(##3 b));
  w_seq:   assert property (@(posedge clk) a |-> weak(##3 b));
  d_seq:   assert property (@(posedge clk) a |-> ##3 b);
  su:      assert property (@(posedge clk) a |-> (a s_until b));
  wu:      assert property (@(posedge clk) a |-> (a until b));
  s_next:  assert property (@(posedge clk) a |-> s_nexttime[2] a);
  w_next:  assert property (@(posedge clk) a |-> nexttime[2] a);
  s_alw:   assert property (@(posedge clk) a |-> s_always [0:3] a);
  w_alw:   assert property (@(posedge clk) a |-> always [0:3] a);
  w_alw2:  assert property (@(posedge clk) a |-> always a);
  // `s #=# p` is `not (s |=> not p)` (16.12.9): the strength comes from p;
  // the else action runs at the end
  fby1:    assert property (@(posedge clk) a |-> (a #=# a)) else $display("fby1 failed at %0t", $time);
  fby2:    assert property (@(posedge clk) a |-> (a #=# strong(a))) else $display("fby2 failed at %0t", $time);
  // decided before the end: not affected
  done:    assert property (@(posedge clk) a |-> a);
  // `not` of a weak sequence is strong
  n_seq:   assert property (@(posedge clk) a |-> not (##2 b));
  // the attempt of a cover that has not matched at the end is not covered
  c_seq:   cover property (@(posedge clk) a ##3 b) $display("covered");
  final $display("final at %0t", $time);
endmodule
