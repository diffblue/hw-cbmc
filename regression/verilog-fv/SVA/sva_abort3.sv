module main(input clk);

  reg [3:0] c = 0;

  always @(posedge clk)
    c <= c + 1;

  // 1800-2017 F.3.4.3.7: reject_on(b) P is not accept_on(b) not P.
  // By F.5.3.1, accept_on only accepts while the operand is undecided on
  // the prefix before b.  P = (c==0) or nexttime c==7 is decided true at
  // t=0, so c==1 at t=1 cannot reject it.  Expected to pass.
  initial p0: assert property (reject_on(c == 1) ((c == 0) or nexttime c == 7));

  // The consequent is met at t=1; c==3 at t=3 is too late.  Expected to
  // pass.
  initial p1: assert property (reject_on(c == 3) (c == 0 |-> ##[1:3] c == 1));

  // Control: c==1 at t=1 fires while the consequent is still open.
  // Expected to fail.
  initial p2: assert property (reject_on(c == 1) (c == 0 |-> ##[1:3] c == 2));

endmodule
