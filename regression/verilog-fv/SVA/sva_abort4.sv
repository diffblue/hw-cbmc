// Abort conditions on the LTL property operators.
module main(input clk);

  reg [3:0] c = 0;

  always @(posedge clk)
    c <= c + 1;

  // 1800-2017 F.5.3: an attempt that is aborted while it is still
  // undecided evaluates to true for accept_on, and to false for
  // reject_on.

  // always c != 3 fails at t=3, but the attempt is aborted at t=2,
  // while it is still undecided.  Expected to pass.
  initial p0: assert property (accept_on (c == 2) always c != 3);

  // Here the abort condition only holds at t=7, after the operand has
  // failed at t=3.  Expected to fail.
  initial p1: assert property (accept_on (c == 7) always c != 3);

  // s_eventually c == 20 never holds, but the attempt is aborted at
  // t=2.  Expected to pass.
  initial p2: assert property (accept_on (c == 2) s_eventually c == 20);

  // The s_until fails at t=3, where c == 3 and c != 5; the attempt is
  // aborted at t=2.  Expected to pass.
  initial p3: assert property (accept_on (c == 2) (c != 3) s_until (c == 5));

  // The same for the weak until.  Expected to pass.
  initial p4: assert property (accept_on (c == 2) (c != 3) until (c == 5));

  // always c != 20 holds, but a safety property is never decided true on
  // a finite prefix, and hence the attempt is still undecided when it is
  // rejected at t=2.  Expected to fail.
  initial p5: assert property (reject_on (c == 2) always c != 20);

  // The evaluation of s_eventually [0:1] ends at t=1, before the abort
  // condition holds at t=2.  Expected to fail.
  initial p6: assert property (accept_on (c == 2) s_eventually [0:1] c == 9);

  // Here the abort condition holds at t=1, inside the window.
  // Expected to pass.
  initial p7: assert property (accept_on (c == 1) s_eventually [0:1] c == 9);

endmodule
