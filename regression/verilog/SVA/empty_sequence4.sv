module main(input clk);

  reg [3:0] c = 0;

  always @(posedge clk)
    c <= c + 1;

  // 1800-2017 16.9.2: (seq ##n empty) is (seq ##(n-1) 1) for n > 0, and
  // (empty ##n seq) is (##(n-1) seq).  Both operands of the ##1 below
  // admit an empty match.  The matches of the antecedent at t=0 are
  //   (c==0) ##1 (c==5)   -- no match,
  //   empty ##1 (c==5) = ##0 (c==5)   -- no match,
  //   (c==0) ##1 empty = (c==0) ##0 1   -- matches at t=0.
  // Expected to pass.
  initial p0: assert property (((c == 0)[*0:1] ##1 (c == 5)[*0:1]) |-> c == 0);

  // Expected to fail, by the same match.
  initial p1: assert property (((c == 0)[*0:1] ##1 (c == 5)[*0:1]) |-> c == 7);

endmodule
