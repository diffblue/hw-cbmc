module main(input clk);

  reg [3:0] c = 0;

  always @(posedge clk)
    c <= c + 1;

  // 1800-2017 16.9.2: (seq ##n empty) is (seq ##(n-1) 1) for n > 0.  For
  // the range, (c==0) ##[1:3] empty is (c==0) ##[0:2] 1, which matches
  // at t=0, t=1 and t=2.
  initial p0: assert property (((c == 0) ##[1:3] (c == 9)[*0:1]) |-> c <= 2);

  // The match ending at t=2 is a match of the antecedent, and the
  // consequent fails there.  Expected to fail.
  initial p1: assert property (((c == 0) ##[1:3] (c == 9)[*0:1]) |-> c <= 1);

  // (empty ##[0:1] seq) is (##[0:0] seq), since ##0 does not result in a
  // match of the empty sequence.  The only match is c==5 at t=0, which
  // does not hold.  Expected to pass.
  initial p2: assert property (((c == 1)[*0:1] ##[0:1] c == 5) |-> 0);

endmodule
