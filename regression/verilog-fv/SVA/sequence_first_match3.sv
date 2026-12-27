module main(input clk);

  reg [3:0] c = 0;

  always @(posedge clk)
    c <= c + 1;

  // 1800-2017 F.5.2: w matches first_match(R) iff w matches R and no
  // proper prefix of w matches R.  (c==0)[*0:2] admits the empty match,
  // which is a proper prefix of every other match, so first_match of it
  // is the empty match only.  By 16.9.2, empty ##1 seq is ##0 seq.
  //
  // ##0 c==1 does not match at t=0; expected to pass (vacuously).
  initial p0: assert property ((first_match((c == 0)[*0:2]) ##1 c == 1) |-> 0);

  // ##0 c==0 matches at t=0; expected to fail.
  initial p1: assert property ((first_match((c == 0)[*0:2]) ##1 c == 0) |-> c == 5);

endmodule
