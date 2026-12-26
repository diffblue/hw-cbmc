module main(input clk);

  reg [3:0] c = 0;

  always @(posedge clk)
    c <= c + 1;

  // 1800-2017 16.9.2: (empty ##n seq) is (##(n-1) seq) for n > 0.
  // The antecedent (c==0)[*0:2] ##[1:3] c==2 has the matches
  //   empty ##[1:3] c==2  =  ##[0:2] c==2, ending at t=2, and
  //   (c==0)[*1] ##[1:3] c==2, ending at t=2.
  initial p0: assert property (((c == 0)[*0:2] ##[1:3] c == 2) |-> c == 2);
  initial p1: assert property (((c == 0)[*0:2] ##[1:3] c == 2) |-> c == 3);

  // Only the empty alternative matches here: ##[0:2] c==0 matches at t=0.
  // Expected to fail.
  initial p2: assert property (((c == 0)[*0:2] ##[1:3] c == 0) |-> c == 5);

endmodule
