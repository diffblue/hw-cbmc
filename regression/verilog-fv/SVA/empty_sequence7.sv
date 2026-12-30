module main(input clk);

  // 0, 1, 2, ...
  reg [3:0] x = 0;

  always @(posedge clk)
    if(x != 9)
      x <= x + 1;

  // 1800-2017 16.12.7: s |=> p is s ##1 1 |-> p, and (empty ##1 1) is 1.
  // Hence, if s has an empty match, then p must hold in the first cycle.
  initial p0: assert property ((x == 0)[*0:1] |=> x <= 1); // pass
  initial p1: assert property ((x == 0)[*0:1] |=> x == 1); // fail
  initial p2: assert property ((x == 5)[*0:1] #=# x == 0); // pass
  initial p3: assert property ((x == 5)[*0:1] #=# x == 1); // fail

  // Any of the repetitions may be the empty match.
  initial p4: assert property (strong(((x == 0)[*0:1])[*2])); // pass
  initial p5: assert property (strong(((x == 1)[*0:1])[*2])); // fail

  // 16.9.5: the match of the conjunction has the length of the longer
  // one of the two matches.
  initial p6: assert property (strong((x == 5)[*0:1] and x == 0)); // pass
  initial p7: assert property (strong((x == 5)[*0:1] and x == 1)); // fail
  initial p8: assert property (((x == 5)[*0:1] and (x == 5)[*0:1]) |=> x == 1); // fail

  // 16.9.2.1: (empty ##2 empty) is (##1 empty), which is 1, whereas
  // (empty ##0 empty) does not match.
  initial p9: assert property (strong((x == 5)[*0:1] ##2 (x == 5)[*0:1])); // pass
  initial p10: assert property (strong((x == 5)[*0:1] ##0 (x == 5)[*0:1])); // fail
  initial p11: assert property (((x == 5)[*0:1] ##2 (x == 5)[*0:1]) |=> x == 1); // pass
  initial p12: assert property (((x == 5)[*0:1] ##2 (x == 5)[*0:1]) |=> x == 0); // fail

  // the empty match is within every match
  initial p13: assert property (strong((x == 5)[*0:1] within (x == 0 ##1 x == 1))); // pass

endmodule
