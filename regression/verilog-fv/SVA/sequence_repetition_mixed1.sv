module main(input clk);

  // 0, 1, 2, ...
  reg [3:0] x = 0;

  always @(posedge clk)
    if(x != 9)
      x <= x + 1;

  // 1800-2017 16.9.2: s[*2] is s ##1 s, where the two repetitions may have
  // different matches of s.
  initial p0: assert property (strong((x == 0 or (1 ##1 x == 2))[*2])); // pass
  initial p1: assert property (strong(((1 ##1 x == 1) or x == 2)[*2])); // pass
  initial p2: assert property (strong((x == 1 or (1 ##1 x == 2))[*2])); // fail
  initial p3: assert property ((x == 0 or (1 ##1 x == 2))[*2] |-> x == 3); // fail

endmodule
