module main(input clk);

  reg [3:0] c = 0;

  always @(posedge clk)
    c <= c + 1;

  // 1800-2017 16.9.2: (empty ##[1:$] seq) is (##[0:$] seq), and ##[+] and
  // ##[*] are ##[1:$] and ##[0:$].  (c==1)[*0:1] admits the empty match at
  // t=0, so each antecedent matches at t=2 via ##[0:$] c==2, and c==9 must
  // hold there.  Both are expected to fail.
  initial p0: assert property (((c == 1)[*0:1] ##[+] c == 2) |-> c == 9);
  initial p1: assert property (((c == 1)[*0:1] ##[*] c == 2) |-> c == 9);

endmodule
