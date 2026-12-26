module main(input clk);

  reg [3:0] c = 0;

  always @(posedge clk)
    c <= c + 1;

  // 1800-2017 F.5.2: w matches R1 intersect R2 iff w matches both R1 and
  // R2.  1[*0] matches only the empty word and c==0 only a one-letter
  // word, so the intersection has no match and the implication is
  // vacuously true.  Expected to pass.
  initial p0: assert property (((1[*0]) intersect (c == 0)) |-> 0);

  // empty and empty is the empty match, which yields no obligation for an
  // overlapped implication (16.12.7).  Expected to pass.
  initial p1: assert property (((1[*0]) and (1[*0])) |-> 0);

  // F.3.4.2.4: e throughout R is e[*0:$] intersect R, hence the empty
  // match for R = 1[*0].  Expected to pass.
  initial p2: assert property (((c == 0) throughout (1[*0])) |-> 0);

  // F.3.4.2.4: R1 within R2 is (1[*0:$] ##1 R1 ##1 1[*0:$]) intersect R2;
  // the left operand has length at least one, so there is no match for
  // R2 = 1[*0].  Expected to pass.
  initial p3: assert property (((c == 0) within (1[*0])) |-> 0);

  // Controls: empty and c==0 is the one-letter match c==0 (16.9.5), and
  // the union contains the one-letter match.  Expected to fail.
  initial p4: assert property (((1[*0]) and (c == 0)) |-> 0);
  initial p5: assert property (((1[*0]) or (c == 0)) |-> 0);

endmodule
