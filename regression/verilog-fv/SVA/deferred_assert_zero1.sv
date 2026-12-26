module main(input [3:0] i);
  // 1800-2017 16.4: observed deferred immediate assertions
  p0: assume #0 (i != 3);
  p1: assert #0 (i != 3);
  p2: assert #0 (i != 4);
  p3: cover #0 (i == 4);

  // procedural, and with a zero that is not spelled 0
  always_comb p4: assert #00 (i != 5);
  always_comb p5: cover #0 (i == 3);
endmodule
