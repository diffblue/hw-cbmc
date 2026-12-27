module main(input [3:0] i);
  // 1800-2017 16.4: the delay of an observed deferred immediate
  // assertion is #0
  p1: assert #1 (i != 3);
endmodule
