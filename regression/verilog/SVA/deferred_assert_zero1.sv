module main;
  logic a = 1;
  // 1800-2017 16.4: observed deferred immediate assertions
  p1: assert #0 (a != 0);
  p2: cover #0 (a != 0);
  initial p3: assume #0 (a != 0);
endmodule
