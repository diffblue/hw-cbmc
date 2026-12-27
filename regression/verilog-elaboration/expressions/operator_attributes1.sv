module main;
  wire [7:0] a = 1, b = 2;
  wire c = 1;
  // 1800-2017 5.12: attributes of binary operators and the conditional
  // operator
  wire [7:0] s = a + (* mode = "cla" *) b;
  wire [7:0] t = c ? (* no_glitch *) a : b;
  p1: assert final (s == 3);
  p2: assert final (t == 1);
endmodule
