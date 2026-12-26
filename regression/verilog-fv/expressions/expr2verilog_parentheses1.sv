module main(input [3:0] a, b, c, input x);
  p0: assert property (x == (a != 0));
  p1: assert property ((x == a) != 0);
  p2: assert property (a - (b - c) == 0);
  p3: assert property ((a - b) - c == 0);
  p4: assert property ((a < b) < c);
  p5: assert property (a < (b < c));
  p6: assert property (a / (b * c) == 0);
  p7: assert property (a -> (b -> c));
  p8: assert property ((a -> b) -> c);
endmodule
