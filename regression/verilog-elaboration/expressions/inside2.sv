module main(input [3:0] a);

  // 1800-2017 11.4.13: the operands are compared using the type
  // determined by all operands
  p1: assert property (a inside {[9:10]} == (a >= 9 && a <= 10));
  p2: assert property (!(a inside {8'd200, [4'd11:4'd11]}) || a == 11);

endmodule
