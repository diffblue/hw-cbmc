module main;

  // A based literal without a size has at least 32 bits, and is padded with
  // zeros on the left when it has fewer digits.  The s does not affect the
  // bit pattern (1800-2017 5.7.1).
  p0: assert final ('sb1 == 1);
  p1: assert final ('sh8 == 8);
  p2: assert final ('so7 == 7);
  p3: assert final ('shff == 255);

  wire signed [15:0] w = 'sb1;
  p4: assert final (w == 1);

  // with a size
  p5: assert final (32'sb1 == 1);
  p6: assert final (1'sb1 == -1);
  p7: assert final ('shffffffff == -1);

  // no sign extension
  p8: assert final ('sb1 == -1);

endmodule
