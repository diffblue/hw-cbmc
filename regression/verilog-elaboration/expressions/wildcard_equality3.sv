module main;

  // 1800-2017 11.4.6: x and z bits in the left operand are not
  // wildcards; the result is x if such a bit is compared with a bit
  // of the right operand that is not a wildcard.
  p0: assert final ((4'bx001==?4'b1001)===1'bx);
  p1: assert final ((4'b1z01!=?4'b1001)===1'bx);
  p2: assert final ((4'bx001==?4'bx001)===1);

  // fails
  p3: assert final ((4'bx001==?4'b1001)===1'b0);

endmodule
