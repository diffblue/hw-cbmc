// 1800-2017 23.2.2.3: the direction of the first ANSI port
// defaults to inout.
module main(signed [3:0] a, b, wire c);
  p1: assert final ($bits(a) == 4 && $bits(b) == 4 && $bits(c) == 1);
  p2: assert final ((b < 0) == b[3]); // b is signed
endmodule
