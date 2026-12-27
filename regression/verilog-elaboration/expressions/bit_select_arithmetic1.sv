module main(input [3:0] a);

  // A bit-select is a one-bit unsigned value (1800-2017 11.8.1). In a
  // one-bit context, + and - are an exclusive or, and * is an and.
  bit [3:0] b;
  assign b = a;

  p0: assert final (((b[1] - b[2]) == b[3]) == ((b[1] ^ b[2]) == b[3]));
  p1: assert final (((b[1] + b[2]) == b[3]) == ((b[1] ^ b[2]) == b[3]));
  p2: assert final (((b[1] * b[2]) == b[3]) == ((b[1] & b[2]) == b[3]));
  p3: assert final (b[1] == b[2]);

endmodule
