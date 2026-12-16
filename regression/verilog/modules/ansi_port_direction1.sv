typedef logic [7:0] byte_t;

// 1800-2017 23.2.2.3: the direction of an ANSI port can be omitted,
// and is then inherited from the previous port.
module sub(input [3:0] a, signed [3:0] b, wire [3:0] c,
           output [4:0] x, signed [5:0] y, byte_t z, integer w);
  assign x = a + c;
  assign y = b;
  always_comb z = a;
  always_comb w = b;
endmodule

module main(input [3:0] a, b, c);
  wire [4:0] x;
  wire [5:0] y;
  byte_t z;
  integer w;

  sub s(a, b, c, x, y, z, w);

  p1: assert final (x == a + c);
  p2: assert final (y == {{2{b[3]}}, b}); // s.b is signed
  p3: assert final (z == a);
  p4: assert final (w == $signed(b));
  p5: assert final ($bits(s.y) == 6 && $bits(s.z) == 8 && $bits(s.w) == 32);
  p6: assert final ($bits(s.c) == 4);
endmodule
