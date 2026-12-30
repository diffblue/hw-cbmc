module main(input c);

  // Unpacked arrays of equivalent types (1800-2017 6.22.2): the same number
  // of elements, and equivalent element types.  The elements correspond from
  // left to right.
  byte unsigned a [1:0] = '{1, 2};
  bit [7:0] b [0:1] = '{3, 4};
  bit [7:0] q [0:1];
  assign q = c ? a : b;
  p0: assert final (q[0] == (c ? 1 : 3));
  p1: assert final (q[1] == (c ? 2 : 4));

  // integral operands: the maximum of the sizes, signed if both are
  bit signed [3:0] s = -7;
  bit [3:0] u = 9;
  byte n = -1;
  byte unsigned m = 255;
  p2: assert final (!c || (c ? s : 8'sd1) == -7);
  p3: assert final (!c || (c ? s : 8'd1) == 9);
  p4: assert final (!c || (c ? s : u) == 9);
  p5: assert final ((c ? n : m) == 255);

endmodule
