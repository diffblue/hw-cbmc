module main(input [6:0] index, input [7:0] a, output reg [7:0] y, z);

  int lut [0:69];

  always_comb begin
    lut = '{ 0,  1,  2,  3,  4,  5,  6,  7,  8,  9,
              10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
              20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
              30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
              40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
              50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
              60, 61, 62, 63, 64, 65, 66, 67, 68, 69};

    // a read with an index that is not a constant
    z = lut[index];

    // the loop bound is an element of the lookup table
    y = 0;
    for(int i = 0; i < lut[5]; i++)
      y = y + a;
  end

  p0: assert final (y == 8'(5 * a));
  p1: assert final (index < 70 -> z == index);

endmodule
