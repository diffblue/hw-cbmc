module main;

  wire [15:0] w1;
  wire [16:0] w2;

  // 1800-2017 A.4.2: a genvar_iteration may use an assignment operator
  for(genvar i = 0; i < 16; i += 2)
    assign w1[i] = 1;

  for(genvar i = 1; i < 16; i += 2)
    assign w1[i] = 0;

  for(genvar i = 1; i <= 16; i *= 2)
    assign w2[i] = 1;

  p1: assert final (w1 == 'b0101_0101_0101_0101);
  p2: assert final (w2[1] && w2[2] && w2[4] && w2[8] && w2[16]);

endmodule
