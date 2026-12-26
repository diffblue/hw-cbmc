module main;

  wire [16:0] w1;
  wire [3:0] w2, w3;

  // 1800-2017 A.4.2: a genvar_iteration may use an assignment operator
  // or an increment/decrement operator
  for(genvar i = 16; i > 2; i -= 2)
    assign w1[i] = 1;

  for(genvar i = 15; i > 2; i -= 2)
    assign w1[i] = 0;

  assign w1[2:0] = 0;

  for(genvar i = 0; i < 4; i++)
    assign w2[i] = i == 2;

  for(genvar i = 4; i > 0; i--)
    assign w3[i - 1] = i == 4;

  p1: assert final (w1 == 'b1_0101_0101_0101_0000);
  p2: assert final (w2 == 'b0100);
  p3: assert final (w3 == 'b1000);

endmodule
