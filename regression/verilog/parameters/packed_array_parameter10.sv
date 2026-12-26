module main;

  // The value of a parameter of a packed array type is converted as in
  // an assignment to the vector that the array subdivides (1800-2017
  // 6.20.2, 7.4.1, 10.7): the size of the array is the context for the
  // value, which is sign-extended if signed, and truncated if too large.
  localparam logic [1:0][3:0] P1 = 1'b1;
  localparam logic [1:0][3:0] P2 = 4'hf + 4'h1;
  localparam logic [1:0][3:0] P3 = -4'sd2;
  localparam logic [1:0][3:0] P4 = 4'sb1000;
  localparam logic [1:0][3:0] P5 = 12'habc;
  localparam logic [1:0][3:0] P6 = -1;
  localparam logic [1:0][3:0] P7 = 'h5;
  localparam logic [1:0][3:0] P8 = 1 ? '1 : '0;
  localparam logic [3:0][3:0] P9 = 16'sh8000 >>> 4;
  localparam logic [1:0][63:0] P10 = '1;
  localparam logic [1:0][3:0] P11 = 2.6;

  p1: assert final (P1 == 8'h01 && P1[0] == 4'h1);
  p2: assert final (P2 == 8'h10 && P2[1] == 4'h1);
  p3: assert final (P3 == 8'hfe && P3[1] == 4'hf && P3[0] == 4'he);
  p4: assert final (P4 == 8'hf8);
  p5: assert final (P5 == 8'hbc && P5[1] == 4'hb);
  p6: assert final (P6 == 8'hff);
  p7: assert final (P7 == 8'h05);
  p8: assert final (P8 == 8'hff && P8[1] == 4'hf);
  p9: assert final (P9 == 16'hf800 && P9[3] == 4'hf && P9[2] == 4'h8);
  p10: assert final (P10[1] == '1 && P10[0][63] == 1'b1 && $bits(P10) == 128);
  p11: assert final (P11 == 8'h03);
  p12: assert final (P2 == 8'h00);

endmodule
