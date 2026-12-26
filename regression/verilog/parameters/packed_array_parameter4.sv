module main;

  // The ranges of the dimensions of a parameter of a packed array type:
  // the leftmost element is the most significant one, whatever the
  // direction and the bounds of the range (1800-2017 7.4.1, 7.4.5).
  localparam logic [0:1][3:0] A = 8'h12;
  localparam logic [0:1][0:3] B = 8'h12;
  localparam logic [2:1][3:0] C = 8'h12;
  localparam logic [1:2][3:0] D = 8'h12;
  localparam logic [5:4][7:4] E = 8'h12;
  localparam bit [0:2][1:0][0:1] F = 12'h123;
  localparam logic [1:0][1:0][1:0][1:0] G = 16'h1234;

  p1: assert final (A == 8'h12 && A[0] == 4'h1 && A[1] == 4'h2);
  p2: assert final (A[0][0] == 1'b1 && A[1][1] == 1'b1 && A[1][0] == 1'b0);
  p3: assert final (B == 8'h12 && B[0] == 4'h1 && B[1] == 4'h2);
  p4: assert final (B[0][3] == 1'b1 && B[0][0] == 1'b0 && B[1][2] == 1'b1);
  p5: assert final (C == 8'h12 && C[2] == 4'h1 && C[1] == 4'h2);
  p6: assert final (D == 8'h12 && D[1] == 4'h1 && D[2] == 4'h2);
  p7: assert final (E == 8'h12 && E[5] == 4'h1 && E[4] == 4'h2);
  p8: assert final (E[4][5] == 1'b1 && E[4][4] == 1'b0 && E[5][4] == 1'b1);

  // F[0] is 4'b0001, F[1] is 4'b0010, F[2] is 4'b0011
  p9: assert final (F == 12'h123 && F[0] == 4'h1 && F[2] == 4'h3);
  p10: assert final (F[2][1] == 2'b00 && F[2][0] == 2'b11 && F[1][0] == 2'b10);
  p11: assert final (F[1][0][0] == 1'b1 && F[1][0][1] == 1'b0);

  // four dimensions
  p12: assert final (G == 16'h1234 && G[1] == 8'h12 && G[0][1] == 4'h3);
  p13: assert final (G[0][0][1] == 2'b01 && G[0][0][1][0] == 1'b1);

  p14: assert final (A[1] == 4'h1);

endmodule
