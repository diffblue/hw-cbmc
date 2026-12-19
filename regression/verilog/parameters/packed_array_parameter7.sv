module main;

  // Parameters that are computed from a parameter of a packed array
  // type (1800-2017 6.20.2, 11.2.1). A packed array is used as the
  // vector of its bits in an expression (1800-2017 7.4.1).
  localparam bit [1:0][3:0] P = 8'h12;

  // the same value, with other types
  localparam bit [1:0][3:0] Q1 = P;
  localparam bit [0:1][3:0] Q2 = P;
  localparam bit [1:0][0:3] Q3 = P;
  localparam logic [3:0][1:0] Q4 = P;
  localparam Q5 = P;
  localparam [7:0] Q6 = P;
  localparam int Q7 = P;

  // elements and expressions
  localparam [3:0] E1 = P[1];
  localparam E2 = P[0];
  localparam logic [1:0][3:0] E3 = {P[0], P[1]};
  localparam logic [1:0][3:0] E4 = '{P[0], P[1]};
  localparam logic [3:0][3:0] E5 = {P, P};
  localparam logic [1:0][3:0] E6 = P + 1;
  localparam logic [1:0][3:0] E7 = ~P;
  localparam logic [1:0][3:0] E8 = P[1] + P[0];
  localparam logic [1:0][3:0] E9 = P ? Q1 : E3;
  localparam E10 = P == Q2 && P[0] == Q2[1];
  localparam E11 = P == E6 || P != Q1;

  p1: assert final (Q1 == 8'h12 && Q1[1] == 4'h1 && Q1[0] == 4'h2);
  p2: assert final (Q2 == 8'h12 && Q2[0] == 4'h1 && Q2[1] == 4'h2);
  p3: assert final (Q3 == 8'h12 && Q3[1] == 4'h1 && Q3[0][2] == 1'b1);
  p4: assert final (Q4 == 8'h12 && Q4[2] == 2'b01 && Q4[0] == 2'b10);
  p5: assert final (Q5 == 8'h12 && Q5[1] == 4'h1 && $bits(Q5) == 8);
  p6: assert final (Q6 == 8'h12 && Q7 == 18);
  p7: assert final (E1 == 4'h1 && E2 == 4'h2 && $bits(E2) == 4);
  p8: assert final (E3 == 8'h21 && E3[1] == 4'h2 && E3[0] == 4'h1);
  p9: assert final (E4 == 8'h21 && E4[1] == 4'h2 && E4[0] == 4'h1);
  p10: assert final (E5 == 16'h1212 && E5[3] == 4'h1 && E5[0] == 4'h2);
  p11: assert final (E6 == 8'h13 && E6[0] == 4'h3);
  p12: assert final (E7 == 8'hed && E7[1] == 4'he && E7[0] == 4'hd);
  p13: assert final (E8 == 8'h03 && E8[1] == 4'h0);
  p14: assert final (E9 == 8'h12 && E10 == 1 && E11 == 0);
  p15: assert final (Q2[1] == 4'h1);

endmodule
