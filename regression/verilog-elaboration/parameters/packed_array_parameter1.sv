module main;

  // Parameters of a packed array type with two or more dimensions are
  // constants, whatever the form of their value (1800-2017 6.20.2, 7.4.1).
  localparam logic [1:0][3:0] P1 = 8'h12;
  localparam logic [1:0][3:0] P2 = {4'h3, 4'h4};
  localparam logic [1:0][3:0] P3 = '0;
  localparam logic [1:0][3:0] P4 = '1;
  localparam logic [1:0][3:0] P5 = {2{4'h5}};
  localparam bit [1:0][3:0] P6 = 8'h67;
  localparam logic [2:0][1:0][1:0] P7 = 12'h123;

  p1: assert final (P1 == 8'h12 && P1[1] == 4'h1 && P1[0] == 4'h2);
  p2: assert final (P2 == 8'h34 && P2[1] == 4'h3);
  p3: assert final (P3 == 8'h00);
  p4: assert final (P4 == 8'hff);
  p5: assert final (P5 == 8'h55);
  p6: assert final (P6[0] == 4'h7);
  p7: assert final (P7 == 12'h123 && P7[2] == 4'h1 && P7[0][1] == 2'b00);
  p8: assert final (P1[0] == 4'h1);

endmodule
