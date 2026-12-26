module main(input clk, input [1:0] i);

  // Selects on a parameter of a packed array type (1800-2017 7.4.5,
  // 7.4.6, 11.5.1): elements, bits of elements, and slices, which are
  // packed arrays again.
  localparam logic [1:0][3:0] P = 8'h12;
  localparam logic [2:0][1:0][1:0] P3 = 12'h123;
  localparam logic [0:2][3:0] A = 12'h123;

  // slices and indexed part-selects of the outermost dimension
  p1: assert final (P[1:0] == 8'h12 && P3[2:1] == 8'h12 && P3[1:0] == 8'h23);
  p2: assert final (P3[1 +: 2] == 8'h12 && P3[1 -: 2] == 8'h23);
  p3: assert final (A[0:1] == 8'h12 && A[1:2] == 8'h23);
  p4: assert final (A[1 +: 2] == 8'h23 && A[1 -: 2] == 8'h12);
  p5: assert final ($bits(P3[2:1]) == 8 && $bits(A[0:1]) == 8);

  // bits and part-selects of an element
  p6: assert final (P[0][1] == 1'b1 && P[0][2:1] == 2'b01);
  p7: assert final (P[1][3:2] == 2'b00 && P[0][1 +: 2] == 2'b01 &&
                    P3[0][1][0] == 1'b0);

  // parameters that are slices
  localparam logic [1:0][1:0][1:0] S1 = P3[2:1];
  localparam S2 = P3[1:0];
  p8: assert final (S1 == 8'h12 && S1[1] == 4'h1 && S1[0][0] == 2'b10);
  p9: assert final (S2 == 8'h23 && S2[1] == 4'h2 && $bits(S2) == 8);

  // an index that is not a constant
  wire [3:0] e1 = P[i[0]];
  wire [1:0] e2 = P3[i][i[0]];
  p10: assert property (@(posedge clk) e1 == (i[0] ? 4'h1 : 4'h2));
  p11: assert property (@(posedge clk) i == 2'd1 |-> e2 == 2'b00);
  p12: assert property (@(posedge clk) i == 2'd2 |-> e2 == 2'b01);

  // the parameter as the index of a bit-select and of a part-select
  localparam logic [1:0][1:0] N = 4'b0010;
  wire [7:0] v = {4'b0101, i, i};
  p13: assert property (@(posedge clk) v[N] == i[0] && v[N +: 2] == i);
  p14: assert property (@(posedge clk) v[N[0] +: 2] == i);

  p15: assert final (P3[1:0] == 8'h12);

endmodule
