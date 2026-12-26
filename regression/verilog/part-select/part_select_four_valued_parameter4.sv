module main(input clk, input [3:0] j, input signed [4:0] s, input [7:0] w);

  // Part-selects of a localparam with x and z bits that are partly or
  // wholly out of range, or whose base has x or z: the bits that are
  // out of range are x, and so is the result if the base has x or z
  // (1800-2017 11.5.1).
  localparam logic [7:0] D = 8'b1010_x0z1; // D[0] is the lsb
  localparam logic [0:7] A = 8'b1010_x0z1; // A[7] is the lsb

  // partly out of range
  c0: assert property (@(posedge clk) D[9:6] === 4'bxx10);
  c1: assert property (@(posedge clk) D[1:-2] === 4'bz1xx);
  c2: assert property (@(posedge clk) A[6:9] === 4'bz1xx);
  c3: assert property (@(posedge clk) A[-2:1] === 4'bxx10);
  c4: assert property (@(posedge clk) D[6 +: 4] === 4'bxx10);
  c5: assert property (@(posedge clk) D[1 -: 4] === 4'bz1xx);
  c6: assert property (@(posedge clk) A[6 +: 4] === 4'bz1xx);
  c7: assert property (@(posedge clk) D[11:-2] === 14'bxxxx_1010_x0z1_xx);
  v0: assert property (@(posedge clk) j == 6 |-> D[j +: 4] === 4'bxx10);
  v1: assert property (@(posedge clk) j == 1 |-> D[j -: 4] === 4'bz1xx);
  v2: assert property (@(posedge clk) s == -3 |-> D[s +: 4] === 4'b1xxx);
  v3: assert property (@(posedge clk) j == 6 |-> A[j +: 4] === 4'bz1xx);
  v4: assert property (@(posedge clk) j == 1 |-> A[j -: 4] === 4'bxx10);
  v5: assert property (@(posedge clk)
    s == -2 |-> D[s +: 14] === 14'bxxxx_1010_x0z1_xx);

  // wholly out of range
  w0: assert property (@(posedge clk) D[12:9] === 4'bxxxx);
  w1: assert property (@(posedge clk) D[-1:-4] === 4'bxxxx);
  w2: assert property (@(posedge clk) D[8 +: 4] === 4'bxxxx);
  w3: assert property (@(posedge clk) A[-1 -: 4] === 4'bxxxx);
  w4: assert property (@(posedge clk) j >= 8 |-> D[j +: 4] === 4'bxxxx);
  w5: assert property (@(posedge clk) s <= -4 |-> D[s +: 4] === 4'bxxxx);
  w6: assert property (@(posedge clk) s < 0 |-> D[s -: 4] === 4'bxxxx);
  w7: assert property (@(posedge clk) j >= 8 |-> A[j +: 4] === 4'bxxxx);

  // a base with x or z
  x0: assert property (@(posedge clk) D[3'b10x +: 4] === 4'bxxxx);
  x1: assert property (@(posedge clk) D[3'b1z0 -: 4] === 4'bxxxx);
  x2: assert property (@(posedge clk) D[{j[0], 1'bx} +: 4] === 4'bxxxx);

  // a base with x or z, where the source has neither x nor z
  x3: assert property (@(posedge clk) w[3'b10x +: 4] === 4'bxxxx);
  x4: assert property (@(posedge clk) w[{j[0], 1'bx} -: 4] === 4'bxxxx);

  // the bits that are out of range are not read as 0
  n0: assert property (@(posedge clk) D[9:6] === 4'b0010);
  n1: assert property (@(posedge clk) j == 6 |-> D[j +: 4] === 4'b0010);

endmodule
