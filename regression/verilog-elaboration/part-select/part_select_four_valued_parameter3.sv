module main(input clk, input [3:0] j, input signed [3:0] s);

  // The x and z bits of the result of a part-select of a localparam with
  // x and z bits (1800-2017 11.5.1), for descending and ascending ranges
  // (1800-2017 7.4.1) and for ranges that do not start at 0.
  localparam logic [7:0] D = 8'b1010_x0z1;  // D[0] is the lsb
  localparam logic [0:7] A = 8'b1010_x0z1;  // A[7] is the lsb
  localparam logic [11:4] O = 8'b1010_x0z1; // O[4] is the lsb
  localparam logic [-4:3] N = 8'b1010_x0z1; // N[3] is the lsb

  // [msb:lsb]
  c0: assert property (@(posedge clk) D[3:0] === 4'bx0z1);
  c1: assert property (@(posedge clk) D[5:2] === 4'b10x0);
  c2: assert property (@(posedge clk) A[4:7] === 4'bx0z1);
  c3: assert property (@(posedge clk) A[2:5] === 4'b10x0);
  c4: assert property (@(posedge clk) O[9:6] === 4'b10x0);
  c5: assert property (@(posedge clk) N[-2:1] === 4'b10x0);

  // [base +: width] and [base -: width] with a constant base
  d0: assert property (@(posedge clk) D[2 +: 4] === 4'b10x0);
  d1: assert property (@(posedge clk) D[5 -: 4] === 4'b10x0);
  d2: assert property (@(posedge clk) A[2 +: 4] === 4'b10x0);
  d3: assert property (@(posedge clk) A[5 -: 4] === 4'b10x0);
  d4: assert property (@(posedge clk) O[6 +: 4] === 4'b10x0);
  d5: assert property (@(posedge clk) N[1 -: 4] === 4'b10x0);

  // [base +: width] and [base -: width] with a variable base
  v0: assert property (@(posedge clk) j == 2 |-> D[j +: 4] === 4'b10x0);
  v1: assert property (@(posedge clk) j == 5 |-> D[j -: 4] === 4'b10x0);
  v2: assert property (@(posedge clk) j == 2 |-> A[j +: 4] === 4'b10x0);
  v3: assert property (@(posedge clk) j == 5 |-> A[j -: 4] === 4'b10x0);
  v4: assert property (@(posedge clk) j == 9 |-> O[j -: 4] === 4'b10x0);
  v5: assert property (@(posedge clk) s == -2 |-> N[s +: 4] === 4'b10x0);

  // the x and the z are not confused, and are not read as 0 or 1
  n0: assert property (@(posedge clk) D[3:0] === 4'bz0x1);
  n1: assert property (@(posedge clk) j == 2 |-> D[j +: 4] === 4'b1000);

endmodule
