module main(
  input clk,
  input [1:0][1:0] n,
  input [0:1][1:0] k,
  input [1:0] i);

  // A packed array with two dimensions that is used as a whole is the
  // vector of its bits (1800-2017 7.4.1): as the index of a bit-select
  // and of an indexed part-select, as a condition, as the operand of
  // the bit-wise negation, and as an operand of the equality operators.
  wire [15:0] v = 16'h8421;
  wire [7:0] mem [4] = '{8'h11, 8'h22, 8'h33, 8'h44};
  wire [3:0] m = n;
  wire [3:0] km = k;

  wire b1 = v[n];
  wire [1:0] b2 = v[n +: 2];
  wire [7:0] b3 = mem[n[0]];
  wire [1:0] c1 = n ? 2'd1 : 2'd2;
  wire c2 = n && i[0];
  wire c3 = !n;
  reg c4;
  always_comb if(n) c4 = 1; else c4 = 0;
  wire [3:0] d1 = ~n;
  wire [1:0][1:0] d2 = ~n;

  p1: assert property (@(posedge clk) b1 == v[m] && b2 == v[m +: 2]);
  p2: assert property (@(posedge clk) b3 == mem[m[1:0]]);
  p3: assert property (@(posedge clk) c1 == (m != 0 ? 2'd1 : 2'd2));
  p4: assert property (@(posedge clk) c2 == (m != 0 && i[0]));
  p5: assert property (@(posedge clk) c3 == (m == 0) && c4 == (m != 0));
  p6: assert property (@(posedge clk) d1 == ~m && d2 == ~m && d2[1] == ~m[3:2]);

  // the ranges of n and k differ in their direction
  p7: assert property (@(posedge clk) (n == k) == (m == km));
  p8: assert property (@(posedge clk) (n != k) == (m != km));
  p9: assert property (@(posedge clk) (n === k) == (m == km));

  // 4'b0100 is not zero, but its least significant bit is
  p10: assert property (@(posedge clk) n == 4'b0100 |-> c1 == 2'd2);

endmodule
