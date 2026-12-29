module main(input clk, input [3:0] a, input signed [3:0] s);

  // An assignment to a packed array with two dimensions is an assignment
  // to the vector that the array subdivides (1800-2017 7.4.1): the size
  // of the array is the context for the right-hand side, which is
  // sign-extended if it is signed (1800-2017 10.7, 11.8).
  wire [1:0][3:0] w1 = '1;
  wire [1:0][3:0] w2 = a + 4'hf;
  wire [1:0][3:0] w3 = s;
  wire [1:0][3:0] w4 = -4'sd2;
  wire [1:0][3:0] w5 = {a, a, a};
  wire [1:0][3:0] w6 = a[0] ? '1 : '0;
  wire [1:0][3:0] w7 = 2.6;
  logic [1:0][3:0] v1 = '1;
  logic [1:0][3:0] v2;
  bit [0:1][3:0] v3;

  always_comb v2 = a + 4'hf;
  always_ff @(posedge clk) v3 <= s;

  p1: assert property (@(posedge clk) w1 == 8'hff && w1[1] == 4'hf);
  p2: assert property (@(posedge clk) w2 == {4'h0, a} + 8'h0f);
  p3: assert property (@(posedge clk) w3 == {{4{s[3]}}, s} && w3[0] == s);
  p4: assert property (@(posedge clk) w4 == 8'hfe && w4[0] == 4'he);
  p5: assert property (@(posedge clk) w5 == {a, a} && w5[1] == a);
  p6: assert property (@(posedge clk) w6 == {8{a[0]}});
  p7: assert property (@(posedge clk) w7 == 8'h03);
  p8: assert property (@(posedge clk) v1 == 8'hff && v2 == w2);
  p9: assert property (@(posedge clk) s == -4'sd3 |=> v3[0] == 4'hf);
  p10: assert property (@(posedge clk) a == 4'h1 |-> w2[1] == 4'h0);

endmodule
