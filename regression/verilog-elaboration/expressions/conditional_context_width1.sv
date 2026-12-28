module main(input c, input [7:0] d);

  // The operands of ?: get the width of the context (1800-2017 11.6.1,
  // 11.8.2), also when both are narrower: 3'd7 + 3'd1 has 8 bits here.
  wire [7:0] w1 = c ? 3'd0 : 3'd7 + 3'd1;
  p0: assert final (c || w1 == 8);

  // a shift by a part-select
  wire [7:0] w2 = c ? 3'd0 : 3'd1 << d[2:0];
  p1: assert final (c || w2 == (8'd1 << d[2:0]));

endmodule
