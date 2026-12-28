module main(input [1:0] n, input [7:0] b);

  // powers with a constant base and a non-constant exponent
  // (1800-2017 11.4.3)
  p0: assert final (n != 0 || 8'd3 ** n == 1);
  p1: assert final (n != 1 || 8'd3 ** n == 3);
  p2: assert final (n != 2 || 8'd3 ** n == 9);
  p3: assert final (n != 3 || 8'd3 ** n == 27);

  // 243 * 3 = 729 is 217 modulo 256
  wire [2:0] e = {1'b1, n};
  p4: assert final (n != 2 || 8'd3 ** e == 8'd217);

  // non-constant base
  p5: assert final (n != 2 || b ** n == 8'(b * b));

  // base two
  p6: assert final (n != 3 || 8'd2 ** n == 8);

  p7: assert final (8'd3 ** n != 27);

endmodule
