// Gate primitives (28.4) are operators: and, nand, or, nor, xor and xnor
// with two or more inputs (the first terminal is the output), buf and not
// with several outputs (the last terminal is the input, 28.5).  The
// outputs drive single bits of the vector g, each bit with its own driver;
// the delay of x7 is ignored (warning).
module gates(input logic a, b, c, input logic [3:0] v, output wire [9:0] g,
             output wire n1, n2, b1, b2);
  and  (g[0], a, b);
  nand (g[1], a, b, c);
  or   (g[2], a, b);
  nor  (g[3], a, b, c);
  xor  (g[4], a, b, c);
  xnor (g[5], a, b);
  and  (g[6], v[0], a);
  xor  #2 x7 (g[7], v[3], v[2], v[1], v[0]);
  assign g[9:8] = {a, ~a};
  not  (n1, n2, a);
  buf  (b1, b2, v[0]);
endmodule
