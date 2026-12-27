// 29: user-defined primitives.
primitive mux2 (output y, input s, a, b);
  table
  // s a b : y
     0 1 ? : 1;
     0 0 ? : 0;
     1 ? 1 : 1;
     1 ? 0 : 0;
     x 0 0 : 0;
     x 1 1 : 1;
  endtable
endprimitive
primitive dff (q, clk, d);
  output q; reg q;
  input clk, d;
  initial q = 1'b0;
  table
  // clk d : q : q+
     r   0 : ? : 0;
     r   1 : ? : 1;
     f   ? : ? : -;
     ?   * : ? : -;
     (0x) ? : ? : -;
  endtable
endprimitive
module m (input logic s, a, b, clk, output wire y, q);
  mux2 u1 (y, s, a, b);
  dff #1 u2 (q, clk, y);
endmodule
