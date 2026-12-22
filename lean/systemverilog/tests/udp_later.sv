// 29.3, A.5.4: instances of user-defined primitives declared after the
// module that instantiates them (the parser does not know the name yet;
// Rewrite.udpInstItem turns the instance into a UDP instance).
module top (input wire s, a, b, clk, output wire y, q, output wire [1:0] z);
  mux2 u1 (y, s, a, b);
  dff #(1, 2) u2 (q, clk, y);
  mux2 u3 [1:0] (z, s, {a, b}, {b, a});
  if (1) begin : g
    wire w;
    mux2 u4 (w, s, a, b);
  end
endmodule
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
  table
  // clk d : q : q+
     r   0 : ? : 0;
     r   1 : ? : 1;
     f   ? : ? : -;
     ?   * : ? : -;
  endtable
endprimitive
