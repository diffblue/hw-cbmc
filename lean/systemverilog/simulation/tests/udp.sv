// User-defined primitives (29): the examples of 29.4 to 29.10 -- a
// multiplexer, a latch, edge-sensitive D flip-flops, an SR flip-flop with an
// initial value, a JK flip-flop mixing level and edge entries -- and the
// initial value propagated through delayed gates (29.7, Figure 29-1),
// delays and strengths of UDP instances (29.8), and arrays of instances.
primitive multiplexer (mux, control, dataA, dataB);
  output mux;
  input control, dataA, dataB;
  table
    0 1 ? : 1 ;
    0 0 ? : 0 ;
    1 ? 1 : 1 ;
    1 ? 0 : 0 ;
    x 0 0 : 0 ;
    x 1 1 : 1 ;
  endtable
endprimitive
primitive latch (q, ena_, data);
  output q; reg q;
  input ena_, data;
  table
    0 1 : ? : 1 ;
    0 0 : ? : 0 ;
    1 ? : ? : - ;
  endtable
endprimitive
primitive d_edge_ff (q, clock, data);
  output q; reg q;
  input clock, data;
  table
    (01) 0 : ? : 0 ;
    (01) 1 : ? : 1 ;
    (0?) 1 : 1 : 1 ;
    (0?) 0 : 0 : 0 ;
    (?0) ? : ? : - ;
    ? (??) : ? : - ;
  endtable
endprimitive
primitive srff (q, s, r);
  output q; reg q;
  input s, r;
  initial q = 1'b1;
  table
    1 0 : ? : 1 ;
    f 0 : 1 : - ;
    0 r : ? : 0 ;
    0 f : 0 : - ;
    1 1 : ? : 0 ;
  endtable
endprimitive
primitive jk_edge_ff (q, clock, j, k, preset, clear);
  output q; reg q;
  input clock, j, k, preset, clear;
  table
    ? ?? 01 : ? : 1 ;
    ? ?? *1 : 1 : 1 ;
    ? ?? 10 : ? : 0 ;
    ? ?? 1* : 0 : 0 ;
    r 00 00 : 0 : 1 ;
    r 00 11 : ? : - ;
    r 01 11 : ? : 0 ;
    r 10 11 : ? : 1 ;
    r 11 11 : 0 : 1 ;
    r 11 11 : 1 : 0 ;
    f ?? ?? : ? : - ;
    b *? ?? : ? : - ;
    b ?* ?? : ? : - ;
  endtable
endprimitive
primitive dff1 (q, clk, d);
  input clk, d;
  output q; reg q;
  initial q = 1'b1;
  table
    // clk d q q+
    r 0 : ? : 0 ;
    r 1 : ? : 1 ;
    f ? : ? : - ;
    ? * : ? : - ;
  endtable
endprimitive
module dff (q, qb, clk, d);
  input clk, d;
  output q, qb;
  dff1 g1 (qi, clk, d);
  buf #3 g2 (q, qi);
  not #5 g3 (qb, qi);
  initial #1 $display("29.7: %0t qi=%b q=%b qb=%b", $time, qi, q, qb);
  always @(qi, q, qb) $strobe("29.7: %0t qi=%b q=%b qb=%b", $time, qi, q, qb);
endmodule
// a combinational UDP written without spaces between the fields (29.4)
primitive mux2 (o, s, a, b);
  output o;
  input s, a, b;
  table
    01?:1;
    00?:0;
    1?1:1;
    1?0:0;
    x00:0;
    x11:1;
  endtable
endprimitive
module top;
  reg c, a, b, en, d, clk, s, r, j, k, p, cl;
  wire m, q, fq, sq, jq;
  multiplexer mx (m, c, a, b);
  latch l (q, en, d);
  d_edge_ff #3 ff (fq, clk, d);
  srff sr (sq, s, r);
  jk_edge_ff jk (jq, clk, j, k, p, cl);
  wire q1, q2;
  reg clk2;
  dff u (q1, q2, clk2, d);
  // strengths and arrays of instances
  wire ms;
  wire [3:0] mv;
  reg [3:0] sv;
  mux2 (weak0, pull1) ms1 (ms, c, a, b);
  multiplexer (strong0, strong1) ms2 (ms, c, b, a);
  mux2 #(2, 4) ma[3:0] (mv, sv, 4'b1100, 4'b1010);
  initial begin
    $monitor("%0t m=%b q=%b fq=%b sq=%b jq=%b ms=%v mv=%b", $time, m, q, fq, sq, jq, ms, mv);
    c = 0; a = 1; b = 0; en = 1; d = 0; clk = 0; s = 0; r = 0; j = 0; k = 0; p = 0; cl = 1;
    sv = 4'b0011;
    #10 c = 1; en = 0; sv = 4'b0101;
    #10 d = 1; clk = 1; p = 1; cl = 1;
    #10 c = 1'bx; a = 0; b = 0; clk = 0; j = 1; s = 1; sv = 4'bx01x;
    #10 clk = 1; a = 1'bx; s = 0;
    #10 clk = 0; r = 1; en = 1;
    #10 clk = 1'bx; d = 0;
    #10 clk = 1; k = 1;
    #10 clk = 0;
    #10 clk = 1;
    // the first transition of clk2, from x, is not in the table of dff1
    #10 clk2 = 0;
  end
endmodule
