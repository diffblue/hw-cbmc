// Nets connected to output ports (23.3.3.7) by the entire net, a
// part-select, a bit-select or a concatenation: the bits of a port that
// is a net and that the instance does not drive do not drive the
// connection, so the bits of tri0/tri1 nets without a driver have the
// pull value 0/1 (6.6.5).
module leaf(output [2:0] q, input d);
  assign q[0] = d;
endmodule
module mid(output [3:0] q, input d);
  leaf l(q[2:0], d);
endmodule
module one #(parameter B = 0) (output [2:0] q, input d);
  assign q[B] = d;
endmodule
module none1(output q);
endmodule
module pulled(output tri1 [1:0] q, input d);
  assign q[0] = d;
endmodule
module var_out(output logic [2:0] q, input d);
  assign q[0] = d;
endmodule
module main(input d);
  tri1 [4:0] c;
  leaf sc(c[3:1], d);
  tri0 e0, e2;
  tri1 e1;
  leaf se({e2, e1, e0}, d);
  tri1 [2:0] b;
  leaf sb(b, d);
  tri1 [2:0] f;
  one #(0) sf0(f, d);
  one #(2) sf2(f, !d);
  tri1 [5:0] h;
  leaf sh0(h[2:0], d);
  leaf sh1(h[5:3], !d);
  tri1 [2:0] t;
  none1 st(t[1]);
  tri1 [5:0] n;
  mid sn(n[4:1], d);
  wire [3:0] w;
  leaf sw0(w[1:0], d);
  leaf sw1(w[3:2], !d);
  // a concatenation of nets of different net types
  tri0 m0;
  tri1 m1;
  wire m2;
  wand m3;
  wor m4;
  leaf sm0({m1, m0, m2}, d);
  leaf sm1({m0, m4, m3}, !d);
  // the pull of a port passes to a net without one (Table 23-1)
  wire [2:0] p;
  pulled sp(p[1:0], d);
  // an output variable drives all its bits
  tri1 [3:0] v;
  var_out sv(v[2:0], d);
  // a tri1 net with a driver in the module
  tri1 [1:0] u;
  assign u[1] = d;

  p0: assert final (c == {3'b111, d, 1'b1});
  p1: assert final ({e2, e1, e0} == {2'b01, d});
  p2: assert final (b == {2'b11, d});
  p3: assert final (f == {!d, 1'b1, d});
  p4: assert final (h == {2'b11, !d, 2'b11, d});
  p5: assert final (t == 3'b111);
  p6: assert final (n == {4'b1111, d, 1'b1});
  p7: assert final (w[0] == d && w[2] == !d);
  p8: assert final (m3 == !d && m2 == d && m1 == 1 && m0 == 0);
  p9: assert final (p[1:0] == {1'b1, d});
  p10: assert final (v[3] == 1 && v[0] == d);
  p11: assert final (u == {d, 1'b1});
endmodule
