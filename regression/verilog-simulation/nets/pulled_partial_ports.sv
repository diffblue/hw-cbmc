// Nets connected to an output or inout port by a part-select, a
// bit-select or a concatenation (23.3.3.7): the bits of the port that the
// child does not drive are z and do not drive the net, so a bit of a
// tri0/tri1 net without another driver has its pull value (6.6.5) and the
// other drivers of wired nets resolve alone (6.6.3, 6.6.4).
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
module weakdrv(output [2:0] q);
  assign (weak0, weak1) q[1] = 1'b0;
endmodule
module bidir(inout [2:0] q, input d);
  assign q[0] = d;
endmodule
module nonansi(q, d);
  output [2:0] q;
  input d;
  assign q[0] = d;
endmodule
module portexpr(.q({a, b}), d);
  output a, b;
  wire a, b;
  input d;
  assign b = d;
endmodule
module var_out(output logic [2:0] q, input d);
  assign q[0] = d;
endmodule
module main;
  logic d0 = 0, d1 = 1;
  // part-select, concatenation, two instances
  tri1 [4:0] c;
  leaf sc(c[3:1], d0);
  tri0 e0, e2;
  tri1 e1;
  leaf se({e2, e1, e0}, d0);
  tri1 [5:0] h;
  leaf sh0(h[2:0], d0);
  leaf sh1(h[5:3], d0);
  tri0 [5:0] g;
  leaf sg0(g[2:0], d1);
  leaf sg1(g[5:3], d1);
  // bit-select of an undriven port
  tri1 [2:0] t;
  none1 st(t[1]);
  // nested hierarchy: the port is passed on by a part-select
  tri1 [5:0] n;
  mid sn(n[4:1], d0);
  // wired nets with drivers of different bits
  wand [3:0] wa;
  leaf swa0(wa[2:0], d0);
  one #(2) swa1(wa[3:1], d1);
  wor [3:0] wo;
  leaf swo0(wo[2:0], d1);
  one #(2) swo1(wo[3:1], d0);
  triand [3:0] ta;
  leaf sta(ta[3:1], d0);
  trior [3:0] to;
  leaf sto(to[3:1], d1);
  wire [3:0] w;
  leaf sw0(w[1:0], d1);
  leaf sw1(w[3:2], d0);
  // a concatenation of nets of different net types
  tri0 m0;
  tri1 m1;
  wire m2;
  wand m3;
  wor m4;
  leaf sm0({m1, m0, m2}, d0);
  leaf sm1({m0, m4, m3}, d1);
  // strengths pass through the port connection (a pull beats a weak
  // driver, 28.12)
  tri1 [3:0] s;
  weakdrv ss(s[2:0]);
  wire [3:0] sw;
  weakdrv ssw(sw[2:0]);
  // inout ports
  tri1 [4:0] io;
  bidir sio(io[3:1], d0);
  tri0 io0;
  tri1 io1, io2;
  bidir sio2({io2, io1, io0}, d1);
  // a non-ANSI port and a port expression
  tri1 [3:0] na;
  nonansi sna(na[3:1], d0);
  tri1 [2:0] pe;
  portexpr spe(pe[1:0], d0);
  // an output variable is x until assigned (6.8)
  tri1 [3:0] v;
  var_out sv(v[2:0], d0);
  initial #1 begin
    $display("c=%b e=%b h=%b g=%b", c, {e2, e1, e0}, h, g);
    $display("t=%b n=%b", t, n);
    $display("wa=%b wo=%b ta=%b to=%b w=%b", wa, wo, ta, to, w);
    $display("m=%b%b%b%b%b", m4, m3, m2, m1, m0);
    $display("s=%b s[1]=%v sw=%b sw[1]=%v", s, s[1], sw, sw[1]);
    $display("io=%b io2..0=%b", io, {io2, io1, io0});
    $display("na=%b pe=%b v=%b", na, pe, v);
    // the driven bits follow their drivers
    d0 = 1; d1 = 0;
    #1 $display("c=%b e=%b g=%b n=%b wa=%b io=%b", c, {e2, e1, e0}, g, n, wa, io);
  end
endmodule
