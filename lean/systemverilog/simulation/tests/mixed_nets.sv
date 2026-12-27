// A mix of net types and drivers: an inout port driven from two instances
// (23.3.3.1), wired nets, tri0/tri1, supply nets, resistive MOS switches,
// cmos, tran and rtran (28.8-28.9, 28.14), forcing a bit of a resolved net.
module sub(inout wire p, input en, input v);
  bufif1 (p, v, en);
endmodule
module top;
  logic a, b, en1, en2, v1, v2;
  wand wa; wor wo; tri0 t0; tri1 t1; supply0 g; supply1 vcc;
  wire [3:0] bus;
  wire w, rn, rp, cm, tr1, tr2, rt1, rt2;
  tri [1:0] tb;
  assign wa = a; assign wa = b;
  assign wo = a; assign wo = b;
  assign t0 = a; assign t1 = b;
  assign bus[1:0] = {a, b};
  assign bus[2] = a;
  assign bus[2] = b;
  sub s1 (bus[3], en1, v1);
  sub s2 (bus[3], en2, v2);
  assign w = a;
  assign w = b;
  rnmos (rn, vcc, a);
  rpmos (rp, g, a);
  cmos (cm, a, b, ~b);
  assign (weak1, weak0) tr1 = a;
  tran (tr1, tr2);
  assign (supply1, supply0) rt1 = b;
  rtran (rt1, rt2);
  assign tb = {a, b};
  initial begin
    $monitor("%0t a=%b b=%b wa=%b wo=%b t0=%v t1=%v g=%v vcc=%v bus=%b w=%b rn=%v rp=%v cm=%v tr=%v %v rt=%v %v tb=%v",
      $time, a, b, wa, wo, t0, t1, g, vcc, bus, w, rn, rp, cm, tr1, tr2, rt1, rt2, tb);
    a = 0; b = 0; en1 = 0; en2 = 0; v1 = 0; v2 = 1;
    #1 a = 1; en1 = 1;
    #1 b = 1; en2 = 1;
    #1 a = 1'bz; b = 1'bx; en1 = 0;
    #1 a = 0; b = 1'bz;
    #1 force bus[1] = 1'b1; force w = 1'b0;
    #1 a = 1;
    #1 release bus[1]; release w;
  end
endmodule
