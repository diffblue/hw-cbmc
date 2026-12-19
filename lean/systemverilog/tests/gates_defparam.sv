// 28: gate primitives; 23.10.1: defparam; 3.14.2: timeunit.
module sub;
  parameter int W = 2;
  logic [W-1:0] q;
endmodule
module m (input logic a, b, c, output wire y1, y2, y3, y4);
  timeunit 1ns;
  timeprecision 1ps;
  wire [3:0] v, va, vb;
  and  g1 (y1, a, b, c);
  nand #(2) (y2, a, b);
  or   #(1, 2) g3 (y3, a, b);
  nor  (strong0, weak1) g4 (y4, a, b);
  xor  gx [3:0] (v, va, vb);
  wire n1, n2;
  buf  b1 (n1, n2, a);
  not  #3 i1 (w, b);
  bufif1 e1 (en_out, a, b);
  notif0 #(1, 2, 3) e2 (en_out2, a, b);
  pullup (pu);
  pulldown (strong0) (pd);
  nmos  s1 (so1, a, b);
  cmos  s2 (so2, a, b, c);
  tran  t1 (ta, tb);
  tranif1 t2 (tc, td, a);
  sub u ();
  sub u2 ();
  defparam u.W = 4, u2.W = 3;
  specify
    (a => y1) = (1, 2);
    specparam tRise = 5;
  endspecify
endmodule
