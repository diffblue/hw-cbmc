// Gate primitives (28.4, 28.5, 28.6): four-state truth tables, gate
// delays, multiple outputs of buf and not, and defparam (23.10.1).
module sub;
  parameter int W = 1;
  initial #20 $display("W=%0d", W);
endmodule

module top;
  logic a, b, en;
  wire ya, yn, yo, ynr, yx, yxn, b1, b2, n1, t1, t0, f1, f0, yd;
  and   g1 (ya, a, b);
  nand  g2 (yn, a, b);
  or    g3 (yo, a, b);
  nor   g4 (ynr, a, b);
  xor   g5 (yx, a, b);
  xnor  g6 (yxn, a, b);
  buf   g7 (b1, b2, a);
  not   g8 (n1, a);
  bufif1 g9 (t1, a, en);
  bufif0 g10 (t0, a, en);
  notif1 g11 (f1, a, en);
  notif0 g12 (f0, a, en);
  and   #3 g13 (yd, a, b);
  sub u ();
  defparam u.W = 7;
  initial begin
    en = 1;
    a = 0; b = 0;
    #5 $display("%b%b %b%b%b%b%b%b %b%b%b %b%b%b%b %b", a, b, ya, yn, yo, ynr, yx, yxn, b1, b2, n1, t1, t0, f1, f0, yd);
    a = 1; b = 1;
    #1 $display("%b%b %b%b%b%b%b%b %b%b%b %b%b%b%b %b", a, b, ya, yn, yo, ynr, yx, yxn, b1, b2, n1, t1, t0, f1, f0, yd);
    #3 $display("%b%b %b%b%b%b%b%b %b%b%b %b%b%b%b %b", a, b, ya, yn, yo, ynr, yx, yxn, b1, b2, n1, t1, t0, f1, f0, yd);
    a = 1'bx; b = 0; en = 0;
    #5 $display("%b%b %b%b%b%b%b%b %b%b%b %b%b%b%b %b", a, b, ya, yn, yo, ynr, yx, yxn, b1, b2, n1, t1, t0, f1, f0, yd);
    a = 1'bz; b = 1; en = 1'bx;
    #5 $display("%b%b %b%b%b%b%b%b %b%b%b %b%b%b%b %b", a, b, ya, yn, yo, ynr, yx, yxn, b1, b2, n1, t1, t0, f1, f0, yd);
  end
endmodule
