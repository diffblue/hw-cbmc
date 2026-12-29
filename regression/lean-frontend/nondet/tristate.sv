// A net that is not driven (z) has any value, or its pull.
module main(input clk, input d, input en);
  wire q; tri1 p; wire s; wire u;
  bufif1 g0(q, d, en);
  notif0 g1(p, d, en);
  nmos g2(s, d, en);
  pulldown g3(u);
  bufif1 g4(u, d, en);

  p0: assert property (@(posedge clk) en |-> q == d);
  p1: assert property (@(posedge clk) q == d);
  p2: assert property (@(posedge clk) p == (en | !d));
  p3: assert property (@(posedge clk) en |-> s == d);
  p4: assert property (@(posedge clk) u == (en & d));
endmodule
