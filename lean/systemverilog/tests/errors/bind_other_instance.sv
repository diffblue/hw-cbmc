// a bind directive with a target instance adds the instance to that
// instance only (23.11): `u2` has no `c`
module chk; logic x; endmodule
module leaf; endmodule
module top;
  leaf u1();
  leaf u2();
  wire w1 = u1.c.x;
  wire w2 = u2.c.x;
endmodule

bind top.u1 chk c();
