// a target instance that is not an instance of the target scope (23.11)
module chk; endmodule
module a; endmodule
module b; endmodule
module top;
  a u1();
  b u2();
endmodule

bind a : top.u1, top.u2 chk c();
