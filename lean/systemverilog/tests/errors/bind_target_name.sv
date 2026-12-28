// the first name of the target instance of a bind directive is not found
// (23.8, 23.11)
module chk; endmodule
module leaf; endmodule
module top;
  leaf u1();
  bind nosuch.u1 chk c();
endmodule
