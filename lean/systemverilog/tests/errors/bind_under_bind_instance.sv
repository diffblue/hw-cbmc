// a bind directive cannot bind into an instance created by a bind
// directive (23.11)
module chk; endmodule
module chk2; endmodule
module leaf; endmodule
module top;
  leaf u();
endmodule

bind leaf chk c();
bind top.u.c chk2 c2();
