// two bind directives add an instance of the same name to a scope (23.11)
module chk; endmodule
module leaf; endmodule
module top;
  leaf u1();
  leaf u2();
endmodule

bind leaf chk c();
bind top.u2 chk c();
