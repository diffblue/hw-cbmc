// the target instance of a bind directive does not exist (23.11)
module chk; endmodule
module leaf; endmodule
module top;
  leaf u1();
endmodule

bind top.no_such_instance chk c();
