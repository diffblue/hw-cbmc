// a bind directive cannot bind into a scope below an instance created by
// a bind directive (23.11): `inner` is instantiated in the bound `chk`
module inner; endmodule
module chk;
  inner i();
endmodule
module chk2; endmodule
module leaf; endmodule
module top;
  leaf u();
endmodule

bind leaf chk c();
bind inner chk2 c2();
