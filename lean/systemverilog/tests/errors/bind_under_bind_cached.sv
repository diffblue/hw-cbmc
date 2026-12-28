// as bind_under_bind.sv, but `chk` is also instantiated in the design,
// where its instance `i` of `inner` is a legal target, before it is bound
// into `leaf` (23.11)
module inner; endmodule
module chk;
  inner i();
endmodule
module chk2; endmodule
module leaf; endmodule
module top;
  chk first();
  leaf u();
endmodule

bind inner chk2 c2();
bind leaf chk c();
