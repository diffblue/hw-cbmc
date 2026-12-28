// the target scope of a bind directive is a module or an interface, not a
// program (23.11, A.1.4)
module chk; endmodule
program p; endprogram
module top;
  p u();
endmodule

bind p chk c();
