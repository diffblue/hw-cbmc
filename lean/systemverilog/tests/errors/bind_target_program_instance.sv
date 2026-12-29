// the target instance of a bind directive is an instance of a module or an
// interface, not of a program (23.11)
module chk; endmodule
program p; endprogram
module top;
  p u();
  bind u chk c();
endmodule
