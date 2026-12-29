// a target scope is a module or an interface, also when the directive is
// in a module, where the name could also be that of an instance (23.11)
program p; endprogram
module chk; endmodule
module top;
  p u ();
  bind p chk c ();
endmodule
