// the name of a bound instance clashes with a port of the target scope
// (23.11, 3.13), here of a non-ANSI port without a net declaration
module chk (); endmodule
module tgt (a);
  input a;
endmodule
module top; logic x; tgt t (x); endmodule
bind tgt chk a ();
