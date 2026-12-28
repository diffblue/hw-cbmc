// the name of a bound instance clashes with a name imported into the
// target scope (23.11, 3.13, 26.3): `n` is a wildcard import candidate
// that a reference of the target scope has imported
package pk; logic n; endpackage
module chk (); endmodule
module tgt; import pk::*; wire u = n; endmodule
module top; tgt t (); endmodule
bind tgt chk n ();
