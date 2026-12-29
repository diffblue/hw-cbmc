// a bind directive does not import a wildcard import candidate of its
// target scope (23.11): no reference of `tgt` has imported `w`
package pk; logic [7:0] w = 5; endpackage
module chk (input logic [7:0] v); endmodule
module tgt; import pk::*; endmodule
module top; tgt t (); endmodule
bind tgt chk c (w);
