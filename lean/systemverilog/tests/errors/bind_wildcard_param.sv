// as bind_wildcard.sv, in a parameter value (23.11)
package pk; parameter int K = 3; endpackage
module chk #(parameter int P = 0) (); endmodule
module tgt; import pk::*; endmodule
module top; tgt t (); endmodule
bind tgt chk #(.P(K)) c ();
