// as bind_unit_decl.sv, for a parameter that the target scope itself
// uses (23.11)
parameter int U = 7;
module chk #(parameter int P = 0) (); endmodule
module tgt; logic [7:0] q = U; endmodule
module top; tgt t (); endmodule
bind tgt chk #(.P(U)) c ();
