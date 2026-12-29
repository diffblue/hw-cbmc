// as bind_param_ref_param.sv, in the target scope, where the bound
// instance is added at the end (23.11)
module chk #(parameter int W = 4) (); endmodule
module tgt (); localparam int L = c.W; endmodule
module top; tgt t (); endmodule
bind tgt chk #(.W(6)) c ();
