// as bind_param_ref_param.sv: `sub` refers to the parameter in a
// constant expression, which is legal in its instance in the bound
// instance `c`, but not in its instance `s2` outside of it (23.11)
module sub (); localparam int Z = top.t.c.W; endmodule
module chk #(parameter int W = 4) (); sub s (); endmodule
module tgt (); endmodule
module top; tgt t (); sub s2 (); endmodule
bind tgt chk #(.W(6)) c ();
