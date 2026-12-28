// as bind_param_ref_range.sv, in the value of a parameter (23.11)
module chk #(parameter int W = 4) (); endmodule
module tgt (); endmodule
module top;
  tgt t ();
  localparam int L = t.c.W;
endmodule
bind tgt chk #(.W(6)) c ();
