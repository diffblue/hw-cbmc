// as bind_param_ref_range.sv, in a generate condition (23.11)
module chk #(parameter int W = 4) (); endmodule
module tgt (); endmodule
module top;
  tgt t ();
  if (t.c.W == 6) begin : g
  end
endmodule
bind tgt chk #(.W(6)) c ();
