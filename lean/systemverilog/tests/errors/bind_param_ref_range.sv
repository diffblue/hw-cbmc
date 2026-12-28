// a hierarchical reference to a parameter of an instance created by a
// bind directive is not used outside of it where a constant expression is
// required (23.11): a range
module chk #(parameter int W = 4) (); endmodule
module tgt (); endmodule
module top;
  tgt t ();
  logic [t.c.W-1:0] r;
endmodule
bind tgt chk #(.W(6)) c ();
