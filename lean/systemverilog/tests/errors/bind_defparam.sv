// a defparam in an instance created by a bind directive does not change
// parameters outside of it (23.11, like 23.10.1 for generate blocks)
module leaf #(parameter int P = 1) (); endmodule
module chk ();
  defparam top.t.l.P = 7;
endmodule
module tgt (); leaf l (); endmodule
module top; tgt t (); endmodule
bind tgt chk c ();
