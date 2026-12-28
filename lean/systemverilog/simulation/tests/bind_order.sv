// The order of bind directives does not matter (23.11): the instance of
// the first directive is connected to a variable of the instance of the
// second one, which is also bound at the end of `tgt`.
module src (); logic [7:0] x = 8'd42; endmodule
module use_ (input logic [7:0] v); initial #1 $display("%m v=%0d", v); endmodule
module tgt (); endmodule
module top; tgt t (); endmodule
bind tgt use_ u (s.x);
bind tgt src s ();
