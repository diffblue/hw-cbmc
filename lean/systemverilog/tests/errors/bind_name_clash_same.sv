// two instances of one bind directive have the same name (23.11, 3.13)
module chk (); endmodule
module tgt; endmodule
module top; tgt t (); endmodule
bind tgt chk c (), c ();
