// a directive with a target scope and one with a target instance add
// instances of the same name to `top.t` (23.11)
module chk (); endmodule
module tgt; endmodule
module top; tgt t (); endmodule
bind tgt chk c ();
bind top.t chk c ();
