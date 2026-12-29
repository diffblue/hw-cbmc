// as bind_defparam.sv, for a defparam below the bound instance, with an
// upward name (23.11, 23.8)
module leaf #(parameter int P = 1) (); endmodule
module sub (); defparam t.l.P = 9; endmodule
module chk (); sub s (); endmodule
module tgt (); leaf l (); endmodule
module top; tgt t (); endmodule
bind tgt chk c ();
