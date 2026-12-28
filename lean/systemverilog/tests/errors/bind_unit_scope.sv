// as bind_unit_decl.sv, by the name `$unit::U` (23.11)
parameter int U = 7;
module chk #(parameter int P = 0) (); endmodule
module tgt; endmodule
module top; tgt t (); endmodule
bind tgt chk #(.P($unit::U)) c ();
