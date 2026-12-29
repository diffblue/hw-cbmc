// the declarations of the compilation-unit scope are not visible in a
// bind directive (23.11), also in a directive of the compilation unit
logic [7:0] uw = 9;
module chk (input logic [7:0] v); endmodule
module tgt; endmodule
module top; tgt t (); endmodule
bind tgt chk c (uw);
