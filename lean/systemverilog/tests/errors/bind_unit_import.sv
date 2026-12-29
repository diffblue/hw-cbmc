// a name imported into the compilation-unit scope is not visible in a
// bind directive either (23.11)
package pk; logic [7:0] w = 5; endpackage
import pk::w;
module chk (input logic [7:0] v); endmodule
module tgt; endmodule
module top; tgt t (); endmodule
bind tgt chk c (w);
