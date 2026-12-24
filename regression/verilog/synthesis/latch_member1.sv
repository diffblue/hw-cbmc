// Latch inference for a member of a packed struct and for an element
// of an unpacked array.
module main(input clk, input en, input [3:0] d);
  struct packed { logic [3:0] x, y; } s;
  reg [3:0] m[0:1];
  always @(en or d) if(en) s.x = d;
  always @(en or d) if(en) m[1] = d;
  p0: assert property (@(posedge clk) en |-> s.x == d && m[1] == d);
  p1: assert property (@(posedge clk) ##1 !en |-> s.x == $past(s.x));
  p2: assert property (@(posedge clk) ##1 !en |-> m[1] == $past(m[1]));
  n0: assert property (@(posedge clk) s.x == d);
endmodule
