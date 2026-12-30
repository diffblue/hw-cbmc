// An instance drives a part of a variable, and a latch drives the rest.
module sub(input i, output [1:0] o);
  assign o = {i, i};
endmodule

module main(input clk, input en, input [1:0] d, input x);
  logic [3:0] q;
  sub u(.i(x), .o(q[1:0]));
  always @(en or d) if(en) q[3:2] = d;
  p0: assert property (@(posedge clk) q[1:0] == {x, x});
  p1: assert property (@(posedge clk) en |-> q[3:2] == d);
  n0: assert property (@(posedge clk) ##1 !en |-> q[1:0] == $past(q[1:0]));
endmodule
