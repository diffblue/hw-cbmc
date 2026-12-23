// A transparent latch (1800-2017 9.2.2.3) follows its data input while
// the enable is active, and holds its value otherwise. The latch must not
// constrain its inputs: d is a free input, hence n0 fails.
module main(input clk, input en, input [7:0] d);
  reg [7:0] q;
  always @(en or d)
    if(en) q = d;
  n0: assert property (@(posedge clk) en && $past(en) |-> d == $past(d));
  p0: assert property (@(posedge clk) en |-> q == d);
  p1: assert property (@(posedge clk) ##1 (!en -> q == $past(q)));
endmodule
