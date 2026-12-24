// A process reads the values of the variables that it assigns from
// before it executes (1800-2017 9.2.2.3). For a latch, these are the
// values in the previous state: `old' gets the previous value of q.
module main(input clk, input en, input [3:0] d);
  reg [3:0] q, old;
  always_latch
    if(en) begin
      old = q;
      q = d;
    end
  n0: assert property (@(posedge clk) en |-> old == q);
  p0: assert property (@(posedge clk) ##1 en |-> old == $past(q));
  p1: assert property (@(posedge clk) en |-> q == d);
endmodule
