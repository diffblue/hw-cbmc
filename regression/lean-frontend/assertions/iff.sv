// The condition of a clocking event (1800-2017 9.4.2.3) restricts the clock
// ticks, and must not be dropped: p0, p1, p2 and p3 would get the wrong
// verdict.
module main(input clk, input en);
  reg x = 0;
  always @(posedge clk) x <= !x;

  reg [3:0] a = 0;
  always @(posedge clk) if(en) a <= a + 1;

  // explicit clocking event
  p0: assert property (@(posedge clk iff en) x |=> !x);

  // the clocking event of a named sequence
  sequence s;
    @(posedge clk iff en) a == 1 ##1 a == 2;
  endsequence
  p1: assert property (@(posedge clk) a == 1 |-> s);

  // the clocking event of an assumption
  p2: assume property (@(posedge clk iff en) a == 0);

  // default clocking
  default clocking cb @(posedge clk iff en);
  endclocking
  p3: assert property (a == 1 |=> a == 2);

  p4: assert property (@(posedge clk) x |=> !x);
endmodule
