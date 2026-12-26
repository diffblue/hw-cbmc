module main(input clk, input en);
  reg [3:0] a = 0;
  always @(posedge clk) if(en) a <= a + 1;

  // 1800-2017 9.4.2.3: the property holds when sampled at the ticks
  // of the default clocking only. The condition must not be dropped.
  default clocking cb @(posedge clk iff en);
  endclocking

  p1: assert property (a == 1 |=> a == 2);
endmodule
