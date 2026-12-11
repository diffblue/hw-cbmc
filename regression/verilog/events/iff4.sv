module main(input clk, input en);
  reg [3:0] a = 0;
  always @(posedge clk) if(en) a <= a + 1;

  // 1800-2017 9.4.2.3: the sequence matches when sampled at the ticks
  // of its clocking event only. The condition must not be dropped.
  sequence s;
    @(posedge clk iff en) a == 1 ##1 a == 2;
  endsequence

  p1: assert property (a == 1 |-> s);
endmodule
