module main(input clk, input rst, input a);
  reg q = 0;
  always @(posedge clk) q <= q | a;   // q never falls
  wire w = q & !rst;
  // w falls only when rst rises, and then the attempt is disabled:
  // no attempt succeeds (1800-2017 16.12, 16.14.3)
  c1: cover property (@(posedge clk) disable iff (rst) w ##1 !w);
  // the same, as a property that is not a sequence
  c2: cover property (@(posedge clk) disable iff (rst) w and nexttime !w);
  // covered with rst low in both cycles
  c3: cover property (@(posedge clk) disable iff (rst) !w ##1 w);
endmodule
