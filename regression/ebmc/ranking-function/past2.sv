// cnt is stuck at 5. The fairness assumption holds when a = 1 forever,
// so the property does not hold.

module top(input clk, input a);

  reg [2:0] cnt = 0;

  always @(posedge clk)
    if(cnt == 0)
      cnt <= 3'd5;

  fair: assume property (s_eventually $past(a));
  live: assert property (s_eventually cnt == 0);

endmodule
