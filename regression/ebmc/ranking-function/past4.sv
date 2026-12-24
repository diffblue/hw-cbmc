// The counter passes 1 again and again, and hence $past(cnt) is 1
// again and again.

module top(input clk);

  reg [2:0] cnt = 0;

  always @(posedge clk)
    if(cnt == 0)
      cnt <= 3'd5;
    else
      cnt <= cnt - 1;

  live: assert property (s_eventually $past(cnt) == 1);

endmodule
