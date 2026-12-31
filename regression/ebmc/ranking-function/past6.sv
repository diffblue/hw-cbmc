// The counter decrements in every second state only: it keeps its
// value in the state after a change.

module top(input clk);

  reg [2:0] cnt = 0;

  always @(posedge clk)
    if(cnt == 0)
      cnt <= 3'd5;
    else if($past(cnt, 1) == cnt)
      cnt <= cnt - 1;

  live: assert property (s_eventually cnt == 0);

endmodule
