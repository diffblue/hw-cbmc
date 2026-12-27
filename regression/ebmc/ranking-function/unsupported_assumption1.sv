// An assumption that the check does not use.

module top(input clk, input rdy);

  reg [2:0] cnt = 0;

  always @(posedge clk)
    if(cnt == 0)
      cnt <= 3'd5;
    else
      cnt <= cnt - 1;

  a: assume property (rdy |=> !rdy);
  live: assert property (s_eventually cnt == 0);

endmodule
