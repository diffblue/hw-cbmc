// The ranking function decreases when rdy holds, but increases
// on another step.

module top(input clk, input rdy);

  reg [2:0] cnt = 0;

  always @(posedge clk)
    if(cnt == 0)
      cnt <= 3'd5;
    else if(rdy)
      cnt <= cnt - 1;
    else if(cnt == 2)
      cnt <= 3;

  fair: assume property (s_eventually rdy);
  live: assert property (s_eventually cnt == 0);

endmodule
