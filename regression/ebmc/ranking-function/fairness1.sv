// The counter only leaves 1 when rdy holds; the property
// needs the fairness assumption.

module top(input clk, input rdy);

  reg [2:0] cnt = 0;

  always @(posedge clk)
    if(cnt == 0)
      cnt <= 3'd5;
    else if(cnt != 1 || rdy)
      cnt <= cnt - 1;

  fair: assume property (s_eventually rdy);
  live: assert property (s_eventually cnt == 0);

endmodule
