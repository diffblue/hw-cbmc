// Two fairness assumptions. The ranking function decreases when
// rdy1 holds, but not always when rdy2 holds.

module top(input clk, input rdy1, input rdy2);

  reg [2:0] cnt = 0;

  always @(posedge clk)
    if(cnt == 0)
      cnt <= 3'd5;
    else if(rdy1)
      cnt <= cnt - 1;

  fair2: assume property (s_eventually rdy2);
  fair1: assume property (s_eventually rdy1);
  live: assert property (s_eventually cnt == 0);

endmodule
