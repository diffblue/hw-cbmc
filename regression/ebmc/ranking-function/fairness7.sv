// Two fairness assumptions. The ranking function decreases when rdy1 or
// rdy2 holds, but increases on another step. The property does not hold.

module top(input clk, input rdy1, input rdy2);

  reg [1:0] cnt = 0;

  always @(posedge clk)
    if(cnt == 0)
      cnt <= 2;
    else if(rdy1 || rdy2)
      cnt <= cnt - 1;
    else if(cnt == 1)
      cnt <= 2;

  fair1: assume property (s_eventually rdy1);
  fair2: assume property (s_eventually rdy2);
  live: assert property (s_eventually cnt == 0);

endmodule
