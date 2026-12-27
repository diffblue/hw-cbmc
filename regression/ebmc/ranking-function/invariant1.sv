// The ranking function decreases only in the states that
// satisfy the invariant assumption.

module top(input clk, input rdy);

  reg [2:0] cnt = 0;

  always @(posedge clk)
    if(cnt == 0)
      cnt <= 3'd5;
    else if(rdy)
      cnt <= cnt - 1;

  inv: assume property (rdy);
  live: assert property (s_eventually cnt == 0);

endmodule
