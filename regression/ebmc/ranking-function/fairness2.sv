// fairness1.sv without the fairness assumption: the counter may
// stay at 1 forever.

module top(input clk, input rdy);

  reg [2:0] cnt = 0;

  always @(posedge clk)
    if(cnt == 0)
      cnt <= 3'd5;
    else if(cnt != 1 || rdy)
      cnt <= cnt - 1;

  live: assert property (s_eventually cnt == 0);

endmodule
