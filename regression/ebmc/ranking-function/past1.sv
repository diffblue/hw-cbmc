// b is the previous value of a. With a = 1 forever, cnt stays at 5,
// and the property does not hold.

module top(input clk, input a, input b);

  reg [2:0] cnt = 0;

  always @(posedge clk)
    if(cnt == 0)
      cnt <= 3'd5;
    else if(!b)
      cnt <= cnt - 1;

  inv: assume property ($past(a) == b);
  live: assert property (s_eventually cnt == 0);

endmodule
