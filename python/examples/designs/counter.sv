module counter(input clk, input rst);

  reg [3:0] cnt;

  initial cnt = 0;

  always @(posedge clk)
    if(rst)
      cnt <= 0;
    else if(cnt != 12)
      cnt <= cnt + 1;
    else
      cnt <= 0;

  // holds
  p1: assert property (@(posedge clk) cnt <= 12);

  // fails: the counter reaches 11
  p2: assert property (@(posedge clk) cnt != 11);

  // reached after 3 clock cycles
  c1: cover property (@(posedge clk) cnt == 3);

  // never reached
  c2: cover property (@(posedge clk) cnt == 14);

endmodule
