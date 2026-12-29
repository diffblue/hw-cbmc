module top(input clk, input en);
  // a counter modulo 10 has 10 reachable states, not 16
  reg [3:0] x;
  initial x = 0;
  always @(posedge clk)
    if(en) x <= x == 9 ? 0 : x + 1;
  assert property (x <= 9);
endmodule
