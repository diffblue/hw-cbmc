// a sequence match item may only assign local variables (16.10)
module m(input logic clk, a, b);
  int count;
  sequence s;
    (a, count = 1) ##1 b;
  endsequence
endmodule
