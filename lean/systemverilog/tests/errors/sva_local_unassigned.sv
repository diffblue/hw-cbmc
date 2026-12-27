// a local variable is read before it is assigned (16.10)
module m(input logic clk, a, b, input logic [7:0] d);
  sequence s;
    int x;
    a ##1 (d == x) ##1 (b, x = d);
  endsequence
endmodule
