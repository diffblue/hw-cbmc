// x is assigned in both operands of an and: blocked (16.10)
module m(input logic clk, a, b, c, d, e, input int data, data1, data2);
  sequence s7;
    int x, y;
    ((a ##1 (b, x = data, y = data1) ##1 c)
      and (d ##1 (1'b1, x = data) ##0 (e == x))) ##1 (x == data2);
  endsequence
endmodule
