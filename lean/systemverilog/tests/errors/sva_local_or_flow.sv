// y does not flow out of an or that assigns it in one operand (16.10)
module m(input logic clk, a, b, c, d, e, input int data, data1, data2);
  sequence s5;
    int x, y;
    ((a ##1 (b, x = data, y = data1) ##1 c)
      or (d ##1 (1'b1, x = data) ##0 (e == x))) ##1 (y == data2);
  endsequence
endmodule
