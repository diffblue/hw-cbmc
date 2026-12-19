// variables assigned in one operand of an or are not visible in the other (16.10)
module m(input logic a, b, c, d, e, input int data);
  sequence s4;
    int x;
    (a ##1 (b, x = data) ##1 c) or (d ##1 (e == x));
  endsequence
endmodule
