// the types of local variables are those allowed in assertions (16.10, 16.6)
module m(input logic a, b);
  sequence s;
    event ev;
    a ##1 b;
  endsequence
endmodule
