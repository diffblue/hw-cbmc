// match items on a sequence that admits an empty match (16.10)
module m(input logic a, b, c, input int e);
  sequence s;
    int x;
    a ##1 (b[*0:1], x = e) ##1 c[*2];
  endsequence
endmodule
