// a non-ANSI output port without a data type is a net (23.2.2.3)
module m(q);
  output q;
  initial q = 0;
endmodule
