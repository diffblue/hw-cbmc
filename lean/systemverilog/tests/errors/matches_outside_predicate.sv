module m;
  typedef union tagged { void Invalid; int Valid; } VInt;
  VInt v;
  bit b;
  initial b = v matches tagged Invalid;
endmodule
