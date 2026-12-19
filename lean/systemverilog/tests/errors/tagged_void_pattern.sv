module m;
  typedef union tagged { void Invalid; int Valid; } VInt;
  VInt v;
  int n;
  initial if (v matches tagged Invalid .n) n = 1;
endmodule
