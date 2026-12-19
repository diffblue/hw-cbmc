module m;
  typedef union tagged { void Invalid; int Valid; } VInt;
  VInt v;
  int k;
  initial begin
    if (v matches tagged Valid .n) k = n;
    else k = n;
  end
endmodule
