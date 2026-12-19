module m;
  typedef union tagged { void Invalid; int Valid; } VInt;
  VInt v;
  int k;
  initial case (v) matches
    tagged Valid k : ;
  endcase
endmodule
