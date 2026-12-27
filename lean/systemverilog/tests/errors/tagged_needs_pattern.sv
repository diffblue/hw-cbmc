module m;
  typedef union tagged { void Invalid; int Valid; } VInt;
  VInt v;
  initial case (v) matches
    tagged Valid : ;
  endcase
endmodule
