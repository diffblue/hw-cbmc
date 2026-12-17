module m;
  typedef struct { int a, b; } S;
  typedef union tagged { void Invalid; S Valid; } U;
  U u;
  initial case (u) matches
    tagged Valid '{.x} : ;
  endcase
endmodule
