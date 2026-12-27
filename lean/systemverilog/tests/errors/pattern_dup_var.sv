module m;
  typedef struct { int a, b; } S;
  typedef union tagged { void Invalid; S Valid; } U;
  U u;
  int n;
  initial if (u matches tagged Valid '{.x, .x}) n = x;
endmodule
