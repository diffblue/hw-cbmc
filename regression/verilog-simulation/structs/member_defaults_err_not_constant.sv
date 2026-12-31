// An illegal default member value (1800-2017 7.2.2)
module main;
  int v;
  typedef struct { int a = v; } t;
  t x;
endmodule
