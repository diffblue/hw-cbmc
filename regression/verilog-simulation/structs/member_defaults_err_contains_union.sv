// An illegal default member value (1800-2017 7.2.2)
module main;
  typedef union { int i; int j; } u_t;
  typedef struct { int a = 1; u_t u; } t;
  t x;
endmodule
