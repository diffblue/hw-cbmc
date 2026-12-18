// 23.3.3, 6.22.3: unpacked structures of different types
typedef struct { int a; } s_t;
typedef struct { int a; } t_t;
module child(output s_t o);
endmodule
module top;
  t_t x;
  child c(.o(x));
endmodule
