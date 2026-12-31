// An illegal default member value (1800-2017 7.2.2)
module main;
  typedef union { int a = 1; int b; } t;
  t x;
endmodule
