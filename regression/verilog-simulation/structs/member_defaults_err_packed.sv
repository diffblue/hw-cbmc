// An illegal default member value (1800-2017 7.2.2)
module main;
  typedef struct packed { bit [3:0] a = 1; } t;
  t x;
endmodule
