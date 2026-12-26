module main;

  typedef struct { int x; } st;

  // 1800-2017 10.9.2: the key of a structure assignment pattern is
  // a member name, a type, or default
  st s = '{1: 2};

endmodule
