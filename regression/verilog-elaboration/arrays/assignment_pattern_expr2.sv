module main;

  // 1800-2017 A.6.7.1: the type of an assignment pattern expression
  // may be given by a type parameter
  parameter type T = bit [1:0];

  T x = T'{1, 0};

  initial p0: assert (x == 2);

endmodule
