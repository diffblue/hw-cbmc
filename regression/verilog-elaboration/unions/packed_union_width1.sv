module main;

  // The members of a packed union must have the same size (1800-2017
  // 7.3.1).
  typedef union packed { logic [7:0] w; logic [3:0] n; } u_t;
  u_t u;

endmodule
