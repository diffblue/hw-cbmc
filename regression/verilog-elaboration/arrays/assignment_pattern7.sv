module main;

  // 1800-2017 10.9.1: "It shall be an error to specify the same index
  // more than once in a single array pattern expression."
  int a[2] = '{0: 1, 0: 2, default: 3};

endmodule
