module sub #(localparam L1 = 1, L2 = 2) ();

endmodule

module main;

  // 1800-2017 6.20.1: local parameters cannot be overridden
  sub #(10, 20) submodule();

endmodule
