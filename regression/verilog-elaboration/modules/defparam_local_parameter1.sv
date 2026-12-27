module sub;
  localparam L = 0;
  wire [7:0] value = L;
endmodule

module main;

  // Local parameters cannot be modified by a defparam (1800-2017 6.20.4).
  sub instance1();

  // The error is given at the module level as well.
  defparam instance1.L = 9;

endmodule
