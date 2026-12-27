module sub;
  parameter type T = bit;
  T value;
endmodule

module main;
  sub instance1();

  // A defparam cannot override a type parameter (1800-2017 6.20.3).
  defparam instance1.T = 5;
endmodule
