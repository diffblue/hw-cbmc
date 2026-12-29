module sub;
  parameter P = 0;
  wire [7:0] value = P;
endmodule

module main;

  // The defparam does not select an element of the array
  // (1800-2017 23.10.1).
  sub a[2]();
  defparam a.P = 9;

endmodule
