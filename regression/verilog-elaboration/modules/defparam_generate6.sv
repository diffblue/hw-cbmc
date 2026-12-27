module sub;
  parameter P = 0;
  wire [7:0] value = P;
endmodule

module main;

  sub instance1();

  // The branch is a generate block, also without begin-end (1800-2017 27.5).
  // Hence, the instance is outside of the hierarchy of that block, 23.10.1.
  if(1)
    defparam instance1.P = 9;

endmodule
