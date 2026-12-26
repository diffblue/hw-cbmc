module sub;
  parameter P = 0;
  wire [7:0] value = P;
endmodule

module main;

  sub instance1();

  // A defparam in a generate block must not change a parameter outside of
  // the hierarchy of that block (1800-2017 23.10.1).
  if(1) begin : block
    defparam instance1.P = 9;
  end

  p0: assert final (instance1.value == 0);

endmodule
